//! Post-sale setup for Fixed-Supply LeanRWA (1,000,000 LRWA, Mint Authority REVOKED).
//! Opens custody, seals the LRWA mint and funds the farm and liquidity vaults.
use super::*;
use solana_system_interface::instruction as system;
use solana_sysvar::rent::Rent;

fn allocate(
    pid: &Key,
    accounts: &[AccountInfo],
    account: &AccountInfo,
    seed: &[u8],
    size: usize,
    owner: &Key,
    extra: u64,
) -> Result<Key, E> {
    let (key, bump) = Key::find_program_address(&[seed], pid);
    require(
        account.key == &key
            && account.owner == &Key::default()
            && account.is_writable
            && account.data_is_empty()
            && !account.executable,
        E::AccountAlreadyInitialized,
    )?;
    let rent = Rent::get()?
        .minimum_balance(size)
        .checked_add(extra)
        .ok_or(MATH)?;
    let amount = rent.saturating_sub(account.lamports());
    if amount > 0 {
        invoke_signed(
            &system::transfer(accounts[0].key, &key, amount),
            accounts,
            &[],
        )?;
    }
    for ix in [
        system::allocate(&key, size as u64),
        system::assign(&key, owner),
    ] {
        invoke_signed(&ix, accounts, &[&[seed, &[bump]]])?;
    }
    require(
        account.owner == owner && account.data_len() == size,
        E::InvalidAccountData,
    )?;
    Ok(key)
}

const ATA: Key = Key::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const LIQUIDITY_RESERVE: u64 = 150_000_000_000;

// Lean Launch mode 1 hands the mint and the protocol allocation to the same PDA.
// Consume that authority once. A failed transfer rolls back the entire instruction.
#[inline(never)]
fn seal_mint(a: &[AccountInfo], x: &AccountInfo, issuer: &AccountInfo, mint_bump: u8) -> ProgramResult {
    require(*x.key == X && x.owner == &TOKEN && x.data_len() == 82 && x.is_writable, E::InvalidAccountData)?;
    {
        let data = x.try_borrow_data()?;
        if data[..4] == [0; 4] {
            return Ok(());
        }
        require(data[..4] == [1,0,0,0] && &data[4..36] == issuer.key.as_ref(), E::InvalidAccountData)?;
    }
    invoke_signed(&Instruction {
        program_id: TOKEN,
        accounts: vec![Meta::new(*x.key, false), Meta::new_readonly(*issuer.key, true)],
        data: vec![6, 0, 0], // SPL SetAuthority(MintTokens, None)
    }, a, &[&[b"mint", &[mint_bump]]])
}

pub fn prepare(pid: &Key, a: &[AccountInfo]) -> ProgramResult {
    let [sponsor, tick, book, farm, bx, by, asset_x, proceeds, farm_vault, liquidity_vault, barn, barn_lrwa, x, y, issuer, token, sys, issuer_x] =
        a
    else {
        return Err(E::NotEnoughAccountKeys);
    };
    for (i, acc) in a.iter().enumerate() {
        require(!a[..i].iter().any(|k| k.key == acc.key), E::InvalidArgument)?;
    }
    require(
        sponsor.is_signer
            && sponsor.is_writable
            && sponsor.owner == sys.key
            && sponsor.data_is_empty()
            && *sys.key == Key::default()
            && sys.executable
            && *token.key == TOKEN
            && token.executable,
        E::InvalidArgument,
    )?;
    let (signer, mint_bump) = Key::find_program_address(&[b"mint"], pid);
    require(*issuer.key == signer, E::InvalidSeeds)?;
    let (ata, _) = Key::find_program_address(&[signer.as_ref(), TOKEN.as_ref(), X.as_ref()], &ATA);
    require(*issuer_x.key == ata, E::InvalidSeeds)?;
    asset(issuer_x, &X, &signer)?;
    let before = read(issuer_x, 64)?;
    let allocation = farm_lab::stream::FARM_RESERVE + LIQUIDITY_RESERVE;
    require(before >= allocation, E::InsufficientFunds)?;
    seal_mint(a, x, issuer, mint_bump)?;
    validate_mints(x, y, &signer)?;
    require(
        (allocation..=farm_lab::stream::START).contains(&read(x, 36)?),
        E::InvalidAccountData,
    )?;
    allocate(pid, a, tick, b"tick", TICK_LEN, pid, 0)?;
    allocate(pid, a, book, b"book", BOOK_LEN, pid, 0)?;
    let farm_key = allocate(pid, a, farm, b"farm", farm_lab::FARM_LEN, pid, 0)?;
    let barn_key = allocate(pid, a, barn, b"barn", farm_lab::barn::BARN_LEN, pid, 0)?;
    tick.try_borrow_mut_data()?[0] = 5;
    book.try_borrow_mut_data()?[0] = 2;
    barn.try_borrow_mut_data()?[0] = farm_lab::barn::BARN_TAG;

    let lp = derived(pid, b"lp");
    let treasury = derived(pid, b"treasury");
    for (account, seed, mint, owner, extra) in [
        (bx, b"working-x".as_slice(), x, lp, 0),
        (by, b"working-y", y, lp, 0),
        (asset_x, b"asset", x, treasury, 0),
        (proceeds, b"proceeds", y, treasury, 0),
        (farm_vault, b"farm_vault", x, farm_key, 0),
        (liquidity_vault, b"liquidity_vault", x, signer, 0),
        (barn_lrwa, b"barn_lrwa", x, barn_key, 0),
    ] {
        allocate(pid, a, account, seed, 165, &TOKEN, extra)?;
        let mut data = Vec::with_capacity(33);
        data.push(18); // InitializeAccount3
        data.extend_from_slice(owner.as_ref());
        invoke_signed(
            &Instruction {
                program_id: TOKEN,
                data,
                accounts: vec![
                    Meta::new(*account.key, false),
                    Meta::new_readonly(*mint.key, false),
                ],
            },
            a,
            &[],
        )?;
        asset(account, mint.key, &owner)?;
    }
    let seeds: &[&[u8]] = &[b"mint", &[mint_bump]];
    for (vault, amount) in [(farm_vault, farm_lab::stream::FARM_RESERVE), (liquidity_vault, LIQUIDITY_RESERVE)] {
        market::transfer_from_reserve(a, issuer, issuer_x, vault, amount, seeds)?;
        require(read(vault, 64)? == amount, E::InvalidAccountData)?;
    }
    let surplus = before - allocation;
    if surplus > 0 {
        let mut burn_data = Vec::with_capacity(9);
        burn_data.push(8); // SPL Token Burn
        burn_data.extend_from_slice(&surplus.to_le_bytes());
        invoke_signed(
            &Instruction {
                program_id: TOKEN,
                data: burn_data,
                accounts: vec![
                    Meta::new(*issuer_x.key, false),
                    Meta::new(*x.key, false),
                    Meta::new_readonly(*issuer.key, true),
                ],
            },
            a,
            &[seeds],
        )?;
    }
    require(read(issuer_x, 64)? == 0, E::InvalidAccountData)?;
    #[cfg(feature = "localnet-auto-activate")]
    farm_lab::activate(pid, farm, 0)?;
    Ok(())
}

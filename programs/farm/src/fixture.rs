//! Integrated 8-Pool Multi-xStocks (Token-2022) Fixed-Supply Farm + Real Yield Barn.
//!
//! Fixed Supply: 1,000,000 LRWA (Mint Authority REVOKED, Freeze Authority REVOKED).
//! - Farm rewards transfer from `[b"farm_vault"]` (250,000 LRWA reserve), never `MintTo`.
//! - Crop Growth: <48h Sprout (1.0x, 15% LRWA burn), 48-72h Seedling (1.0x),
//!   3-10d Growing (1.5x), >=11d Golden Harvest (2.0x).
//! - Real Yield Barn (`[b"barn"]`): receives 50% of all xStock deposit fees for $LRWA stakers.
use crate::barn::{Barn, BarnPosition, BARN_LEN, BARN_POS_LEN, BARN_POS_TAG};
use crate::stream::{
    split, weighted_staked_at, Position, Result, Stream, SubPool, MATH, POOL_COUNT,
};
use solana_account_info::AccountInfo;
use solana_cpi::{invoke, invoke_signed};
use solana_instruction::{AccountMeta, Instruction};
use solana_program_error::{ProgramError as Error, ProgramResult};
use solana_pubkey::Pubkey;
use solana_system_interface::instruction as system;
use solana_sysvar::{clock::Clock, rent::Rent, Sysvar};

const SYS: Pubkey = Pubkey::new_from_array([0; 32]);
const TOKEN: Pubkey = Pubkey::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022: Pubkey = Pubkey::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const ATA: Pubkey = Pubkey::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");

#[cfg(not(any(feature = "mainnet", feature = "devnet")))]
pub const FEE: Pubkey = Pubkey::new_from_array([51; 32]);
#[cfg(any(feature = "mainnet", feature = "devnet"))]
pub const FEE: Pubkey =
    Pubkey::from_str_const(include_str!("../../../config/fee-wallet.txt").trim_ascii());
#[cfg(not(any(feature = "mainnet", feature = "devnet")))]
const MINT: Pubkey = Pubkey::new_from_array([73; 32]);
#[cfg(any(feature = "mainnet", feature = "devnet"))]
const MINT: Pubkey = Pubkey::from_str_const(env!("LEANRWA_X"));

#[cfg(not(any(feature = "mainnet", feature = "devnet")))]
pub const XSTOCK_MINTS: [Pubkey; POOL_COUNT] = [
    Pubkey::new_from_array([81; 32]),
    Pubkey::new_from_array([82; 32]),
    Pubkey::new_from_array([83; 32]),
    Pubkey::new_from_array([84; 32]),
    Pubkey::new_from_array([85; 32]),
    Pubkey::new_from_array([86; 32]),
    Pubkey::new_from_array([87; 32]),
    Pubkey::new_from_array([88; 32]),
];
#[cfg(feature = "devnet")]
pub const XSTOCK_MINTS: [Pubkey; POOL_COUNT] = [
    Pubkey::from_str_const(env!("LEANRWA_XSTOCK_0")),
    Pubkey::from_str_const(env!("LEANRWA_XSTOCK_1")),
    Pubkey::from_str_const(env!("LEANRWA_XSTOCK_2")),
    Pubkey::from_str_const(env!("LEANRWA_XSTOCK_3")),
    Pubkey::from_str_const(env!("LEANRWA_XSTOCK_4")),
    Pubkey::from_str_const(env!("LEANRWA_XSTOCK_5")),
    Pubkey::from_str_const(env!("LEANRWA_XSTOCK_6")),
    Pubkey::from_str_const(env!("LEANRWA_XSTOCK_7")),
];
#[cfg(feature = "mainnet")]
pub const XSTOCK_MINTS: [Pubkey; POOL_COUNT] = [
    Pubkey::from_str_const("XsoCS1TfEyfFhfvj8EtZ528L3CaKBDBRqRapnBbDF2W"), // 0: SPYx
    Pubkey::from_str_const("Xs8S1uUs1zvS2p7iwtsG3b6fkhpvmwz4GYU3gWAmWHZ"), // 1: QQQx
    Pubkey::from_str_const("Xsc9qvGR1efVDFGLrVsmkzv3qi45LTBjeUKSPmx9qEh"), // 2: NVDAx
    Pubkey::from_str_const("XsDoVfqeBukxuZHWhdvWHBhgEHjGNst4MLodqsJHzoB"), // 3: TSLAx
    Pubkey::from_str_const("XsCPL9dNWBMvFtTmwcCA5v3xWPSMEBCszbQdiLLq6aN"), // 4: GOOGLx
    Pubkey::from_str_const("Xsv9hRk1z5ystj9MhnA7Lq4vjSsLwzL2nxrwmwtD3re"), // 5: GLDx
    Pubkey::from_str_const("Xs7ZdzSHLU9ftNJsii5fCeJhoRWSC32SQGzGQtePxNu"), // 6: COINx
    Pubkey::from_str_const("Xsa62P5mvPszXL1krVUnU5ar38bBSVcWAB6fmPCo5Zu"), // 7: METAx
];

pub const XSTOCK_DECIMALS: u8 = 8;
const REWARD_DECIMALS: u8 = 6;

const HEADER_LEN: usize = 73;
const SUBPOOL_LEN: usize = 32;
pub const FARM_LEN: usize = HEADER_LEN + POOL_COUNT * SUBPOOL_LEN; // 329 bytes
pub const FARM_TAG: u8 = if cfg!(feature = "integrated") { 3 } else { 1 };
const POS_TAG: u8 = 4;
const POS_LEN: usize = 58; // Adds staked_at: u64 at offset 42..50

fn checked_clock() -> Result<i64> {
    let c = Clock::get()?;
    #[cfg(not(any(feature = "mainnet", feature = "devnet")))]
    check(
        c.epoch == 0 && c.epoch_start_timestamp == 0,
        Error::InvalidArgument,
    )?;
    Ok(c.unix_timestamp)
}

fn check(ok: bool, error: Error) -> ProgramResult {
    if ok {
        Ok(())
    } else {
        Err(error)
    }
}

fn word<const N: usize>(buf: &[u8], at: usize) -> Result<[u8; N]> {
    buf.get(at..at + N)
        .ok_or(Error::InvalidAccountData)?
        .try_into()
        .map_err(|_| Error::InvalidAccountData)
}

fn number(buf: &[u8], at: usize) -> Result<u64> {
    Ok(u64::from_le_bytes(word(buf, at)?))
}

fn decimal(buf: &[u8], at: usize) -> Result<u128> {
    Ok(u128::from_le_bytes(word(buf, at)?))
}

fn unique(accounts: &[AccountInfo]) -> ProgramResult {
    for (i, a) in accounts.iter().enumerate() {
        check(
            !accounts[..i].iter().any(|b| b.key == a.key),
            Error::InvalidArgument,
        )?;
    }
    Ok(())
}

fn ata_address(owner: &Pubkey, mint: &Pubkey, token_program: &Pubkey) -> Pubkey {
    Pubkey::find_program_address(
        &[owner.as_ref(), token_program.as_ref(), mint.as_ref()],
        &ATA,
    )
    .0
}

fn transfer_sol<'a>(
    user: &AccountInfo<'a>,
    dest: &AccountInfo<'a>,
    sys: &AccountInfo<'a>,
    n: u64,
) -> ProgramResult {
    if n == 0 {
        return Ok(());
    }
    let before = user.lamports();
    let old = dest.lamports();
    invoke(
        &system::transfer(user.key, dest.key, n),
        &[user.clone(), dest.clone(), sys.clone()],
    )?;
    check(
        dest.lamports().checked_sub(old) == Some(n)
            && before.checked_sub(user.lamports()) == Some(n),
        Error::InvalidAccountData,
    )
}

fn validate_xstock_mint(mint: &AccountInfo, expected: &Pubkey) -> ProgramResult {
    check(
        mint.key == expected
            && !mint.executable
            && mint.owner == &TOKEN_2022
            && mint.data_len() >= 82,
        Error::InvalidAccountData,
    )?;
    let d = mint.try_borrow_data()?;
    check(
        d[44] == XSTOCK_DECIMALS && d[45] == 1,
        Error::InvalidAccountData,
    )
}

fn validate_xstock_account(
    acc: &AccountInfo,
    mint: &Pubkey,
    owner: &Pubkey,
    strict_custody: bool,
) -> ProgramResult {
    check(
        acc.is_writable
            && !acc.executable
            && acc.owner == &TOKEN_2022
            && acc.data_len() >= 165,
        Error::InvalidAccountData,
    )?;
    let d = acc.try_borrow_data()?;
    check(
        d[0..32] == mint.to_bytes()
            && d[32..64] == owner.to_bytes()
            && d[108] == 1
            && d[109..113] == [0; 4],
        Error::InvalidAccountData,
    )?;
    if strict_custody {
        check(
            d[72..76] == [0; 4] && d[129..133] == [0; 4],
            Error::InvalidAccountData,
        )?;
    }
    Ok(())
}

fn validate_fixed_lrwa_mint(mint: &AccountInfo) -> ProgramResult {
    check(
        mint.key == &MINT
            && !mint.executable
            && mint.owner == &TOKEN
            && mint.data_len() == 82,
        Error::InvalidAccountData,
    )?;
    let m = mint.try_borrow_data()?;
    // Fixed Supply guarantee: MintAuthority == None AND FreezeAuthority == None!
    check(
        m[..4] == [0; 4]
            && m[44] == REWARD_DECIMALS
            && m[45] == 1
            && m[46..50] == [0; 4],
        Error::InvalidAccountData,
    )
}

fn validate_spl_lrwa_account(acc: &AccountInfo, owner: &Pubkey, strict_custody: bool) -> ProgramResult {
    check(
        acc.is_writable
            && !acc.executable
            && acc.owner == &TOKEN
            && acc.data_len() == 165,
        Error::InvalidAccountData,
    )?;
    let t = acc.try_borrow_data()?;
    check(
        t[..32] == MINT.to_bytes()
            && t[32..64] == owner.to_bytes()
            && t[108] == 1
            && t[109..113] == [0; 4],
        Error::InvalidAccountData,
    )?;
    if strict_custody {
        check(
            t[72..76] == [0; 4] && t[129..133] == [0; 4],
            Error::InvalidAccountData,
        )?;
    }
    Ok(())
}

fn validate_hook_accounts(
    id: &Pubkey,
    core: &[AccountInfo],
    extra: &[AccountInfo],
) -> ProgramResult {
    check(extra.len() <= 16, Error::InvalidArgument)?;
    for (idx, acc) in extra.iter().enumerate() {
        check(
            acc.owner != id
                && !acc.is_signer
                && !core.iter().any(|c| c.key == acc.key)
                && !extra[..idx].iter().any(|prev| prev.key == acc.key),
            Error::InvalidArgument,
        )?;
    }
    Ok(())
}

struct TransferAccounts<'a, 'b> {
    src: &'a AccountInfo<'b>,
    mint: &'a AccountInfo<'b>,
    dst: &'a AccountInfo<'b>,
    authority: &'a AccountInfo<'b>,
    token_prog: &'a AccountInfo<'b>,
    hook_accounts: &'a [AccountInfo<'b>],
}

fn transfer_checked<'a>(
    token_program_id: &Pubkey,
    accts: TransferAccounts<'_, 'a>,
    amount: u64,
    decimals: u8,
    signer_seeds: Option<&[&[u8]]>,
) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    let TransferAccounts {
        src,
        mint,
        dst,
        authority,
        token_prog,
        hook_accounts,
    } = accts;
    let src_before = number(&src.try_borrow_data()?, 64)?;
    let dst_before = number(&dst.try_borrow_data()?, 64)?;
    let mut data = Vec::with_capacity(10);
    data.push(12u8); // TransferChecked
    data.extend_from_slice(&amount.to_le_bytes());
    data.push(decimals);
    let forward_hooks = token_program_id == &TOKEN_2022 && !hook_accounts.is_empty();
    let mut metas = Vec::with_capacity(if forward_hooks { 4 + hook_accounts.len() } else { 4 });
    metas.extend([
        AccountMeta::new(*src.key, false),
        AccountMeta::new_readonly(*mint.key, false),
        AccountMeta::new(*dst.key, false),
        AccountMeta::new_readonly(*authority.key, true),
    ]);
    if forward_hooks {
        for acc in hook_accounts {
            metas.push(AccountMeta {
                pubkey: *acc.key,
                is_signer: false,
                is_writable: acc.is_writable,
            });
        }
    }
    let ix = Instruction {
        program_id: *token_program_id,
        accounts: metas,
        data,
    };
    if forward_hooks {
        let mut infos = Vec::with_capacity(5 + hook_accounts.len());
        infos.extend([
            src.clone(),
            mint.clone(),
            dst.clone(),
            authority.clone(),
            token_prog.clone(),
        ]);
        infos.extend(hook_accounts.iter().cloned());
        match signer_seeds {
            Some(seeds) => invoke_signed(&ix, &infos, &[seeds])?,
            None => invoke(&ix, &infos)?,
        }
    } else {
        let infos = [
            src.clone(),
            mint.clone(),
            dst.clone(),
            authority.clone(),
            token_prog.clone(),
        ];
        match signer_seeds {
            Some(seeds) => invoke_signed(&ix, &infos, &[seeds])?,
            None => invoke(&ix, &infos)?,
        }
    }
    let src_after = number(&src.try_borrow_data()?, 64)?;
    let dst_after = number(&dst.try_borrow_data()?, 64)?;
    check(
        src_before.checked_sub(src_after) == Some(amount)
            && dst_after.checked_sub(dst_before) == Some(amount),
        Error::InvalidAccountData,
    )
}

fn burn_spl<'a>(
    src: &AccountInfo<'a>,
    mint: &AccountInfo<'a>,
    authority: &AccountInfo<'a>,
    token_prog: &AccountInfo<'a>,
    amount: u64,
    signer_seeds: &[&[u8]],
) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    let src_before = number(&src.try_borrow_data()?, 64)?;
    let supply_before = number(&mint.try_borrow_data()?, 36)?;
    let mut data = Vec::with_capacity(9);
    data.push(8u8); // SPL Burn
    data.extend_from_slice(&amount.to_le_bytes());
    let ix = Instruction {
        program_id: TOKEN,
        accounts: vec![
            AccountMeta::new(*src.key, false),
            AccountMeta::new(*mint.key, false),
            AccountMeta::new_readonly(*authority.key, true),
        ],
        data,
    };
    invoke_signed(
        &ix,
        &[src.clone(), mint.clone(), authority.clone(), token_prog.clone()],
        &[signer_seeds],
    )?;
    check(
        src_before.checked_sub(number(&src.try_borrow_data()?, 64)?) == Some(amount)
            && supply_before.checked_sub(number(&mint.try_borrow_data()?, 36)?) == Some(amount),
        Error::InvalidAccountData,
    )
}

fn state_with_pda<'a>(
    id: &Pubkey,
    account: &AccountInfo<'a>,
    create: Option<(&AccountInfo<'a>, &AccountInfo<'a>)>,
    seeds: &[&[u8]],
    (key, bump): (Pubkey, u8),
    size: usize,
    tag: u8,
) -> Result<bool> {
    check(key == *account.key, Error::InvalidSeeds)?;
    check(
        account.is_writable && !account.executable,
        Error::InvalidAccountData,
    )?;
    let fresh = account.owner == &SYS && account.try_borrow_data()?.is_empty();
    if fresh {
        let (user, sys) = create.ok_or(Error::UninitializedAccount)?;
        let needed = Rent::get()?
            .minimum_balance(size)
            .saturating_sub(account.lamports());
        transfer_sol(user, account, sys, needed)?;
        let bytes = [bump];
        let mut signed = seeds.to_vec();
        signed.push(&bytes);
        for instruction in [
            system::allocate(account.key, size as u64),
            system::assign(account.key, id),
        ] {
            invoke_signed(&instruction, &[account.clone(), sys.clone()], &[&signed])?;
        }
        let mut bytes = account.try_borrow_mut_data()?;
        check(
            account.owner == id && bytes.len() == size,
            Error::InvalidAccountData,
        )?;
        bytes[0] = tag;
    }
    let bytes = account.try_borrow_data()?;
    check(
        account.owner == id && bytes.len() == size && bytes[0] == tag,
        Error::InvalidAccountData,
    )?;
    Ok(fresh)
}

fn state<'a>(
    id: &Pubkey,
    account: &AccountInfo<'a>,
    create: Option<(&AccountInfo<'a>, &AccountInfo<'a>)>,
    seeds: &[&[u8]],
    size: usize,
    tag: u8,
) -> Result<bool> {
    let pda = Pubkey::find_program_address(seeds, id);
    state_with_pda(id, account, create, seeds, pda, size, tag)
}

fn load_farm_with_pda<'a>(
    pid: &Pubkey,
    farm: &AccountInfo<'a>,
    pda: (Pubkey, u8),
    create: Option<(&AccountInfo<'a>, &AccountInfo<'a>)>,
) -> Result<Stream> {
    if state_with_pda(pid, farm, create, &[b"farm"], pda, FARM_LEN, FARM_TAG)? {
        return Ok(Stream::default());
    }
    let a = farm.try_borrow_data()?;
    check(
        a[1..9] == [0; 8] && a[17..33] == [0; 16],
        Error::InvalidAccountData,
    )?;
    let mut pools = [SubPool::default(); POOL_COUNT];
    for (i, pool) in pools.iter_mut().enumerate() {
        let base = HEADER_LEN + i * SUBPOOL_LEN;
        pool.total = number(&a, base)?;
        pool.index = decimal(&a, base + 8)?;
        pool.remainder = number(&a, base + 24)?;
    }
    Ok(Stream {
        last: number(&a, 9)?,
        issued: number(&a, 33)?,
        supply: number(&a, 49)?,
        peak: number(&a, 57)?,
        claimed: number(&a, 65)?,
        budget_peak: number(&a, 41)?,
        pools,
    })
}

fn load_farm<'a>(
    pid: &Pubkey,
    farm: &AccountInfo<'a>,
    create: Option<(&AccountInfo<'a>, &AccountInfo<'a>)>,
) -> Result<Stream> {
    let pda = Pubkey::find_program_address(&[b"farm"], pid);
    load_farm_with_pda(pid, farm, pda, create)
}

#[cfg(feature = "integrated")]
pub fn activate(pid: &Pubkey, farm: &AccountInfo, start_at: u64) -> ProgramResult {
    check(
        *farm.key == Pubkey::find_program_address(&[b"farm"], pid).0
            && farm.owner == pid
            && farm.is_writable
            && !farm.executable
            && farm.try_borrow_data()?[..] == [0; FARM_LEN],
        Error::InvalidAccountData,
    )?;
    farm.try_borrow_mut_data()?[0] = FARM_TAG;
    let init = Stream {
        last: start_at,
        ..Stream::default()
    };
    store_farm(&init, farm)
}

fn store_farm(f: &Stream, farm: &AccountInfo) -> ProgramResult {
    let mut a = farm.try_borrow_mut_data()?;
    a[1..9].copy_from_slice(&[0; 8]);
    a[9..17].copy_from_slice(&f.last.to_le_bytes());
    a[17..33].copy_from_slice(&[0; 16]);
    a[33..41].copy_from_slice(&f.issued.to_le_bytes());
    a[41..49].copy_from_slice(&f.budget_peak.to_le_bytes());
    a[49..57].copy_from_slice(&f.supply.to_le_bytes());
    a[57..65].copy_from_slice(&f.peak.to_le_bytes());
    a[65..73].copy_from_slice(&f.claimed.to_le_bytes());
    for (i, pool) in f.pools.iter().enumerate() {
        let base = HEADER_LEN + i * SUBPOOL_LEN;
        a[base..base + 8].copy_from_slice(&pool.total.to_le_bytes());
        a[base + 8..base + 24].copy_from_slice(&pool.index.to_le_bytes());
        a[base + 24..base + 32].copy_from_slice(&pool.remainder.to_le_bytes());
    }
    Ok(())
}

fn store(
    f: &Stream,
    pool_id: u8,
    p: &Position,
    farm: &AccountInfo,
    pos: &AccountInfo,
) -> ProgramResult {
    store_farm(f, farm)?;
    let mut b = pos.try_borrow_mut_data()?;
    b[1..9].copy_from_slice(&p.balance.to_le_bytes());
    b[9..25].copy_from_slice(&p.checkpoint.to_le_bytes());
    b[25..41].copy_from_slice(&p.unpaid.to_le_bytes());
    b[41] = pool_id;
    b[42..50].copy_from_slice(&p.staked_at.to_le_bytes());
    b[50..58].copy_from_slice(&[0; 8]);
    Ok(())
}

fn accrue(pid: &Pubkey, farm: &AccountInfo, now: u64) -> Result<Stream> {
    #[cfg(target_os = "solana")]
    check(
        u64::try_from(checked_clock()?).ok() == Some(now),
        Error::InvalidArgument,
    )?;
    let mut f = load_farm(pid, farm, None)?;
    f.advance(now)?;
    Ok(f)
}

pub fn checkpoint(pid: &Pubkey, farm: &AccountInfo, now: u64) -> Result<u64> {
    let f = accrue(pid, farm, now)?;
    store_farm(&f, farm)?;
    Ok(f.supply)
}

#[cfg(feature = "integrated")]
pub fn reconcile(pid: &Pubkey, farm: &AccountInfo, now: u64, physical: u64) -> Result<u64> {
    #[cfg(target_os = "solana")]
    check(
        u64::try_from(checked_clock()?).ok() == Some(now),
        Error::InvalidArgument,
    )?;
    let mut f = load_farm(pid, farm, None)?;
    // During the 24h post-adoption warmup, farm.last is in the future; clamp
    // so burn reconciliation runs without starting emissions early.
    f.advance(now.max(f.last))?;
    f.observe_mint(physical)?;
    store_farm(&f, farm)?;
    Ok(f.supply)
}

pub fn market_delta(
    pid: &Pubkey,
    farm: &AccountInfo,
    now: u64,
    minted: u64,
    burned: u64,
) -> ProgramResult {
    let mut f = accrue(pid, farm, now)?;
    f.market(minted, burned)?;
    store_farm(&f, farm)
}

/// Dispatch all Farm & Real Yield Barn instructions:
/// - Tag 0 (Router 10): Direct xStock Deposit (`[0, pool_id, gross: u64, fee_bps: u16]`, 11 accts)
/// - Tag 1 (Router 11): Withdraw xStock + Harvest Fixed-Vault LRWA (`[1, pool_id]`, 11 accts)
/// - Tag 2 (Router 12): Atomic SOL-Zap Deposit Delta (`[2, pool_id, min_gross, prior, fee_bps]`, 11 accts)
/// - Tag 3 (Router 13): Real Yield Barn Stake LRWA (`[3, amount: u64]`, 8 accts)
/// - Tag 4 (Router 14): Real Yield Barn Claim xStock Fee (`[4, pool_id]`, 7 accts)
/// - Tag 5 (Router 15): Real Yield Barn Unstake LRWA (`[5, amount: u64]`, 7 accts)
pub fn process(id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let (tag, args) = data.split_first().ok_or(Error::InvalidInstructionData)?;
    match *tag {
        3 => return process_barn_stake(id, accounts, args),
        4 => return process_barn_claim(id, accounts, args),
        5 => return process_barn_unstake(id, accounts, args),
        _ => {}
    }

    let (count, len) = match tag {
        0 => (11, 11),
        1 => (11, 1),
        2 => (11, 19),
        _ => return Err(Error::InvalidInstructionData),
    };
    check(
        args.len() == len && accounts.len() >= count,
        Error::InvalidInstructionData,
    )?;
    let (core, extra) = accounts.split_at(count);
    unique(core)?;
    validate_hook_accounts(id, core, extra)?;

    let [user, farm, pos, xstock_mint, rest @ ..] = core else {
        return Err(Error::NotEnoughAccountKeys);
    };
    check(user.is_signer, Error::MissingRequiredSignature)?;
    check(
        user.owner == &SYS && user.data_is_empty() && !user.executable && user.is_writable,
        Error::InvalidAccountData,
    )?;

    let pool_id = usize::from(args[0]);
    check(pool_id < POOL_COUNT, Error::InvalidArgument)?;
    let expected_xstock = &XSTOCK_MINTS[pool_id];
    validate_xstock_mint(xstock_mint, expected_xstock)?;

    let (farm_key, farm_bump) = Pubkey::find_program_address(&[b"farm"], id);
    check(farm.key == &farm_key, Error::InvalidSeeds)?;
    let expected_vault = ata_address(&farm_key, expected_xstock, &TOKEN_2022);
    let timestamp = checked_clock()?;

    if *tag == 0 || *tag == 2 {
        let [user_x, vault_x, fee_x, token_2022, sys, barn_acc, barn_vault_x] = rest else {
            return Err(Error::NotEnoughAccountKeys);
        };
        check(
            sys.key == &SYS
                && sys.executable
                && !sys.is_writable
                && token_2022.key == &TOKEN_2022
                && token_2022.executable
                && !token_2022.is_writable,
            Error::IncorrectProgramId,
        )?;
        let (barn_key, _) = Pubkey::find_program_address(&[b"barn"], id);
        let expected_fee_ata = ata_address(&FEE, expected_xstock, &TOKEN_2022);
        let expected_barn_ata = ata_address(&barn_key, expected_xstock, &TOKEN_2022);
        check(
            vault_x.key == &expected_vault
                && fee_x.key == &expected_fee_ata
                && barn_acc.key == &barn_key
                && barn_vault_x.key == &expected_barn_ata,
            Error::InvalidSeeds,
        )?;
        validate_xstock_account(user_x, expected_xstock, user.key, false)?;
        validate_xstock_account(vault_x, expected_xstock, &farm_key, true)?;
        validate_xstock_account(fee_x, expected_xstock, &FEE, false)?;
        validate_xstock_account(barn_vault_x, expected_xstock, &barn_key, true)?;
        check(
            barn_acc.owner == id
                && barn_acc.is_writable
                && !barn_acc.executable
                && barn_acc.data_len() == BARN_LEN,
            Error::InvalidAccountData,
        )?;

        let (gross, fee_bps) = if *tag == 0 {
            (number(args, 1)?, u16::from_le_bytes(word(args, 9)?))
        } else {
            let min_gross = number(args, 1)?;
            let prior_balance = number(args, 9)?;
            let bps = u16::from_le_bytes(word(args, 17)?);
            let live_balance = number(&user_x.try_borrow_data()?, 64)?;
            let delta = live_balance
                .checked_sub(prior_balance)
                .ok_or(Error::InvalidArgument)?;
            check(min_gross > 0 && delta >= min_gross, Error::Custom(7))?;
            (delta, bps)
        };

        let (net, fee) = split(gross, fee_bps)?;
        let now = u64::try_from(timestamp).map_err(|_| Error::InvalidArgument)?;
        let (barn_fee, wallet_fee) = {
            let mut barn_data = barn_acc.try_borrow_mut_data()?;
            let mut barn = Barn::unpack(&barn_data)?;
            let barn_now = now.max(barn.last);
            barn.advance(&mut barn_data, barn_now)?;
            let fees = barn.split_and_credit_fee(pool_id, fee)?;
            barn.pack(&mut barn_data)?;
            fees
        };

        let create = Some((user, sys));
        let mut f = load_farm_with_pda(id, farm, (farm_key, farm_bump), create)?;
        // Refuse new deposits into an issuer-impaired pool vault.
        check(
            number(&vault_x.try_borrow_data()?, 64)? >= f.pools[pool_id].total,
            Error::InvalidAccountData,
        )?;
        let fresh_pos = state(
            id,
            pos,
            create,
            &[b"stake", &[pool_id as u8], user.key.as_ref()],
            POS_LEN,
            POS_TAG,
        )?;
        let mut p = if fresh_pos {
            Position::default()
        } else {
            let b = pos.try_borrow_data()?;
            check(
                b[41] == pool_id as u8 && b[50..58] == [0; 8],
                Error::InvalidAccountData,
            )?;
            Position {
                balance: number(&b, 1)?,
                checkpoint: decimal(&b, 9)?,
                unpaid: decimal(&b, 25)?,
                staked_at: number(&b, 42)?,
            }
        };

        let farm_now = now.max(f.last);
        f.advance_position(pool_id, &mut p, farm_now)?;
        p.staked_at = weighted_staked_at(p.balance, p.staked_at, net, farm_now)?;
        p.balance = p.balance.checked_add(net).ok_or(MATH)?;
        f.pools[pool_id].total = f.pools[pool_id].total.checked_add(net).ok_or(MATH)?;

        transfer_checked(
            &TOKEN_2022,
            TransferAccounts {
                src: user_x,
                mint: xstock_mint,
                dst: vault_x,
                authority: user,
                token_prog: token_2022,
                hook_accounts: extra,
            },
            net,
            XSTOCK_DECIMALS,
            None,
        )?;
        transfer_checked(
            &TOKEN_2022,
            TransferAccounts {
                src: user_x,
                mint: xstock_mint,
                dst: barn_vault_x,
                authority: user,
                token_prog: token_2022,
                hook_accounts: extra,
            },
            barn_fee,
            XSTOCK_DECIMALS,
            None,
        )?;
        transfer_checked(
            &TOKEN_2022,
            TransferAccounts {
                src: user_x,
                mint: xstock_mint,
                dst: fee_x,
                authority: user,
                token_prog: token_2022,
                hook_accounts: extra,
            },
            wallet_fee,
            XSTOCK_DECIMALS,
            None,
        )?;
        check(
            number(&vault_x.try_borrow_data()?, 64)? >= f.pools[pool_id].total,
            Error::InvalidAccountData,
        )?;
        return store(&f, pool_id as u8, &p, farm, pos);
    }

    // Tag 1 (Router 11): Withdraw full xStock principal + pay Fixed-Vault LRWA with Crop Growth & <48h burn.
    let [vault_x, user_x, token_2022, reward_mint, dst, farm_vault, token] = rest else {
        return Err(Error::NotEnoughAccountKeys);
    };
    let (farm_vault_key, _) = Pubkey::find_program_address(&[b"farm_vault"], id);
    check(
        farm_vault.key == &farm_vault_key
            && token.key == &TOKEN
            && token.executable
            && !token.is_writable
            && token_2022.key == &TOKEN_2022
            && token_2022.executable
            && !token_2022.is_writable,
        Error::IncorrectProgramId,
    )?;
    check(vault_x.key == &expected_vault, Error::InvalidSeeds)?;
    validate_xstock_account(vault_x, expected_xstock, &farm_key, true)?;
    validate_xstock_account(user_x, expected_xstock, user.key, false)?;

    // Enforce Fixed Supply (MintAuthority == None, FreezeAuthority == None)!
    check(reward_mint.is_writable, Error::InvalidAccountData)?;
    validate_fixed_lrwa_mint(reward_mint)?;
    validate_spl_lrwa_account(dst, user.key, false)?;
    validate_spl_lrwa_account(farm_vault, &farm_key, true)?;

    let mut f = load_farm_with_pda(id, farm, (farm_key, farm_bump), None)?;
    state(
        id,
        pos,
        None,
        &[b"stake", &[pool_id as u8], user.key.as_ref()],
        POS_LEN,
        POS_TAG,
    )?;
    let mut p = {
        let b = pos.try_borrow_data()?;
        check(
            b[41] == pool_id as u8 && b[50..58] == [0; 8],
            Error::InvalidAccountData,
        )?;
        Position {
            balance: number(&b, 1)?,
            checkpoint: decimal(&b, 9)?,
            unpaid: decimal(&b, 25)?,
            staked_at: number(&b, 42)?,
        }
    };

    let now = u64::try_from(timestamp).unwrap_or(0).max(f.last);
    f.advance_position(pool_id, &mut p, now)?;

    let prior_supply = number(&reward_mint.try_borrow_data()?, 36)?;
    let vault_available = number(&farm_vault.try_borrow_data()?, 64)?;
    let vault_x_before = number(&vault_x.try_borrow_data()?, 64)?;
    let pool_total_before = f.pools[pool_id].total;
    let (principal, payout, early_burn) = f.exit(pool_id, &mut p, prior_supply, now, vault_available)?;
    // If issuer permanentDelegate reduced vault balance below tracked total,
    // settle pro-rata so remaining farmers are never permanently locked.
    let actual_principal = if vault_x_before >= pool_total_before || pool_total_before == 0 {
        principal
    } else {
        (u128::from(principal) * u128::from(vault_x_before) / u128::from(pool_total_before)) as u64
    };

    store(&f, pool_id as u8, &p, farm, pos)?;

    let farm_seeds: &[&[u8]] = &[b"farm", &[farm_bump]];
    // 1. Return staked xStock principal (pro-rata only if issuer-impaired).
    transfer_checked(
        &TOKEN_2022,
        TransferAccounts {
            src: vault_x,
            mint: xstock_mint,
            dst: user_x,
            authority: farm,
            token_prog: token_2022,
            hook_accounts: extra,
        },
        actual_principal,
        XSTOCK_DECIMALS,
        Some(farm_seeds),
    )?;
    if vault_x_before >= pool_total_before {
        check(
            number(&vault_x.try_borrow_data()?, 64)? >= f.pools[pool_id].total,
            Error::InvalidAccountData,
        )?;
    }

    // 2. Transfer earned LRWA (with Crop Growth multiplier) from Fixed Farm Vault.
    transfer_checked(
        &TOKEN,
        TransferAccounts {
            src: farm_vault,
            mint: reward_mint,
            dst,
            authority: farm,
            token_prog: token,
            hook_accounts: &[],
        },
        payout,
        REWARD_DECIMALS,
        Some(farm_seeds),
    )?;

    // 3. Permanently burn 15% early-harvest tax (<48h) from Fixed Farm Vault!
    burn_spl(farm_vault, reward_mint, farm, token, early_burn, farm_seeds)
}

/// Tag 3 (Router 13): Stake fixed-supply $LRWA in the Real Yield Barn.
/// Data: `[3, amount: u64]`. Accounts (8):
/// `wallet+ barn+ barn_stake+ lrwa_mint user_lrwa_ata+ barn_lrwa_vault+ spl_token system`.
fn process_barn_stake(id: &Pubkey, accounts: &[AccountInfo], args: &[u8]) -> ProgramResult {
    check(args.len() == 8 && accounts.len() == 8, Error::InvalidInstructionData)?;
    unique(accounts)?;
    let [user, barn_acc, bpos_acc, lrwa_mint, user_lrwa, barn_lrwa, token, sys] = accounts else {
        return Err(Error::NotEnoughAccountKeys);
    };
    check(user.is_signer && user.is_writable && user.owner == &SYS && user.data_is_empty(), Error::MissingRequiredSignature)?;
    check(
        token.key == &TOKEN && token.executable && !token.is_writable && sys.key == &SYS && sys.executable && !sys.is_writable,
        Error::IncorrectProgramId,
    )?;
    let (barn_key, _) = Pubkey::find_program_address(&[b"barn"], id);
    let (barn_lrwa_key, _) = Pubkey::find_program_address(&[b"barn_lrwa"], id);
    check(barn_acc.key == &barn_key && barn_lrwa.key == &barn_lrwa_key, Error::InvalidSeeds)?;
    check(barn_acc.owner == id && barn_acc.is_writable && !barn_acc.executable && barn_acc.data_len() == BARN_LEN, Error::InvalidAccountData)?;
    validate_fixed_lrwa_mint(lrwa_mint)?;
    validate_spl_lrwa_account(user_lrwa, user.key, false)?;
    validate_spl_lrwa_account(barn_lrwa, &barn_key, true)?;

    let amount = number(args, 0)?;
    let fresh = state(
        id,
        bpos_acc,
        Some((user, sys)),
        &[b"barn_stake", user.key.as_ref()],
        BARN_POS_LEN,
        BARN_POS_TAG,
    )?;
    let now = u64::try_from(checked_clock()?).map_err(|_| Error::InvalidArgument)?;
    {
        let mut barn_data = barn_acc.try_borrow_mut_data()?;
        let mut bpos_data = bpos_acc.try_borrow_mut_data()?;
        let mut barn = Barn::unpack(&barn_data)?;
        let barn_now = now.max(barn.last);
        barn.advance(&mut barn_data, barn_now)?;
        let mut bpos = if fresh {
            BarnPosition {
                staked: 0,
                checkpoints: barn.acc_per_share,
                unpaid_scaled: [0; POOL_COUNT],
            }
        } else {
            BarnPosition::unpack(&bpos_data)?
        };
        barn.stake(&mut bpos, amount)?;
        barn.pack(&mut barn_data)?;
        bpos.pack(&mut bpos_data)?;
    }
    transfer_checked(
        &TOKEN,
        TransferAccounts {
            src: user_lrwa,
            mint: lrwa_mint,
            dst: barn_lrwa,
            authority: user,
            token_prog: token,
            hook_accounts: &[],
        },
        amount,
        REWARD_DECIMALS,
        None,
    )
}

/// Tag 4 (Router 14): Claim accrued real xStock yield from the Real Yield Barn.
/// Data: `[4, pool_id: u8]`. Accounts (7 + optional Token-2022 TransferHook extra accounts):
/// `wallet+ barn+ barn_stake+ xstock_mint barn_xstock_vault+ user_xstock_ata+ token_2022 [hook...]`.
fn process_barn_claim(id: &Pubkey, accounts: &[AccountInfo], args: &[u8]) -> ProgramResult {
    check(args.len() == 1 && accounts.len() >= 7, Error::InvalidInstructionData)?;
    let (core, extra) = accounts.split_at(7);
    unique(core)?;
    validate_hook_accounts(id, core, extra)?;
    let [user, barn_acc, bpos_acc, xstock_mint, barn_vault_x, user_x, token_2022] = core else {
        return Err(Error::NotEnoughAccountKeys);
    };
    check(user.is_signer && user.owner == &SYS && user.data_is_empty(), Error::MissingRequiredSignature)?;
    check(token_2022.key == &TOKEN_2022 && token_2022.executable && !token_2022.is_writable, Error::IncorrectProgramId)?;
    let pool_id = usize::from(args[0]);
    check(pool_id < POOL_COUNT, Error::InvalidArgument)?;
    let expected_xstock = &XSTOCK_MINTS[pool_id];
    validate_xstock_mint(xstock_mint, expected_xstock)?;

    let (barn_key, barn_bump) = Pubkey::find_program_address(&[b"barn"], id);
    let expected_barn_ata = ata_address(&barn_key, expected_xstock, &TOKEN_2022);
    check(barn_acc.key == &barn_key && barn_vault_x.key == &expected_barn_ata, Error::InvalidSeeds)?;
    check(barn_acc.owner == id && barn_acc.is_writable && !barn_acc.executable && barn_acc.data_len() == BARN_LEN, Error::InvalidAccountData)?;
    validate_xstock_account(barn_vault_x, expected_xstock, &barn_key, true)?;
    validate_xstock_account(user_x, expected_xstock, user.key, false)?;

    state(id, bpos_acc, None, &[b"barn_stake", user.key.as_ref()], BARN_POS_LEN, BARN_POS_TAG)?;
    let now = u64::try_from(checked_clock()?).map_err(|_| Error::InvalidArgument)?;
    let vault_bal = number(&barn_vault_x.try_borrow_data()?, 64)?;
    let actual_payout = {
        let mut barn_data = barn_acc.try_borrow_mut_data()?;
        let mut bpos_data = bpos_acc.try_borrow_mut_data()?;
        let mut barn = Barn::unpack(&barn_data)?;
        let barn_now = now.max(barn.last);
        barn.advance(&mut barn_data, barn_now)?;
        let outstanding = barn.total_rewards[pool_id]
            .checked_sub(barn.total_claimed[pool_id])
            .ok_or(MATH)?;
        let mut bpos = BarnPosition::unpack(&bpos_data)?;
        let due = barn.claim(&mut bpos, pool_id)?;
        barn.pack(&mut barn_data)?;
        bpos.pack(&mut bpos_data)?;
        if due == 0 || vault_bal >= outstanding {
            due
        } else if outstanding == 0 {
            0
        } else {
            u64::try_from(u128::from(due) * u128::from(vault_bal) / u128::from(outstanding))
                .map_err(|_| MATH)?
                .min(vault_bal)
        }
    };

    if actual_payout == 0 {
        return Ok(());
    }
    let barn_seeds: &[&[u8]] = &[b"barn", &[barn_bump]];
    transfer_checked(
        &TOKEN_2022,
        TransferAccounts {
            src: barn_vault_x,
            mint: xstock_mint,
            dst: user_x,
            authority: barn_acc,
            token_prog: token_2022,
            hook_accounts: extra,
        },
        actual_payout,
        XSTOCK_DECIMALS,
        Some(barn_seeds),
    )
}

/// Tag 5 (Router 15): Unstake $LRWA from the Real Yield Barn (0 lockup, 0 penalty).
/// Data: `[5, amount: u64]`. Accounts (7):
/// `wallet+ barn+ barn_stake+ lrwa_mint barn_lrwa_vault+ user_lrwa_ata+ spl_token`.
fn process_barn_unstake(id: &Pubkey, accounts: &[AccountInfo], args: &[u8]) -> ProgramResult {
    check(args.len() == 8 && accounts.len() == 7, Error::InvalidInstructionData)?;
    unique(accounts)?;
    let [user, barn_acc, bpos_acc, lrwa_mint, barn_lrwa, user_lrwa, token] = accounts else {
        return Err(Error::NotEnoughAccountKeys);
    };
    check(user.is_signer && user.owner == &SYS && user.data_is_empty(), Error::MissingRequiredSignature)?;
    check(token.key == &TOKEN && token.executable && !token.is_writable, Error::IncorrectProgramId)?;
    let (barn_key, barn_bump) = Pubkey::find_program_address(&[b"barn"], id);
    let (barn_lrwa_key, _) = Pubkey::find_program_address(&[b"barn_lrwa"], id);
    check(barn_acc.key == &barn_key && barn_lrwa.key == &barn_lrwa_key, Error::InvalidSeeds)?;
    check(barn_acc.owner == id && barn_acc.is_writable && !barn_acc.executable && barn_acc.data_len() == BARN_LEN, Error::InvalidAccountData)?;
    validate_fixed_lrwa_mint(lrwa_mint)?;
    validate_spl_lrwa_account(barn_lrwa, &barn_key, true)?;
    validate_spl_lrwa_account(user_lrwa, user.key, false)?;

    let amount = number(args, 0)?;
    state(id, bpos_acc, None, &[b"barn_stake", user.key.as_ref()], BARN_POS_LEN, BARN_POS_TAG)?;
    let now = u64::try_from(checked_clock()?).map_err(|_| Error::InvalidArgument)?;
    {
        let mut barn_data = barn_acc.try_borrow_mut_data()?;
        let mut bpos_data = bpos_acc.try_borrow_mut_data()?;
        let mut barn = Barn::unpack(&barn_data)?;
        let barn_now = now.max(barn.last);
        barn.advance(&mut barn_data, barn_now)?;
        let mut bpos = BarnPosition::unpack(&bpos_data)?;
        barn.unstake(&mut bpos, amount)?;
        barn.pack(&mut barn_data)?;
        bpos.pack(&mut bpos_data)?;
    }

    let barn_seeds: &[&[u8]] = &[b"barn", &[barn_bump]];
    transfer_checked(
        &TOKEN,
        TransferAccounts {
            src: barn_lrwa,
            mint: lrwa_mint,
            dst: user_lrwa,
            authority: barn_acc,
            token_prog: token,
            hook_accounts: &[],
        },
        amount,
        REWARD_DECIMALS,
        Some(barn_seeds),
    )
}

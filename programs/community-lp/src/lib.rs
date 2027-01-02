//! LeanRWA Hybrid Permanent Self-Growing Community LP (fixed 2% wSOL Meteora DAMM v2).
//!
//! - 100% independent of Pool #1 and Observer.
//! - Protocol Vault position is permanently locked (`permanent_lock_position`) at creation and
//!   on every compound / donation. Nobody can ever withdraw or unlock it.
//! - Community LP members retain 100% withdrawal rights over their own unlocked principal.
//! - All claimed LP wSOL fees (both Vault and Members) split 50% / 50%:
//!   50% to the recipient (fee_wallet or member), 50% into the vault's compound_y account.
//! - Permissionless `compound` uses <= 1% of active Pool #2 wSOL, enforces 97% pre-swap spot
//!   output floor and <= +3% spot impact cap, adds liquidity to Vault, and permanently locks it.
//! - Permissionless `rescue_compound` (Tag 10) moves compound_x/compound_y to `FEE_WALLET` only
//!   if Pool #2 has not compounded for 30 days AND its Meteora terms/status are unhealthy.
//! - Zero admin, zero pause, zero performance fee, zero upgrade authority once finalized.
#![allow(unexpected_cfgs)]
mod math;

use solana_account_info::AccountInfo;
use solana_cpi::invoke_signed;
use solana_instruction::{AccountMeta as Meta, Instruction};
use solana_program_error::{ProgramError as E, ProgramResult};
use solana_pubkey::Pubkey as Key;
use solana_system_interface::instruction as system;
use solana_sysvar::{clock::Clock, rent::Rent, Sysvar};

solana_program_entrypoint::entrypoint!(process);

const CP: Key = Key::from_str_const("cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG");
const X: Key = Key::from_str_const("ZyiVERkaDkcs9x2puDE3pB4qhFd4tKHHLJaiz2ALRWA");
const Y: Key = Key::from_str_const("So11111111111111111111111111111111111111112");
const FEE_WALLET: Key = Key::from_str_const("5PijEukeCgW5pbg6rp3K9T8V8tJkebgwnAcfUud77Cdm");
const AUTH: Key = Key::from_str_const("HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC");
const EVENT: Key = Key::from_str_const("3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet");
const TOKEN: Key = Key::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const T22: Key = Key::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const ATA: Key = Key::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const LOADER: Key = Key::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");

const MIN_POSITION: u128 = 2 << 64;
const VAULT_MAGIC: &[u8; 8] = b"LRWLPV03";
const VAULT_LEN: usize = 240;
const MEMBER_MAGIC: &[u8; 8] = b"LRWLMEM1";
const MEMBER_LEN: usize = 16;

const TAG_INIT: u8 = 0;
const TAG_ADD_MEMBER: u8 = 1;
const TAG_REMOVE_MEMBER: u8 = 2;
const TAG_CLAIM_MEMBER: u8 = 3;
const TAG_CLOSE_MEMBER: u8 = 4;
const TAG_CLAIM_VAULT: u8 = 5;
const TAG_COMPOUND: u8 = 6;
const TAG_ADD_PERMANENT: u8 = 7;
const TAG_LOCK_MEMBER: u8 = 8;
const TAG_CLAIM_REWARD: u8 = 9;
const TAG_RESCUE_COMPOUND: u8 = 10;

const IX_INIT_POOL: [u8; 8] = [95, 180, 10, 172, 84, 174, 232, 40];
const IX_CREATE_POS: [u8; 8] = [48, 215, 197, 153, 96, 203, 180, 133];
const IX_ADD_LIQ: [u8; 8] = [181, 157, 89, 67, 143, 182, 52, 72];
const IX_REMOVE_LIQ: [u8; 8] = [80, 85, 209, 72, 24, 206, 177, 108];
const IX_CLAIM_FEE: [u8; 8] = [180, 38, 154, 17, 133, 33, 162, 211];
const IX_CLOSE_POS: [u8; 8] = [123, 134, 81, 0, 49, 68, 98, 98];
const IX_PERM_LOCK: [u8; 8] = [165, 176, 125, 6, 231, 171, 186, 213];
const IX_SWAP2: [u8; 8] = [65, 75, 63, 76, 235, 91, 91, 136];
const IX_CLAIM_REWARD: [u8; 8] = [149, 95, 181, 242, 94, 90, 158, 162];

const BAD: E = E::InvalidAccountData;
const ARGS: E = E::InvalidInstructionData;
const EARLY: E = E::Custom(1);
const EMPTY: E = E::Custom(2);
const LIMIT: E = E::Custom(3);
const MISMATCH: E = E::Custom(4);
const EXPIRED: E = E::Custom(5);
const DUST: E = E::Custom(6);
const GUARD: E = E::Custom(7);

fn check(ok: bool, err: E) -> ProgramResult {
    if ok {
        Ok(())
    } else {
        Err(err)
    }
}
fn u64at(d: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(d[i..i + 8].try_into().unwrap())
}
fn word(d: &[u8], i: usize) -> u128 {
    u128::from_le_bytes(d[i..i + 16].try_into().unwrap())
}
fn counter(d: &[u8], i: usize) -> [u128; 2] {
    [word(d, i), word(d, i + 16)]
}
fn key_at(d: &[u8], i: usize) -> Key {
    let raw: [u8; 32] = d[i..i + 32].try_into().unwrap();
    Key::new_from_array(raw)
}
fn pda(id: &Key, seeds: &[&[u8]]) -> Key {
    Key::find_program_address(seeds, id).0
}
fn derive_pool_pdas(cfg: &Key) -> (Key, Key, Key) {
    let (a, b) = if X.as_ref() >= Y.as_ref() {
        (X, Y)
    } else {
        (Y, X)
    };
    let pool = pda(&CP, &[b"pool", cfg.as_ref(), a.as_ref(), b.as_ref()]);
    let rx = pda(&CP, &[b"token_vault", X.as_ref(), pool.as_ref()]);
    let ry = pda(&CP, &[b"token_vault", Y.as_ref(), pool.as_ref()]);
    (pool, rx, ry)
}
fn ro(a: &AccountInfo) -> Meta {
    Meta::new_readonly(*a.key, false)
}
fn rw(a: &AccountInfo) -> Meta {
    Meta::new(*a.key, false)
}
fn sign(a: &AccountInfo) -> Meta {
    Meta::new_readonly(*a.key, true)
}
fn pay(a: &AccountInfo) -> Meta {
    Meta::new(*a.key, true)
}
fn send(
    a: &[AccountInfo],
    program_id: Key,
    accounts: Vec<Meta>,
    data: Vec<u8>,
    seeds: &[&[&[u8]]],
) -> ProgramResult {
    invoke_signed(
        &Instruction {
            program_id,
            accounts,
            data,
        },
        a,
        seeds,
    )
}
fn blank(a: &AccountInfo) -> bool {
    *a.owner == Key::default() && a.data_is_empty() && !a.executable
}
fn unique(a: &[AccountInfo]) -> ProgramResult {
    for (i, t) in a.iter().enumerate() {
        check(!a[..i].iter().any(|u| u.key == t.key), E::InvalidArgument)?;
    }
    Ok(())
}

fn alloc_pda(
    a: &[AccountInfo],
    payer: &AccountInfo,
    target: &AccountInfo,
    owner: &Key,
    space: usize,
    seeds: &[&[u8]],
    magic: Option<&[u8; 8]>,
) -> ProgramResult {
    let lamports = Rent::get()?
        .minimum_balance(space)
        .saturating_sub(target.lamports());
    if lamports > 0 {
        invoke_signed(&system::transfer(payer.key, target.key, lamports), a, &[])?;
    }
    invoke_signed(&system::allocate(target.key, space as u64), a, &[seeds])?;
    invoke_signed(&system::assign(target.key, owner), a, &[seeds])?;
    if let Some(tag) = magic {
        target.try_borrow_mut_data()?[..8].copy_from_slice(tag);
    }
    Ok(())
}

fn init_token_account(
    a: &[AccountInfo],
    payer: &AccountInfo,
    target: &AccountInfo,
    mint: &AccountInfo,
    owner: &Key,
    seeds: &[&[u8]],
) -> ProgramResult {
    alloc_pda(a, payer, target, &TOKEN, 165, seeds, None)?;
    let mut data = Vec::with_capacity(33);
    data.push(18u8); // SPL Token InitializeAccount3
    data.extend_from_slice(owner.as_ref());
    send(a, TOKEN, vec![rw(target), ro(mint)], data, &[])
}

fn token_balance(a: &AccountInfo, mint: &Key, owner: &Key) -> Result<u64, E> {
    let d = a.try_borrow_data()?;
    check(
        a.owner == &TOKEN
            && d.len() == 165
            && &d[..32] == mint.as_ref()
            && &d[32..64] == owner.as_ref()
            && d[72..76] == [0; 4]
            && d[108] == 1
            && d[109..113] == u32::from(*mint == Y).to_le_bytes()
            && d[129..133] == [0; 4],
        BAD,
    )?;
    let amount = u64at(&d, 64);
    if *mint == Y {
        check(
            a.lamports()
                .checked_sub(u64at(&d, 113))
                .is_some_and(|backing| backing >= amount),
            BAD,
        )?;
    }
    Ok(amount)
}

fn verify_mints<'a>(x: &AccountInfo<'a>, y: &AccountInfo<'a>) -> ProgramResult {
    for (acc, dec) in [(x, 6u8), (y, 9u8)] {
        let d = acc.try_borrow_data()?;
        check(
            acc.owner == &TOKEN && d.len() == 82 && d[44] == dec && d[45] == 1,
            BAD,
        )?;
    }
    Ok(())
}

#[derive(Default, Copy, Clone)]
struct VaultState {
    last_vault_claim: u64,
    last_compound: u64,
    total_to_fee_wallet: u64,
    total_to_compound: u64,
    total_compounded_wsol: u64,
    total_locked_added: u128,
    total_direct_compound_y: u64,
    pool: Key,
    rx: Key,
    ry: Key,
    cfg: Key,
    total_rescued_wsol: u64,
}

impl VaultState {
    fn load(pid: &Key, a: &AccountInfo) -> Result<Self, E> {
        let d = a.try_borrow_data()?;
        check(
            a.owner == pid
                && d.len() == VAULT_LEN
                && &d[..8] == VAULT_MAGIC
                && &d[8..40] == a.key.as_ref(),
            BAD,
        )?;
        Ok(Self {
            last_vault_claim: u64at(&d, 40),
            last_compound: u64at(&d, 48),
            total_to_fee_wallet: u64at(&d, 56),
            total_to_compound: u64at(&d, 64),
            total_compounded_wsol: u64at(&d, 72),
            total_locked_added: word(&d, 80),
            total_direct_compound_y: u64at(&d, 96),
            pool: key_at(&d, 104),
            rx: key_at(&d, 136),
            ry: key_at(&d, 168),
            cfg: key_at(&d, 200),
            total_rescued_wsol: u64at(&d, 232),
        })
    }
    fn save(&self, a: &AccountInfo) -> ProgramResult {
        let mut d = a.try_borrow_mut_data()?;
        d[..8].copy_from_slice(VAULT_MAGIC);
        d[8..40].copy_from_slice(a.key.as_ref());
        d[40..48].copy_from_slice(&self.last_vault_claim.to_le_bytes());
        d[48..56].copy_from_slice(&self.last_compound.to_le_bytes());
        d[56..64].copy_from_slice(&self.total_to_fee_wallet.to_le_bytes());
        d[64..72].copy_from_slice(&self.total_to_compound.to_le_bytes());
        d[72..80].copy_from_slice(&self.total_compounded_wsol.to_le_bytes());
        d[80..96].copy_from_slice(&self.total_locked_added.to_le_bytes());
        d[96..104].copy_from_slice(&self.total_direct_compound_y.to_le_bytes());
        d[104..136].copy_from_slice(self.pool.as_ref());
        d[136..168].copy_from_slice(self.rx.as_ref());
        d[168..200].copy_from_slice(self.ry.as_ref());
        d[200..232].copy_from_slice(self.cfg.as_ref());
        d[232..240].copy_from_slice(&self.total_rescued_wsol.to_le_bytes());
        Ok(())
    }
}

fn reconcile_direct_compound_y(vstate: &mut VaultState, avail_y: u64) -> ProgramResult {
    let tracked_y = u128::from(vstate.total_to_compound)
        .checked_add(u128::from(vstate.total_direct_compound_y))
        .and_then(|s| s.checked_sub(u128::from(vstate.total_compounded_wsol)))
        .and_then(|s| s.checked_sub(u128::from(vstate.total_rescued_wsol)))
        .ok_or(MISMATCH)?;
    let direct_in = u128::from(avail_y).saturating_sub(tracked_y);
    let direct_in_u64 = u64::try_from(direct_in).map_err(|_| MISMATCH)?;
    vstate.total_direct_compound_y = vstate
        .total_direct_compound_y
        .checked_add(direct_in_u64)
        .ok_or(MISMATCH)?;
    Ok(())
}

#[derive(Default, Copy, Clone)]
struct Market {
    total: u128,
    price: u128,
    index_b: [u128; 2],
}

#[inline(never)]
fn read_market(
    vstate: &VaultState,
    vault: &AccountInfo,
    pool: &AccountInfo,
    strict_len: bool,
) -> Result<Market, E> {
    let d = pool.try_borrow_data()?;
    let len_ok = if strict_len {
        d.len() == 1112
    } else {
        d.len() >= 1112
    };
    check(
        pool.owner == &CP
            && len_ok
            && d[..8] == [241, 154, 109, 4, 17, 177, 109, 188]
            && &d[648..680] == vault.key.as_ref()
            && &d[168..200] == X.as_ref()
            && &d[200..232] == Y.as_ref()
            && &d[232..264] == vstate.rx.as_ref()
            && &d[264..296] == vstate.ry.as_ref()
            && word(&d, 424) == math::LOW
            && word(&d, 440) == math::HIGH
            && d[484] == 1 // OnlyB quote fee mode (wSOL)
            && d[485] == 0 // pool_type == 0 (permissionless)
            && d[696] == 1,
        BAD,
    )?;
    Ok(Market {
        total: word(&d, 360),
        price: word(&d, 456),
        index_b: counter(&d, 520),
    })
}

fn check_pool_terms(pool: &AccountInfo) -> ProgramResult {
    let d = pool.try_borrow_data()?;
    check(
        pool.owner == &CP
            && d.len() == 1112
            && u64at(&d, 8) == math::FEE_NUMERATOR
            && d[16..40] == [0; 24]
            && d[56] == 0 // static fee (no dynamic fee)
            && d[486] == 1
            && d[481] == 0, // pool_status == 0 (enabled)
        BAD,
    )
}

#[derive(Default, Copy, Clone)]
struct Position {
    unlocked: u128,
    vested: u128,
    locked: u128,
    checkpoint_b: [u128; 2],
    pending_b: u64,
    reward_pending: [u64; 2],
}

#[inline(never)]
fn read_position(
    vstate: &VaultState,
    nft: &AccountInfo,
    pos: &AccountInfo,
    mint: &Key,
    owner: &Key,
    strict_len: bool,
) -> Result<Position, E> {
    let n = nft.try_borrow_data()?;
    let d = pos.try_borrow_data()?;
    let nft_len_ok = if strict_len {
        n.len() == 165
    } else {
        n.len() >= 165
    };
    let pos_len_ok = if strict_len {
        d.len() == 408
    } else {
        d.len() >= 408
    };
    check(
        nft.owner == &T22
            && nft_len_ok
            && &n[..32] == mint.as_ref()
            && &n[32..64] == owner.as_ref()
            && u64at(&n, 64) == 1
            && n[72..76] == [0; 4]
            && n[108] == 1
            && n[129..133] == [0; 4]
            && pos.owner == &CP
            && pos_len_ok
            && d[..8] == [170, 188, 143, 228, 122, 64, 247, 208]
            && &d[8..40] == vstate.pool.as_ref()
            && &d[40..72] == mint.as_ref()
            && d[392..396] == [0; 4]
            && u64at(&d, 136) == 0,
        BAD,
    )?;
    Ok(Position {
        unlocked: word(&d, 152),
        vested: word(&d, 168),
        locked: word(&d, 184),
        checkpoint_b: counter(&d, 104),
        pending_b: u64at(&d, 144),
        reward_pending: [u64at(&d, 248), u64at(&d, 296)],
    })
}

fn spl_approve(
    a: &[AccountInfo],
    token_acc: &AccountInfo,
    delegate: &AccountInfo,
    owner: &AccountInfo,
    limit: u64,
) -> ProgramResult {
    let mut data = Vec::with_capacity(9);
    data.push(4u8);
    data.extend_from_slice(&limit.to_le_bytes());
    send(
        a,
        TOKEN,
        vec![rw(token_acc), ro(delegate), sign(owner)],
        data,
        &[],
    )
}

fn spl_revoke(a: &[AccountInfo], token_acc: &AccountInfo, owner: &AccountInfo) -> ProgramResult {
    send(a, TOKEN, vec![rw(token_acc), sign(owner)], vec![5u8], &[])
}

fn spl_transfer_signed(
    a: &[AccountInfo],
    src: &AccountInfo,
    dst: &AccountInfo,
    authority: &AccountInfo,
    amount: u64,
    seeds: &[&[u8]],
) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    let mut data = Vec::with_capacity(9);
    data.push(3u8);
    data.extend_from_slice(&amount.to_le_bytes());
    send(
        a,
        TOKEN,
        vec![rw(src), rw(dst), sign(authority)],
        data,
        &[seeds],
    )
}

#[allow(clippy::too_many_arguments)]
fn cpi_perm_lock(
    a: &[AccountInfo],
    pool: &AccountInfo,
    pos: &AccountInfo,
    nft: &AccountInfo,
    signer: &AccountInfo,
    event: &AccountInfo,
    cp: &AccountInfo,
    liq: u128,
    seeds: &[&[u8]],
) -> ProgramResult {
    let mut data = Vec::with_capacity(24);
    data.extend_from_slice(&IX_PERM_LOCK);
    data.extend_from_slice(&liq.to_le_bytes());
    send(
        a,
        CP,
        vec![rw(pool), rw(pos), ro(nft), sign(signer), ro(event), ro(cp)],
        data,
        &[seeds],
    )
}

#[allow(clippy::too_many_arguments)]
fn cpi_add_liq(
    a: &[AccountInfo],
    pool: &AccountInfo,
    pos: &AccountInfo,
    user_x: &AccountInfo,
    user_y: &AccountInfo,
    rx: &AccountInfo,
    ry: &AccountInfo,
    x: &AccountInfo,
    y: &AccountInfo,
    nft: &AccountInfo,
    signer: &AccountInfo,
    token: &AccountInfo,
    event: &AccountInfo,
    cp: &AccountInfo,
    liq: u128,
    max_x: u64,
    max_y: u64,
    seeds: &[&[u8]],
) -> ProgramResult {
    let mut data = Vec::with_capacity(40);
    data.extend_from_slice(&IX_ADD_LIQ);
    data.extend_from_slice(&liq.to_le_bytes());
    data.extend_from_slice(&max_x.to_le_bytes());
    data.extend_from_slice(&max_y.to_le_bytes());
    send(
        a,
        CP,
        vec![
            rw(pool),
            rw(pos),
            rw(user_x),
            rw(user_y),
            rw(rx),
            rw(ry),
            ro(x),
            ro(y),
            ro(nft),
            sign(signer),
            ro(token),
            ro(token),
            ro(event),
            ro(cp),
        ],
        data,
        &[seeds],
    )
}

#[allow(clippy::too_many_arguments)]
fn cpi_claim_fee(
    a: &[AccountInfo],
    auth: &AccountInfo,
    pool: &AccountInfo,
    pos: &AccountInfo,
    dst_x: &AccountInfo,
    dst_y: &AccountInfo,
    rx: &AccountInfo,
    ry: &AccountInfo,
    x: &AccountInfo,
    y: &AccountInfo,
    nft: &AccountInfo,
    signer: &AccountInfo,
    token: &AccountInfo,
    event: &AccountInfo,
    cp: &AccountInfo,
    seeds: &[&[u8]],
) -> ProgramResult {
    send(
        a,
        CP,
        vec![
            ro(auth),
            ro(pool),
            rw(pos),
            rw(dst_x),
            rw(dst_y),
            rw(rx),
            rw(ry),
            ro(x),
            ro(y),
            ro(nft),
            sign(signer),
            ro(token),
            ro(token),
            ro(event),
            ro(cp),
        ],
        IX_CLAIM_FEE.to_vec(),
        &[seeds],
    )
}

fn parse_order(d: &[u8], now: u64) -> Result<(u8, u128, u64, u64, u128), E> {
    match (d.first().copied(), d.len()) {
        (
            Some(
                tag @ (TAG_CLAIM_MEMBER | TAG_CLOSE_MEMBER | TAG_CLAIM_VAULT | TAG_COMPOUND
                | TAG_RESCUE_COMPOUND),
            ),
            1,
        ) => Ok((tag, 0, 0, 0, 0)),
        (Some(TAG_INIT), 57) => {
            let l = word(d, 1);
            let x = u64at(d, 17);
            let y = u64at(d, 25);
            let deadline = u64at(d, 33);
            let root = word(d, 41);
            check(
                l >= MIN_POSITION
                    && (x != 0 || y != 0)
                    && (math::LOW + 1..math::HIGH).contains(&root),
                ARGS,
            )?;
            check(now <= deadline, EXPIRED)?;
            Ok((TAG_INIT, l, x, y, root))
        }
        (Some(tag @ (TAG_ADD_MEMBER | TAG_REMOVE_MEMBER | TAG_ADD_PERMANENT)), 41) => {
            let l = word(d, 1);
            let x = u64at(d, 17);
            let y = u64at(d, 25);
            let deadline = u64at(d, 33);
            check(l > 0 && (x != 0 || y != 0), ARGS)?;
            check(now <= deadline, EXPIRED)?;
            if tag != TAG_REMOVE_MEMBER {
                check(l >= MIN_POSITION, DUST)?;
            }
            Ok((tag, l, x, y, 0))
        }
        (Some(TAG_LOCK_MEMBER), 33) => {
            let l = word(d, 1);
            let expected_unlocked = word(d, 17);
            check(l > 0, ARGS)?;
            check(l >= MIN_POSITION, DUST)?;
            Ok((TAG_LOCK_MEMBER, l, 0, 0, expected_unlocked))
        }
        (Some(TAG_CLAIM_REWARD), 3) => {
            let reward_index = d[1];
            let skip_reward = d[2];
            check(reward_index < 2 && skip_reward <= 1, ARGS)?;
            Ok((
                TAG_CLAIM_REWARD,
                0,
                u64::from(reward_index),
                u64::from(skip_reward),
                0,
            ))
        }
        _ => Err(ARGS),
    }
}

/// Tag 0: Initialize pool (any valid 2% static OnlyB Meteora config) + permanent vault
/// + compound_x/compound_y PDAs and lock initial L forever. Locked to program upgrade authority.
#[inline(never)]
fn handle_init(
    pid: &Key,
    a: &[AccountInfo],
    l: u128,
    max_x: u64,
    max_y: u64,
    root: u128,
    now: u64,
) -> ProgramResult {
    check(a.len() == 22, ARGS)?;
    unique(a)?;
    let [payer, vault, v_receipt, v_nft, v_pos, comp_x, comp_y, pool, rx, ry, payer_x, payer_y, x, y, auth, event, cp, token, t22, sys, cfg, prog_data] =
        a
    else {
        return Err(ARGS);
    };
    check(
        payer.is_signer && payer.is_writable && blank(payer),
        E::MissingRequiredSignature,
    )?;
    let expected_pd = pda(&LOADER, &[pid.as_ref()]);
    {
        let pd = prog_data.try_borrow_data()?;
        check(
            prog_data.key == &expected_pd
                && prog_data.owner == &LOADER
                && !prog_data.executable
                && pd.len() >= 45
                && pd[..4] == 3u32.to_le_bytes()
                && pd[12] == 1
                && &pd[13..45] == payer.key.as_ref(),
            E::MissingRequiredSignature,
        )?;
    }
    let (v_key, bv) = Key::find_program_address(&[b"vault"], pid);
    let (vr_key, bvr) = Key::find_program_address(&[b"vault_receipt"], pid);
    let (cx_key, bcx) = Key::find_program_address(&[b"compound_x"], pid);
    let (cy_key, bcy) = Key::find_program_address(&[b"compound_y"], pid);
    let (exp_pool, exp_rx, exp_ry) = derive_pool_pdas(cfg.key);
    for (acc, expected) in [
        (vault, v_key),
        (v_receipt, vr_key),
        (v_nft, pda(&CP, &[b"position_nft_account", vr_key.as_ref()])),
        (v_pos, pda(&CP, &[b"position", vr_key.as_ref()])),
        (comp_x, cx_key),
        (comp_y, cy_key),
        (pool, exp_pool),
        (rx, exp_rx),
        (ry, exp_ry),
        (x, X),
        (y, Y),
        (auth, AUTH),
        (event, EVENT),
        (cp, CP),
        (token, TOKEN),
        (t22, T22),
        (sys, Key::default()),
        (
            payer_x,
            pda(&ATA, &[payer.key.as_ref(), TOKEN.as_ref(), X.as_ref()]),
        ),
        (
            payer_y,
            pda(&ATA, &[payer.key.as_ref(), TOKEN.as_ref(), Y.as_ref()]),
        ),
    ] {
        check(acc.key == &expected, E::InvalidSeeds)?;
    }
    for prog in [cp, token, t22, sys] {
        check(prog.executable, E::IncorrectProgramId)?;
    }
    for w in [
        vault, v_receipt, v_nft, v_pos, comp_x, comp_y, pool, rx, ry, payer_x, payer_y,
    ] {
        check(w.is_writable, BAD)?;
    }
    verify_mints(x, y)?;
    {
        let c = cfg.try_borrow_data()?;
        check(
            cfg.owner == &CP
                && c.len() == 328
                && c[..8] == [155, 12, 170, 224, 30, 250, 204, 130]
                && u64at(&c, 72) == math::FEE_NUMERATOR
                && c[80..105] == [0; 25]
                && c[201] == 1,
            BAD,
        )?;
    }
    check(
        blank(vault)
            && blank(v_receipt)
            && blank(v_nft)
            && blank(v_pos)
            && blank(comp_x)
            && blank(comp_y)
            && blank(pool)
            && blank(rx)
            && blank(ry),
        E::AccountAlreadyInitialized,
    )?;

    let px0 = token_balance(payer_x, &X, payer.key)?;
    let py0 = token_balance(payer_y, &Y, payer.key)?;
    let rent = Rent::get()?;
    let opening_ry = ry.lamports().saturating_sub(rent.minimum_balance(165));

    let v_seeds: &[&[u8]] = &[b"vault", &[bv]];
    let vr_seeds: &[&[u8]] = &[b"vault_receipt", &[bvr]];
    let cx_seeds: &[&[u8]] = &[b"compound_x", &[bcx]];
    let cy_seeds: &[&[u8]] = &[b"compound_y", &[bcy]];

    alloc_pda(a, payer, vault, pid, VAULT_LEN, v_seeds, Some(VAULT_MAGIC))?;
    init_token_account(a, payer, comp_x, x, vault.key, cx_seeds)?;
    init_token_account(a, payer, comp_y, y, vault.key, cy_seeds)?;

    let mut data = Vec::with_capacity(41);
    data.extend_from_slice(&IX_INIT_POOL);
    data.extend_from_slice(&l.to_le_bytes());
    data.extend_from_slice(&root.to_le_bytes());
    data.push(0); // activation_point = None (active immediately)
    send(
        a,
        CP,
        vec![
            ro(vault),
            pay(v_receipt),
            rw(v_nft),
            pay(payer),
            ro(cfg),
            ro(auth),
            rw(pool),
            rw(v_pos),
            ro(x),
            ro(y),
            rw(rx),
            rw(ry),
            rw(payer_x),
            rw(payer_y),
            ro(token),
            ro(token),
            ro(t22),
            ro(sys),
            ro(event),
            ro(cp),
        ],
        data,
        &[vr_seeds],
    )?;

    let dx = px0
        .checked_sub(token_balance(payer_x, &X, payer.key)?)
        .ok_or(MISMATCH)?;
    let dy = py0
        .checked_sub(token_balance(payer_y, &Y, payer.key)?)
        .ok_or(MISMATCH)?;
    check(
        dx <= max_x
            && dy <= max_y
            && (dx != 0 || dy != 0)
            && token_balance(rx, &X, auth.key)? == dx
            && token_balance(ry, &Y, auth.key)?.checked_sub(opening_ry) == Some(dy),
        MISMATCH,
    )?;
    let vstate = VaultState {
        last_vault_claim: now,
        last_compound: now,
        total_to_fee_wallet: 0,
        total_to_compound: 0,
        total_compounded_wsol: 0,
        total_locked_added: l,
        total_direct_compound_y: 0,
        pool: exp_pool,
        rx: exp_rx,
        ry: exp_ry,
        cfg: *cfg.key,
        total_rescued_wsol: 0,
    };
    check_pool_terms(pool)?;
    let mkt = read_market(&vstate, vault, pool, true)?;
    let pos_mid = read_position(&vstate, v_nft, v_pos, v_receipt.key, vault.key, true)?;
    check(
        mkt.total == l
            && mkt.price == root
            && pos_mid.unlocked == l
            && pos_mid.vested == 0
            && pos_mid.locked == 0,
        MISMATCH,
    )?;

    // Immediately and permanently lock 100% of initial vault liquidity forever.
    cpi_perm_lock(a, pool, v_pos, v_nft, vault, event, cp, l, v_seeds)?;
    let pos_end = read_position(&vstate, v_nft, v_pos, v_receipt.key, vault.key, true)?;
    check(
        pos_end.unlocked == 0 && pos_end.vested == 0 && pos_end.locked == l,
        MISMATCH,
    )?;

    vstate.save(vault)
}

/// Tags 1, 2, 4: member add, remove, close (19 accounts).
/// Tag 3: member claim_member (21 accounts, adds compound_x and compound_y).
#[inline(never)]
fn handle_member(
    pid: &Key,
    a: &[AccountInfo],
    tag: u8,
    l: u128,
    arg_x: u64,
    arg_y: u64,
    now: u64,
) -> ProgramResult {
    let want_len = if tag == TAG_CLAIM_MEMBER { 21 } else { 19 };
    check(a.len() == want_len, ARGS)?;
    unique(a)?;
    let [user, vault, member, receipt, nft, pos, pool, rx, ry, user_x, user_y, x, y, auth, event, cp, token, t22, sys] =
        &a[..19]
    else {
        return Err(ARGS);
    };
    if tag != TAG_CLAIM_MEMBER {
        check(user.is_signer, E::MissingRequiredSignature)?;
    }
    let (v_key, bv) = Key::find_program_address(&[b"vault"], pid);
    let (m_key, bm) = Key::find_program_address(&[b"member", user.key.as_ref()], pid);
    let (r_key, br) = Key::find_program_address(&[b"receipt", user.key.as_ref()], pid);
    check(vault.key == &v_key, E::InvalidSeeds)?;
    let mut vstate = VaultState::load(pid, vault)?;
    for (acc, expected) in [
        (vault, v_key),
        (member, m_key),
        (receipt, r_key),
        (nft, pda(&CP, &[b"position_nft_account", r_key.as_ref()])),
        (pos, pda(&CP, &[b"position", r_key.as_ref()])),
        (pool, vstate.pool),
        (rx, vstate.rx),
        (ry, vstate.ry),
        (x, X),
        (y, Y),
        (auth, AUTH),
        (event, EVENT),
        (cp, CP),
        (token, TOKEN),
        (t22, T22),
        (sys, Key::default()),
    ] {
        check(acc.key == &expected, E::InvalidSeeds)?;
    }
    // Only a signing owner may withdraw or claim to alternate owned SPL accounts.
    if !(user.is_signer && matches!(tag, TAG_REMOVE_MEMBER | TAG_CLAIM_MEMBER)) {
        for (acc, mint) in [(user_x, X), (user_y, Y)] {
            check(
                acc.key == &pda(&ATA, &[user.key.as_ref(), TOKEN.as_ref(), mint.as_ref()]),
                E::InvalidSeeds,
            )?;
        }
    }
    for prog in [cp, token, t22, sys] {
        check(prog.executable, E::IncorrectProgramId)?;
    }
    check(
        member.is_writable && pos.is_writable && (tag == TAG_CLAIM_MEMBER || pool.is_writable),
        BAD,
    )?;

    let strict_len = tag == TAG_ADD_MEMBER;
    let v_seeds: &[&[u8]] = &[b"vault", &[bv]];
    let m_seeds: &[&[u8]] = &[b"member", user.key.as_ref(), &[bm]];
    let r_seeds: &[&[u8]] = &[b"receipt", user.key.as_ref(), &[br]];
    let before = read_market(&vstate, vault, pool, strict_len)?;

    if tag == TAG_CLOSE_MEMBER {
        let md = member.try_borrow_data()?;
        check(
            member.owner == pid && md.len() == MEMBER_LEN && &md[..8] == MEMBER_MAGIC,
            BAD,
        )?;
        drop(md);
        let pstate = read_position(&vstate, nft, pos, receipt.key, member.key, false)?;
        let total_l = pstate.unlocked.checked_add(pstate.locked).ok_or(LIMIT)?;
        let due = math::pending_fee(
            total_l,
            before.index_b,
            pstate.checkpoint_b,
            pstate.pending_b,
        );
        check(
            pstate.unlocked == 0
                && pstate.vested == 0
                && pstate.locked == 0
                && pstate.pending_b == 0
                && pstate.reward_pending == [0, 0]
                && due == 0
                && user.is_writable
                && receipt.is_writable
                && nft.is_writable,
            LIMIT,
        )?;
        send(
            a,
            CP,
            vec![
                rw(receipt),
                rw(nft),
                rw(pool),
                rw(pos),
                ro(auth),
                rw(user),
                sign(member),
                ro(t22),
                ro(event),
                ro(cp),
            ],
            IX_CLOSE_POS.to_vec(),
            &[m_seeds],
        )?;
        check(
            receipt.lamports() == 0 && nft.lamports() == 0 && pos.lamports() == 0,
            MISMATCH,
        )?;
        let refund = user
            .lamports()
            .checked_add(member.lamports())
            .ok_or(MISMATCH)?;
        **member.try_borrow_mut_lamports()? = 0;
        **user.try_borrow_mut_lamports()? = refund;
        member.resize(0)?;
        member.assign(&Key::default());
        return Ok(());
    }

    for w in [rx, ry, user_x, user_y] {
        check(w.is_writable, BAD)?;
    }
    verify_mints(x, y)?;

    let fresh = blank(member);
    let (pstate, last_claim) = if fresh {
        check(
            tag == TAG_ADD_MEMBER
                && user.is_writable
                && blank(user)
                && receipt.is_writable
                && blank(receipt)
                && nft.is_writable
                && blank(nft)
                && blank(pos),
            BAD,
        )?;
        check_pool_terms(pool)?;
        alloc_pda(
            a,
            user,
            member,
            pid,
            MEMBER_LEN,
            m_seeds,
            Some(MEMBER_MAGIC),
        )?;
        member.try_borrow_mut_data()?[8..16].copy_from_slice(&now.to_le_bytes());
        send(
            a,
            CP,
            vec![
                ro(member),
                pay(receipt),
                rw(nft),
                rw(pool),
                rw(pos),
                ro(auth),
                pay(user),
                ro(t22),
                ro(sys),
                ro(event),
                ro(cp),
            ],
            IX_CREATE_POS.to_vec(),
            &[r_seeds],
        )?;
        (Position::default(), now)
    } else {
        let md = member.try_borrow_data()?;
        check(
            member.owner == pid && md.len() == MEMBER_LEN && &md[..8] == MEMBER_MAGIC,
            BAD,
        )?;
        let last = u64at(&md, 8);
        drop(md);
        let p = read_position(&vstate, nft, pos, receipt.key, member.key, strict_len)?;
        check(p.vested == 0, BAD)?;
        (p, last)
    };

    if tag == TAG_CLAIM_MEMBER {
        let comp_x = &a[19];
        let comp_y = &a[20];
        check(
            vault.is_writable
                && comp_x.is_writable
                && comp_y.is_writable
                && comp_x.key == &pda(pid, &[b"compound_x"])
                && comp_y.key == &pda(pid, &[b"compound_y"]),
            E::InvalidSeeds,
        )?;
        let total_l = pstate.unlocked.checked_add(pstate.locked).ok_or(LIMIT)?;
        let due = math::pending_fee(
            total_l,
            before.index_b,
            pstate.checkpoint_b,
            pstate.pending_b,
        );
        check(math::claim_due(now, last_claim), EARLY)?;
        check(due > 0, EMPTY)?;
        let (comp_share, payout) = math::split_fee(due);

        let cx0 = token_balance(comp_x, &X, vault.key)?;
        let cy0 = token_balance(comp_y, &Y, vault.key)?;
        let ux0 = token_balance(user_x, &X, user.key)?;
        let uy0 = token_balance(user_y, &Y, user.key)?;
        let rx0 = token_balance(rx, &X, auth.key)?;
        let ry0 = token_balance(ry, &Y, auth.key)?;

        cpi_claim_fee(
            a, auth, pool, pos, comp_x, comp_y, rx, ry, x, y, nft, member, token, event, cp,
            m_seeds,
        )?;
        check(
            token_balance(comp_x, &X, vault.key)? == cx0
                && token_balance(comp_y, &Y, vault.key)?.checked_sub(cy0) == Some(due)
                && rx0 == token_balance(rx, &X, auth.key)?
                && ry0.checked_sub(token_balance(ry, &Y, auth.key)?) == Some(due),
            MISMATCH,
        )?;
        spl_transfer_signed(a, comp_y, user_y, vault, payout, v_seeds)?;
        check(
            token_balance(comp_y, &Y, vault.key)?.checked_sub(cy0) == Some(comp_share)
                && token_balance(user_x, &X, user.key)? == ux0
                && token_balance(user_y, &Y, user.key)?.checked_sub(uy0) == Some(payout),
            MISMATCH,
        )?;
        let after = read_market(&vstate, vault, pool, false)?;
        let next = read_position(&vstate, nft, pos, receipt.key, member.key, false)?;
        check(
            after.total == before.total
                && after.price == before.price
                && after.index_b == before.index_b
                && next.unlocked == pstate.unlocked
                && next.vested == 0
                && next.locked == pstate.locked
                && next.checkpoint_b == after.index_b
                && next.pending_b == 0,
            MISMATCH,
        )?;
        member.try_borrow_mut_data()?[8..16].copy_from_slice(&now.to_le_bytes());
        vstate.total_to_compound = vstate
            .total_to_compound
            .checked_add(comp_share)
            .ok_or(MISMATCH)?;
        return vstate.save(vault);
    }

    let total_l = pstate.unlocked.checked_add(pstate.locked).ok_or(LIMIT)?;
    let due = math::pending_fee(
        total_l,
        before.index_b,
        pstate.checkpoint_b,
        pstate.pending_b,
    );
    let ux0 = token_balance(user_x, &X, user.key)?;
    let uy0 = token_balance(user_y, &Y, user.key)?;
    let rx0 = token_balance(rx, &X, auth.key)?;
    let ry0 = token_balance(ry, &Y, auth.key)?;

    if tag == TAG_ADD_MEMBER {
        check_pool_terms(pool)?;
        let next_l = pstate.unlocked.checked_add(l).ok_or(LIMIT)?;
        let next_total = before.total.checked_add(l).ok_or(LIMIT)?;
        check(total_l.checked_add(l).ok_or(LIMIT)? >= MIN_POSITION, DUST)?;
        spl_approve(a, user_x, member, user, arg_x)?;
        spl_approve(a, user_y, member, user, arg_y)?;
        cpi_add_liq(
            a, pool, pos, user_x, user_y, rx, ry, x, y, nft, member, token, event, cp, l, arg_x,
            arg_y, m_seeds,
        )?;
        spl_revoke(a, user_x, user)?;
        spl_revoke(a, user_y, user)?;

        let dx = ux0
            .checked_sub(token_balance(user_x, &X, user.key)?)
            .ok_or(MISMATCH)?;
        let dy = uy0
            .checked_sub(token_balance(user_y, &Y, user.key)?)
            .ok_or(MISMATCH)?;
        let after = read_market(&vstate, vault, pool, true)?;
        let next = read_position(&vstate, nft, pos, receipt.key, member.key, true)?;
        check(
            dx <= arg_x
                && dy <= arg_y
                && (dx != 0 || dy != 0)
                && token_balance(rx, &X, auth.key)?.checked_sub(rx0) == Some(dx)
                && token_balance(ry, &Y, auth.key)?.checked_sub(ry0) == Some(dy)
                && next.unlocked == next_l
                && next.vested == 0
                && next.locked == pstate.locked
                && after.total == next_total
                && after.price == before.price
                && after.index_b == before.index_b
                && next.checkpoint_b == after.index_b
                && next.pending_b == due,
            MISMATCH,
        )?;
        Ok(())
    } else {
        // TAG_REMOVE_MEMBER
        let next_l = pstate.unlocked.checked_sub(l).ok_or(LIMIT)?;
        let next_total = before.total.checked_sub(l).ok_or(LIMIT)?;
        check(next_l == 0 || next_l >= MIN_POSITION, DUST)?;
        let mut data = Vec::with_capacity(40);
        data.extend_from_slice(&IX_REMOVE_LIQ);
        data.extend_from_slice(&l.to_le_bytes());
        data.extend_from_slice(&arg_x.to_le_bytes());
        data.extend_from_slice(&arg_y.to_le_bytes());
        send(
            a,
            CP,
            vec![
                ro(auth),
                rw(pool),
                rw(pos),
                rw(user_x),
                rw(user_y),
                rw(rx),
                rw(ry),
                ro(x),
                ro(y),
                ro(nft),
                sign(member),
                ro(token),
                ro(token),
                ro(event),
                ro(cp),
            ],
            data,
            &[m_seeds],
        )?;
        let dx = token_balance(user_x, &X, user.key)?
            .checked_sub(ux0)
            .ok_or(MISMATCH)?;
        let dy = token_balance(user_y, &Y, user.key)?
            .checked_sub(uy0)
            .ok_or(MISMATCH)?;
        let after = read_market(&vstate, vault, pool, false)?;
        let next = read_position(&vstate, nft, pos, receipt.key, member.key, false)?;
        check(
            dx >= arg_x
                && dy >= arg_y
                && rx0.checked_sub(token_balance(rx, &X, auth.key)?) == Some(dx)
                && ry0.checked_sub(token_balance(ry, &Y, auth.key)?) == Some(dy)
                && next.unlocked == next_l
                && next.vested == 0
                && next.locked == pstate.locked
                && after.total == next_total
                && after.price == before.price
                && after.index_b == before.index_b
                && next.checkpoint_b == after.index_b
                && next.pending_b == due,
            MISMATCH,
        )?;
        Ok(())
    }
}

/// Tag 5: Permissionless claim of permanently locked Vault fees -> 50% fee_wallet, 50% compound_y.
#[inline(never)]
fn handle_claim_vault(pid: &Key, a: &[AccountInfo], now: u64) -> ProgramResult {
    check(a.len() == 16, ARGS)?;
    unique(a)?;
    let [vault, v_receipt, v_nft, v_pos, pool, rx, ry, comp_x, comp_y, fw_y, x, y, auth, event, cp, token] =
        a
    else {
        return Err(ARGS);
    };
    let (v_key, bv) = Key::find_program_address(&[b"vault"], pid);
    check(vault.key == &v_key, E::InvalidSeeds)?;
    let mut vstate = VaultState::load(pid, vault)?;
    let vr_key = pda(pid, &[b"vault_receipt"]);
    let fw_ata = pda(&ATA, &[FEE_WALLET.as_ref(), TOKEN.as_ref(), Y.as_ref()]);
    for (acc, expected) in [
        (vault, v_key),
        (v_receipt, vr_key),
        (v_nft, pda(&CP, &[b"position_nft_account", vr_key.as_ref()])),
        (v_pos, pda(&CP, &[b"position", vr_key.as_ref()])),
        (pool, vstate.pool),
        (rx, vstate.rx),
        (ry, vstate.ry),
        (comp_x, pda(pid, &[b"compound_x"])),
        (comp_y, pda(pid, &[b"compound_y"])),
        (fw_y, fw_ata),
        (x, X),
        (y, Y),
        (auth, AUTH),
        (event, EVENT),
        (cp, CP),
        (token, TOKEN),
    ] {
        check(acc.key == &expected, E::InvalidSeeds)?;
    }
    check(cp.executable && token.executable, E::IncorrectProgramId)?;
    for w in [vault, v_pos, rx, ry, comp_x, comp_y, fw_y] {
        check(w.is_writable, BAD)?;
    }
    verify_mints(x, y)?;

    check(math::claim_due(now, vstate.last_vault_claim), EARLY)?;
    let before = read_market(&vstate, vault, pool, false)?;
    let pstate = read_position(&vstate, v_nft, v_pos, v_receipt.key, vault.key, false)?;
    check(
        pstate.unlocked == 0 && pstate.vested == 0 && pstate.locked > 0,
        BAD,
    )?;

    let due = math::pending_fee(
        pstate.locked,
        before.index_b,
        pstate.checkpoint_b,
        pstate.pending_b,
    );
    check(due > 0, EMPTY)?;
    let (comp_share, payout) = math::split_fee(due);

    let cx0 = token_balance(comp_x, &X, vault.key)?;
    let cy0 = token_balance(comp_y, &Y, vault.key)?;
    let fw0 = token_balance(fw_y, &Y, &FEE_WALLET)?;
    let rx0 = token_balance(rx, &X, auth.key)?;
    let ry0 = token_balance(ry, &Y, auth.key)?;

    let v_seeds: &[&[u8]] = &[b"vault", &[bv]];
    cpi_claim_fee(
        a, auth, pool, v_pos, comp_x, comp_y, rx, ry, x, y, v_nft, vault, token, event, cp, v_seeds,
    )?;
    check(
        token_balance(comp_x, &X, vault.key)? == cx0
            && token_balance(comp_y, &Y, vault.key)?.checked_sub(cy0) == Some(due)
            && token_balance(rx, &X, auth.key)? == rx0
            && ry0.checked_sub(token_balance(ry, &Y, auth.key)?) == Some(due),
        MISMATCH,
    )?;
    spl_transfer_signed(a, comp_y, fw_y, vault, payout, v_seeds)?;
    check(
        token_balance(comp_y, &Y, vault.key)?.checked_sub(cy0) == Some(comp_share)
            && token_balance(fw_y, &Y, &FEE_WALLET)?.checked_sub(fw0) == Some(payout),
        MISMATCH,
    )?;
    let after = read_market(&vstate, vault, pool, false)?;
    let next = read_position(&vstate, v_nft, v_pos, v_receipt.key, vault.key, false)?;
    check(
        after.total == before.total
            && after.price == before.price
            && after.index_b == before.index_b
            && next.unlocked == 0
            && next.vested == 0
            && next.locked == pstate.locked
            && next.checkpoint_b == after.index_b
            && next.pending_b == 0,
        MISMATCH,
    )?;
    vstate.last_vault_claim = now;
    vstate.total_to_fee_wallet = vstate
        .total_to_fee_wallet
        .checked_add(payout)
        .ok_or(MISMATCH)?;
    vstate.total_to_compound = vstate
        .total_to_compound
        .checked_add(comp_share)
        .ok_or(MISMATCH)?;
    vstate.save(vault)
}

/// Tag 6: Permissionless atomic buyback -> add LP -> permanent_lock_position (100% Pool #1 independent).
#[inline(never)]
fn handle_compound(pid: &Key, a: &[AccountInfo], now: u64) -> ProgramResult {
    check(a.len() == 15, ARGS)?;
    unique(a)?;
    let [vault, v_receipt, v_nft, v_pos, pool, rx, ry, comp_x, comp_y, x, y, auth, event, cp, token] =
        a
    else {
        return Err(ARGS);
    };
    let (v_key, bv) = Key::find_program_address(&[b"vault"], pid);
    check(vault.key == &v_key, E::InvalidSeeds)?;
    let mut vstate = VaultState::load(pid, vault)?;
    let vr_key = pda(pid, &[b"vault_receipt"]);
    for (acc, expected) in [
        (vault, v_key),
        (v_receipt, vr_key),
        (v_nft, pda(&CP, &[b"position_nft_account", vr_key.as_ref()])),
        (v_pos, pda(&CP, &[b"position", vr_key.as_ref()])),
        (pool, vstate.pool),
        (rx, vstate.rx),
        (ry, vstate.ry),
        (comp_x, pda(pid, &[b"compound_x"])),
        (comp_y, pda(pid, &[b"compound_y"])),
        (x, X),
        (y, Y),
        (auth, AUTH),
        (event, EVENT),
        (cp, CP),
        (token, TOKEN),
    ] {
        check(acc.key == &expected, E::InvalidSeeds)?;
    }
    check(cp.executable && token.executable, E::IncorrectProgramId)?;
    for w in [vault, v_pos, pool, rx, ry, comp_x, comp_y] {
        check(w.is_writable, BAD)?;
    }
    verify_mints(x, y)?;

    check(math::compound_due(now, vstate.last_compound), EARLY)?;
    check_pool_terms(pool)?;
    let before = read_market(&vstate, vault, pool, true)?;
    let pstate = read_position(&vstate, v_nft, v_pos, v_receipt.key, vault.key, true)?;
    check(
        pstate.unlocked == 0 && pstate.vested == 0 && pstate.locked > 0,
        BAD,
    )?;

    let avail_x = token_balance(comp_x, &X, vault.key)?;
    let avail_y = token_balance(comp_y, &Y, vault.key)?;
    // Track any wSOL transferred directly into compound_y outside claim_vault/claim_member.
    reconcile_direct_compound_y(&mut vstate, avail_y)?;
    let (_, pool_y) = math::inventory(before.total, before.price)?;
    // Cap compound wSOL usage per tx at 1% of Pool #2 active wSOL (swap leg ~0.5% depth).
    let use_y = avail_y.min(pool_y / math::COMPOUND_CAP_DIVISOR);
    check(use_y >= math::MIN_COMPOUND_WSOL, EMPTY)?;

    let plan = math::solve_compound(before.total, before.price, avail_x, use_y)?;
    check(plan.add_l > 0, EMPTY)?;
    // Pool #1-independent guard: post-swap spot impact <= +3% (1.0148^2 <= 1.03).
    check(
        math::post_spot_within_cap(before.price, plan.post_root),
        GUARD,
    )?;

    let rx0 = token_balance(rx, &X, auth.key)?;
    let ry0 = token_balance(ry, &Y, auth.key)?;
    let v_seeds: &[&[u8]] = &[b"vault", &[bv]];

    let mut cur_x = avail_x;
    let mut cur_y = avail_y;
    let mut spent_swap_wsol = 0u64;
    let mut got_swap_x = 0u64;

    if plan.swap_wsol > 0 {
        let floor_x = math::compound_min_out_x(plan.swap_wsol, before.price)?;
        check(plan.swap_out_x > 0 && plan.swap_out_x >= floor_x, GUARD)?;
        let mut sdata = Vec::with_capacity(25);
        sdata.extend_from_slice(&IX_SWAP2);
        sdata.extend_from_slice(&plan.swap_wsol.to_le_bytes());
        sdata.extend_from_slice(&plan.swap_out_x.to_le_bytes());
        sdata.push(0u8); // ExactIn (swap_mode = 0)
        send(
            a,
            CP,
            vec![
                ro(auth),
                rw(pool),
                rw(comp_y),
                rw(comp_x),
                rw(rx),
                rw(ry),
                ro(x),
                ro(y),
                sign(vault),
                ro(token),
                ro(token),
                ro(cp),
                ro(event),
                ro(cp),
            ],
            sdata,
            &[v_seeds],
        )?;
        let post_swap_x = token_balance(comp_x, &X, vault.key)?;
        let post_swap_y = token_balance(comp_y, &Y, vault.key)?;
        got_swap_x = post_swap_x.checked_sub(cur_x).ok_or(MISMATCH)?;
        spent_swap_wsol = cur_y.checked_sub(post_swap_y).ok_or(MISMATCH)?;
        check(
            spent_swap_wsol == plan.swap_wsol
                && got_swap_x == plan.swap_out_x
                && read_market(&vstate, vault, pool, true)?.price == plan.post_root,
            MISMATCH,
        )?;
        cur_x = post_swap_x;
        cur_y = post_swap_y;
    }

    let add_max_x = plan.post_x.min(cur_x);
    let add_max_y = plan.post_y.min(cur_y);
    cpi_add_liq(
        a, pool, v_pos, comp_x, comp_y, rx, ry, x, y, v_nft, vault, token, event, cp, plan.add_l,
        add_max_x, add_max_y, v_seeds,
    )?;
    let mid_pos = read_position(&vstate, v_nft, v_pos, v_receipt.key, vault.key, true)?;
    check(
        mid_pos.unlocked == plan.add_l && mid_pos.vested == 0 && mid_pos.locked == pstate.locked,
        MISMATCH,
    )?;

    // Immediately and permanently lock all newly added liquidity forever.
    cpi_perm_lock(a, pool, v_pos, v_nft, vault, event, cp, plan.add_l, v_seeds)?;

    let end_x = token_balance(comp_x, &X, vault.key)?;
    let end_y = token_balance(comp_y, &Y, vault.key)?;
    let add_dx = cur_x.checked_sub(end_x).ok_or(MISMATCH)?;
    let add_dy = cur_y.checked_sub(end_y).ok_or(MISMATCH)?;
    let rx_after = token_balance(rx, &X, auth.key)?;
    let ry_after = token_balance(ry, &Y, auth.key)?;
    check(
        add_dx <= add_max_x
            && add_dy <= add_max_y
            && (add_dx != 0 || add_dy != 0)
            && u128::from(rx_after) + u128::from(got_swap_x)
                == u128::from(rx0) + u128::from(add_dx)
            && u128::from(ry_after)
                == u128::from(ry0) + u128::from(spent_swap_wsol) + u128::from(add_dy),
        MISMATCH,
    )?;

    let after = read_market(&vstate, vault, pool, true)?;
    let end_pos = read_position(&vstate, v_nft, v_pos, v_receipt.key, vault.key, true)?;
    let expected_pending = math::pending_fee(
        pstate.locked,
        after.index_b,
        pstate.checkpoint_b,
        pstate.pending_b,
    );
    check(
        after.total == before.total.checked_add(plan.add_l).ok_or(MISMATCH)?
            && after.price == plan.post_root
            && end_pos.unlocked == 0
            && end_pos.vested == 0
            && end_pos.locked == pstate.locked.checked_add(plan.add_l).ok_or(MISMATCH)?
            && end_pos.checkpoint_b == after.index_b
            && end_pos.pending_b == expected_pending,
        MISMATCH,
    )?;

    let total_used_wsol = avail_y.checked_sub(end_y).ok_or(MISMATCH)?;
    vstate.last_compound = now;
    vstate.total_compounded_wsol = vstate
        .total_compounded_wsol
        .checked_add(total_used_wsol)
        .ok_or(MISMATCH)?;
    vstate.total_locked_added = vstate
        .total_locked_added
        .checked_add(plan.add_l)
        .ok_or(MISMATCH)?;
    vstate.save(vault)
}

/// Tag 7: Permissionless donation into the permanently locked Vault position.
#[inline(never)]
fn handle_add_permanent(
    pid: &Key,
    a: &[AccountInfo],
    l: u128,
    max_x: u64,
    max_y: u64,
) -> ProgramResult {
    check(a.len() == 16, ARGS)?;
    unique(a)?;
    let [donor, vault, v_receipt, v_nft, v_pos, pool, rx, ry, donor_x, donor_y, x, y, auth, event, cp, token] =
        a
    else {
        return Err(ARGS);
    };
    check(donor.is_signer, E::MissingRequiredSignature)?;
    let (v_key, bv) = Key::find_program_address(&[b"vault"], pid);
    check(vault.key == &v_key, E::InvalidSeeds)?;
    let mut vstate = VaultState::load(pid, vault)?;
    let vr_key = pda(pid, &[b"vault_receipt"]);
    for (acc, expected) in [
        (vault, v_key),
        (v_receipt, vr_key),
        (v_nft, pda(&CP, &[b"position_nft_account", vr_key.as_ref()])),
        (v_pos, pda(&CP, &[b"position", vr_key.as_ref()])),
        (pool, vstate.pool),
        (rx, vstate.rx),
        (ry, vstate.ry),
        (
            donor_x,
            pda(&ATA, &[donor.key.as_ref(), TOKEN.as_ref(), X.as_ref()]),
        ),
        (
            donor_y,
            pda(&ATA, &[donor.key.as_ref(), TOKEN.as_ref(), Y.as_ref()]),
        ),
        (x, X),
        (y, Y),
        (auth, AUTH),
        (event, EVENT),
        (cp, CP),
        (token, TOKEN),
    ] {
        check(acc.key == &expected, E::InvalidSeeds)?;
    }
    check(cp.executable && token.executable, E::IncorrectProgramId)?;
    for w in [vault, v_pos, pool, rx, ry, donor_x, donor_y] {
        check(w.is_writable, BAD)?;
    }
    verify_mints(x, y)?;

    check_pool_terms(pool)?;
    let before = read_market(&vstate, vault, pool, true)?;
    let pstate = read_position(&vstate, v_nft, v_pos, v_receipt.key, vault.key, true)?;
    check(
        pstate.unlocked == 0 && pstate.vested == 0 && pstate.locked > 0,
        BAD,
    )?;

    let dx0 = token_balance(donor_x, &X, donor.key)?;
    let dy0 = token_balance(donor_y, &Y, donor.key)?;
    let rx0 = token_balance(rx, &X, auth.key)?;
    let ry0 = token_balance(ry, &Y, auth.key)?;
    let vault_due = math::pending_fee(
        pstate.locked,
        before.index_b,
        pstate.checkpoint_b,
        pstate.pending_b,
    );
    let v_seeds: &[&[u8]] = &[b"vault", &[bv]];

    spl_approve(a, donor_x, vault, donor, max_x)?;
    spl_approve(a, donor_y, vault, donor, max_y)?;
    cpi_add_liq(
        a, pool, v_pos, donor_x, donor_y, rx, ry, x, y, v_nft, vault, token, event, cp, l, max_x,
        max_y, v_seeds,
    )?;
    spl_revoke(a, donor_x, donor)?;
    spl_revoke(a, donor_y, donor)?;

    let mid = read_position(&vstate, v_nft, v_pos, v_receipt.key, vault.key, true)?;
    check(
        mid.unlocked == l && mid.vested == 0 && mid.locked == pstate.locked,
        MISMATCH,
    )?;

    cpi_perm_lock(a, pool, v_pos, v_nft, vault, event, cp, l, v_seeds)?;

    let dx = dx0
        .checked_sub(token_balance(donor_x, &X, donor.key)?)
        .ok_or(MISMATCH)?;
    let dy = dy0
        .checked_sub(token_balance(donor_y, &Y, donor.key)?)
        .ok_or(MISMATCH)?;
    let after = read_market(&vstate, vault, pool, true)?;
    let end = read_position(&vstate, v_nft, v_pos, v_receipt.key, vault.key, true)?;
    check(
        dx <= max_x
            && dy <= max_y
            && (dx != 0 || dy != 0)
            && token_balance(rx, &X, auth.key)?.checked_sub(rx0) == Some(dx)
            && token_balance(ry, &Y, auth.key)?.checked_sub(ry0) == Some(dy)
            && after.total == before.total.checked_add(l).ok_or(MISMATCH)?
            && after.price == before.price
            && after.index_b == before.index_b
            && end.unlocked == 0
            && end.vested == 0
            && end.locked == pstate.locked.checked_add(l).ok_or(MISMATCH)?
            && end.checkpoint_b == after.index_b
            && end.pending_b == vault_due,
        MISMATCH,
    )?;

    vstate.total_locked_added = vstate.total_locked_added.checked_add(l).ok_or(MISMATCH)?;
    vstate.save(vault)
}

/// Tag 8: Member permanently locks part or 100% of their own unlocked LP while retaining 50% fee rights forever.
/// Includes `expected_unlocked` snapshot check to prevent same-wallet stale-state races.
#[inline(never)]
fn handle_lock_member(
    pid: &Key,
    a: &[AccountInfo],
    l: u128,
    expected_unlocked: u128,
) -> ProgramResult {
    check(a.len() == 9, ARGS)?;
    unique(a)?;
    let [user, vault, member, receipt, nft, pos, pool, event, cp] = a else {
        return Err(ARGS);
    };
    check(user.is_signer, E::MissingRequiredSignature)?;
    let v_key = pda(pid, &[b"vault"]);
    check(vault.key == &v_key, E::InvalidSeeds)?;
    let vstate = VaultState::load(pid, vault)?;
    let (m_key, bm) = Key::find_program_address(&[b"member", user.key.as_ref()], pid);
    let r_key = pda(pid, &[b"receipt", user.key.as_ref()]);
    for (acc, expected) in [
        (vault, v_key),
        (member, m_key),
        (receipt, r_key),
        (nft, pda(&CP, &[b"position_nft_account", r_key.as_ref()])),
        (pos, pda(&CP, &[b"position", r_key.as_ref()])),
        (pool, vstate.pool),
        (event, EVENT),
        (cp, CP),
    ] {
        check(acc.key == &expected, E::InvalidSeeds)?;
    }
    check(cp.executable, E::IncorrectProgramId)?;
    check(pos.is_writable && pool.is_writable, BAD)?;

    let md = member.try_borrow_data()?;
    check(
        member.owner == pid && md.len() == MEMBER_LEN && &md[..8] == MEMBER_MAGIC,
        BAD,
    )?;
    drop(md);

    let before = read_market(&vstate, vault, pool, false)?;
    let pstate = read_position(&vstate, nft, pos, receipt.key, member.key, false)?;
    check(pstate.vested == 0, BAD)?;
    check(pstate.unlocked == expected_unlocked, MISMATCH)?;
    let next_unlocked = pstate.unlocked.checked_sub(l).ok_or(LIMIT)?;
    let next_locked = pstate.locked.checked_add(l).ok_or(LIMIT)?;
    check(next_unlocked == 0 || next_unlocked >= MIN_POSITION, DUST)?;
    check(next_locked >= MIN_POSITION, DUST)?;
    let total_l = pstate.unlocked.checked_add(pstate.locked).ok_or(LIMIT)?;
    let due = math::pending_fee(
        total_l,
        before.index_b,
        pstate.checkpoint_b,
        pstate.pending_b,
    );

    let m_seeds: &[&[u8]] = &[b"member", user.key.as_ref(), &[bm]];
    cpi_perm_lock(a, pool, pos, nft, member, event, cp, l, m_seeds)?;

    let after = read_market(&vstate, vault, pool, false)?;
    let next = read_position(&vstate, nft, pos, receipt.key, member.key, false)?;
    let due_after = math::pending_fee(total_l, after.index_b, next.checkpoint_b, next.pending_b);
    check(
        after.total == before.total
            && after.price == before.price
            && after.index_b == before.index_b
            && next.unlocked == next_unlocked
            && next.vested == 0
            && next.locked == next_locked
            && due_after == due,
        MISMATCH,
    )?;
    Ok(())
}

/// Tag 9: Member claims Meteora DAMM v2 reward slot (0 or 1) to their own token account.
#[inline(never)]
fn handle_claim_member_reward(
    pid: &Key,
    a: &[AccountInfo],
    reward_index: u8,
    skip_reward: u8,
) -> ProgramResult {
    check(a.len() == 14, ARGS)?;
    unique(a)?;
    let [user, vault, member, receipt, nft, pos, pool, reward_vault, reward_mint, user_reward_ata, auth, token_prog, event, cp] =
        a
    else {
        return Err(ARGS);
    };
    check(user.is_signer, E::MissingRequiredSignature)?;
    let v_key = pda(pid, &[b"vault"]);
    check(vault.key == &v_key, E::InvalidSeeds)?;
    let vstate = VaultState::load(pid, vault)?;
    let (m_key, bm) = Key::find_program_address(&[b"member", user.key.as_ref()], pid);
    let r_key = pda(pid, &[b"receipt", user.key.as_ref()]);
    for (acc, expected) in [
        (vault, v_key),
        (member, m_key),
        (receipt, r_key),
        (nft, pda(&CP, &[b"position_nft_account", r_key.as_ref()])),
        (pos, pda(&CP, &[b"position", r_key.as_ref()])),
        (pool, vstate.pool),
        (auth, AUTH),
        (event, EVENT),
        (cp, CP),
    ] {
        check(acc.key == &expected, E::InvalidSeeds)?;
    }
    check(token_prog.key == &TOKEN || token_prog.key == &T22, BAD)?;
    check(
        cp.executable && token_prog.executable,
        E::IncorrectProgramId,
    )?;
    for w in [pos, pool, reward_vault, user_reward_ata] {
        check(w.is_writable, BAD)?;
    }
    check(
        reward_vault.key != &vstate.rx
            && reward_vault.key != &vstate.ry
            && reward_vault.key != &pda(pid, &[b"compound_x"])
            && reward_vault.key != &pda(pid, &[b"compound_y"]),
        BAD,
    )?;
    {
        let td = user_reward_ata.try_borrow_data()?;
        check(
            user_reward_ata.owner == token_prog.key
                && td.len() >= 165
                && &td[..32] == reward_mint.key.as_ref()
                && &td[32..64] == user.key.as_ref()
                && td[108] == 1,
            BAD,
        )?;
    }

    let md = member.try_borrow_data()?;
    check(
        member.owner == pid && md.len() == MEMBER_LEN && &md[..8] == MEMBER_MAGIC,
        BAD,
    )?;
    drop(md);

    let before = read_market(&vstate, vault, pool, false)?;
    let pstate = read_position(&vstate, nft, pos, receipt.key, member.key, false)?;
    check(pstate.vested == 0, BAD)?;

    let mut data = Vec::with_capacity(10);
    data.extend_from_slice(&IX_CLAIM_REWARD);
    data.push(reward_index);
    data.push(skip_reward);
    let m_seeds: &[&[u8]] = &[b"member", user.key.as_ref(), &[bm]];
    send(
        a,
        CP,
        vec![
            ro(auth),
            rw(pool),
            rw(pos),
            rw(reward_vault),
            ro(reward_mint),
            rw(user_reward_ata),
            ro(nft),
            sign(member),
            ro(token_prog),
            ro(event),
            ro(cp),
        ],
        data,
        &[m_seeds],
    )?;

    let after = read_market(&vstate, vault, pool, false)?;
    let next = read_position(&vstate, nft, pos, receipt.key, member.key, false)?;
    check(
        after.total == before.total
            && after.price == before.price
            && after.index_b == before.index_b
            && next.unlocked == pstate.unlocked
            && next.vested == 0
            && next.locked == pstate.locked
            && next.reward_pending[usize::from(reward_index)] == 0,
        MISMATCH,
    )?;
    Ok(())
}

/// Tag 10: Permissionless emergency rescue of compound_x / compound_y to FEE_WALLET
/// ONLY if >= 30 days have passed since last compound AND Pool #2 Meteora terms/status are unhealthy.
#[inline(never)]
fn handle_rescue_compound(pid: &Key, a: &[AccountInfo], now: u64) -> ProgramResult {
    check(a.len() == 10, ARGS)?;
    unique(a)?;
    let [vault, pool, comp_x, comp_y, fw_x, fw_y, x, y, cp, token] = a else {
        return Err(ARGS);
    };
    let (v_key, bv) = Key::find_program_address(&[b"vault"], pid);
    check(vault.key == &v_key, E::InvalidSeeds)?;
    let mut vstate = VaultState::load(pid, vault)?;
    let fw_x_ata = pda(&ATA, &[FEE_WALLET.as_ref(), TOKEN.as_ref(), X.as_ref()]);
    let fw_y_ata = pda(&ATA, &[FEE_WALLET.as_ref(), TOKEN.as_ref(), Y.as_ref()]);
    for (acc, expected) in [
        (vault, v_key),
        (pool, vstate.pool),
        (comp_x, pda(pid, &[b"compound_x"])),
        (comp_y, pda(pid, &[b"compound_y"])),
        (fw_x, fw_x_ata),
        (fw_y, fw_y_ata),
        (x, X),
        (y, Y),
        (cp, CP),
        (token, TOKEN),
    ] {
        check(acc.key == &expected, E::InvalidSeeds)?;
    }
    check(cp.executable && token.executable, E::IncorrectProgramId)?;
    for w in [vault, comp_x, comp_y, fw_x, fw_y] {
        check(w.is_writable, BAD)?;
    }
    verify_mints(x, y)?;

    check(math::rescue_due(now, vstate.last_compound), EARLY)?;
    check(check_pool_terms(pool).is_err(), LIMIT)?;

    let avail_x = token_balance(comp_x, &X, vault.key)?;
    let avail_y = token_balance(comp_y, &Y, vault.key)?;
    check(avail_x > 0 || avail_y > 0, EMPTY)?;
    let fw_x0 = token_balance(fw_x, &X, &FEE_WALLET)?;
    let fw_y0 = token_balance(fw_y, &Y, &FEE_WALLET)?;
    reconcile_direct_compound_y(&mut vstate, avail_y)?;

    let v_seeds: &[&[u8]] = &[b"vault", &[bv]];
    spl_transfer_signed(a, comp_x, fw_x, vault, avail_x, v_seeds)?;
    spl_transfer_signed(a, comp_y, fw_y, vault, avail_y, v_seeds)?;

    check(
        token_balance(comp_x, &X, vault.key)? == 0
            && token_balance(comp_y, &Y, vault.key)? == 0
            && token_balance(fw_x, &X, &FEE_WALLET)?.checked_sub(fw_x0) == Some(avail_x)
            && token_balance(fw_y, &Y, &FEE_WALLET)?.checked_sub(fw_y0) == Some(avail_y),
        MISMATCH,
    )?;

    vstate.total_rescued_wsol = vstate
        .total_rescued_wsol
        .checked_add(avail_y)
        .ok_or(MISMATCH)?;
    vstate.last_compound = now;
    vstate.save(vault)
}

pub fn process(pid: &Key, a: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let now = u64::try_from(Clock::get()?.unix_timestamp).map_err(|_| BAD)?;
    check(now > 0, BAD)?;
    let (tag, l, arg_x, arg_y, root_or_expected) = parse_order(data, now)?;
    match tag {
        TAG_INIT => handle_init(pid, a, l, arg_x, arg_y, root_or_expected, now),
        TAG_ADD_MEMBER | TAG_REMOVE_MEMBER | TAG_CLAIM_MEMBER | TAG_CLOSE_MEMBER => {
            handle_member(pid, a, tag, l, arg_x, arg_y, now)
        }
        TAG_CLAIM_VAULT => handle_claim_vault(pid, a, now),
        TAG_COMPOUND => handle_compound(pid, a, now),
        TAG_ADD_PERMANENT => handle_add_permanent(pid, a, l, arg_x, arg_y),
        TAG_LOCK_MEMBER => handle_lock_member(pid, a, l, root_or_expected),
        TAG_CLAIM_REWARD => handle_claim_member_reward(pid, a, arg_x as u8, arg_y as u8),
        TAG_RESCUE_COMPOUND => handle_rescue_compound(pid, a, now),
        _ => Err(ARGS),
    }
}

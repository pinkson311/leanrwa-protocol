//! Exercise the public router API on the Fixed-Supply 8-pool Multi-xStocks farm layout.
#![cfg(feature = "local-fixture")]

#[cfg(feature = "integrated")]
use farm_lab::reconcile;
use farm_lab::{checkpoint, market_delta};
use solana_account_info::AccountInfo;
use solana_program_error::ProgramError as Error;
use solana_pubkey::Pubkey;

const START: u64 = 1_000_000_000_000;
const FARM_RESERVE: u64 = 250_000_000_000;
const DAY: u64 = 86_400;
const DAILY: u64 = 1_200_000_000;
const POOL_COUNT: usize = 8;
const PER_POOL_DAILY: u64 = DAILY / (POOL_COUNT as u64); // 150_000_000 exact base (300 at 2.0x)
const POOL_DENOM: u64 = DAY * (POOL_COUNT as u64);

const HEADER_LEN: usize = 73;
const SUBPOOL_LEN: usize = 32;
const LEN: usize = HEADER_LEN + POOL_COUNT * SUBPOOL_LEN; // 329
const TAG: u8 = if cfg!(feature = "integrated") { 3 } else { 1 };

fn ledger(stakes: [u64; POOL_COUNT]) -> [u8; LEN] {
    let mut raw = [0u8; LEN];
    raw[0] = TAG;
    raw[49..57].copy_from_slice(&START.to_le_bytes());
    raw[57..65].copy_from_slice(&START.to_le_bytes());
    for (i, stake) in stakes.iter().enumerate() {
        let base = HEADER_LEN + i * SUBPOOL_LEN;
        raw[base..base + 8].copy_from_slice(&stake.to_le_bytes());
    }
    raw
}

fn read(account: &AccountInfo, at: usize) -> u64 {
    u64::from_le_bytes(
        account.try_borrow_data().unwrap()[at..at + 8]
            .try_into()
            .unwrap(),
    )
}

#[test]
fn fixed_supply_checkpoints_and_burn_deltas_never_mint() {
    let pid = Pubkey::new_unique();
    let key = Pubkey::find_program_address(&[b"farm"], &pid).0;
    let mut raw = ledger([10; POOL_COUNT]);
    let mut rent = 3_500_000;
    let farm = AccountInfo::new(&key, false, true, &mut rent, &mut raw, &pid, false);

    // Fixed supply rejects any non-zero mint delta.
    assert_eq!(
        market_delta(&pid, &farm, DAY, 1, 0),
        Err(Error::InvalidArgument)
    );

    // Day 1 across all 8 active pools emits exact DAILY = 1_200_000_000 from Farm Vault, supply stays START.
    assert_eq!(checkpoint(&pid, &farm, DAY).unwrap(), START);
    assert_eq!(read(&farm, 33), DAILY);

    // Market burn of 50_000 LRWA permanently lowers live supply while peak stays START.
    market_delta(&pid, &farm, 2 * DAY, 0, 50_000_000_000).unwrap();
    assert_eq!(read(&farm, 33), 2 * DAILY);
    assert_eq!(read(&farm, 49), START - 50_000_000_000);
    assert_eq!(read(&farm, 57), START);
    assert_eq!(read(&farm, HEADER_LEN), 10);
    assert_eq!(read(&farm, 9), 2 * DAY);
    assert_eq!(farm.lamports(), 3_500_000);
}

#[test]
fn empty_farm_emits_zero_and_single_pool_emits_exact_150_per_day() {
    let pid = Pubkey::new_unique();
    let key = Pubkey::find_program_address(&[b"farm"], &pid).0;
    let mut raw = ledger([0; POOL_COUNT]);
    let mut rent = 3_500_000;
    let farm = AccountInfo::new(&key, false, true, &mut rent, &mut raw, &pid, false);
    assert_eq!(checkpoint(&pid, &farm, DAY * 400).unwrap(), START);
    assert_eq!(read(&farm, 33), 0);
    // Activate pool 0 (SPYx) only: emits exact PER_POOL_DAILY = 150 LRWA/day.
    farm.try_borrow_mut_data().unwrap()[HEADER_LEN] = 1;
    assert_eq!(checkpoint(&pid, &farm, DAY * 401).unwrap(), START);
    assert_eq!(read(&farm, 33), PER_POOL_DAILY);
}

#[test]
fn failed_delta_and_regressing_time_leave_bytes_untouched() {
    let pid = Pubkey::new_unique();
    let key = Pubkey::find_program_address(&[b"farm"], &pid).0;
    let mut raw = ledger([1, 0, 0, 0, 0, 0, 0, 0]);
    let mut rent = 3_500_000;
    let farm = AccountInfo::new(&key, false, true, &mut rent, &mut raw, &pid, false);
    checkpoint(&pid, &farm, 1).unwrap();
    let before = farm.try_borrow_data().unwrap().to_vec();
    assert_eq!(checkpoint(&pid, &farm, 0), Err(Error::InvalidArgument));
    assert_eq!(
        market_delta(&pid, &farm, 0, 0, 5),
        Err(Error::InvalidArgument)
    );
    assert_eq!(
        market_delta(&pid, &farm, DAY, 0, START + 1),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(&**farm.try_borrow_data().unwrap(), before);
    assert_eq!(checkpoint(&pid, &farm, DAY).unwrap(), START);
    assert_eq!(read(&farm, 33), PER_POOL_DAILY);
}

#[test]
fn helpers_require_existing_writable_canonical_farm() {
    let pid = Pubkey::new_unique();
    let key = Pubkey::find_program_address(&[b"farm"], &pid).0;
    let other = Pubkey::new_unique();
    let bad = Error::InvalidAccountData;
    for (address, owner, writable, executable, length, error) in [
        (other, pid, true, false, LEN, Error::InvalidSeeds),
        (key, other, true, false, LEN, bad.clone()),
        (key, pid, false, false, LEN, bad.clone()),
        (key, pid, true, true, LEN, bad.clone()),
        (key, pid, true, false, LEN - 1, bad.clone()),
        (key, pid, true, false, LEN + 1, bad.clone()),
        (
            key,
            Pubkey::default(),
            true,
            false,
            0,
            Error::UninitializedAccount,
        ),
    ] {
        let mut raw = ledger([1, 0, 0, 0, 0, 0, 0, 0]).to_vec();
        raw.resize(length, 0);
        let before = raw.clone();
        let mut rent = 3_500_000;
        let farm = AccountInfo::new(
            &address, false, writable, &mut rent, &mut raw, &owner, executable,
        );
        assert_eq!(checkpoint(&pid, &farm, 1), Err(error.clone()));
        #[cfg(feature = "integrated")]
        assert_eq!(reconcile(&pid, &farm, 1, START), Err(error.clone()));
        assert_eq!(market_delta(&pid, &farm, 1, 0, 1), Err(error));
        assert_eq!(raw, before);
    }
    for (offset, value) in [
        (0, 0u64),
        (HEADER_LEN + 8, 1),
        (HEADER_LEN + 24, POOL_DENOM),
        (49, START + 1),
        (57, 0),
        (33, FARM_RESERVE + 1),
    ] {
        let mut raw = ledger([1, 0, 0, 0, 0, 0, 0, 0]);
        raw[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
        let before = raw;
        let mut rent = 3_500_000;
        let farm = AccountInfo::new(&key, false, true, &mut rent, &mut raw, &pid, false);
        assert_eq!(checkpoint(&pid, &farm, 1), Err(bad.clone()));
        assert_eq!(market_delta(&pid, &farm, 1, 0, 1), Err(bad.clone()));
        assert_eq!(raw, before);
    }
}

#[cfg(feature = "integrated")]
#[test]
fn reconcile_tracks_physical_burns_monotonically() {
    let pid = Pubkey::new_unique();
    let key = Pubkey::find_program_address(&[b"farm"], &pid).0;
    let mut raw = ledger([3, 0, 0, 0, 0, 0, 0, 0]);
    let mut rent = 3_500_000;
    let farm = AccountInfo::new(&key, false, true, &mut rent, &mut raw, &pid, false);

    assert_eq!(reconcile(&pid, &farm, DAY, START).unwrap(), START);
    assert_eq!(
        reconcile(&pid, &farm, DAY, START - 500).unwrap(),
        START - 500
    );
    // Physical supply cannot ever increase on a Mint-Revoked fixed-supply token!
    assert_eq!(
        reconcile(&pid, &farm, 2 * DAY, START - 499),
        Err(Error::InvalidAccountData)
    );
    assert_eq!(read(&farm, 49), START - 500);
    assert_eq!(read(&farm, 57), START);
}

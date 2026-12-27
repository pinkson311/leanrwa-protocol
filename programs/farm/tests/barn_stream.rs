use farm_lab::barn::{
    Barn, BarnPosition, Stream, BARN_LEN, BARN_POS_LEN, BARN_POS_TAG, BARN_TAG, DAY, HISTORY,
    SNAPSHOT, WINDOW,
};
use farm_lab::stream::{split, DEPOSIT_FEE_BPS, MIN_DEPOSIT_GROSS, POOL_COUNT, SCALE, START};
use solana_program_error::ProgramError;

const T0: u64 = 1_700_000_000;

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn range(&mut self, bound: u64) -> u64 {
        self.next_u64() % bound
    }
}

fn read_snapshot(buf: &[u8], slot: usize) -> (u64, [u128; POOL_COUNT]) {
    let p = HISTORY + slot * SNAPSHOT;
    let day = u64::from_le_bytes(buf[p..p + 8].try_into().unwrap());
    let mut acc = [0u128; POOL_COUNT];
    for (i, item) in acc.iter_mut().enumerate() {
        let k = p + 8 + 16 * i;
        *item = u128::from_le_bytes(buf[k..k + 16].try_into().unwrap());
    }
    (day, acc)
}

fn assert_conservation(barn: &Barn, wallets: &[BarnPosition], paid: &[u128; POOL_COUNT]) {
    let sum_staked: u128 = wallets.iter().map(|w| u128::from(w.staked)).sum();
    assert_eq!(sum_staked, u128::from(barn.total_staked));
    assert!(barn.total_staked <= START);
    assert!(barn.active <= barn.last);

    for i in 0..POOL_COUNT {
        let s = barn.streams[i];
        assert!(barn.total_claimed[i] <= barn.total_rewards[i]);
        assert!(s.budget.checked_add(s.pending).is_some_and(|sum| sum <= barn.total_rewards[i]));
        assert!(s.released <= s.budget);
        assert_eq!(s.released, s.vested(barn.active).unwrap());
        assert!(s.budget > s.released || s.pending == 0);
        assert!(barn.carry[i] < barn.total_staked.max(1));

        let mut wallets_total = 0u128;
        for w in wallets {
            let delta = barn.acc_per_share[i]
                .checked_sub(w.checkpoints[i])
                .expect("checkpoint ahead of acc_per_share");
            let pending = u128::from(w.staked)
                .checked_mul(delta)
                .expect("pending overflow");
            wallets_total = wallets_total
                .checked_add(w.unpaid_scaled[i])
                .and_then(|v| v.checked_add(pending))
                .expect("wallets_total overflow");
        }

        let unvested = u128::from((s.budget - s.released) + s.pending)
            .checked_mul(SCALE)
            .expect("unvested overflow");
        let lhs = paid[i]
            .checked_mul(SCALE)
            .and_then(|v| v.checked_add(wallets_total))
            .and_then(|v| v.checked_add(u128::from(barn.carry[i])))
            .and_then(|v| v.checked_add(unvested))
            .expect("lhs overflow");
        let rhs = u128::from(barn.total_rewards[i])
            .checked_mul(SCALE)
            .expect("rhs overflow");
        assert_eq!(lhs, rhs, "conservation violated for mint {i}");
    }
}

fn assert_barn_roundtrip(barn: &Barn, buf: &mut [u8; BARN_LEN]) {
    let history_before = buf[HISTORY..].to_vec();
    barn.pack(buf).unwrap();
    assert_eq!(buf[HISTORY..], history_before[..]);
    assert_eq!(Barn::unpack(buf).unwrap(), *barn);
}

#[test]
fn account_round_trips_and_old_abi_rejection() {
    assert_eq!(BARN_TAG, 3);
    assert_eq!(BARN_POS_TAG, 2);
    assert_eq!(HISTORY, 601);
    assert_eq!(SNAPSHOT, 136);
    assert_eq!(BARN_LEN, 1689);
    assert_eq!(BARN_POS_LEN, 265);

    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut alice = BarnPosition::default();
    let mut bob = BarnPosition::default();

    barn.advance(&mut buf, T0).unwrap();
    barn.stake(&mut alice, 300_000_000).unwrap();
    barn.stake(&mut bob, 700_000_000).unwrap();
    for i in 0..POOL_COUNT {
        barn.split_and_credit_fee(i, 1_000_000 + (i as u64) * 123_457)
            .unwrap();
    }
    barn.advance(&mut buf, T0 + 2 * DAY + 12_345).unwrap();
    barn.claim(&mut alice, 0).unwrap();

    // Barn round-trip preserves midnight history bytes.
    assert_barn_roundtrip(&barn, &mut buf);

    // BarnPosition round-trip.
    let mut pbuf = [0u8; BARN_POS_LEN];
    alice.pack(&mut pbuf).unwrap();
    assert_eq!(BarnPosition::unpack(&pbuf).unwrap(), alice);
    bob.pack(&mut pbuf).unwrap();
    assert_eq!(BarnPosition::unpack(&pbuf).unwrap(), bob);

    // Reject v1 Barn ABI (201 B, tag 1) and mismatched lengths/tags.
    let mut v1_barn = [0u8; 201];
    v1_barn[0] = 1;
    assert_eq!(
        Barn::unpack(&v1_barn),
        Err(ProgramError::InvalidAccountData)
    );

    let mut wrong_tag_barn = buf;
    wrong_tag_barn[0] = 1;
    assert_eq!(
        Barn::unpack(&wrong_tag_barn),
        Err(ProgramError::InvalidAccountData)
    );
    assert_eq!(
        Barn::unpack(&buf[..BARN_LEN - 1]),
        Err(ProgramError::InvalidAccountData)
    );
    let mut oversized_barn = vec![0u8; BARN_LEN + 1];
    oversized_barn[..BARN_LEN].copy_from_slice(&buf);
    assert_eq!(
        Barn::unpack(&oversized_barn),
        Err(ProgramError::InvalidAccountData)
    );

    // Reject v1 BarnPosition ABI (201 B, tag 1) and mismatched lengths/tags.
    let mut v1_pos = [0u8; 201];
    v1_pos[0] = 1;
    assert_eq!(
        BarnPosition::unpack(&v1_pos),
        Err(ProgramError::InvalidAccountData)
    );
    let mut wrong_tag_pos = pbuf;
    wrong_tag_pos[0] = 1;
    assert_eq!(
        BarnPosition::unpack(&wrong_tag_pos),
        Err(ProgramError::InvalidAccountData)
    );
    assert_eq!(
        BarnPosition::unpack(&pbuf[..BARN_POS_LEN - 1]),
        Err(ProgramError::InvalidAccountData)
    );
    assert_eq!(
        barn.pack(&mut [0u8; 201]),
        Err(ProgramError::InvalidAccountData)
    );
    assert_eq!(
        alice.pack(&mut [0u8; 201]),
        Err(ProgramError::InvalidAccountData)
    );

    // Reject corrupted v3 Barn invariants on unpack.
    let mut bad = buf;
    bad[1..9].copy_from_slice(&(START + 1).to_le_bytes()); // total_staked > START
    assert_eq!(Barn::unpack(&bad), Err(ProgramError::InvalidAccountData));

    let mut bad = buf;
    let over_last = barn.last + 1;
    bad[17..25].copy_from_slice(&over_last.to_le_bytes()); // active > last
    assert_eq!(Barn::unpack(&bad), Err(ProgramError::InvalidAccountData));

    let mut bad = buf;
    let over_claimed = barn.total_rewards[0] + 1;
    bad[25 + 24..25 + 32].copy_from_slice(&over_claimed.to_le_bytes()); // total_claimed > total_rewards
    assert_eq!(Barn::unpack(&bad), Err(ProgramError::InvalidAccountData));

    let mut bad = buf;
    let over_rewards = barn.total_rewards[0] + 1;
    bad[25 + 48..25 + 56].copy_from_slice(&over_rewards.to_le_bytes()); // budget > total_rewards
    assert_eq!(Barn::unpack(&bad), Err(ProgramError::InvalidAccountData));

    let mut bad = buf;
    let bad_released = barn.streams[0].released + 1;
    bad[25 + 56..25 + 64].copy_from_slice(&bad_released.to_le_bytes()); // released != vested
    assert_eq!(Barn::unpack(&bad), Err(ProgramError::InvalidAccountData));

    let mut bad = buf;
    let bad_start = barn.active + 1;
    bad[25 + 40..25 + 48].copy_from_slice(&bad_start.to_le_bytes()); // start > active
    assert_eq!(Barn::unpack(&bad), Err(ProgramError::InvalidAccountData));

    let mut bad = buf;
    bad[25 + 32..25 + 40].copy_from_slice(&barn.total_staked.to_le_bytes()); // carry >= total_staked
    assert_eq!(Barn::unpack(&bad), Err(ProgramError::InvalidAccountData));

    // Empty barn with non-zero carry is also rejected.
    let mut empty_buf = [0u8; BARN_LEN];
    Barn::default().pack(&mut empty_buf).unwrap();
    empty_buf[25 + 32..25 + 40].copy_from_slice(&1u64.to_le_bytes());
    assert_eq!(
        Barn::unpack(&empty_buf),
        Err(ProgramError::InvalidAccountData)
    );
}

#[test]
fn same_timestamp_stake_exit_with_fees_and_late_joins() {
    // 1. Same-timestamp sandwich / flash-stake capture yields 0.
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut alice = BarnPosition::default();
    let mut eve = BarnPosition::default();
    let mut paid = [0u128; POOL_COUNT];

    barn.advance(&mut buf, T0).unwrap();
    barn.stake(&mut alice, 100_000_000).unwrap();

    // Eve stakes 9x Alice at the same timestamp right before a large fee,
    // then tries to claim and exit at the same timestamp.
    barn.advance(&mut buf, T0).unwrap();
    barn.stake(&mut eve, 900_000_000).unwrap();
    assert_eq!(
        barn.split_and_credit_fee(0, 100_000_000).unwrap(),
        (50_000_000, 50_000_000)
    );
    barn.advance(&mut buf, T0).unwrap();
    assert_eq!(barn.claim(&mut eve, 0).unwrap(), 0);
    barn.unstake(&mut eve, 900_000_000).unwrap();
    assert_eq!(barn.claim(&mut eve, 0).unwrap(), 0);
    assert_conservation(&barn, &[alice.clone(), eve.clone()], &paid);

    // After 7 days, Alice captures 100% of the stream.
    barn.advance(&mut buf, T0 + WINDOW).unwrap();
    let alice_due = barn.claim(&mut alice, 0).unwrap();
    paid[0] += u128::from(alice_due);
    assert_eq!(alice_due, 50_000_000);
    assert_eq!(barn.claim(&mut eve, 0).unwrap(), 0);
    assert_conservation(&barn, &[alice, eve], &paid);

    // 2. Late join only shares yield vested after joining.
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut alice = BarnPosition::default();
    let mut bob = BarnPosition::default();
    let mut paid = [0u128; POOL_COUNT];

    barn.advance(&mut buf, T0).unwrap();
    barn.stake(&mut alice, 100_000_000).unwrap();
    assert_eq!(
        barn.split_and_credit_fee(1, 14_000_000).unwrap(),
        (7_000_000, 7_000_000)
    );

    // Day 3: Bob joins with equal stake.
    barn.advance(&mut buf, T0 + 3 * DAY).unwrap();
    barn.stake(&mut bob, 100_000_000).unwrap();
    assert_eq!(barn.claim(&mut bob, 1).unwrap(), 0);

    // Day 7: stream finishes. Alice gets 3M solo + 2M shared = 5M; Bob gets 2M.
    barn.advance(&mut buf, T0 + WINDOW).unwrap();
    let a = barn.claim(&mut alice, 1).unwrap();
    let b = barn.claim(&mut bob, 1).unwrap();
    paid[1] += u128::from(a) + u128::from(b);
    assert_eq!(a, 5_000_000);
    assert_eq!(b, 2_000_000);
    assert_conservation(&barn, &[alice, bob], &paid);
}

#[test]
fn no_retroactive_claims_and_monotonic_clock() {
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut alice = BarnPosition::default();
    let mut bob = BarnPosition::default();

    // Clock rejects 0 and backwards movement.
    assert_eq!(
        barn.advance(&mut buf, 0),
        Err(ProgramError::InvalidAccountData)
    );
    barn.advance(&mut buf, T0).unwrap();
    assert_eq!(
        barn.advance(&mut buf, T0 - 1),
        Err(ProgramError::InvalidAccountData)
    );

    // Fee while empty routes 100% to fee wallet; empty time does not advance active.
    assert_eq!(
        barn.split_and_credit_fee(0, 10_000_000).unwrap(),
        (0, 10_000_000)
    );
    barn.advance(&mut buf, T0 + 10 * DAY).unwrap();
    assert_eq!(barn.active, 0);
    assert_eq!(barn.total_rewards[0], 0);

    // Alice stakes after empty period: zero retroactive credit.
    barn.stake(&mut alice, 50_000_000).unwrap();
    assert_eq!(barn.claim(&mut alice, 0).unwrap(), 0);

    // Fund and fully vest a stream while only Alice is staked.
    assert_eq!(
        barn.split_and_credit_fee(0, 2_000_000).unwrap(),
        (1_000_000, 1_000_000)
    );
    barn.advance(&mut buf, T0 + 10 * DAY + WINDOW).unwrap();

    // Bob joins after the stream has completely vested: Bob gets 0 forever.
    barn.stake(&mut bob, 500_000_000).unwrap();
    assert_eq!(barn.claim(&mut bob, 0).unwrap(), 0);
    barn.advance(&mut buf, T0 + 10 * DAY + 2 * WINDOW).unwrap();
    assert_eq!(barn.claim(&mut bob, 0).unwrap(), 0);
    assert_eq!(barn.claim(&mut alice, 0).unwrap(), 1_000_000);
}

#[test]
fn flat_7d_linear_rollover_on_day_3_combines_only_remaining_and_new() {
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut alice = BarnPosition::default();
    let mut paid = [0u128; POOL_COUNT];

    barn.advance(&mut buf, T0).unwrap();
    barn.stake(&mut alice, 100_000_000).unwrap();

    // Day 0: credit 7,000,000 to Barn (1,000,000 / day).
    assert_eq!(
        barn.split_and_credit_fee(0, 14_000_000).unwrap(),
        (7_000_000, 7_000_000)
    );
    assert_eq!(
        barn.streams[0],
        Stream {
            start: 0,
            budget: 7_000_000,
            released: 0,
            pending: 0,
        }
    );

    // Advance 3 days: 3,000,000 released, 4,000,000 remaining.
    barn.advance(&mut buf, T0 + 3 * DAY).unwrap();
    assert_eq!(barn.active, 3 * DAY);
    assert_eq!(barn.streams[0].released, 3_000_000);

    // Day 3: credit 3,000,000 new share -> rolls ONLY remaining 4M + new 3M = 7M over fresh 7d.
    assert_eq!(
        barn.split_and_credit_fee(0, 6_000_000).unwrap(),
        (3_000_000, 3_000_000)
    );
    assert_eq!(barn.total_rewards[0], 10_000_000);
    assert_eq!(
        barn.streams[0],
        Stream {
            start: 3 * DAY,
            budget: 7_000_000,
            released: 0,
            pending: 0,
        }
    );

    // Linear check across the new 7-day window.
    barn.advance(&mut buf, T0 + 4 * DAY).unwrap();
    assert_eq!(barn.streams[0].released, 1_000_000);
    barn.advance(&mut buf, T0 + 6 * DAY).unwrap();
    assert_eq!(barn.streams[0].released, 3_000_000);
    barn.advance(&mut buf, T0 + 10 * DAY).unwrap();
    assert_eq!(barn.streams[0].released, 7_000_000);
    barn.advance(&mut buf, T0 + 12 * DAY).unwrap();
    assert_eq!(barn.streams[0].released, 7_000_000);

    let due = barn.claim(&mut alice, 0).unwrap();
    paid[0] += u128::from(due);
    assert_eq!(due, 10_000_000);
    assert_conservation(&barn, &[alice.clone()], &paid);

    // v3 dust protection: tiny fee (fee=2 -> share=1 < 1M >> 4) parks in pending
    // without delaying the remaining 1M; the active stream finishes on schedule on day 7.
    let base = T0 + 12 * DAY;
    assert_eq!(
        barn.split_and_credit_fee(2, 14_000_000).unwrap(),
        (7_000_000, 7_000_000)
    );
    barn.advance(&mut buf, base + 6 * DAY).unwrap();
    assert_eq!(barn.streams[2].released, 6_000_000);
    let before_odd = barn.streams[2];
    assert_eq!(barn.split_and_credit_fee(2, 1).unwrap(), (0, 1));
    assert_eq!(barn.streams[2], before_odd);

    assert_eq!(barn.split_and_credit_fee(2, 2).unwrap(), (1, 1));
    assert_eq!(barn.streams[2].budget, 7_000_000);
    assert_eq!(barn.streams[2].released, 6_000_000);
    assert_eq!(barn.streams[2].pending, 1);
    barn.advance(&mut buf, base + 7 * DAY).unwrap();
    assert_eq!(barn.streams[2].budget, 1);
    assert_eq!(barn.streams[2].pending, 0);
    assert_eq!(barn.streams[2].released, 0);
    assert_conservation(&barn, &[alice], &paid);
}

#[test]
fn pause_while_empty_resumes_linearly_on_restake() {
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut alice = BarnPosition::default();
    let mut bob = BarnPosition::default();
    let mut paid = [0u128; POOL_COUNT];

    barn.advance(&mut buf, T0).unwrap();
    barn.stake(&mut alice, 100_000_000).unwrap();
    assert_eq!(
        barn.split_and_credit_fee(0, 14_000_000).unwrap(),
        (7_000_000, 7_000_000)
    );

    // 2 days vest -> Alice exits completely and claims 2M.
    barn.advance(&mut buf, T0 + 2 * DAY).unwrap();
    barn.unstake(&mut alice, 100_000_000).unwrap();
    let a = barn.claim(&mut alice, 0).unwrap();
    paid[0] += u128::from(a);
    assert_eq!(a, 2_000_000);
    assert_eq!(barn.total_staked, 0);
    assert_eq!(barn.active, 2 * DAY);

    // 30 days pass while empty: active clock pauses, no rewards vest, empty fees go 100% to fee wallet.
    barn.advance(&mut buf, T0 + 32 * DAY).unwrap();
    assert_eq!(barn.active, 2 * DAY);
    assert_eq!(barn.streams[0].released, 2_000_000);
    assert_eq!(
        barn.split_and_credit_fee(0, 10_000_000).unwrap(),
        (0, 10_000_000)
    );
    assert_conservation(&barn, &[alice.clone(), bob.clone()], &paid);

    // Bob stakes: gets 0 immediately, then captures remaining 5M over the next 5 active days.
    barn.stake(&mut bob, 50_000_000).unwrap();
    assert_eq!(barn.claim(&mut bob, 0).unwrap(), 0);
    barn.advance(&mut buf, T0 + 37 * DAY).unwrap();
    assert_eq!(barn.active, WINDOW);
    assert_eq!(barn.streams[0].released, 7_000_000);
    let b = barn.claim(&mut bob, 0).unwrap();
    paid[0] += u128::from(b);
    assert_eq!(b, 5_000_000);
    assert_conservation(&barn, &[alice, bob], &paid);
}

#[test]
fn claim_frequency_invariance() {
    let run = |step_secs: u64, claim_each_step: bool| -> (u64, u64, Barn) {
        let mut barn = Barn::default();
        let mut buf = [0u8; BARN_LEN];
        let mut alice = BarnPosition::default();
        let mut bob = BarnPosition::default();
        let mut paid = [0u128; POOL_COUNT];

        barn.advance(&mut buf, T0).unwrap();
        barn.stake(&mut alice, 333_333_333).unwrap();
        barn.stake(&mut bob, 666_666_667).unwrap();
        // Non-divisible budget against both WINDOW and stake ratio.
        barn.split_and_credit_fee(3, 2_000_007).unwrap();

        let mut now = T0;
        let mut a_total = 0u64;
        let mut b_total = 0u64;
        while now < T0 + WINDOW {
            now = (now + step_secs).min(T0 + WINDOW);
            barn.advance(&mut buf, now).unwrap();
            if claim_each_step {
                let da = barn.claim(&mut alice, 3).unwrap();
                let db = barn.claim(&mut bob, 3).unwrap();
                a_total += da;
                b_total += db;
                paid[3] += u128::from(da) + u128::from(db);
            }
        }
        let da = barn.claim(&mut alice, 3).unwrap();
        let db = barn.claim(&mut bob, 3).unwrap();
        a_total += da;
        b_total += db;
        paid[3] += u128::from(da) + u128::from(db);
        assert_conservation(&barn, &[alice, bob], &paid);
        (a_total, b_total, barn)
    };

    let (a_once, b_once, barn_once) = run(WINDOW, false);
    let (a_hourly, b_hourly, barn_hourly) = run(3_600, true);
    let (a_poll, b_poll, barn_poll) = run(600, false);

    assert_eq!(a_hourly, a_once);
    assert_eq!(b_hourly, b_once);
    assert_eq!(a_poll, a_once);
    assert_eq!(b_poll, b_once);
    assert_eq!(barn_hourly.streams[3], barn_once.streams[3]);
    assert_eq!(barn_poll.acc_per_share[3], barn_once.acc_per_share[3]);
    assert_eq!(barn_poll.carry[3], barn_once.carry[3]);
}

#[test]
fn one_third_and_two_thirds_final_exit_exact_payout_both_orders() {
    for (stake_small, stake_large, fee, expected_small_first, expected_large_first) in [
        (1u64, 2u64, 20u64, (3u64, 7u64), (6u64, 4u64)),
        (
            100_000_000,
            200_000_000,
            2_000_000,
            (333_333, 666_667),
            (666_666, 333_334),
        ),
        (
            100_000_000,
            200_000_000,
            2_000_002,
            (333_333, 666_668),
            (666_667, 333_334),
        ),
    ] {
        let share = fee / 2;

        // Order A: 1/3 exits first, then 2/3 exits.
        {
            let mut barn = Barn::default();
            let mut buf = [0u8; BARN_LEN];
            let mut small = BarnPosition::default();
            let mut large = BarnPosition::default();
            let mut paid = [0u128; POOL_COUNT];

            barn.advance(&mut buf, T0).unwrap();
            barn.stake(&mut small, stake_small).unwrap();
            barn.stake(&mut large, stake_large).unwrap();
            assert_eq!(barn.split_and_credit_fee(0, fee).unwrap(), (share, share));
            barn.advance(&mut buf, T0 + WINDOW).unwrap();

            barn.unstake(&mut small, stake_small).unwrap();
            let p_small = barn.claim(&mut small, 0).unwrap();
            paid[0] += u128::from(p_small);
            assert_conservation(&barn, &[small.clone(), large.clone()], &paid);

            barn.unstake(&mut large, stake_large).unwrap();
            let p_large = barn.claim(&mut large, 0).unwrap();
            paid[0] += u128::from(p_large);
            assert_conservation(&barn, &[small.clone(), large.clone()], &paid);

            assert_eq!((p_small, p_large), expected_small_first);
            assert_eq!(p_small + p_large, share);
            assert_eq!(barn.carry[0], 0);
            assert_eq!(small.unpaid_scaled[0], 0);
            assert_eq!(large.unpaid_scaled[0], 0);
        }

        // Order B: 2/3 exits first, then 1/3 exits.
        {
            let mut barn = Barn::default();
            let mut buf = [0u8; BARN_LEN];
            let mut small = BarnPosition::default();
            let mut large = BarnPosition::default();
            let mut paid = [0u128; POOL_COUNT];

            barn.advance(&mut buf, T0).unwrap();
            barn.stake(&mut small, stake_small).unwrap();
            barn.stake(&mut large, stake_large).unwrap();
            assert_eq!(barn.split_and_credit_fee(0, fee).unwrap(), (share, share));
            barn.advance(&mut buf, T0 + WINDOW).unwrap();

            barn.unstake(&mut large, stake_large).unwrap();
            let p_large = barn.claim(&mut large, 0).unwrap();
            paid[0] += u128::from(p_large);
            assert_conservation(&barn, &[small.clone(), large.clone()], &paid);

            barn.unstake(&mut small, stake_small).unwrap();
            let p_small = barn.claim(&mut small, 0).unwrap();
            paid[0] += u128::from(p_small);
            assert_conservation(&barn, &[small.clone(), large.clone()], &paid);

            assert_eq!((p_large, p_small), expected_large_first);
            assert_eq!(p_small + p_large, share);
            assert_eq!(barn.carry[0], 0);
            assert_eq!(small.unpaid_scaled[0], 0);
            assert_eq!(large.unpaid_scaled[0], 0);
        }
    }
}

#[test]
fn midnight_snapshots_ring_buffer_and_long_gaps() {
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut alice = BarnPosition::default();

    let day0 = 20_000u64;
    let start_ts = day0 * DAY + 3_600; // 01:00 UTC on day0
    barn.advance(&mut buf, start_ts).unwrap();
    // The first partial day has no opening snapshot.
    for slot in 0..8 {
        assert_eq!(read_snapshot(&buf, slot), (0, [0; POOL_COUNT]));
    }

    barn.stake(&mut alice, 1_000_000).unwrap();
    barn.split_and_credit_fee(0, 14_000_000).unwrap(); // 7M over 7d = 1M/day

    // Advance past day0+1 midnight by 1,000s.
    barn.advance(&mut buf, (day0 + 1) * DAY + 1_000).unwrap();
    let (snap_day, snap_acc) = read_snapshot(&buf, ((day0 + 1) % 8) as usize);
    assert_eq!(snap_day, day0 + 1);
    let expected_vested_23h =
        (7_000_000u128 * u128::from(23u64 * 3_600) / u128::from(WINDOW)) as u64;
    let expected_acc_23h = u128::from(expected_vested_23h) * SCALE / 1_000_000u128;
    assert_eq!(snap_acc[0], expected_acc_23h);
    // Current acc_per_share has advanced past the midnight snapshot.
    assert!(barn.acc_per_share[0] > snap_acc[0]);

    // Packing preserves the ring buffer snapshots.
    assert_barn_roundtrip(&barn, &mut buf);

    // Advance 3 days at once -> writes days day0+2, day0+3, day0+4.
    barn.advance(&mut buf, (day0 + 4) * DAY + 500).unwrap();
    for offset in 1..=4 {
        let d = day0 + offset;
        let (sd, _) = read_snapshot(&buf, (d % 8) as usize);
        assert_eq!(sd, d);
    }

    // Jump 100 days at once -> writes only the latest 8 UTC midnights (day0+97..=day0+104).
    let target_day = day0 + 104;
    barn.advance(&mut buf, target_day * DAY + 777).unwrap();
    let mut prev_acc = 0u128;
    for d in (target_day - 7)..=target_day {
        let (sd, sacc) = read_snapshot(&buf, (d % 8) as usize);
        assert_eq!(sd, d);
        assert!(sacc[0] >= prev_acc);
        prev_acc = sacc[0];
    }
    // Seven completed UTC days span [target_day - 7, target_day]; after stream finished,
    // both endpoints hold the final acc_per_share.
    let (_, oldest_acc) = read_snapshot(&buf, ((target_day - 7) % 8) as usize);
    let (_, newest_acc) = read_snapshot(&buf, (target_day % 8) as usize);
    assert_eq!(newest_acc[0], 7_000_000u128 * SCALE / 1_000_000u128);
    assert_eq!(oldest_acc[0], newest_acc[0]);

    // Empty barn days record midnights with zero added yield.
    barn.unstake(&mut alice, 1_000_000).unwrap();
    barn.advance(&mut buf, (target_day + 2) * DAY + 10).unwrap();
    let (sd, sacc) = read_snapshot(&buf, ((target_day + 2) % 8) as usize);
    assert_eq!(sd, target_day + 2);
    assert_eq!(sacc[0], newest_acc[0]);
}

#[test]
fn tiny_and_huge_amounts_and_error_bounds() {
    // Fixed deposit fee helper rules (500 bps, minimum gross MIN_DEPOSIT_GROSS = 1_000_000).
    assert_eq!(
        split(MIN_DEPOSIT_GROSS - 1, DEPOSIT_FEE_BPS),
        Err(ProgramError::InvalidArgument)
    );
    assert_eq!(
        split(MIN_DEPOSIT_GROSS, DEPOSIT_FEE_BPS),
        Ok((950_000, 50_000))
    );
    assert_eq!(
        split(MIN_DEPOSIT_GROSS + 40, DEPOSIT_FEE_BPS),
        Ok((950_038, 50_002))
    );
    assert_eq!(split(MIN_DEPOSIT_GROSS, 499), Err(ProgramError::InvalidArgument));

    // Tiny: stake = 1, fee = 1 (0 to barn) and fee = 2 (1 to barn).
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut w = BarnPosition::default();
    let mut paid = [0u128; POOL_COUNT];
    barn.advance(&mut buf, T0).unwrap();
    assert_eq!(barn.stake(&mut w, 0), Err(ProgramError::InvalidArgument));
    assert_eq!(barn.unstake(&mut w, 0), Err(ProgramError::InvalidArgument));
    assert_eq!(
        barn.unstake(&mut w, 1),
        Err(ProgramError::InsufficientFunds)
    );
    assert_eq!(
        barn.split_and_credit_fee(POOL_COUNT, 100),
        Err(ProgramError::InvalidArgument)
    );
    assert_eq!(
        barn.claim(&mut w, POOL_COUNT),
        Err(ProgramError::InvalidArgument)
    );

    barn.stake(&mut w, 1).unwrap();
    assert_eq!(barn.split_and_credit_fee(0, 1).unwrap(), (0, 1));
    assert_eq!(barn.split_and_credit_fee(0, 2).unwrap(), (1, 1));
    barn.advance(&mut buf, T0 + WINDOW).unwrap();
    let due = barn.claim(&mut w, 0).unwrap();
    paid[0] += u128::from(due);
    assert_eq!(due, 1);
    assert_conservation(&barn, &[w], &paid);

    // Tiny reward (share = 1) with maximum supply staked (START = 10^12).
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut w = BarnPosition::default();
    let mut paid = [0u128; POOL_COUNT];
    barn.advance(&mut buf, T0).unwrap();
    assert_eq!(
        barn.stake(&mut w, START + 1),
        Err(ProgramError::InvalidAccountData)
    );
    barn.stake(&mut w, START).unwrap();
    assert_eq!(barn.split_and_credit_fee(0, 2).unwrap(), (1, 1));
    barn.advance(&mut buf, T0 + WINDOW).unwrap();
    let due = barn.claim(&mut w, 0).unwrap();
    paid[0] += u128::from(due);
    assert_eq!(due, 1);
    assert_conservation(&barn, &[w], &paid);

    // Huge reward (fee = u64::MAX -> share = u64::MAX / 2) with stake = 1 and stake = START.
    for stake_amt in [1u64, START] {
        let mut barn = Barn::default();
        let mut buf = [0u8; BARN_LEN];
        let mut w = BarnPosition::default();
        let mut paid = [0u128; POOL_COUNT];
        barn.advance(&mut buf, T0).unwrap();
        barn.stake(&mut w, stake_amt).unwrap();
        let (share, wallet_fee) = barn.split_and_credit_fee(7, u64::MAX).unwrap();
        assert_eq!(share, u64::MAX / 2);
        assert_eq!(wallet_fee, u64::MAX - share);
        barn.advance(&mut buf, T0 + WINDOW).unwrap();
        let due = barn.claim(&mut w, 7).unwrap();
        paid[7] += u128::from(due);
        assert_eq!(due, share);
        assert_conservation(&barn, &[w.clone()], &paid);
        assert_barn_roundtrip(&barn, &mut buf);

        // Overflowing total_rewards returns ArithmeticOverflow cleanly.
        assert_eq!(
            barn.split_and_credit_fee(7, u64::MAX).unwrap(),
            (share, wallet_fee)
        );
        assert_eq!(
            barn.split_and_credit_fee(7, u64::MAX),
            Err(ProgramError::ArithmeticOverflow)
        );
        assert_conservation(&barn, &[w], &paid);
    }
}

#[test]
fn deterministic_randomized_multi_owner_multi_pool_conservation() {
    const WALLETS: usize = 6;
    const STEPS: usize = 1_500;

    let mut rng = Rng(0x4C45_414E_5257_4132);
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut wallets: [BarnPosition; WALLETS] = core::array::from_fn(|_| BarnPosition::default());
    let mut paid = [0u128; POOL_COUNT];
    let mut now = T0;

    barn.advance(&mut buf, now).unwrap();
    assert_conservation(&barn, &wallets, &paid);
    assert_barn_roundtrip(&barn, &mut buf);

    for step in 0..STEPS {
        match rng.range(100) {
            // Advance clock (25%)
            0..=24 => {
                let dt = match rng.range(4) {
                    0 => 0,
                    1 => 1 + rng.range(300),
                    2 => 301 + rng.range(DAY),
                    _ => DAY + rng.range(9 * DAY),
                };
                now += dt;
                barn.advance(&mut buf, now).unwrap();
            }
            // Stake (25%)
            25..=49 => {
                let remaining_cap = START - barn.total_staked;
                if remaining_cap > 0 {
                    let w = rng.range(WALLETS as u64) as usize;
                    let raw = match rng.range(4) {
                        0 => 1 + rng.range(10),
                        1 => 1 + rng.range(10_000),
                        2 => 1 + rng.range(50_000_000),
                        _ => 1 + rng.range(remaining_cap.min(200_000_000)),
                    };
                    let amount = raw.min(remaining_cap);
                    barn.stake(&mut wallets[w], amount).unwrap();
                }
            }
            // Unstake partial or full (20%)
            50..=69 => {
                let w = rng.range(WALLETS as u64) as usize;
                let staked = wallets[w].staked;
                if staked > 0 {
                    let amount = if rng.range(3) == 0 {
                        staked
                    } else {
                        1 + rng.range(staked)
                    };
                    barn.unstake(&mut wallets[w], amount).unwrap();
                }
            }
            // Credit fee to a random pool (15%)
            70..=84 => {
                let pool = rng.range(POOL_COUNT as u64) as usize;
                let fee = match rng.range(5) {
                    0 => 1,
                    1 => 2,
                    2 => 3 + rng.range(100),
                    3 => 1_000 + rng.range(10_000_000),
                    _ => 10_000_000 + rng.range(50_000_000_000),
                };
                let (share, wallet_fee) = barn.split_and_credit_fee(pool, fee).unwrap();
                assert_eq!(share + wallet_fee, fee);
                if barn.total_staked == 0 {
                    assert_eq!(share, 0);
                } else {
                    assert_eq!(share, fee / 2);
                }
            }
            // Claim a random pool for a random wallet (15%)
            _ => {
                let w = rng.range(WALLETS as u64) as usize;
                let pool = rng.range(POOL_COUNT as u64) as usize;
                let due = barn.claim(&mut wallets[w], pool).unwrap();
                paid[pool] += u128::from(due);
            }
        }

        assert_conservation(&barn, &wallets, &paid);
        if step % 25 == 0 {
            assert_barn_roundtrip(&barn, &mut buf);
            let mut pbuf = [0u8; BARN_POS_LEN];
            for w in &wallets {
                w.pack(&mut pbuf).unwrap();
                assert_eq!(BarnPosition::unpack(&pbuf).unwrap(), *w);
            }
        }
    }

    // Final drain: ensure any paused streams vest, exit all wallets, claim all pools.
    if barn.total_staked == 0 {
        barn.stake(&mut wallets[0], 1).unwrap();
        assert_conservation(&barn, &wallets, &paid);
    }
    now += WINDOW;
    barn.advance(&mut buf, now).unwrap();
    now += WINDOW;
    barn.advance(&mut buf, now).unwrap();
    assert_conservation(&barn, &wallets, &paid);

    for w in 0..WALLETS {
        let staked = wallets[w].staked;
        if staked > 0 {
            barn.unstake(&mut wallets[w], staked).unwrap();
            assert_conservation(&barn, &wallets, &paid);
        }
    }
    for w in 0..WALLETS {
        for pool in 0..POOL_COUNT {
            let due = barn.claim(&mut wallets[w], pool).unwrap();
            paid[pool] += u128::from(due);
            assert_conservation(&barn, &wallets, &paid);
        }
    }

    assert_eq!(barn.total_staked, 0);
    for pool in 0..POOL_COUNT {
        assert_eq!(barn.streams[pool].released, barn.streams[pool].budget);
        assert_eq!(barn.streams[pool].pending, 0);
        assert_eq!(barn.carry[pool], 0);
        assert_eq!(paid[pool], u128::from(barn.total_rewards[pool]));
        assert_eq!(barn.total_claimed[pool], barn.total_rewards[pool]);
        for w in &wallets {
            assert_eq!(w.unpaid_scaled[pool], 0);
        }
    }
    assert_barn_roundtrip(&barn, &mut buf);
}

#[test]
fn dust_fees_queue_without_resetting_active_stream() {
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut alice = BarnPosition::default();
    let mut paid = [0u128; POOL_COUNT];
    barn.advance(&mut buf, T0).unwrap();
    barn.stake(&mut alice, 1_000_000).unwrap();
    barn.split_and_credit_fee(0, 14_000_000).unwrap(); // 7M stream
    barn.advance(&mut buf, T0 + 3 * DAY).unwrap(); // left = 4M, threshold = 4M >> 4 = 250K
    let start_before = barn.streams[0].start;
    // Dust share = 200K < 250K -> queued in pending, start unchanged!
    barn.split_and_credit_fee(0, 400_000).unwrap();
    assert_eq!(barn.streams[0].start, start_before);
    assert_eq!(barn.streams[0].pending, 200_000);
    assert_conservation(&barn, &[alice.clone()], &paid);
    // Another 50K share brings pending to 250K == left >> 4 -> triggers clean rollover!
    barn.split_and_credit_fee(0, 100_000).unwrap();
    assert_eq!(barn.streams[0].start, barn.active);
    assert_eq!(barn.streams[0].pending, 0);
    assert_eq!(barn.streams[0].budget, 4_250_000);
    assert_conservation(&barn, &[alice.clone()], &paid);
    // Queue another dust share and let the active stream expire: pending promotes at finish!
    barn.split_and_credit_fee(0, 200_000).unwrap(); // share = 100K < 4.25M >> 4 (265,625)
    let expected_finish = barn.streams[0].start + WINDOW;
    assert_eq!(barn.streams[0].pending, 100_000);
    barn.advance(&mut buf, T0 + expected_finish + 3 * DAY).unwrap();
    assert_eq!(barn.streams[0].pending, 0);
    assert_eq!(barn.streams[0].start, expected_finish);
    assert_eq!(barn.streams[0].budget, 100_000);
    barn.advance(&mut buf, T0 + expected_finish + WINDOW).unwrap();
    paid[0] += u128::from(barn.claim(&mut alice, 0).unwrap());
    assert_eq!(paid[0], 7_350_000);
    assert_conservation(&barn, &[alice], &paid);
}

#[test]
fn first_interaction_at_midnight_has_seven_complete_days_at_expiry() {
    let mut b = Barn::default();
    let mut buf = [0; BARN_LEN];
    let mut pos = BarnPosition::default();
    let day = 20_000u64;
    b.advance(&mut buf, day * DAY).unwrap();
    b.stake(&mut pos, 1).unwrap();
    b.split_and_credit_fee(0, 14).unwrap();
    b.advance(&mut buf, day * DAY + WINDOW).unwrap();
    let first = read_snapshot(&buf, (day % 8) as usize);
    let last = read_snapshot(&buf, ((day + 7) % 8) as usize);
    assert_eq!((first.0, last.0), (day, day + 7));
    assert_eq!(last.1[0] - first.1[0], 7 * SCALE);
}

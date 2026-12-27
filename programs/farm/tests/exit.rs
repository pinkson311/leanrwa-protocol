use farm_lab::barn::{Barn, BarnPosition};
use farm_lab::stream::{
    harvest_settlement, reserve_tier_and_threshold, split, weighted_staked_at, Position, Stream,
    EARLY_HARVEST_SECS, FARM_RESERVE, GOLDEN_SECS, GROWING_SECS, POOL_COUNT, REWARD, SCALE, START,
};
use solana_program_error::ProgramError;

const DAY: u64 = 86_400;
const PER_POOL_DAILY: u64 = REWARD / (POOL_COUNT as u64); // Exact 150_000_000 (150 LRWA/day base, 300 at 2.0x)

#[test]
fn only_the_fixed_fee_is_accepted_and_no_deposit_rounds_to_zero_fee() {
    for bps in 0..=u16::MAX {
        if bps != 500 {
            assert_eq!(split(100_000_000, bps), Err(ProgramError::InvalidArgument));
        }
    }
    for gross in [0, 1, 19, 20, 999_999] {
        assert_eq!(split(gross, 500), Err(ProgramError::InvalidArgument));
    }
    for gross in [1_000_000, 1_000_001, 10_000_000, u64::MAX] {
        let (net, fee) = split(gross, 500).unwrap();
        assert!(net > 0 && fee > 0);
        assert_eq!(net + fee, gross);
        assert_eq!(fee, gross / 20);
    }
}

#[test]
fn fixed_farm_reserve_halves_asymptotically_and_never_exceeds_250k() {
    assert_eq!(reserve_tier_and_threshold(0), (0, 125_000_000_000));
    assert_eq!(
        reserve_tier_and_threshold(125_000_000_000),
        (1, 187_500_000_000)
    );
    assert_eq!(
        reserve_tier_and_threshold(187_500_000_000),
        (2, 218_750_000_000)
    );

    let mut f = Stream::default();
    for p in &mut f.pools {
        p.total = 1;
    }
    // Day 1 emits exact 1,200 LRWA base across all 8 pools.
    f.advance(DAY).unwrap();
    assert_eq!(f.issued, REWARD);
    assert_eq!(f.supply, START); // Fixed supply never mints!

    // With no harvests each base unit reserves two units. Day 105 is just into tier 2.
    f.advance(105 * DAY).unwrap();
    assert_eq!(f.issued,94_000_000_000);
    assert_eq!(f.budget_peak, 188_000_000_000);

    // Advance 100 years: issued saturates cleanly <= FARM_RESERVE.
    f.advance(36_500 * DAY).unwrap();
    assert!(f.issued <= FARM_RESERVE);
    assert_eq!(f.supply, START);
}

#[test]
fn crop_growth_stages_and_early_harvest_burn_mechanics() {
    let base = 1_000_000_000u64; // 1,000 LRWA
    let vault = FARM_RESERVE;

    // Sprout (<48h): 1.0x with 15% LRWA burn
    assert_eq!(
        harvest_settlement(base, EARLY_HARVEST_SECS - 1, vault),
        (850_000_000, 150_000_000)
    );
    // Seedling (48h..72h): 1.0x, 0% burn
    assert_eq!(
        harvest_settlement(base, EARLY_HARVEST_SECS, vault),
        (1_000_000_000, 0)
    );
    assert_eq!(
        harvest_settlement(base, GROWING_SECS - 1, vault),
        (1_000_000_000, 0)
    );
    // Growing (3d..10d): 1.5x, 0% burn
    assert_eq!(
        harvest_settlement(base, GROWING_SECS, vault),
        (1_500_000_000, 0)
    );
    assert_eq!(
        harvest_settlement(base, GOLDEN_SECS - 1, vault),
        (1_500_000_000, 0)
    );
    // Golden Harvest (>=11d): 2.0x, 0% burn
    assert_eq!(
        harvest_settlement(base, GOLDEN_SECS, vault),
        (2_000_000_000, 0)
    );
    // Always capped by vault balance (never reverts or overdraws)
    assert_eq!(
        harvest_settlement(base, GOLDEN_SECS, 1_200_000_000),
        (1_200_000_000, 0)
    );
}

#[test]
fn stake_weighted_timestamp_prevents_golden_harvest_gaming() {
    // 1 wei staked at t=100, then 999,999 topped up at t=1_000_100 => weighted ~ t=1_000_099 (reset!)
    let w = weighted_staked_at(1, 100, 999_999, 1_000_100).unwrap();
    assert_eq!(w, 1_000_099);

    // Equal top-up halves age
    let half = weighted_staked_at(100, 1_000, 100, 2_000).unwrap();
    assert_eq!(half, 1_500);
}

#[test]
fn eight_xstocks_pools_accrue_and_exit_with_crop_growth_and_burn() {
    let mut f = Stream::default();
    f.pools[0].total = 10; // SPYx
    f.pools[2].total = 20; // NVDAx
    f.pools[5].total = 50; // GLDx

    let mut p_spy = Position {
        balance: 10,
        staked_at: 0,
        ..Position::default()
    };
    let mut p_nvda = Position {
        balance: 20,
        staked_at: 0,
        ..Position::default()
    };
    let mut p_gld = Position {
        balance: 50,
        staked_at: 0,
        ..Position::default()
    };

    // Day 1 (<48h Sprout): SPYx exits early -> 15% burned permanently!
    f.advance(DAY).unwrap();
    p_spy.settle(f.pools[0].index).unwrap();
    let expected_burn = PER_POOL_DAILY * 15 / 100;
    let expected_payout = PER_POOL_DAILY - expected_burn;
    assert_eq!(
        f.exit(0, &mut p_spy, START, DAY, FARM_RESERVE).unwrap(),
        (10, expected_payout, expected_burn)
    );
    let supply_after_burn = START - expected_burn;
    assert_eq!(f.supply, supply_after_burn);

    // Day 4 (3d..10d Growing): NVDAx exits -> 1.5x boost, 0% burn!
    f.advance(4 * DAY).unwrap();
    p_nvda.settle(f.pools[2].index).unwrap();
    let nvda_base = 4 * PER_POOL_DAILY;
    let nvda_boosted = nvda_base + nvda_base / 2;
    assert_eq!(
        f.exit(2, &mut p_nvda, supply_after_burn, 4 * DAY, FARM_RESERVE)
            .unwrap(),
        (20, nvda_boosted, 0)
    );

    // Day 12 (>=11d Golden Harvest): GLDx exits -> 2.0x boost, 0% burn, bonus booked into f.issued!
    f.advance(12 * DAY).unwrap();
    p_gld.settle(f.pools[5].index).unwrap();
    let gld_base = 12 * PER_POOL_DAILY;
    let gld_boosted = gld_base * 2;
    let issued_before_gld = f.issued;
    assert_eq!(
        f.exit(5, &mut p_gld, supply_after_burn, 12 * DAY, FARM_RESERVE)
            .unwrap(),
        (50, gld_boosted, 0)
    );
    assert_eq!(f.issued - issued_before_gld, gld_base);
    assert_eq!(f.pools[0].total, 0);
    assert_eq!(f.pools[2].total, 0);
    assert_eq!(f.pools[5].total, 0);
}

#[test]
fn real_yield_barn_splits_fees_50_50_and_distributes_across_all_8_xstocks() {
    let mut barn = Barn::default();
    let mut alice = BarnPosition::default();
    let mut bob = BarnPosition::default();

    // Empty barn routes 100% of fee to fee_wallet (0 orphaned).
    assert_eq!(barn.split_and_credit_fee(0, 1_000).unwrap(), (0, 1_000));

    // Alice stakes 100k LRWA, Bob stakes 300k LRWA (25% / 75% share).
    barn.stake(&mut alice, 100_000_000_000).unwrap();
    barn.stake(&mut bob, 300_000_000_000).unwrap();

    // SPYx deposit fee = 20_000_000 (0.2 SPYx) -> 10_000_000 to Barn, 10_000_000 to fee_wallet.
    assert_eq!(
        barn.split_and_credit_fee(0, 20_000_000).unwrap(),
        (10_000_000, 10_000_000)
    );
    // NVDAx deposit fee = 40_000_000 (0.4 NVDAx) -> 20_000_000 to Barn.
    assert_eq!(
        barn.split_and_credit_fee(2, 40_000_000).unwrap(),
        (20_000_000, 20_000_000)
    );

    let mut buf = vec![0; farm_lab::barn::BARN_LEN];
    barn.advance(&mut buf, farm_lab::barn::WINDOW).unwrap();
    assert_eq!(barn.claim(&mut alice, 0).unwrap(), 2_500_000);
    assert_eq!(barn.claim(&mut bob, 0).unwrap(), 7_500_000);
    assert_eq!(barn.claim(&mut alice, 2).unwrap(), 5_000_000);
    assert_eq!(barn.claim(&mut bob, 2).unwrap(), 15_000_000);

    // Unstake works with zero penalty.
    barn.unstake(&mut alice, 100_000_000_000).unwrap();
    assert_eq!(barn.total_staked, 300_000_000_000);
}

#[test]
fn zero_whole_rewards_and_last_exit_preserve_invariants() {
    let mut f = Stream::default();
    f.pools[3].total = 1_000_000_000;
    let mut p = Position {
        balance: 1,
        staked_at: 0,
        ..Position::default()
    };
    f.advance(1).unwrap();
    p.settle(f.pools[3].index).unwrap();
    let per_sec = REWARD / (DAY * POOL_COUNT as u64);
    let fraction = u128::from(per_sec) * SCALE / 1_000_000_000;
    assert_eq!(f.exit(3, &mut p, START, 1, FARM_RESERVE).unwrap(), (1, 0, 0));
    assert_eq!(p.unpaid, fraction);
}

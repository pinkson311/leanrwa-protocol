use farm_lab::stream::{
    split, weighted_staked_at, Position, Stream, FARM_RESERVE, POOL_COUNT, START,
};

#[test]
fn one_position_per_plot_harvest_after_120_days() {
    let (a, end_a) = simulate(false);
    let (b, end_b) = simulate(true);
    assert!(
        end_a > 0 && end_b > 0 && a == b,
        "Farm reserve was exhausted and payouts differ by withdrawal order"
    );
}

fn simulate(reverse: bool) -> ([u64; POOL_COUNT], u64) {
    let start = 1_800_000_000;
    let mut f = Stream::default();
    let mut positions = [(); POOL_COUNT].map(|_| Position::default());
    let (net, _) = split(100_000_000, 500).unwrap();
    for (i, p) in positions.iter_mut().enumerate() {
        f.advance_position(i, p, start).unwrap();
        p.staked_at = weighted_staked_at(p.balance, p.staked_at, net, start).unwrap();
        p.balance += net;
        f.pools[i].total += net;
    }
    for day in 1..=120 {
        f.advance(start + day * 86400).unwrap();
    }
    let now = start + 120 * 86400;
    let mut vault = FARM_RESERVE;
    let mut due = 0;
    let mut paid = 0;
    let lrwa = |v: u64| v as f64 / 1e6;
    println!(
        "base issued {} LRWA, vault {} LRWA",
        lrwa(f.issued),
        lrwa(vault)
    );
    let mut actual = [0u64; POOL_COUNT];
    for j in 0..POOL_COUNT {
        let i = if reverse { POOL_COUNT - 1 - j } else { j };
        let p = &mut positions[i];
        f.advance_position(i, p, now).unwrap();
        let expected = p.claimable().unwrap() * 2;
        let (principal, payout, burn) = f.exit(i, p, START, now, vault).unwrap();
        vault -= payout + burn;
        paid += payout;
        actual[i] = payout;
        due += expected;
        assert_eq!(payout, expected);
        assert_eq!(principal, net);
        assert_eq!(f.claimed + vault, FARM_RESERVE);
        assert!(f.committed().unwrap() < FARM_RESERVE);
        assert!(f.committed().unwrap() <= f.budget_peak);
        assert_eq!(burn, 0);
        println!(
            "pool {i}, 2x {:.6}, payout {:.6}, remaining {:.6} LRWA",
            lrwa(expected),
            lrwa(payout),
            lrwa(vault)
        );
    }
    println!(
        "total 2x {:.6} LRWA, total paid {:.6} LRWA",
        lrwa(due),
        lrwa(paid)
    );
    (actual, vault)
}

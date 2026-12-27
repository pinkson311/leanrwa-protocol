use farm_lab::barn::{Barn, BarnPosition, BARN_LEN, DAY};

const UNIT: u64 = 1_000_000;
const BASE_TIME: u64 = 1_800_000_000;

fn ts(day: u64) -> u64 {
    BASE_TIME + day * DAY
}

fn trace_line(step: &str, barn: &Barn, alice: u64, bob: u64) {
    let vault = barn.total_rewards[0] - (alice + bob);
    let s = barn.streams[0];
    println!(
        "BARN_TRACE step={} alice={} bob={} vault={} budget={} released={} acc={} carry={}",
        step, alice, bob, vault, s.budget, s.released, barn.acc_per_share[0], barn.carry[0]
    );
}

#[test]
fn barn_two_owner_trace() {
    let mut barn = Barn::default();
    let mut buf = [0u8; BARN_LEN];
    let mut alice = BarnPosition::default();
    let mut bob = BarnPosition::default();
    let mut alice_paid = 0u64;
    let mut bob_paid = 0u64;

    let mut claim_all = |barn: &mut Barn, alice: &mut BarnPosition, bob: &mut BarnPosition| {
        alice_paid += barn.claim(alice, 0).unwrap();
        bob_paid += barn.claim(bob, 0).unwrap();
        (alice_paid, bob_paid)
    };

    barn.advance(&mut buf, ts(120)).unwrap();
    barn.stake(&mut alice, UNIT).unwrap();
    barn.stake(&mut bob, 2 * UNIT).unwrap();
    assert_eq!(
        barn.split_and_credit_fee(0, 2 * 700_000_000).unwrap(),
        (700_000_000, 700_000_000)
    );
    barn.unstake(&mut bob, 2 * UNIT).unwrap();
    let (a, b) = claim_all(&mut barn, &mut alice, &mut bob);
    assert_eq!((a, b), (0, 0));
    trace_line("day120", &barn, a, b);

    barn.advance(&mut buf, ts(123)).unwrap();
    barn.stake(&mut bob, UNIT).unwrap();
    assert_eq!(
        barn.split_and_credit_fee(0, 2 * 700_000_000).unwrap(),
        (700_000_000, 700_000_000)
    );
    let (a, b) = claim_all(&mut barn, &mut alice, &mut bob);
    assert_eq!((a, b), (300_000_000, 0));
    assert_eq!(barn.streams[0].budget, 1_100_000_000);
    trace_line("day123", &barn, a, b);

    barn.advance(&mut buf, ts(130)).unwrap();
    let (a, b) = claim_all(&mut barn, &mut alice, &mut bob);
    assert_eq!((a, b), (850_000_000, 550_000_000));
    trace_line("day130", &barn, a, b);

    barn.stake(&mut bob, UNIT).unwrap();
    assert_eq!(
        barn.split_and_credit_fee(0, 2 * 250_000_000).unwrap(),
        (250_000_000, 250_000_000)
    );
    barn.advance(&mut buf, ts(137)).unwrap();
    let (a, b) = claim_all(&mut barn, &mut alice, &mut bob);
    assert_eq!((a, b), (933_333_333, 716_666_666));
    trace_line("day137", &barn, a, b);

    barn.unstake(&mut alice, UNIT).unwrap();
    barn.unstake(&mut bob, 2 * UNIT).unwrap();
    let (a, b) = claim_all(&mut barn, &mut alice, &mut bob);
    assert_eq!((a, b), (933_333_333, 716_666_667));
    trace_line("exit", &barn, a, b);

    let (a, b) = claim_all(&mut barn, &mut alice, &mut bob);
    assert_eq!((a, b), (933_333_333, 716_666_667));
    trace_line("repeat", &barn, a, b);
}

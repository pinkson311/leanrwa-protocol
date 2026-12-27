//! Keep the settlement amount independent of spot. The two most recent
//! authenticated samples and live spot may veto a stale mint, never size one.
use super::*;

// Same integer floor as the observer, even when the result exceeds u64.
// A valid DAMM root is between 2^32 and 2^96, so both intermediates fit.
fn spot(root: u128, reverse: bool) -> u128 {
    if reverse {
        const TOP: u128 = 1_000_000u128 << 96;
        let q = TOP / root;
        let r = TOP % root;
        ((q << 32) | ((r << 32) / root)) / root
    } else {
        let scaled = root * 1_000;
        curve::wide(scaled, scaled).0
    }
}

pub(super) fn readable(root: u128, reverse: bool) -> bool {
    (LOW..=HIGH).contains(&root) && (1..=u64::MAX as u128).contains(&spot(root, reverse))
}

fn conflict(high: u64, current: u128, last: u64, previous: u64) -> bool {
    let threshold = u128::from(high) * 9 / 10;
    current <= threshold && u128::from(last.max(previous)) <= threshold
}

/// Veto settlement whenever live DAMM spot diverges from the published
/// 15-minute median by more than 5% in either direction.
pub(crate) fn spot_diverges(median: u64, root: u128, reverse: bool) -> bool {
    if median == 0 || !(LOW..=HIGH).contains(&root) {
        return true;
    }
    let live = spot(root, reverse);
    let m = u128::from(median);
    live.checked_mul(100)
        .is_none_or(|l100| l100 < m * 95 || l100 > m * 105)
}

pub(super) fn check_samples(
    history: &AccountInfo,
    published: u64,
    high: u64,
    root: u128,
    reverse: bool,
) -> Result<bool, E> {
    require(
        *history.key == derived(&FEED, b"observations"),
        E::InvalidSeeds,
    )?;
    require(
        history.owner == &FEED && !history.executable && history.data_len() == 168,
        INVALID,
    )?;
    let data = history.try_borrow_data()?;
    // A complete 900s window holds 15 fixed 60s intervals (DAMMOBS2).
    // Header holds the newest raw spot; interval 0 holds the preceding clamped sample.
    require(
        &data[..8] == b"DAMMOBS2"
            && read(history, 8)? == published
            && data[32] == 15
            && data[41] == 60,
        INVALID,
    )?;
    let last = read(history, 16)?;
    let previous = read(history, 33)?;
    require(last > 0 && previous > 0, INVALID)?;
    Ok(conflict(high, spot(root, reverse), last, previous))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_price_boundaries_in_both_orders() {
        let q = 1u128 << 64;
        for reverse in [false, true] {
            assert_eq!(spot(q, reverse), 1_000_000);
            assert!(!readable(LOW, reverse));
            assert!(!readable(HIGH, reverse));
            assert!(!readable(0, reverse));
        }
        let first = q.div_ceil(1000);
        assert!(!readable(first - 1, false));
        assert_eq!(spot(first, false), 1);
        assert!(readable(first, false));
        assert_eq!(spot(q * 1000, true), 1);
        assert!(readable(q * 1000, true));
        assert!(!readable(q * 1000 + 1, true));
        let top = (1u128 << 96).div_ceil(1000);
        assert!(!readable(top, false));
        assert!(readable(top - 1, false));
        let inverse = (1u128 << 32) * 1000;
        assert!(!readable(inverse, true));
        assert!(readable(inverse + 1, true));
    }

    #[test]
    fn only_a_sustained_conflict_can_veto() {
        assert!(conflict(100, 90, 89, 90));
        assert!(!conflict(100, 91, 90, 90));
        assert!(!conflict(100, 90, 91, 90));
        assert!(!conflict(100, 90, 90, 91));
        assert!(!conflict(101, 91, 90, 90));
        assert!(!conflict(u64::MAX, u128::MAX, 1, 1));
    }

    #[test]
    fn spot_divergence_guard_bounds() {
        let q = 1u128 << 64; // spot = 1_000_000 in both orders
        for reverse in [false, true] {
            assert!(!spot_diverges(1_000_000, q, reverse));
            assert!(!spot_diverges(952_381, q, reverse)); // 1_000_000 <= 105% * 952_381
            assert!(spot_diverges(952_380, q, reverse));  // 1_000_000 > 105% * 952_380
            assert!(!spot_diverges(1_052_631, q, reverse)); // 1_000_000 >= 95% * 1_052_631
            assert!(spot_diverges(1_052_632, q, reverse));  // 1_000_000 < 95% * 1_052_632
            assert!(spot_diverges(0, q, reverse));
            assert!(spot_diverges(1_000_000, 0, reverse));
            assert!(spot_diverges(1_000_000, LOW - 1, reverse));
            assert!(spot_diverges(1_000_000, HIGH + 1, reverse));
        }
    }
}

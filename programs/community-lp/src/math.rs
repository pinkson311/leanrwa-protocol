//! Pure integer math for LeanRWA Hybrid Permanent Community LP.
//! - Exact U256 fee-growth delta accounting (Q128.128) for Meteora DAMM v2.
//! - Exact full-range DAMM v2 curve solver for atomic compound swaps (Token A = LRWA, Token B = wSOL, 2% OnlyB fee).
//! - Pool #1-independent 1% active wSOL cap, 97% pre-swap spot floor, <= +3% spot impact cap, and 30-day disabled-pool rescue delay.
use solana_program_error::ProgramError as E;

pub const LOW: u128 = 4_295_048_016;
pub const HIGH: u128 = 79_226_673_521_066_979_257_578_248_091;
pub const FEE_NUMERATOR: u64 = 20_000_000;
pub const FEE_SCALE: u64 = 1_000_000_000;
pub const CLAIM_COOLDOWN: u64 = 300;
pub const COMPOUND_COOLDOWN: u64 = 120;
pub const RESCUE_DELAY: u64 = 30 * 86_400;
pub const COMPOUND_CAP_DIVISOR: u64 = 100;
pub const MIN_COMPOUND_WSOL: u64 = 100_000;
const MASK: u128 = u64::MAX as u128;
const MATH: E = E::ArithmeticOverflow;

fn require(ok: bool, err: E) -> Result<(), E> {
    if ok {
        Ok(())
    } else {
        Err(err)
    }
}

/// Exact two-limb product of two u128 values returning (high, low).
pub fn wide(a: u128, b: u128) -> (u128, u128) {
    let (a0, a1) = (a & MASK, a >> 64);
    let (b0, b1) = (b & MASK, b >> 64);
    let p = a0 * b0;
    let m = a1 * b0 + (p >> 64);
    let n = a0 * b1 + (m & MASK);
    (a1 * b1 + (m >> 64) + (n >> 64), (n << 64) | (p & MASK))
}

#[inline(always)]
fn digit(r: u128, limb: u128, d: u128) -> (u128, u128) {
    let head = d >> 64;
    let mut q = (r / head).min(MASK);
    let mut rest = r - q * head;
    for _ in 0..2 {
        if rest > MASK || q * (d & MASK) <= ((rest << 64) | limb) {
            break;
        }
        q -= 1;
        rest += head;
    }
    (q, ((rest << 64) | limb).wrapping_sub(q * (d & MASK)))
}

#[inline(never)]
pub fn divide((h, l): (u128, u128), d: u128) -> Result<(u128, u128), E> {
    require(h < d, MATH)?;
    if h == 0 {
        return Ok((l / d, l % d));
    }
    let n = d.leading_zeros();
    let upper = if n == 0 {
        h
    } else {
        (h << n) | (l >> (128 - n))
    };
    let lower = l << n;
    let divisor = d << n;
    let (a, r) = digit(upper, lower >> 64, divisor);
    let (b, r) = digit(r, lower & MASK, divisor);
    Ok(((a << 64) | b, r >> n))
}

/// Claimable wSOL fee lamports: pending + floor(((global - checkpoint) mod 2^256) * liquidity / 2^128), saturated to u64.
pub fn pending_fee(liquidity: u128, global: [u128; 2], checkpoint: [u128; 2], booked: u64) -> u64 {
    let (d0, borrow) = global[0].overflowing_sub(checkpoint[0]);
    let d1 = global[1]
        .wrapping_sub(checkpoint[1])
        .wrapping_sub(u128::from(borrow));
    if liquidity == 0 || (d0 == 0 && d1 == 0) {
        return booked;
    }
    if d1 != 0 {
        let hi_term = d1.saturating_mul(liquidity);
        if hi_term > u64::MAX as u128 {
            return u64::MAX;
        }
        let lo_term = wide(d0, liquidity).0;
        return booked
            .saturating_add(u64::try_from(hi_term.saturating_add(lo_term)).unwrap_or(u64::MAX));
    }
    let earned = wide(d0, liquidity).0;
    booked.saturating_add(u64::try_from(earned).unwrap_or(u64::MAX))
}

pub fn claim_due(now: u64, last: u64) -> bool {
    now >= last.saturating_add(CLAIM_COOLDOWN)
}

pub fn compound_due(now: u64, last: u64) -> bool {
    now >= last.saturating_add(COMPOUND_COOLDOWN)
}

pub fn rescue_due(now: u64, last_compound: u64) -> bool {
    now >= last_compound.saturating_add(RESCUE_DELAY)
}

/// Split claimed fees 50/50: (compound_share, payout_to_recipient).
/// Odd lamport favors recipient so payout + compound_share == due identically.
pub fn split_fee(due: u64) -> (u64, u64) {
    let compound = due / 2;
    (compound, due - compound)
}

/// floor(sqrt_price^2 * 10^6 / 2^128) for Token A = LRWA (6 dec), Token B = wSOL (9 dec).
#[allow(dead_code)]
pub fn spot(root: u128) -> u128 {
    let scaled = root * 1_000;
    wide(scaled, scaled).0
}

/// Enforce non-decreasing sqrt_price with spot impact <= +3% (1.0148^2 = 1.029819 <= 1.03)
/// across all valid Q64.64 prices without losing precision at tiny integer spot values.
pub fn post_spot_within_cap(pre_root: u128, post_root: u128) -> bool {
    if !(LOW..=HIGH).contains(&pre_root)
        || !(LOW..=HIGH).contains(&post_root)
        || post_root < pre_root
    {
        return false;
    }
    post_root
        .checked_mul(10_000)
        .zip(pre_root.checked_mul(10_148))
        .is_some_and(|(lhs, rhs)| lhs <= rhs)
}

/// Minimum LRWA expected from swapping `swap_wsol` at `pre_root`:
/// 97% of the 2%-fee-adjusted pre-swap spot output (computed directly in Q64.64).
pub fn compound_min_out_x(swap_wsol: u64, pre_root: u128) -> Result<u64, E> {
    if swap_wsol == 0 {
        return Ok(0);
    }
    require((LOW..=HIGH).contains(&pre_root), MATH)?;
    let num = u128::from(swap_wsol)
        .checked_mul(u128::from(FEE_SCALE - FEE_NUMERATOR))
        .ok_or(MATH)?
        .checked_mul(97)
        .ok_or(MATH)?;
    let den = u128::from(FEE_SCALE).checked_mul(100).ok_or(MATH)?;
    let adj_y = u64::try_from(num / den).map_err(|_| MATH)?;
    let q1 = divide((0, u128::from(adj_y) << 64), pre_root)?.0;
    let q2 = divide((q1 >> 64, q1 << 64), pre_root)?.0;
    u64::try_from(q2).map_err(|_| MATH)
}

fn narrow(v: u128) -> Result<u64, E> {
    u64::try_from(v).map_err(|_| MATH)
}

fn x_between_floor(l: u128, s: u128, t: u128) -> Result<u64, E> {
    require(t >= s && s >= LOW, MATH)?;
    narrow(divide(wide(l, t - s), t)?.0 / s)
}

fn x_between_ceil(l: u128, s: u128, t: u128) -> Result<u64, E> {
    require(t >= s && s >= LOW, MATH)?;
    let (q1, r1) = divide(wide(l, t - s), t)?;
    let q2 = q1 / s;
    let rem = q1 % s != 0 || r1 != 0;
    narrow(q2.checked_add(u128::from(rem)).ok_or(MATH)?)
}

fn y_between_floor(l: u128, s: u128, t: u128) -> Result<u64, E> {
    narrow(wide(l, t.checked_sub(s).ok_or(MATH)?).0)
}

fn y_between_ceil(l: u128, s: u128, t: u128) -> Result<u64, E> {
    let (hi, lo) = wide(l, t.checked_sub(s).ok_or(MATH)?);
    narrow(hi.checked_add(u128::from(lo != 0)).ok_or(MATH)?)
}

pub fn inventory(l: u128, s: u128) -> Result<(u64, u64), E> {
    Ok((x_between_floor(l, s, HIGH)?, y_between_floor(l, LOW, s)?))
}

fn x_liq(x: u64, s: u128) -> u128 {
    if s >= HIGH {
        return u128::MAX;
    }
    (x as u128)
        .checked_mul(s)
        .and_then(|xs| divide(wide(xs, HIGH), HIGH - s).ok())
        .map_or(u128::MAX, |v| v.0)
}

fn y_liq(y: u64, s: u128) -> u128 {
    divide((y as u128, 0), s - LOW).map_or(u128::MAX, |v| v.0)
}

/// Largest liquidity whose rounded-up (Meteora deposit ceil) requirements fit within (x, y).
pub fn max_add_liquidity(x: u64, y: u64, s: u128) -> Result<u128, E> {
    require((LOW..=HIGH).contains(&s), MATH)?;
    let mut l = x_liq(x, s).min(y_liq(y, s));
    if l == u128::MAX {
        return Ok(0);
    }
    for _ in 0..8 {
        if l == 0 {
            break;
        }
        let need_x = x_between_ceil(l, s, HIGH).unwrap_or(u64::MAX);
        let need_y = y_between_ceil(l, LOW, s).unwrap_or(u64::MAX);
        if need_x <= x && need_y <= y {
            return Ok(l);
        }
        // Step down conservatively by the excess liquidity equivalent.
        let dec_x = if need_x > x {
            x_liq(need_x - x, s).max(1)
        } else {
            0
        };
        let dec_y = if need_y > y {
            y_liq(need_y - y, s).max(1)
        } else {
            0
        };
        let step = dec_x.max(dec_y).max(1);
        l = l.saturating_sub(step);
    }
    // Check one final time after backoff steps.
    if l > 0
        && x_between_ceil(l, s, HIGH).unwrap_or(u64::MAX) <= x
        && y_between_ceil(l, LOW, s).unwrap_or(u64::MAX) <= y
    {
        Ok(l)
    } else {
        Ok(0)
    }
}

#[derive(Debug, Copy, Clone)]
pub struct CompoundPlan {
    pub swap_wsol: u64,
    pub swap_out_x: u64,
    pub post_root: u128,
    pub post_x: u64,
    pub post_y: u64,
    pub add_l: u128,
}

/// Exact-in B->A (wSOL -> LRWA) swap quote with 2% OnlyB fee collected on input B.
pub fn swap_b_to_a(l: u128, s: u128, gross_wsol: u64) -> Result<(u128, u64), E> {
    let fee = (u128::from(gross_wsol) * u128::from(FEE_NUMERATOR)).div_ceil(u128::from(FEE_SCALE));
    let net_wsol =
        u64::try_from(u128::from(gross_wsol).checked_sub(fee).ok_or(MATH)?).map_err(|_| MATH)?;
    let post_s = s
        .checked_add(divide((net_wsol as u128, 0), l)?.0)
        .ok_or(MATH)?;
    require((LOW..=HIGH).contains(&post_s), MATH)?;
    let out_x = x_between_floor(l, s, post_s)?;
    Ok((post_s, out_x))
}

fn compound_excess_x(
    l: u128,
    s: u128,
    avail_x: u64,
    avail_y: u64,
    swap_wsol: u64,
) -> Result<bool, E> {
    let (post_root, swap_out_x) = if swap_wsol == 0 {
        (s, 0)
    } else {
        swap_b_to_a(l, s, swap_wsol)?
    };
    let post_x = avail_x.checked_add(swap_out_x).ok_or(MATH)?;
    let post_y = avail_y.checked_sub(swap_wsol).ok_or(MATH)?;
    Ok(x_liq(post_x, post_root) > y_liq(post_y, post_root))
}

fn quote_compound(
    l: u128,
    s: u128,
    avail_x: u64,
    avail_y: u64,
    swap_wsol: u64,
) -> Result<CompoundPlan, E> {
    let (post_root, swap_out_x) = if swap_wsol == 0 {
        (s, 0)
    } else {
        swap_b_to_a(l, s, swap_wsol)?
    };
    let post_x = avail_x.checked_add(swap_out_x).ok_or(MATH)?;
    let post_y = avail_y.checked_sub(swap_wsol).ok_or(MATH)?;
    let add_l = max_add_liquidity(post_x, post_y, post_root)?;
    Ok(CompoundPlan {
        swap_wsol,
        swap_out_x,
        post_root,
        post_x,
        post_y,
        add_l,
    })
}

/// Solve optimal B->A swap size so (avail_x + out_x, avail_y - swap_wsol) deposits maximum locked L.
pub fn solve_compound(l: u128, s: u128, avail_x: u64, avail_y: u64) -> Result<CompoundPlan, E> {
    require(l > 0 && (LOW..=HIGH).contains(&s), MATH)?;
    let max_net_y = y_between_floor(l, s, HIGH).unwrap_or(u64::MAX);
    let max_gross_y = (u128::from(max_net_y) * u128::from(FEE_SCALE))
        .div_ceil(u128::from(FEE_SCALE - FEE_NUMERATOR))
        .min(u128::from(u64::MAX)) as u64;
    let mut hi = max_gross_y.min(avail_y);
    let mut lo = 0u64;
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if !compound_excess_x(l, s, avail_x, avail_y, mid)? {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let left = quote_compound(l, s, avail_x, avail_y, lo)?;
    let right = quote_compound(l, s, avail_x, avail_y, hi)?;
    let mut plan = if left.add_l >= right.add_l {
        left
    } else {
        right
    };
    if plan.swap_out_x == 0 || (plan.post_root == HIGH && plan.post_x != 0) {
        plan = quote_compound(l, s, avail_x, avail_y, 0)?;
    }
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_fee_conserves_exact_lamports() {
        for v in [0u64, 1, 2, 3, 99, 1_000_000_001, u64::MAX] {
            let (comp, pay) = split_fee(v);
            assert_eq!(comp + pay, v);
            assert!(pay >= comp && pay - comp <= 1);
        }
    }

    #[test]
    fn pending_fee_matches_q128_growth_and_saturates() {
        let l = 10u128 << 64;
        // Delta of 2^64 in low limb means 10 lamports total fee.
        assert_eq!(pending_fee(l, [1u128 << 64, 0], [0, 0], 5), 15);
        // Borrow across 128-bit limb boundary: (2^128 + 1) - (2^128 - 1) = 2.
        assert_eq!(pending_fee(1u128 << 127, [1, 1], [u128::MAX, 0], 0), 1);
        // Saturation prevents panic on extreme values.
        assert_eq!(pending_fee(u128::MAX, [0, 2], [0, 0], 0), u64::MAX);
    }

    #[test]
    fn pending_fee_wraps_across_u256_boundary() {
        // (1 - (2^256 - 1)) mod 2^256 = 2; (2 * 2^127) >> 128 = 1.
        assert_eq!(
            pending_fee(1u128 << 127, [1, 0], [u128::MAX, u128::MAX], 5),
            6
        );
        // Zero delta returns booked.
        assert_eq!(pending_fee(10u128 << 64, [42, 7], [42, 7], 9), 9);
    }

    #[test]
    fn compound_guards_bound_impact_and_min_out() {
        let q = 1u128 << 64; // 1_000_000 lamports/LRWA
        assert!(post_spot_within_cap(q, q));
        assert!(post_spot_within_cap(q, (q * 10_148) / 10_000));
        assert!(!post_spot_within_cap(q, (q * 10_149) / 10_000));
        assert!(!post_spot_within_cap(q, q - 1));
        assert_eq!(compound_min_out_x(0, q).unwrap(), 0);
        // q = 2^64 => 1 raw LRWA unit = 1 lamport (0.001 SOL / LRWA).
        // 1 SOL (1e9 lamports) -> 1000 * 0.98 * 0.97 = 950.6 LRWA (950_600_000 raw units).
        let floor_x = compound_min_out_x(1_000_000_000, q).unwrap();
        assert_eq!(floor_x, 950_600_000);
        assert!(rescue_due(RESCUE_DELAY + 100, 100));
        assert!(!rescue_due(RESCUE_DELAY + 99, 100));
    }

    #[test]
    fn solve_compound_balances_both_sides() {
        let q = 1u128 << 64;
        let s = q / 50; // ~0.0004 SOL/LRWA
        let l = 5_000_000_000u128 * q; // ~100M? check inventory
        let (px, py) = inventory(l, s).unwrap();
        assert!(px > 0 && py > 0);
        let plan = solve_compound(l, s, 0, py / 100).unwrap();
        assert!(plan.swap_wsol > 0 && plan.swap_wsol < py / 100);
        assert!(plan.swap_out_x > 0 && plan.add_l > 0);
        let need_x = x_between_ceil(plan.add_l, plan.post_root, HIGH).unwrap();
        let need_y = y_between_ceil(plan.add_l, LOW, plan.post_root).unwrap();
        assert!(need_x <= plan.post_x && need_y <= plan.post_y);
        // Zero excess X when already balanced: swap ~half of avail_y
        let ratio = plan.swap_wsol as f64 / (py / 100) as f64;
        assert!(ratio > 0.45 && ratio < 0.55, "ratio={ratio}");
    }
}

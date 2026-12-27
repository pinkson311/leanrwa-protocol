//! Fixed-supply (1,000,000 LRWA, Mint Authority Revoked) 8-pool xStocks farm ledger
//! with Crop Growth multipliers (1.0x -> 1.5x -> 2.0x) and <48h 15% early-harvest burn.
//!
//! All rewards are paid from the pre-funded 250,000 LRWA Farm Vault (never minted).
//! Eight equal-weight xStocks sub-pools share 1,200 base LRWA/day at Tier 0 (150 base LRWA/day
//! per active plot), halving asymptotically on peak commitments, including the full 2x liability.
use solana_program_error::ProgramError;

pub type Result<T> = core::result::Result<T, ProgramError>;

pub const POOL_COUNT: usize = 8;
pub const SCALE: u128 = 1_000_000_000_000_000_000;
/// Fixed Hard Cap: 1,000,000 LRWA (6 decimals). Mint authority is revoked forever.
pub const START: u64 = 1_000_000_000_000;
/// Pre-funded Farm Reward Vault: 250,000 LRWA (25% of fixed supply).
pub const FARM_RESERVE: u64 = 250_000_000_000;
const DAY: u128 = 86_400;
/// Each of the 8 equal-weight plots accrues `(REWARD >> tier) / (DAY * 8)` per second.
/// At Tier 0: base `1,200 LRWA/day` (`150/plot`), scaling up to `2,400 LRWA/day` (`300/plot`) at 2.0x Golden Harvest.
pub const POOL_DENOM: u128 = DAY * (POOL_COUNT as u128);
pub const REWARD: u64 = 1_200_000_000;
pub const MATH: ProgramError = ProgramError::ArithmeticOverflow;

// Crop Growth stage thresholds (seconds).
pub const EARLY_HARVEST_SECS: u64 = 48 * 3_600; // < 48h: 1.0x with 15% LRWA burn
pub const GROWING_SECS: u64 = 72 * 3_600; // 3d..10d: 1.5x yield boost
pub const GOLDEN_SECS: u64 = 11 * 86_400; // >= 11d: 2.0x Golden Harvest boost
pub const EARLY_BURN_BPS: u64 = 1_500; // 15% of earned LRWA burned on early harvest

pub const DEPOSIT_FEE_BPS: u16 = 500;
/// Minimum farm deposit (0.01 xStock at 8 decimals) to deter dust sniping.
pub const MIN_DEPOSIT_GROSS: u64 = 1_000_000;
/// 24-hour pre-emission warmup after Tag 3 adoption to eliminate Slot-0 sniping.
pub const FARM_WARMUP_SECS: u64 = 86_400;

/// Reject dust deposits below `MIN_DEPOSIT_GROSS` (0.01 xStock). Keep the wire
/// field as a caller assertion so a stale client cannot silently pay a higher rate.
pub fn split(gross: u64, bps: u16) -> Result<(u64, u64)> {
    if bps != DEPOSIT_FEE_BPS || gross < MIN_DEPOSIT_GROSS {
        return Err(ProgramError::InvalidArgument);
    }
    let fee = (u128::from(gross) * u128::from(bps) / 10_000) as u64;
    Ok((gross - fee, fee))
}

/// Stake-weighted average timestamp on top-up so a 1-wei Day-0 deposit cannot
/// inflate a large Day-11 top-up into instant 2.0x Golden Harvest.
pub fn weighted_staked_at(old_balance: u64, old_staked_at: u64, added: u64, now: u64) -> Result<u64> {
    if old_balance == 0 || old_staked_at == 0 {
        return Ok(now);
    }
    let total = u128::from(old_balance)
        .checked_add(u128::from(added))
        .ok_or(MATH)?;
    let num = u128::from(old_balance)
        .checked_mul(u128::from(old_staked_at))
        .ok_or(MATH)?
        .checked_add(u128::from(added).checked_mul(u128::from(now)).ok_or(MATH)?)
        .ok_or(MATH)?;
    u64::try_from(num / total).map_err(|_| MATH)
}

/// Crop Growth settlement: returns `(user_payout, early_burn_amount)`.
/// Never exceeds `vault_available` and never penalizes xStock principal.
pub fn harvest_settlement(base_due: u64, age_secs: u64, vault_available: u64) -> (u64, u64) {
    if base_due == 0 || vault_available == 0 {
        return (0, 0);
    }
    if age_secs < EARLY_HARVEST_SECS {
        let capped = base_due.min(vault_available);
        let burn = ((u128::from(capped) * u128::from(EARLY_BURN_BPS)) / 10_000) as u64;
        return (capped - burn, burn);
    }
    let boosted = if age_secs >= GOLDEN_SECS {
        base_due.saturating_mul(2)
    } else if age_secs >= GROWING_SECS {
        base_due.saturating_add(base_due / 2)
    } else {
        base_due
    };
    (boosted.min(vault_available), 0)
}

/// Compute halving tier `t` and next peak-commitment threshold for Fixed Farm Reserve:
///   Tier 0: [0, 125_000)      -> 1,200 base/day
///   Tier 1: [125_000, 187_500)-> 600 base/day
///   Tier 2: [187_500, 218_750)-> 300 base/day
///   ...
pub fn reserve_tier_and_threshold(issued: u64) -> (u32, u64) {
    let mut tier = 0u32;
    let mut threshold = FARM_RESERVE / 2;
    let mut step = FARM_RESERVE / 4;
    while issued >= threshold && step > 0 && tier < 31 {
        tier += 1;
        threshold = threshold.saturating_add(step);
        step /= 2;
    }
    if issued >= threshold {
        (tier, FARM_RESERVE)
    } else {
        (tier, threshold.min(FARM_RESERVE))
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy, Default)]
pub struct SubPool {
    /// Total net staked raw Token-2022 base units in this xStock pool.
    pub total: u64,
    /// Cumulative base reward-per-unit scaled by `SCALE` (10^18).
    pub index: u128,
    /// Exact fractional numerator carry `< POOL_DENOM` (zero when `total == 0`).
    pub remainder: u64,
}

#[derive(Debug, PartialEq, Eq, Clone)]
pub struct Stream {
    pub last: u64,
    /// Base accruals plus the bonuses actually paid.
    pub issued: u64,
    /// Current live physical SPL supply (`<= START`, decreases strictly on burns).
    pub supply: u64,
    /// Historical peak supply (`START` on fixed-supply launch).
    pub peak: u64,
    /// Payouts plus burns. issued - claimed bounds all unpaid base rewards.
    pub claimed: u64,
    /// Highest amount ever spent or reserved. Releasing unused bonuses cannot undo a halving.
    pub budget_peak: u64,
    pub pools: [SubPool; POOL_COUNT],
}

impl Default for Stream {
    fn default() -> Self {
        Self {
            last: 0,
            issued: 0,
            supply: START,
            peak: START,
            claimed: 0,
            budget_peak: 0,
            pools: [SubPool::default(); POOL_COUNT],
        }
    }
}

impl Stream {
    pub fn pool(&self, pool_id: usize) -> Result<&SubPool> {
        self.pools
            .get(pool_id)
            .ok_or(ProgramError::InvalidArgument)
    }

    pub fn pool_mut(&mut self, pool_id: usize) -> Result<&mut SubPool> {
        self.pools
            .get_mut(pool_id)
            .ok_or(ProgramError::InvalidArgument)
    }

    #[cfg(feature = "integrated")]
    pub fn observe_mint(&mut self, physical: u64) -> Result<()> {
        if physical > START {
            return Err(ProgramError::InvalidAccountData);
        }
        // Fixed supply can only decrease via burns.
        if physical > self.supply {
            return Err(ProgramError::InvalidAccountData);
        }
        self.supply = physical;
        Ok(())
    }

    pub fn committed(&self) -> Result<u64> {
        let outstanding = self.issued.checked_sub(self.claimed).ok_or(MATH)?;
        self.issued.checked_add(outstanding).ok_or(MATH)
    }

    pub fn validate(&self) -> Result<()> {
        if self.peak < START
            || self.supply > self.peak
            || self.supply > START
            || self.issued > FARM_RESERVE
        {
            return Err(ProgramError::InvalidAccountData);
        }
        if self.claimed > self.issued || self.budget_peak > FARM_RESERVE
            || self.committed()? >= FARM_RESERVE
        {
            return Err(ProgramError::InvalidAccountData);
        }
        let max_index = u128::from(self.issued) * SCALE;
        for pool in &self.pools {
            if u128::from(pool.remainder) >= POOL_DENOM
                || (pool.total == 0 && pool.remainder != 0)
                || pool.index > max_index
            {
                return Err(ProgramError::InvalidAccountData);
            }
        }
        Ok(())
    }

    /// Record a market burn (`minted` is always 0 on fixed-supply, expansions transfer from Liquidity Reserve).
    pub fn market(&mut self, minted: u64, burned: u64) -> Result<()> {
        if minted > 0 {
            return Err(ProgramError::InvalidArgument);
        }
        self.supply = self.supply.checked_sub(burned).ok_or(MATH)?;
        Ok(())
    }

    fn check_credit(&self, pool_id: usize, p: &Position) -> Result<()> {
        let pool = self.pool(pool_id)?;
        let max_unpaid = u128::from(self.issued) * SCALE;
        if p.checkpoint > pool.index || p.unpaid > max_unpaid {
            return Err(ProgramError::InvalidAccountData);
        }
        Ok(())
    }

    pub fn advance_position(&mut self, pool_id: usize, p: &mut Position, now: u64) -> Result<()> {
        self.validate()?;
        self.check_credit(pool_id, p)?;
        self.advance(now)?;
        let index = self.pool(pool_id)?.index;
        p.settle(index)
    }

    /// Settle full exit of an xStock position with Crop Growth multiplier & early-harvest burn.
    /// Returns `(principal_xstock, user_lrwa_payout, early_burn_lrwa)`.
    pub fn exit(
        &mut self,
        pool_id: usize,
        position: &mut Position,
        physical: u64,
        now: u64,
        vault_available: u64,
    ) -> Result<(u64, u64, u64)> {
        let principal = position.balance;
        if principal == 0 {
            return Err(ProgramError::InsufficientFunds);
        }
        let pool_index = self.pool(pool_id)?.index;
        if position.checkpoint != pool_index {
            return Err(ProgramError::InvalidAccountData);
        }
        self.check_credit(pool_id, position)?;
        let remaining = self
            .pool(pool_id)?
            .total
            .checked_sub(principal)
            .ok_or(MATH)?;
        let base_due = position.claimable()?;
        let age = now.saturating_sub(position.staked_at);
        let (payout, burn) = harvest_settlement(base_due, age, vault_available);
        // Each whole base unit was backed twice at accrual. Release its reservation,
        // then charge only the actual payout + burn. Do not mask accounting errors with min().
        let spent = payout.checked_add(burn).ok_or(MATH)?;
        let outstanding = self.issued.checked_sub(self.claimed)
            .and_then(|n| n.checked_sub(base_due)).ok_or(MATH)?;
        let claimed = self.claimed.checked_add(spent).ok_or(MATH)?;
        let issued = claimed.checked_add(outstanding).ok_or(MATH)?;
        if issued.checked_add(outstanding).ok_or(MATH)? > self.committed()? {
            return Err(ProgramError::InvalidAccountData);
        }
        #[cfg(feature = "integrated")]
        self.observe_mint(physical)?;
        #[cfg(not(feature = "integrated"))]
        let _ = physical;
        self.supply = self.supply.checked_sub(burn).ok_or(MATH)?;
        self.budget_peak = self.budget_peak.max(self.committed()?);
        self.claimed = claimed;
        self.issued = issued;

        let pool = self.pool_mut(pool_id)?;
        pool.total = remaining;
        if remaining == 0 {
            pool.remainder = 0;
        }
        position.balance = 0;
        position.staked_at = 0;
        position.unpaid %= SCALE;
        Ok((principal, payout, burn))
    }

    fn active_delta(&self, seconds: u128, daily: u128) -> u128 {
        let mut sum = 0u128;
        for pool in &self.pools {
            if pool.total > 0 {
                let num = seconds * daily + u128::from(pool.remainder);
                sum = sum.saturating_add(num / POOL_DENOM);
            }
        }
        sum
    }

    fn has_active_pools(&self) -> bool {
        self.pools.iter().any(|p| p.total > 0)
    }

    pub fn advance(&mut self, now: u64) -> Result<()> {
        self.validate()?;
        if now < self.last {
            return Err(ProgramError::InvalidArgument);
        }
        if now == self.last {
            return Ok(());
        }
        let mut elapsed = u128::from(now - self.last);
        self.last = now;
        if !self.has_active_pools() {
            for pool in &mut self.pools {
                pool.remainder = 0;
            }
            return Ok(());
        }

        self.budget_peak = self.budget_peak.max(self.committed()?);
        while elapsed > 0 {
            let (tier, threshold) = reserve_tier_and_threshold(self.budget_peak);
            let daily = u128::from(REWARD >> tier);
            let committed = self.committed()?;
            // A grant of one base unit consumes two units of capacity even if
            // nobody harvests for years. Leave at least one micro-LRWA unissued.
            let remaining = u128::from(threshold.saturating_sub(committed).div_ceil(2)
                .min((FARM_RESERVE - 1 - committed) / 2));
            if remaining == 0 || daily == 0 {
                for pool in &mut self.pools {
                    pool.remainder = 0;
                }
                break;
            }

            let full_delta = self.active_delta(elapsed, daily);
            if full_delta < remaining {
                let mut total_emitted = 0u64;
                for pool in &mut self.pools {
                    if pool.total == 0 {
                        continue;
                    }
                    let num = elapsed * daily + u128::from(pool.remainder);
                    let d = u64::try_from(num / POOL_DENOM).map_err(|_| MATH)?;
                    pool.remainder = (num % POOL_DENOM) as u64;
                    if d > 0 {
                        pool.index = pool
                            .index
                            .checked_add(u128::from(d) * SCALE / u128::from(pool.total))
                            .ok_or(MATH)?;
                        total_emitted = total_emitted.checked_add(d).ok_or(MATH)?;
                    }
                }
                self.issued = self.issued.checked_add(total_emitted).ok_or(MATH)?;
                elapsed = 0;
            } else {
                let mut lo = 1u128;
                let mut hi = elapsed;
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    if self.active_delta(mid, daily) >= remaining {
                        hi = mid;
                    } else {
                        lo = mid + 1;
                    }
                }
                let dt = lo;
                let pre = dt - 1;
                let mut rem_cap = u64::try_from(remaining).map_err(|_| MATH)?;
                let mut total_emitted = 0u64;

                let mut pre_rem = [0u64; POOL_COUNT];
                for (i, pool) in self.pools.iter_mut().enumerate() {
                    if pool.total == 0 {
                        continue;
                    }
                    let num = pre * daily + u128::from(pool.remainder);
                    let d = u64::try_from(num / POOL_DENOM).map_err(|_| MATH)?;
                    pre_rem[i] = (num % POOL_DENOM) as u64;
                    if d > 0 {
                        pool.index = pool
                            .index
                            .checked_add(u128::from(d) * SCALE / u128::from(pool.total))
                            .ok_or(MATH)?;
                        total_emitted = total_emitted.checked_add(d).ok_or(MATH)?;
                        rem_cap = rem_cap.checked_sub(d).ok_or(MATH)?;
                    }
                }

                // Pro-rate the final second across all active pools. Rounding
                // the cumulative shares leaves less than one unit of error.
                let wanted = self.active_delta(dt, daily) - u128::from(total_emitted);
                let last_budget = rem_cap;
                let mut cumulative = 0u128;
                for (i, pool) in self.pools.iter_mut().enumerate() {
                    if pool.total == 0 {
                        continue;
                    }
                    let num = daily + u128::from(pre_rem[i]);
                    let want = u64::try_from(num / POOL_DENOM).map_err(|_| MATH)?;
                    cumulative += u128::from(want);
                    let allocated = u64::try_from(cumulative * u128::from(last_budget) / wanted).map_err(|_| MATH)?;
                    let grant = allocated.checked_sub(last_budget - rem_cap).ok_or(MATH)?;
                    if grant > 0 {
                        pool.index = pool
                            .index
                            .checked_add(u128::from(grant) * SCALE / u128::from(pool.total))
                            .ok_or(MATH)?;
                        total_emitted = total_emitted.checked_add(grant).ok_or(MATH)?;
                        rem_cap = rem_cap.checked_sub(grant).ok_or(MATH)?;
                    }
                    pool.remainder = 0;
                }

                self.issued = self.issued.checked_add(total_emitted).ok_or(MATH)?;
                elapsed -= dt;
            }
            self.budget_peak = self.budget_peak.max(self.committed()?);
        }
        Ok(())
    }
}

#[derive(Default, Debug, PartialEq, Eq, Clone)]
pub struct Position {
    pub balance: u64,
    pub checkpoint: u128,
    pub unpaid: u128,
    pub staked_at: u64,
}

impl Position {
    pub fn claimable(&self) -> Result<u64> {
        u64::try_from(self.unpaid / SCALE).map_err(|_| MATH)
    }

    pub fn settle(&mut self, index: u128) -> Result<()> {
        let diff = index.checked_sub(self.checkpoint).ok_or(MATH)?;
        let earned = diff.checked_mul(u128::from(self.balance)).ok_or(MATH)?;
        self.unpaid = self.unpaid.checked_add(earned).ok_or(MATH)?;
        self.checkpoint = index;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stream_all_active(total: u64) -> Stream {
        let mut f = Stream::default();
        for p in &mut f.pools {
            p.total = total;
        }
        f
    }

    #[test]
    fn fixed_supply_halving_tiers_bound_farm_reserve() {
        assert_eq!(reserve_tier_and_threshold(0), (0, 125_000_000_000));
        assert_eq!(
            reserve_tier_and_threshold(125_000_000_000),
            (1, 187_500_000_000)
        );
        assert_eq!(
            reserve_tier_and_threshold(187_500_000_000),
            (2, 218_750_000_000)
        );

        let mut f = stream_all_active(1);
        f.advance(86_400).unwrap();
        // Exact 1,200 base LRWA/day across 8 pools (150/plot) without changing fixed START supply!
        assert_eq!(f.issued, REWARD);
        assert_eq!(f.supply, START);
        assert_eq!(f.pools[0].index, u128::from(REWARD / 8) * SCALE);

        // Even after 100 years, cumulative issued strictly stays <= FARM_RESERVE (250,000 LRWA).
        f.advance(86_400 * 365 * 100).unwrap();
        assert!(f.issued <= FARM_RESERVE);
        assert_eq!(f.supply, START);
    }

    #[test]
    fn crop_growth_stages_and_early_harvest_burn() {
        let base = 1_000_000_000u64; // 1,000 LRWA
        let vault = FARM_RESERVE;
        // < 48h (Sprout): 15% burned permanently, 85% to user.
        assert_eq!(harvest_settlement(base, 3_600, vault), (850_000_000, 150_000_000));
        // 48h..72h (Seedling): 1.0x, 0% burn.
        assert_eq!(harvest_settlement(base, EARLY_HARVEST_SECS, vault), (base, 0));
        // 3d..10d (Growing): 1.5x boost.
        assert_eq!(harvest_settlement(base, GROWING_SECS, vault), (1_500_000_000, 0));
        // >= 11d (Golden Harvest): 2.0x boost.
        assert_eq!(harvest_settlement(base, GOLDEN_SECS, vault), (2_000_000_000, 0));
        // Respects vault cap cleanly.
        assert_eq!(harvest_settlement(base, GOLDEN_SECS, 1_200_000_000), (1_200_000_000, 0));
    }

    #[test]
    fn weighted_timestamp_prevents_day_zero_dust_exploit() {
        // 1 wei staked at t=100, then 1_000_000_000 staked at t=1_000_100 -> age stays ~0!
        let ts = weighted_staked_at(1, 100, 1_000_000_000, 1_000_100).unwrap();
        assert_eq!(ts, 1_000_099);
        // Equal top-up halfway averages cleanly.
        assert_eq!(weighted_staked_at(100, 1_000, 100, 2_000).unwrap(), 1_500);
    }

    #[test]
    fn delayed_settlement_matches_hourly_across_reserve_halvings() {
        let mut f = stream_all_active(1);
        let mut g = f.clone();
        for t in 1..=200 * 24 {
            g.advance(3600 * t).unwrap();
        }
        f.advance(86_400 * 200).unwrap();
        assert_eq!(f, g);
        assert_eq!(f.budget_peak, 2 * f.issued);
        assert_eq!(reserve_tier_and_threshold(f.budget_peak).0, 3);
    }
}

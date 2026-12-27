//! Fixed-size, per-mint Barn streams. New funding rolls only the unreleased
//! balance into a new seven-day term. Whole units vest against the original
//! term, so neither polling nor frequent claims reset a division remainder.
use crate::stream::{Result, MATH, POOL_COUNT, SCALE, START};
use solana_program_error::ProgramError;
const BAD: ProgramError = ProgramError::InvalidAccountData;
pub const BARN_TAG: u8 = 3;
pub const DAY: u64 = 86_400;
pub const WINDOW: u64 = 7 * DAY;
pub const HISTORY: usize = 25 + POOL_COUNT * 72;
pub const SNAPSHOT: usize = 8 + POOL_COUNT * 16;
pub const BARN_LEN: usize = HISTORY + 8 * SNAPSHOT; // 1689 bytes
pub const BARN_POS_TAG: u8 = 2;
pub const BARN_POS_LEN: usize = 9 + POOL_COUNT * 32;

#[derive(Debug, PartialEq, Eq, Clone, Default)]
pub struct BarnPosition {
    pub staked: u64,
    pub checkpoints: [u128; POOL_COUNT],
    pub unpaid_scaled: [u128; POOL_COUNT],
}

fn read64(data: &[u8], start: usize) -> Result<u64> {
    data.get(start..start + 8)
        .and_then(|s| s.try_into().ok())
        .map(u64::from_le_bytes)
        .ok_or(BAD)
}

fn read128(data: &[u8], start: usize) -> Result<u128> {
    data.get(start..start + 16)
        .and_then(|s| s.try_into().ok())
        .map(u128::from_le_bytes)
        .ok_or(BAD)
}

impl BarnPosition {
    pub fn unpack(buf: &[u8]) -> Result<Self> {
        if buf.len() != BARN_POS_LEN || buf[0] != BARN_POS_TAG {
            return Err(ProgramError::InvalidAccountData);
        }
        let mut pos = Self {
            staked: read64(buf, 1)?,
            ..Self::default()
        };
        for i in 0..POOL_COUNT {
            pos.checkpoints[i] = read128(buf, 9 + 16 * i)?;
            pos.unpaid_scaled[i] = read128(buf, 137 + 16 * i)?;
        }
        Ok(pos)
    }

    pub fn pack(&self, buf: &mut [u8]) -> Result<()> {
        if buf.len() != BARN_POS_LEN {
            return Err(ProgramError::InvalidAccountData);
        }
        buf[0] = BARN_POS_TAG;
        buf[1..9].copy_from_slice(&self.staked.to_le_bytes());
        for i in 0..POOL_COUNT {
            buf[9 + 16 * i..25 + 16 * i].copy_from_slice(&self.checkpoints[i].to_le_bytes());
            buf[137 + 16 * i..153 + 16 * i].copy_from_slice(&self.unpaid_scaled[i].to_le_bytes());
        }
        Ok(())
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy, Default)]
pub struct Stream {
    pub start: u64,
    pub budget: u64,
    pub released: u64,
    pub pending: u64,
}

impl Stream {
    pub fn vested(&self, active: u64) -> Result<u64> {
        let elapsed = active.checked_sub(self.start).ok_or(BAD)?.min(WINDOW);
        Ok((u128::from(self.budget) * u128::from(elapsed) / u128::from(WINDOW)) as u64)
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Default)]
pub struct Barn {
    pub total_staked: u64,
    pub last: u64,
    pub active: u64,
    pub acc_per_share: [u128; POOL_COUNT],
    pub total_rewards: [u64; POOL_COUNT],
    pub total_claimed: [u64; POOL_COUNT],
    pub carry: [u64; POOL_COUNT],
    pub streams: [Stream; POOL_COUNT],
}

impl Barn {
    pub fn unpack(buf: &[u8]) -> Result<Self> {
        if buf.len() != BARN_LEN || buf[0] != BARN_TAG {
            return Err(BAD);
        }
        let mut b = Self {
            total_staked: read64(buf, 1)?,
            last: read64(buf, 9)?,
            active: read64(buf, 17)?,
            ..Self::default()
        };
        if b.total_staked > START || b.active > b.last {
            return Err(BAD);
        }
        for i in 0..POOL_COUNT {
            let p = 25 + i * 72;
            b.acc_per_share[i] = read128(buf, p)?;
            b.total_rewards[i] = read64(buf, p + 16)?;
            b.total_claimed[i] = read64(buf, p + 24)?;
            b.carry[i] = read64(buf, p + 32)?;
            let s = Stream {
                start: read64(buf, p + 40)?,
                budget: read64(buf, p + 48)?,
                released: read64(buf, p + 56)?,
                pending: read64(buf, p + 64)?,
            };
            if b.total_claimed[i] > b.total_rewards[i]
                || s.budget
                    .checked_add(s.pending)
                    .is_none_or(|sum| sum > b.total_rewards[i])
                || s.released != s.vested(b.active)?
                || (s.budget == s.released && s.pending > 0)
                || b.carry[i] >= b.total_staked.max(1)
            {
                return Err(BAD);
            }
            b.streams[i] = s;
        }
        Ok(b)
    }

    // The eight daily snapshots are written in place by advance, not copied
    // onto the sBPF stack. Packing the current state preserves this history.
    pub fn pack(&self, buf: &mut [u8]) -> Result<()> {
        if buf.len() != BARN_LEN {
            return Err(BAD);
        }
        buf[0] = BARN_TAG;
        buf[1..9].copy_from_slice(&self.total_staked.to_le_bytes());
        buf[9..17].copy_from_slice(&self.last.to_le_bytes());
        buf[17..25].copy_from_slice(&self.active.to_le_bytes());
        for i in 0..POOL_COUNT {
            let p = 25 + i * 72;
            let s = self.streams[i];
            buf[p..p + 16].copy_from_slice(&self.acc_per_share[i].to_le_bytes());
            buf[p + 16..p + 24].copy_from_slice(&self.total_rewards[i].to_le_bytes());
            buf[p + 24..p + 32].copy_from_slice(&self.total_claimed[i].to_le_bytes());
            buf[p + 32..p + 40].copy_from_slice(&self.carry[i].to_le_bytes());
            buf[p + 40..p + 48].copy_from_slice(&s.start.to_le_bytes());
            buf[p + 48..p + 56].copy_from_slice(&s.budget.to_le_bytes());
            buf[p + 56..p + 64].copy_from_slice(&s.released.to_le_bytes());
            buf[p + 64..p + 72].copy_from_slice(&s.pending.to_le_bytes());
        }
        Ok(())
    }

    fn advance_to(&mut self, now: u64) -> Result<()> {
        let dt = now.checked_sub(self.last).ok_or(BAD)?;
        self.last = now;
        // Time in an empty Barn creates no retroactive credit for a new staker.
        if self.total_staked == 0 || dt == 0 {
            return Ok(());
        }
        self.active = self.active.checked_add(dt).ok_or(MATH)?;
        for i in 0..POOL_COUNT {
            let mut s = self.streams[i];
            if s.budget != s.released {
                let vested = s.vested(self.active)?;
                let delta = vested.checked_sub(s.released).ok_or(BAD)?;
                s.released = vested;
                self.streams[i] = s;
                if delta != 0 {
                    self.distribute(i, u128::from(delta) * SCALE)?;
                }
            }
            if s.budget == s.released && s.pending > 0 {
                let finish = s.start.checked_add(WINDOW).ok_or(MATH)?.min(self.active);
                let mut next = Stream {
                    start: finish,
                    budget: s.pending,
                    released: 0,
                    pending: 0,
                };
                let vested = next.vested(self.active)?;
                next.released = vested;
                self.streams[i] = next;
                if vested != 0 {
                    self.distribute(i, u128::from(vested) * SCALE)?;
                }
            }
        }
        Ok(())
    }

    // No scheduler is required. Record at most eight UTC midnights even when
    // there were no calls for months. A day without stake adds zero yield.
    pub fn advance(&mut self, buf: &mut [u8], now: u64) -> Result<()> {
        if buf.len() != BARN_LEN || now < self.last || now == 0 {
            return Err(BAD);
        }
        // Count the first day only if the very first interaction is at midnight.
        let day = now / DAY;
        if self.last != 0 || now == day * DAY {
            let first = if self.last == 0 {
                day
            } else {
                (self.last / DAY + 1).max(day.saturating_sub(7))
            };
            for d in first..=day {
                self.advance_to(d * DAY)?;
                let p = HISTORY + (d % 8) as usize * SNAPSHOT;
                buf[p..p + 8].copy_from_slice(&d.to_le_bytes());
                for (i, acc) in self.acc_per_share.iter().enumerate() {
                    let k = p + 8 + 16 * i;
                    buf[k..k + 16].copy_from_slice(&acc.to_le_bytes());
                }
            }
        }
        self.advance_to(now)
    }

    /// Call after advancing the clock, before transferring the two shares.
    #[inline(never)]
    pub fn split_and_credit_fee(&mut self, i: usize, fee: u64) -> Result<(u64, u64)> {
        if i >= POOL_COUNT {
            return Err(ProgramError::InvalidArgument);
        }
        let share = if self.total_staked == 0 { 0 } else { fee / 2 };
        if share > 0 {
            let s = self.streams[i];
            let left = s.budget.checked_sub(s.released).ok_or(BAD)?;
            let queued = s.pending.checked_add(share).ok_or(MATH)?;
            let budget = left.checked_add(queued).ok_or(MATH)?;
            let total = self.total_rewards[i].checked_add(share).ok_or(MATH)?;
            self.total_rewards[i] = total;
            if queued >= (left >> 4) {
                self.streams[i] = Stream {
                    start: self.active,
                    budget,
                    released: 0,
                    pending: 0,
                };
            } else {
                self.streams[i].pending = queued;
            }
        }
        Ok((share, fee - share))
    }
}
impl Barn {
    fn distribute(&mut self, i: usize, scaled: u128) -> Result<()> {
        let divisor = u128::from(self.total_staked);
        if divisor == 0 {
            return Err(ProgramError::InvalidAccountData);
        }
        let numerator = scaled.checked_add(u128::from(self.carry[i])).ok_or(MATH)?;
        self.acc_per_share[i] = self.acc_per_share[i]
            .checked_add(numerator / divisor)
            .ok_or(MATH)?;
        self.carry[i] = (numerator % divisor) as u64;
        Ok(())
    }

    // Always settle using the old balance before mutating either side.
    fn settle(&mut self, pos: &mut BarnPosition) -> Result<()> {
        if pos.staked > self.total_staked {
            return Err(ProgramError::InvalidAccountData);
        }
        for i in 0..POOL_COUNT {
            let diff = self.acc_per_share[i]
                .checked_sub(pos.checkpoints[i])
                .ok_or(ProgramError::InvalidAccountData)?;
            let credit = diff.checked_mul(u128::from(pos.staked)).ok_or(MATH)?;
            pos.unpaid_scaled[i] = pos.unpaid_scaled[i].checked_add(credit).ok_or(MATH)?;
            // Account for even the last scaled unit when there is one holder.
            if pos.staked > 0 && pos.staked == self.total_staked {
                pos.unpaid_scaled[i] = pos.unpaid_scaled[i]
                    .checked_add(self.carry[i] as u128)
                    .ok_or(MATH)?;
                self.carry[i] = 0;
            }
            pos.checkpoints[i] = self.acc_per_share[i];
        }
        Ok(())
    }

    pub fn stake(&mut self, pos: &mut BarnPosition, amount: u64) -> Result<()> {
        if amount == 0 {
            return Err(ProgramError::InvalidArgument);
        }
        let total = self.total_staked.checked_add(amount).ok_or(MATH)?;
        if total > START {
            return Err(ProgramError::InvalidAccountData);
        }
        self.settle(pos)?;
        pos.staked = pos.staked.checked_add(amount).ok_or(MATH)?;
        self.total_staked = total;
        Ok(())
    }

    pub fn unstake(&mut self, pos: &mut BarnPosition, amount: u64) -> Result<()> {
        if amount == 0 {
            return Err(ProgramError::InvalidArgument);
        }
        if pos.staked < amount {
            return Err(ProgramError::InsufficientFunds);
        }
        self.settle(pos)?;
        pos.staked -= amount;
        self.total_staked = self.total_staked.checked_sub(amount).ok_or(MATH)?;
        if self.total_staked > 0 {
            for i in 0..POOL_COUNT {
                // Only on complete exit, recycle less than one raw unit into
                // the remaining stake. Whole unpaid tokens never leave this wallet.
                let fraction = if pos.staked == 0 {
                    pos.unpaid_scaled[i] % SCALE
                } else {
                    0
                };
                pos.unpaid_scaled[i] -= fraction;
                self.distribute(i, fraction)?;
            }
        }
        Ok(())
    }

    pub fn claim(&mut self, pos: &mut BarnPosition, i: usize) -> Result<u64> {
        if i >= POOL_COUNT {
            return Err(ProgramError::InvalidArgument);
        }
        self.settle(pos)?;
        let due = u64::try_from(pos.unpaid_scaled[i] / SCALE).map_err(|_| MATH)?;
        self.total_claimed[i] = self.total_claimed[i].checked_add(due).ok_or(MATH)?;
        pos.unpaid_scaled[i] %= SCALE;
        Ok(due)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn barn_distributes_real_xstock_fees_proportionally() {
        let mut barn = Barn::default();
        // Empty barn sends 100% of fee to fee_wallet (zero stuck funds).
        assert_eq!(
            barn.split_and_credit_fee(0, 10_000_000).unwrap(),
            (0, 10_000_000)
        );

        let mut alice = BarnPosition::default();
        let mut bob = BarnPosition::default();
        barn.stake(&mut alice, 300_000_000).unwrap(); // 300 LRWA (75%)
        barn.stake(&mut bob, 100_000_000).unwrap(); // 100 LRWA (25%)

        // 10_000_000 SPYx fee -> 5_000_000 to Barn, 5_000_000 to fee_wallet.
        assert_eq!(
            barn.split_and_credit_fee(0, 10_000_000).unwrap(),
            (5_000_000, 5_000_000)
        );
        // 4_000_000 NVDAx fee -> 2_000_000 to Barn.
        assert_eq!(
            barn.split_and_credit_fee(2, 4_000_000).unwrap(),
            (2_000_000, 2_000_000)
        );

        assert_eq!(barn.claim(&mut alice, 0).unwrap(), 0);
        barn.advance(&mut [0; BARN_LEN], WINDOW).unwrap();
        assert_eq!(barn.claim(&mut alice, 0).unwrap(), 3_750_000);
        assert_eq!(barn.claim(&mut bob, 0).unwrap(), 1_250_000);
        assert_eq!(barn.claim(&mut alice, 2).unwrap(), 1_500_000);
        assert_eq!(barn.claim(&mut bob, 2).unwrap(), 500_000);

        // Round-trip serialization check.
        let mut raw = [0u8; BARN_LEN];
        barn.pack(&mut raw).unwrap();
        assert_eq!(Barn::unpack(&raw).unwrap(), barn);

        barn.unstake(&mut alice, 300_000_000).unwrap();
        assert_eq!(barn.total_staked, 100_000_000);
    }
}

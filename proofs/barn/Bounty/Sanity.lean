import Bounty

namespace Bounty.Sanity

-- Concrete 7-day rollover witness:
-- 700_000_000 raw funded -> at day 3, 300_000_000 vested and 400_000_000 unreleased ->
-- adding 700_000_000 fresh Barn fee gives 1_100_000_000 budget for the next 7 days.
def stakedBarn : Barn :=
  { initialBarn with totalStaked := 100_000_000 }

def fundedBarn : Barn :=
  (creditFee stakedBarn 1_400_000_000).1

def day3Barn : Barn :=
  advanceTo fundedBarn (3 * day)

def rolledBarn : Barn :=
  (creditFee day3Barn 1_400_000_000).1

def day10Barn : Barn :=
  advanceTo rolledBarn (10 * day)

def rolloverCheck : Prop :=
  window = 604_800 ∧
  fundedBarn.stream = ⟨0, 700_000_000, 0, 0⟩ ∧
  vested fundedBarn.stream (3 * day) = 300_000_000 ∧
  day3Barn.stream = ⟨0, 700_000_000, 300_000_000, 0⟩ ∧
  unreleased day3Barn.stream = 400_000_000 ∧
  rolledBarn.stream = ⟨3 * day, 1_100_000_000, 0, 0⟩ ∧
  rolledBarn.totalRewards = 1_400_000_000 ∧
  rolledBarn.accPerShare = day3Barn.accPerShare ∧
  day10Barn.stream = ⟨3 * day, 1_100_000_000, 1_100_000_000, 0⟩ ∧
  unreleased day10Barn.stream = 0 ∧
  -- Dust fee (< 400M / 16 = 25M) queues in pending without resetting start.
  let dust := (creditFee day3Barn 200_000).1
  dust.stream = ⟨0, 700_000_000, 300_000_000, 100_000⟩

-- Multi-checkpoint equality vs single advance (day 1, day 2, day 3 vs straight to day 3).
def checkpointCheck : Prop :=
  advanceAlong fundedBarn [day, 2 * day, 3 * day] = day3Barn

-- Empty barn pauses vesting and routes 100% of fees to fee_wallet.
def emptyPauseCheck : Prop :=
  creditFee initialBarn 10_000_000 = (initialBarn, (0, 10_000_000)) ∧
  advanceTo initialBarn (3 * day) = { initialBarn with last := 3 * day }

-- Proportional two-holder distribution and full-exit fractional recycling witness.
def twoHolderSys0 : System :=
  let s1 := sysOpenPosition (sysOpenPosition initialSystem)
  let s2 := sysStake s1 0 300_000_000
  let s3 := sysStake s2 1 100_000_000
  let s4 := sysCreditFee s3 10_000_000
  sysAdvance s4 window

def twoHolderCheck : Prop :=
  let c0 := claimOne twoHolderSys0.barn (getPos twoHolderSys0.positions 0)
  let c1 := claimOne c0.1 (getPos twoHolderSys0.positions 1)
  c0.2.2 = 3_750_000 ∧ c1.2.2 = 1_250_000

-- Full exit with sub-unit scaled dust recycles < 1 raw unit to remaining staker
-- while preserving all whole tokens owed to the exiting wallet.
def recycleSys0 : System :=
  let s1 := sysOpenPosition (sysOpenPosition initialSystem)
  let s2 := sysStake s1 0 1
  let s3 := sysStake s2 1 2
  let s4 := sysCreditFee s3 20 -- 10 raw units to Barn: 1/3 -> 3.333..., 2/3 -> 6.666...
  sysAdvance s4 window

def recycleSysAfterExit : System :=
  sysUnstake recycleSys0 0 1

def recycleCheck : Prop :=
  let exited := getPos recycleSysAfterExit.positions 0
  let remaining := getPos recycleSysAfterExit.positions 1
  let claimExited := claimOne recycleSysAfterExit.barn exited
  let claimRemaining := claimOne claimExited.1 remaining
  exited.staked = 0 ∧
  exited.unpaidScaled = 3 * scale ∧
  claimExited.2.2 = 3 ∧
  claimExited.2.1.unpaidScaled = 0 ∧
  claimRemaining.2.2 = 7 ∧
  claimRemaining.2.1.unpaidScaled = 0 ∧
  claimRemaining.1.carry = 0

theorem satisfiable :
    rolloverCheck ∧ checkpointCheck ∧ emptyPauseCheck ∧ twoHolderCheck ∧ recycleCheck := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold rolloverCheck; decide
  · unfold checkpointCheck; decide
  · unfold emptyPauseCheck; decide
  · unfold twoHolderCheck; decide
  · unfold recycleCheck; decide

-- Discriminating bad cases that must violate the Barn model properties.

-- Bad case 1: buggy rollover adds fresh fee to the whole old budget instead of unreleased.
def buggyRolloverOvercount (b : Barn) (fee : Nat) : Barn :=
  let share := barnFee b.totalStaked fee
  if share = 0 then b
  else
    { b with
      totalRewards := b.totalRewards + share
      stream := ⟨b.active, b.stream.budget + share, 0, 0⟩ }

-- Bad case 2: buggy rollover discards the unreleased balance.
def buggyRolloverDropLeft (b : Barn) (fee : Nat) : Barn :=
  let share := barnFee b.totalStaked fee
  if share = 0 then b
  else
    { b with
      totalRewards := b.totalRewards + share
      stream := ⟨b.active, share, 0, 0⟩ }

-- Bad case 3: buggy polling-sensitive vesting that floors each delta independently
-- instead of against the original term (loses division remainders across checkpoints).
def buggyStepVest (budget dt : Nat) : Nat :=
  budget * Nat.min dt window / window

-- Bad case 4: buggy full-exit unstake that drops sub-unit scaled carry instead of recycling it.
def buggyUnstakeDropFraction (b : Barn) (pos : Position) (amount : Nat) : Barn × Position :=
  let res := settleOne b pos
  let pos1 : Position := { res.2 with staked := res.2.staked - amount }
  let b1 : Barn := { res.1 with totalStaked := res.1.totalStaked - amount }
  if b1.totalStaked > 0 then
    let fraction := if pos1.staked = 0 then pos1.unpaidScaled % scale else 0
    (b1, { pos1 with unpaidScaled := pos1.unpaidScaled - fraction })
  else
    (b1, pos1)

-- Bad case 5: buggy advance that ticks active time even when totalStaked = 0.
def buggyAdvanceEmpty (b : Barn) (now : Nat) : Barn :=
  { b with last := now, active := b.active + (now - b.last) }

theorem discriminates :
    rolloverCheck ∧
    (buggyRolloverOvercount day3Barn 1_400_000_000).stream.budget ≠ 1_100_000_000 ∧
    (buggyRolloverDropLeft day3Barn 1_400_000_000).stream.budget ≠ 1_100_000_000 ∧
    (buggyStepVest 1 (window / 2) + buggyStepVest 1 (window - window / 2) ≠
      vested ⟨0, 1, 0, 0⟩ window) ∧
    (let bad := buggyUnstakeDropFraction recycleSys0.barn (getPos recycleSys0.positions 0) 1
     let ps' := setPos recycleSys0.positions 0 bad.2
     sumOwed bad.1.accPerShare ps' + bad.1.carry ≠
       sumOwed recycleSys0.barn.accPerShare recycleSys0.positions + recycleSys0.barn.carry) ∧
    (buggyAdvanceEmpty initialBarn (3 * day)).active ≠ initialBarn.active := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rolloverCheck; decide
  · decide
  · decide
  · decide
  · decide
  · decide

end Bounty.Sanity

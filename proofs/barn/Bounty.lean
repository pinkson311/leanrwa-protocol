import Std

namespace Bounty

-- Seven-day per-mint Barn streaming parameters (programs/farm/src/barn.rs).
def day : Nat := 86_400
def window : Nat := 7 * day
def scale : Nat := 10 ^ 18

structure Stream where
  start : Nat
  budget : Nat
  released : Nat
  pending : Nat
  deriving DecidableEq, Repr

structure Barn where
  totalStaked : Nat
  last : Nat
  active : Nat
  accPerShare : Nat
  totalRewards : Nat
  totalClaimed : Nat
  carry : Nat
  stream : Stream
  deriving DecidableEq, Repr

structure Position where
  staked : Nat
  checkpoint : Nat
  unpaidScaled : Nat
  deriving DecidableEq, Repr

structure System where
  barn : Barn
  positions : List Position
  totalClaimed : Nat
  deriving DecidableEq, Repr

def defaultPos : Position := ⟨0, 0, 0⟩
def initialBarn : Barn := ⟨0, 0, 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩⟩
def initialSystem : System := ⟨initialBarn, [], 0⟩

-- Linear floor vesting against the active stream's original term.
def unreleased (s : Stream) : Nat := s.budget - s.released

def vested (s : Stream) (active : Nat) : Nat :=
  let elapsed := Nat.min (active - s.start) window
  s.budget * elapsed / window

-- Index quotient/remainder distribution across active stake.
def distributeIndex (acc carry totalStaked scaled : Nat) : Nat × Nat :=
  if totalStaked = 0 then (acc, carry)
  else
    let numerator := scaled + carry
    (acc + numerator / totalStaked, numerator % totalStaked)

def distribute (b : Barn) (scaled : Nat) : Barn :=
  let res := distributeIndex b.accPerShare b.carry b.totalStaked scaled
  { b with accPerShare := res.1, carry := res.2 }

-- Advance wall clock and active stream clock; pauses completely when totalStaked = 0.
-- When the active stream finishes with queued `pending > 0`, promotes `pending` at `min (start + window) active'`.
def promotePending (b : Barn) : Barn :=
  if b.stream.budget = b.stream.released ∧ 0 < b.stream.pending then
    let finish := Nat.min (b.stream.start + window) b.active
    let next : Stream := ⟨finish, b.stream.pending, 0, 0⟩
    let v := vested next b.active
    let b1 := { b with stream := { next with released := v } }
    if v = 0 then b1 else distribute b1 (v * scale)
  else b

def advanceTo (b : Barn) (now : Nat) : Barn :=
  let dt := now - b.last
  let b1 := { b with last := now }
  if b1.totalStaked = 0 ∨ dt = 0 then b1
  else
    let active' := b1.active + dt
    let b2 := { b1 with active := active' }
    let b3 :=
      if b2.stream.budget = b2.stream.released then b2
      else
        let v := vested b2.stream active'
        let delta := v - b2.stream.released
        let s3 := { b2 with stream := { b2.stream with released := v } }
        if delta = 0 then s3 else distribute s3 (delta * scale)
    promotePending b3

-- Checkpoint helpers for arbitrary monotonic advances (including midnight snapshots).
def SortedFrom : Nat → List Nat → Prop
  | _, [] => True
  | prev, t :: ts => prev ≤ t ∧ SortedFrom t ts

def lastTime : Nat → List Nat → Nat
  | prev, [] => prev
  | _, t :: ts => lastTime t ts

def advanceAlong (b : Barn) (ts : List Nat) : Barn :=
  ts.foldl advanceTo b

def releaseStep (s : Stream) (active : Nat) : Stream × Nat :=
  let v := vested s active
  ({ s with released := v }, v - s.released)

def releaseAlong (s : Stream) : List Nat → Stream × Nat
  | [] => (s, 0)
  | t :: ts =>
    let step := releaseStep s t
    let rest := releaseAlong step.1 ts
    (rest.1, step.2 + rest.2)

-- 50/50 fee split and dust-resistant queued rollover (`queued >= left / 16` restarts 7d stream).
def barnFee (totalStaked fee : Nat) : Nat :=
  if totalStaked = 0 then 0 else fee / 2

def walletFee (totalStaked fee : Nat) : Nat :=
  fee - barnFee totalStaked fee

def creditFee (b : Barn) (fee : Nat) : Barn × (Nat × Nat) :=
  let share := barnFee b.totalStaked fee
  let b' :=
    if share = 0 then b
    else
      let left := unreleased b.stream
      let queued := b.stream.pending + share
      if queued ≥ left / 16 then
        { b with
          totalRewards := b.totalRewards + share
          stream := ⟨b.active, left + queued, 0, 0⟩ }
      else
        { b with
          totalRewards := b.totalRewards + share
          stream := { b.stream with pending := queued } }
  (b', (share, fee - share))

-- Per-wallet settlement, staking, unstaking (with full-exit fractional recycling), and claiming.
def settleOne (b : Barn) (pos : Position) : Barn × Position :=
  let diff := b.accPerShare - pos.checkpoint
  let credit := diff * pos.staked
  let unpaid1 := pos.unpaidScaled + credit
  if pos.staked > 0 ∧ pos.staked = b.totalStaked then
    ({ b with carry := 0 },
     { pos with unpaidScaled := unpaid1 + b.carry, checkpoint := b.accPerShare })
  else
    (b,
     { pos with unpaidScaled := unpaid1, checkpoint := b.accPerShare })

def stakeOne (b : Barn) (pos : Position) (amount : Nat) : Barn × Position :=
  let res := settleOne b pos
  ({ res.1 with totalStaked := res.1.totalStaked + amount },
   { res.2 with staked := res.2.staked + amount })

def unstakeOne (b : Barn) (pos : Position) (amount : Nat) : Barn × Position :=
  let res := settleOne b pos
  let pos1 : Position := { res.2 with staked := res.2.staked - amount }
  let b1 : Barn := { res.1 with totalStaked := res.1.totalStaked - amount }
  if b1.totalStaked > 0 then
    let fraction := if pos1.staked = 0 then pos1.unpaidScaled % scale else 0
    let pos2 : Position := { pos1 with unpaidScaled := pos1.unpaidScaled - fraction }
    let b2 := distribute b1 fraction
    (b2, pos2)
  else
    (b1, pos1)

def claimOne (b : Barn) (pos : Position) : Barn × Position × Nat :=
  let res := settleOne b pos
  let due := res.2.unpaidScaled / scale
  let pos1 : Position := { res.2 with unpaidScaled := res.2.unpaidScaled % scale }
  ({ res.1 with totalClaimed := res.1.totalClaimed + due }, pos1, due)

-- Multi-wallet state helpers and accounting totals.
def getPos : List Position → Nat → Position
  | [], _ => defaultPos
  | p :: _, 0 => p
  | _ :: ps, idx + 1 => getPos ps idx

def setPos : List Position → Nat → Position → List Position
  | [], _, _ => []
  | _ :: ps, 0, q => q :: ps
  | p :: ps, idx + 1, q => p :: setPos ps idx q

def sumStaked : List Position → Nat
  | [] => 0
  | p :: ps => p.staked + sumStaked ps

def walletOwedScaled (acc : Nat) (p : Position) : Nat :=
  p.unpaidScaled + (acc - p.checkpoint) * p.staked

def sumOwed (acc : Nat) : List Position → Nat
  | [] => 0
  | p :: ps => walletOwedScaled acc p + sumOwed acc ps

def sumWholeOwed (acc : Nat) : List Position → Nat
  | [] => 0
  | p :: ps => walletOwedScaled acc p / scale + sumWholeOwed acc ps

-- System transitions.
def sysOpenPosition (sys : System) : System :=
  { sys with positions := sys.positions ++ [defaultPos] }

def sysAdvance (sys : System) (now : Nat) : System :=
  { sys with barn := advanceTo sys.barn now }

def sysCreditFee (sys : System) (fee : Nat) : System :=
  { sys with barn := (creditFee sys.barn fee).1 }

def sysStake (sys : System) (idx amount : Nat) : System :=
  let res := stakeOne sys.barn (getPos sys.positions idx) amount
  { sys with barn := res.1, positions := setPos sys.positions idx res.2 }

def sysUnstake (sys : System) (idx amount : Nat) : System :=
  let res := unstakeOne sys.barn (getPos sys.positions idx) amount
  { sys with barn := res.1, positions := setPos sys.positions idx res.2 }

def sysClaim (sys : System) (idx : Nat) : System :=
  let res := claimOne sys.barn (getPos sys.positions idx)
  { sys with
    barn := res.1
    positions := setPos sys.positions idx res.2.1
    totalClaimed := sys.totalClaimed + res.2.2 }

inductive Reachable : System → Prop where
  | initial : Reachable initialSystem
  | openPosition {sys : System} :
      Reachable sys → Reachable (sysOpenPosition sys)
  | advance {sys : System} (now : Nat) :
      Reachable sys → sys.barn.last ≤ now → Reachable (sysAdvance sys now)
  | creditFee {sys : System} (fee : Nat) :
      Reachable sys → Reachable (sysCreditFee sys fee)
  | stake {sys : System} (idx amount : Nat) :
      Reachable sys → idx < sys.positions.length → 0 < amount →
      Reachable (sysStake sys idx amount)
  | unstake {sys : System} (idx amount : Nat) :
      Reachable sys → idx < sys.positions.length → 0 < amount →
      amount ≤ (getPos sys.positions idx).staked →
      Reachable (sysUnstake sys idx amount)
  | claim {sys : System} (idx : Nat) :
      Reachable sys → idx < sys.positions.length →
      Reachable (sysClaim sys idx)

-- Inductive state invariant matching Barn::unpack v3 checks plus exact scaled conservation.
def BarnValid (b : Barn) : Prop :=
  b.active ≤ b.last ∧
  b.stream.start ≤ b.active ∧
  b.stream.released = vested b.stream b.active ∧
  b.stream.released ≤ b.stream.budget ∧
  b.stream.budget + b.stream.pending ≤ b.totalRewards ∧
  b.totalClaimed ≤ b.totalRewards ∧
  (b.stream.budget = b.stream.released → b.stream.pending = 0) ∧
  b.carry < Nat.max b.totalStaked 1

def SystemInvariant (sys : System) : Prop :=
  BarnValid sys.barn ∧
  sys.barn.totalClaimed = sys.totalClaimed ∧
  sumStaked sys.positions = sys.barn.totalStaked ∧
  (∀ p ∈ sys.positions, p.checkpoint ≤ sys.barn.accPerShare) ∧
  sys.totalClaimed * scale + sumOwed sys.barn.accPerShare sys.positions +
    sys.barn.carry + (unreleased sys.barn.stream + sys.barn.stream.pending) * scale =
    sys.barn.totalRewards * scale

-- Target specification properties.
def LinearVesting : Prop :=
  (∀ s active,
    let elapsed := Nat.min (active - s.start) window
    vested s active ≤ s.budget ∧
    vested s active * window + (s.budget * elapsed) % window = s.budget * elapsed ∧
    vested s active * window ≤ s.budget * elapsed ∧
    s.budget * elapsed < (vested s active + 1) * window) ∧
  (∀ s t₁ t₂, t₁ ≤ t₂ → vested s t₁ ≤ vested s t₂) ∧
  (∀ s active, active ≤ s.start → vested s active = 0) ∧
  (∀ s active, s.start + window ≤ active →
    vested s active = s.budget ∧ unreleased { s with released := vested s active } = 0)

def CheckpointTelescoping : Prop :=
  (∀ s t₀ ts, s.released = vested s t₀ → SortedFrom t₀ ts →
    let res := releaseAlong s ts
    res.1 = { s with released := vested s (lastTime t₀ ts) } ∧
    res.2 = vested s (lastTime t₀ ts) - vested s t₀) ∧
  (∀ s ts, s.released = 0 → SortedFrom s.start ts →
    (releaseAlong s ts).2 = vested s (lastTime s.start ts)) ∧
  (∀ b ts, b.stream.start ≤ b.active → b.stream.released = vested b.stream b.active →
    (b.stream.budget = b.stream.released → b.stream.pending = 0) →
    b.carry < Nat.max b.totalStaked 1 → SortedFrom b.last ts →
    advanceAlong b ts = advanceTo b (lastTime b.last ts))

def ZeroStakePauseAndNoClaimReset : Prop :=
  (∀ b now, b.totalStaked = 0 → b.last ≤ now →
    let b' := advanceTo b now
    b' = { b with last := now } ∧
    b'.active = b.active ∧ b'.stream = b.stream ∧
    b'.accPerShare = b.accPerShare ∧ b'.carry = b.carry) ∧
  (∀ b ts, b.totalStaked = 0 → SortedFrom b.last ts →
    advanceAlong b ts = { b with last := lastTime b.last ts }) ∧
  (∀ b pos,
    let res := claimOne b pos
    res.1.stream = b.stream ∧ res.1.active = b.active ∧ res.1.last = b.last ∧
    res.1.accPerShare = b.accPerShare ∧ res.1.totalStaked = b.totalStaked ∧
    res.1.totalRewards = b.totalRewards) ∧
  (∀ sys idx,
    (sysClaim sys idx).barn.stream = sys.barn.stream ∧
    (sysClaim sys idx).barn.active = sys.barn.active ∧
    (sysClaim sys idx).barn.accPerShare = sys.barn.accPerShare)

def FeeSplitAndRollover : Prop :=
  (∀ totalStaked fee, barnFee totalStaked fee + walletFee totalStaked fee = fee) ∧
  (∀ b fee, b.totalStaked = 0 → creditFee b fee = (b, (0, fee))) ∧
  (∀ b fee, 0 < b.totalStaked → (creditFee b fee).2 = (fee / 2, fee - fee / 2)) ∧
  (∀ b fee, 0 < b.totalStaked → 0 < fee / 2 → b.stream.released ≤ b.stream.budget →
    let res := creditFee b fee
    let b' := res.1
    let share := res.2.1
    let left := unreleased b.stream
    let queued := b.stream.pending + share
    share = fee / 2 ∧
    share + res.2.2 = fee ∧
    (if queued ≥ left / 16 then
       b'.stream = ⟨b.active, left + queued, 0, 0⟩ ∧
       unreleased b'.stream = left + queued ∧
       b'.stream.pending = 0 ∧
       vested b'.stream b'.active = 0
     else
       b'.stream = { b.stream with pending := queued }) ∧
    unreleased b'.stream + b'.stream.pending = left + b.stream.pending + share ∧
    b'.totalRewards = b.totalRewards + share ∧
    b'.accPerShare = b.accPerShare ∧
    b'.carry = b.carry ∧
    b'.active = b.active ∧
    b'.last = b.last ∧
    b'.totalStaked = b.totalStaked)

def IndexQuotientRemainder : Prop :=
  (∀ acc carry totalStaked scaled, 0 < totalStaked →
    let res := distributeIndex acc carry totalStaked scaled
    acc ≤ res.1 ∧
    res.2 < totalStaked ∧
    res.1 * totalStaked + res.2 = acc * totalStaked + carry + scaled ∧
    (res.1 - acc) * totalStaked + res.2 = scaled + carry) ∧
  (∀ acc carry totalStaked s₁ s₂, 0 < totalStaked →
    let r₁ := distributeIndex acc carry totalStaked s₁
    distributeIndex r₁.1 r₁.2 totalStaked s₂ = distributeIndex acc carry totalStaked (s₁ + s₂))

def WalletClaimAndExit : Prop :=
  (∀ b pos, pos.checkpoint ≤ b.accPerShare →
    let res := claimOne b pos
    let settled := (settleOne b pos).2
    res.2.2 = settled.unpaidScaled / scale ∧
    res.2.1.unpaidScaled = settled.unpaidScaled % scale ∧
    res.2.2 * scale + res.2.1.unpaidScaled = settled.unpaidScaled ∧
    res.2.1.unpaidScaled < scale ∧
    res.2.1.staked = pos.staked ∧
    res.2.1.checkpoint = b.accPerShare ∧
    res.1.accPerShare = b.accPerShare) ∧
  (∀ b pos, pos.checkpoint ≤ b.accPerShare →
    let res := claimOne b pos
    claimOne res.1 res.2.1 = (res.1, res.2.1, 0)) ∧
  (∀ b pos, 0 < pos.staked → pos.staked ≤ b.totalStaked → pos.checkpoint ≤ b.accPerShare →
    let settled := (settleOne b pos).2
    let res := unstakeOne b pos pos.staked
    res.2.staked = 0 ∧
    res.2.unpaidScaled / scale = settled.unpaidScaled / scale ∧
    (res.1.totalStaked > 0 →
      res.2.unpaidScaled % scale = 0 ∧
      res.2.unpaidScaled + settled.unpaidScaled % scale = settled.unpaidScaled ∧
      settled.unpaidScaled % scale < scale) ∧
    (res.1.totalStaked = 0 →
      res.2.unpaidScaled = settled.unpaidScaled ∧ res.1.carry = 0) ∧
    (∀ accLater, res.1.accPerShare ≤ accLater →
      (claimOne { res.1 with accPerShare := accLater } res.2).2.2 =
        settled.unpaidScaled / scale))

def ReachableConservation : Prop :=
  (∀ sys, Reachable sys → SystemInvariant sys) ∧
  (∀ sys, Reachable sys →
    sys.totalClaimed ≤ sys.barn.totalRewards ∧
    sys.totalClaimed + sumWholeOwed sys.barn.accPerShare sys.positions +
      unreleased sys.barn.stream + sys.barn.stream.pending ≤ sys.barn.totalRewards ∧
    sys.totalClaimed * scale + sumOwed sys.barn.accPerShare sys.positions +
      sys.barn.carry =
        (sys.barn.totalRewards - (unreleased sys.barn.stream + sys.barn.stream.pending)) * scale ∧
    (sys.barn.totalStaked = 0 → sys.barn.carry = 0) ∧
    (∀ p ∈ sys.positions, p.staked ≤ sys.barn.totalStaked)) ∧
  (∀ sys idx, SystemInvariant sys → idx < sys.positions.length →
    0 < (getPos sys.positions idx).staked →
    let sys' := sysUnstake sys idx (getPos sys.positions idx).staked
    SystemInvariant sys' ∧
    sumOwed sys'.barn.accPerShare sys'.positions + sys'.barn.carry =
      sumOwed sys.barn.accPerShare sys.positions + sys.barn.carry ∧
    (getPos sys'.positions idx).staked = 0 ∧
    (getPos sys'.positions idx).unpaidScaled / scale =
      (settleOne sys.barn (getPos sys.positions idx)).2.unpaidScaled / scale)

def Target : Prop :=
  LinearVesting ∧
  CheckpointTelescoping ∧
  ZeroStakePauseAndNoClaimReset ∧
  FeeSplitAndRollover ∧
  IndexQuotientRemainder ∧
  WalletClaimAndExit ∧
  ReachableConservation

end Bounty

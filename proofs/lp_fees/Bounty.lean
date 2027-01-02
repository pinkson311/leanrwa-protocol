import Std

namespace Bounty

-- The two legs use canonical X/Y order, independent of DAMM's A/B order.
structure Leg where
  vault : Fin (2^64)
  dest : Fin (2^64)

structure Snapshot where
  sqrtPrice : Fin (2^128)
  liquidity : Fin (2^128)
  working : Fin (2^128)
  passive : Fin (2^128)
  x : Leg
  y : Leg

-- Both Rust u64.checked_sub calls fail on underflow. Use Nat only after
-- projecting the words, so the differences never wrap modulo 2^64.
def paid? (b a : Leg) : Option Nat :=
  if a.vault.val ≤ b.vault.val ∧ b.dest.val ≤ a.dest.val then
    let paid := b.vault.val - a.vault.val
    if a.dest.val - b.dest.val = paid then some paid else none
  else none

-- Tag 7 numeric checks. Inputs are the validated snapshots around the two
-- successful ClaimPositionFee calls. Expose both paid amounts for the proof.
def check? (b a : Snapshot) : Option (Nat × Nat) :=
  if 0 < b.working.val ∧ 0 < b.passive.val ∧
      a.sqrtPrice = b.sqrtPrice ∧ a.liquidity = b.liquidity ∧
      a.working = b.working ∧ a.passive = b.passive then do
    let x ← paid? b.x a.x
    let y ← paid? b.y a.y
    return (x, y)
  else none

-- The specification uses exact integer sums, without truncated subtraction.
def transfer (b a : Leg) (n : Nat) : Prop :=
  a.vault.val + n = b.vault.val ∧ b.dest.val + n = a.dest.val

def preserved (b a : Snapshot) (x y : Nat) : Prop :=
  a.sqrtPrice = b.sqrtPrice ∧ a.liquidity = b.liquidity ∧
  a.working = b.working ∧ a.passive = b.passive ∧
  transfer b.x a.x x ∧ transfer b.y a.y y

def ClaimLaw : Prop :=
  ∀ b a x y, check? b a = some (x, y) ↔
    0 < b.working.val ∧ 0 < b.passive.val ∧ preserved b a x y

-- Consecutive claims only. A swap or a rebalance starts a new trace.
inductive Claims : Snapshot → Snapshot → Nat → Nat → Prop where
  | start (s) : Claims s s 0 0
  | step {b m a x y dx dy} : Claims b m x y → check? m a = some (dx, dy) →
      Claims b a (x + dx) (y + dy)

def HistoryLaw : Prop :=
  ∀ b a x y, Claims b a x y → preserved b a x y ∧
    x ≤ b.x.vault.val ∧ y ≤ b.y.vault.val ∧
    b.x.dest.val + x < 2^64 ∧ b.y.dest.val + y < 2^64

def Target : Prop := ClaimLaw ∧ HistoryLaw

end Bounty

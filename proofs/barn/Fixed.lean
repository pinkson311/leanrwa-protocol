import Solution

open Bounty

namespace Fixed

abbrev U64 := BitVec 64
abbrev U128 := BitVec 128

def u64Limit : Nat := 2 ^ 64
def u128Limit : Nat := 2 ^ 128

def toU64? (n : Nat) : Option U64 :=
  if n < u64Limit then some (BitVec.ofNat 64 n) else none

def toU128? (n : Nat) : Option U128 :=
  if n < u128Limit then some (BitVec.ofNat 128 n) else none

def widen64 (x : U64) : U128 := BitVec.ofNat 128 x.toNat
def narrow64? (x : U128) : Option U64 := toU64? x.toNat

def checkedAdd64 (a b : U64) : Option U64 := toU64? (a.toNat + b.toNat)
def checkedSub64 (a b : U64) : Option U64 :=
  if b.toNat ≤ a.toNat then some (BitVec.ofNat 64 (a.toNat - b.toNat)) else none

def checkedAdd128 (a b : U128) : Option U128 := toU128? (a.toNat + b.toNat)
def checkedSub128 (a b : U128) : Option U128 :=
  if b.toNat ≤ a.toNat then some (BitVec.ofNat 128 (a.toNat - b.toNat)) else none
def checkedMul128 (a b : U128) : Option U128 := toU128? (a.toNat * b.toNat)

def window64 : U64 := BitVec.ofNat 64 window
def scale128 : U128 := BitVec.ofNat 128 scale

structure StreamW where
  start : U64
  budget : U64
  released : U64
  pending : U64
  deriving DecidableEq, Repr

structure BarnW where
  totalStaked : U64
  last : U64
  active : U64
  accPerShare : U128
  totalRewards : U64
  totalClaimed : U64
  carry : U64
  stream : StreamW
  deriving DecidableEq, Repr

structure PositionW where
  staked : U64
  checkpoint : U128
  unpaidScaled : U128
  deriving DecidableEq, Repr

def StreamW.toBounty (s : StreamW) : Stream :=
  ⟨s.start.toNat, s.budget.toNat, s.released.toNat, s.pending.toNat⟩

def BarnW.toBounty (b : BarnW) : Barn :=
  ⟨b.totalStaked.toNat, b.last.toNat, b.active.toNat,
   b.accPerShare.toNat, b.totalRewards.toNat, b.totalClaimed.toNat,
   b.carry.toNat, b.stream.toBounty⟩

def PositionW.toBounty (p : PositionW) : Position :=
  ⟨p.staked.toNat, p.checkpoint.toNat, p.unpaidScaled.toNat⟩

-- Explicit checked Rust-width u64/u128 operations (barn.rs).

def vestedW (s : StreamW) (active : U64) : Option U64 := do
  let rawElapsed ← checkedSub64 active s.start
  let elapsed := if rawElapsed.toNat ≤ window then rawElapsed else window64
  let prod ← checkedMul128 (widen64 s.budget) (widen64 elapsed)
  narrow64? (BitVec.ofNat 128 (prod.toNat / window))

def distributeIndexW (acc : U128) (carry totalStaked : U64) (scaled : U128) :
    Option (U128 × U64) := do
  if totalStaked.toNat = 0 then none
  else
    let numerator ← checkedAdd128 scaled (widen64 carry)
    let quot := BitVec.ofNat 128 (numerator.toNat / totalStaked.toNat)
    let acc' ← checkedAdd128 acc quot
    let rem ← narrow64? (BitVec.ofNat 128 (numerator.toNat % totalStaked.toNat))
    pure (acc', rem)

def distributeW (b : BarnW) (scaled : U128) : Option BarnW := do
  let (acc', carry') ← distributeIndexW b.accPerShare b.carry b.totalStaked scaled
  pure { b with accPerShare := acc', carry := carry' }

def promotePendingW (b : BarnW) : Option BarnW := do
  if b.stream.budget = b.stream.released ∧ 0 < b.stream.pending.toNat then
    let finishSum ← checkedAdd64 b.stream.start window64
    let finish := if finishSum.toNat ≤ b.active.toNat then finishSum else b.active
    let next : StreamW := ⟨finish, b.stream.pending, BitVec.ofNat 64 0, BitVec.ofNat 64 0⟩
    let v ← vestedW next b.active
    let b1 : BarnW := { b with stream := { next with released := v } }
    if v.toNat = 0 then
      pure b1
    else
      let scaled ← checkedMul128 scale128 (widen64 v)
      distributeW b1 scaled
  else
    pure b

def advanceToW (b : BarnW) (now : U64) : Option BarnW := do
  let dt ← checkedSub64 now b.last
  let b1 : BarnW := { b with last := now }
  if b1.totalStaked.toNat = 0 ∨ dt.toNat = 0 then
    pure b1
  else
    let active' ← checkedAdd64 b1.active dt
    let b2 : BarnW := { b1 with active := active' }
    let b3 ←
      if b2.stream.budget = b2.stream.released then
        pure b2
      else
        let v ← vestedW b2.stream active'
        let delta ← checkedSub64 v b2.stream.released
        let s3 : BarnW := { b2 with stream := { b2.stream with released := v } }
        if delta.toNat = 0 then
          pure s3
        else
          -- Commutative operand order keeps symbolic `delta` on the right of `Nat.mul`.
          let scaled ← checkedMul128 scale128 (widen64 delta)
          distributeW s3 scaled
    promotePendingW b3

def creditFeeW (b : BarnW) (fee : U64) : Option (BarnW × (U64 × U64)) := do
  let share : U64 :=
    if b.totalStaked.toNat = 0 then BitVec.ofNat 64 0 else BitVec.ofNat 64 (fee.toNat / 2)
  let wallet ← checkedSub64 fee share
  if share.toNat = 0 then
    pure (b, (share, wallet))
  else
    let left ← checkedSub64 b.stream.budget b.stream.released
    let queued ← checkedAdd64 b.stream.pending share
    let budget ← checkedAdd64 left queued
    let totalRewards' ← checkedAdd64 b.totalRewards share
    let b' : BarnW :=
      if queued.toNat ≥ left.toNat / 16 then
        { b with
          totalRewards := totalRewards'
          stream := ⟨b.active, budget, BitVec.ofNat 64 0, BitVec.ofNat 64 0⟩ }
      else
        { b with
          totalRewards := totalRewards'
          stream := { b.stream with pending := queued } }
    pure (b', (share, wallet))

def settleOneW (b : BarnW) (pos : PositionW) : Option (BarnW × PositionW) := do
  if pos.staked.toNat > b.totalStaked.toNat then none
  else
    let diff ← checkedSub128 b.accPerShare pos.checkpoint
    let credit ← checkedMul128 diff (widen64 pos.staked)
    let unpaid1 ← checkedAdd128 pos.unpaidScaled credit
    if pos.staked.toNat > 0 ∧ pos.staked = b.totalStaked then
      let unpaid2 ← checkedAdd128 unpaid1 (widen64 b.carry)
      pure ({ b with carry := BitVec.ofNat 64 0 },
            { pos with unpaidScaled := unpaid2, checkpoint := b.accPerShare })
    else
      pure (b, { pos with unpaidScaled := unpaid1, checkpoint := b.accPerShare })

def stakeOneW (b : BarnW) (pos : PositionW) (amount : U64) : Option (BarnW × PositionW) := do
  if amount.toNat = 0 then none
  else
    let total' ← checkedAdd64 b.totalStaked amount
    let (b1, pos1) ← settleOneW b pos
    let staked' ← checkedAdd64 pos1.staked amount
    pure ({ b1 with totalStaked := total' }, { pos1 with staked := staked' })

def unstakeOneW (b : BarnW) (pos : PositionW) (amount : U64) : Option (BarnW × PositionW) := do
  if amount.toNat = 0 ∨ pos.staked.toNat < amount.toNat then none
  else
    let (b1, pos1) ← settleOneW b pos
    let staked' ← checkedSub64 pos1.staked amount
    let total' ← checkedSub64 b1.totalStaked amount
    let pos2 : PositionW := { pos1 with staked := staked' }
    let b2 : BarnW := { b1 with totalStaked := total' }
    if b2.totalStaked.toNat > 0 then
      let fraction : U128 :=
        if pos2.staked.toNat = 0 then BitVec.ofNat 128 (pos2.unpaidScaled.toNat % scale)
        else BitVec.ofNat 128 0
      let unpaid' ← checkedSub128 pos2.unpaidScaled fraction
      let b3 ← distributeW b2 fraction
      pure (b3, { pos2 with unpaidScaled := unpaid' })
    else
      pure (b2, pos2)

def claimOneW (b : BarnW) (pos : PositionW) : Option (BarnW × PositionW × U64) := do
  let (b1, pos1) ← settleOneW b pos
  let due ← narrow64? (BitVec.ofNat 128 (pos1.unpaidScaled.toNat / scale))
  let totalClaimed' ← checkedAdd64 b1.totalClaimed due
  let rem := BitVec.ofNat 128 (pos1.unpaidScaled.toNat % scale)
  pure ({ b1 with totalClaimed := totalClaimed' }, { pos1 with unpaidScaled := rem }, due)

-- Basic word conversion and arithmetic helper lemmas.

private theorem u64_lt_u128 : u64Limit < u128Limit := by decide
private theorem window_lt_u64 : window < u64Limit := by decide
private theorem scale_lt_u128 : scale < u128Limit := by decide
private theorem scale_pos : 0 < scale := by decide

private theorem toNat_ofNat_lt {w n : Nat} (h : n < 2 ^ w) :
    (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

private theorem toNat_widen64 (x : U64) : (widen64 x).toNat = x.toNat :=
  toNat_ofNat_lt (Nat.lt_trans x.isLt u64_lt_u128)

private theorem toNat_window64 : window64.toNat = window :=
  toNat_ofNat_lt window_lt_u64

private theorem toNat_scale128 : scale128.toNat = scale :=
  toNat_ofNat_lt scale_lt_u128

private theorem toU64_eq_some {n : Nat} {x : U64} :
    toU64? n = some x → n < u64Limit ∧ x.toNat = n := by
  unfold toU64?
  split
  · intro h
    cases h
    exact ⟨‹n < u64Limit›, toNat_ofNat_lt ‹n < u64Limit›⟩
  · intro h; cases h

private theorem toU128_eq_some {n : Nat} {x : U128} :
    toU128? n = some x → n < u128Limit ∧ x.toNat = n := by
  unfold toU128?
  split
  · intro h
    cases h
    exact ⟨‹n < u128Limit›, toNat_ofNat_lt ‹n < u128Limit›⟩
  · intro h; cases h

private theorem toU64_of_lt {n : Nat} (h : n < u64Limit) :
    toU64? n = some (BitVec.ofNat 64 n) := by
  simp [toU64?, h]

private theorem toU128_of_lt {n : Nat} (h : n < u128Limit) :
    toU128? n = some (BitVec.ofNat 128 n) := by
  simp [toU128?, h]

private theorem checkedAdd64_some {a b c : U64} :
    checkedAdd64 a b = some c → a.toNat + b.toNat < u64Limit ∧ c.toNat = a.toNat + b.toNat :=
  toU64_eq_some

private theorem checkedSub64_some {a b c : U64} :
    checkedSub64 a b = some c → b.toNat ≤ a.toNat ∧ c.toNat = a.toNat - b.toNat := by
  unfold checkedSub64
  split
  · intro h
    cases h
    have hlt : a.toNat - b.toNat < u64Limit := Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
    exact ⟨‹b.toNat ≤ a.toNat›, toNat_ofNat_lt hlt⟩
  · intro h; cases h

private theorem checkedSub64_of_le {a b : U64} (h : b.toNat ≤ a.toNat) :
    checkedSub64 a b = some (BitVec.ofNat 64 (a.toNat - b.toNat)) := by
  simp [checkedSub64, h]

private theorem checkedAdd128_some {a b c : U128} :
    checkedAdd128 a b = some c → a.toNat + b.toNat < u128Limit ∧ c.toNat = a.toNat + b.toNat :=
  toU128_eq_some

private theorem checkedSub128_some {a b c : U128} :
    checkedSub128 a b = some c → b.toNat ≤ a.toNat ∧ c.toNat = a.toNat - b.toNat := by
  unfold checkedSub128
  split
  · intro h
    cases h
    have hlt : a.toNat - b.toNat < u128Limit := Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
    exact ⟨‹b.toNat ≤ a.toNat›, toNat_ofNat_lt hlt⟩
  · intro h; cases h

private theorem checkedSub128_of_le {a b : U128} (h : b.toNat ≤ a.toNat) :
    checkedSub128 a b = some (BitVec.ofNat 128 (a.toNat - b.toNat)) := by
  simp [checkedSub128, h]

private theorem checkedMul128_some {a b c : U128} :
    checkedMul128 a b = some c → a.toNat * b.toNat < u128Limit ∧ c.toNat = a.toNat * b.toNat :=
  toU128_eq_some

-- Overflow-freedom bounds for fixed-width intermediates.

private theorem budget_mul_elapsed_lt_u128 (budget elapsed : Nat)
    (hb : budget < u64Limit) (he : elapsed ≤ window) :
    budget * elapsed < u128Limit := by
  have h1 : budget * elapsed ≤ u64Limit * window :=
    Nat.mul_le_mul (Nat.le_of_lt hb) he
  have h2 : u64Limit * window < u128Limit := by decide
  exact Nat.lt_of_le_of_lt h1 h2

private theorem delta_mul_scale_add_carry_lt_u128 (delta carry : U64) :
    delta.toNat * scale + carry.toNat < u128Limit := by
  have h1 : delta.toNat * scale ≤ (u64Limit - 1) * scale :=
    Nat.mul_le_mul_right scale (Nat.le_sub_one_of_lt delta.isLt)
  have h2 : carry.toNat ≤ u64Limit - 1 := Nat.le_sub_one_of_lt carry.isLt
  have h3 : (u64Limit - 1) * scale + (u64Limit - 1) < u128Limit := by decide
  omega

private theorem funded_scaled_lt_u128 (totalRewards : U64) :
    totalRewards.toNat * scale < u128Limit := by
  have h := delta_mul_scale_add_carry_lt_u128 totalRewards (BitVec.ofNat 64 0)
  omega

private theorem mem_walletOwed_le_sumOwed (acc : Nat) {ps : List Position} {p : Position}
    (hp : p ∈ ps) : walletOwedScaled acc p ≤ sumOwed acc ps := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · simp [sumOwed]
    · have := ih hmem
      simp only [sumOwed]
      omega

private theorem mem_staked_le_sumStaked {ps : List Position} {p : Position}
    (hp : p ∈ ps) : p.staked ≤ sumStaked ps := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · simp [sumStaked]
    · have := ih hmem
      simp only [sumStaked]
      omega

-- 1. Floor vesting equivalence, non-overflow, and underflow reject.

private theorem vestedW_sound (s : StreamW) (active v : U64)
    (hv : vestedW s active = some v) :
    v.toNat = vested s.toBounty active.toNat := by
  unfold vestedW at hv
  cases hsub : checkedSub64 active s.start with
  | none => simp [hsub] at hv
  | some raw =>
    simp only [hsub, bind, Option.bind] at hv
    have hraw := checkedSub64_some hsub
    let elapsed := if raw.toNat ≤ window then raw else window64
    rw [show (if raw.toNat ≤ window then raw else window64) = elapsed from rfl] at hv
    have hel : elapsed.toNat = Nat.min (active.toNat - s.start.toNat) window := by
      dsimp only [elapsed]
      split
      · rw [hraw.2]
        have : active.toNat - s.start.toNat ≤ window := by omega
        exact (Nat.min_eq_left this).symm
      · rw [toNat_window64]
        have : window ≤ active.toNat - s.start.toNat := by omega
        exact (Nat.min_eq_right this).symm
    cases hmul : checkedMul128 (widen64 s.budget) (widen64 elapsed) with
    | none => simp [hmul] at hv
    | some prod =>
      simp only [hmul] at hv
      have hprod := checkedMul128_some hmul
      rw [toNat_widen64, toNat_widen64, hel] at hprod
      have hnar := toU64_eq_some hv
      have hdiv_lt : prod.toNat / window < u128Limit :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) prod.isLt
      rw [toNat_ofNat_lt hdiv_lt, hprod.2] at hnar
      exact hnar.2

private theorem vestedW_complete (s : StreamW) (active : U64)
    (hle : s.start.toNat ≤ active.toNat) :
    ∃ v, vestedW s active = some v ∧ v.toNat = vested s.toBounty active.toNat := by
  unfold vestedW
  rw [checkedSub64_of_le hle]
  simp only [bind, Option.bind]
  let raw := BitVec.ofNat 64 (active.toNat - s.start.toNat)
  rw [show BitVec.ofNat 64 (active.toNat - s.start.toNat) = raw from rfl]
  have hraw : raw.toNat = active.toNat - s.start.toNat :=
    toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) active.isLt)
  let elapsed := if raw.toNat ≤ window then raw else window64
  rw [show (if raw.toNat ≤ window then raw else window64) = elapsed from rfl]
  have hel : elapsed.toNat = Nat.min (active.toNat - s.start.toNat) window := by
    dsimp only [elapsed]
    split
    · rw [hraw]; exact (Nat.min_eq_left (by omega)).symm
    · rw [toNat_window64]; exact (Nat.min_eq_right (by omega)).symm
  have hprod_lt : (widen64 s.budget).toNat * (widen64 elapsed).toNat < u128Limit := by
    rw [toNat_widen64, toNat_widen64, hel]
    exact budget_mul_elapsed_lt_u128 s.budget.toNat _ s.budget.isLt (Nat.min_le_right _ _)
  unfold checkedMul128
  rw [toU128_of_lt hprod_lt]
  simp only
  let prod := BitVec.ofNat 128 ((widen64 s.budget).toNat * (widen64 elapsed).toNat)
  rw [show BitVec.ofNat 128 ((widen64 s.budget).toNat * (widen64 elapsed).toNat) = prod from rfl]
  have hprod_val : prod.toNat = s.budget.toNat * Nat.min (active.toNat - s.start.toNat) window := by
    rw [toNat_ofNat_lt hprod_lt, toNat_widen64, toNat_widen64, hel]
  have hv_le : vested s.toBounty active.toNat ≤ s.budget.toNat :=
    (Solution.target.1.1 s.toBounty active.toNat).1
  have hdiv_eq : prod.toNat / window = vested s.toBounty active.toNat := by
    rw [hprod_val]; rfl
  have hdiv_lt64 : prod.toNat / window < u64Limit := by
    rw [hdiv_eq]; exact Nat.lt_of_le_of_lt hv_le s.budget.isLt
  have hdiv_lt128 : prod.toNat / window < u128Limit := Nat.lt_trans hdiv_lt64 u64_lt_u128
  unfold narrow64?
  rw [toNat_ofNat_lt hdiv_lt128, toU64_of_lt hdiv_lt64]
  exact ⟨BitVec.ofNat 64 (prod.toNat / window), rfl, by rw [toNat_ofNat_lt hdiv_lt64, hdiv_eq]⟩

private theorem vestedW_reject_lt (s : StreamW) (active : U64)
    (hlt : active.toNat < s.start.toNat) :
    vestedW s active = none := by
  have hnot : ¬ s.start.toNat ≤ active.toNat := by omega
  simp [vestedW, checkedSub64, hnot]

-- 2. Carry distribution equivalence, non-overflow, and overflow/zero-stake rejects.

private theorem distributeIndexW_sound (acc : U128) (carry totalStaked : U64) (scaled : U128)
    (acc' : U128) (carry' : U64)
    (h : distributeIndexW acc carry totalStaked scaled = some (acc', carry')) :
    0 < totalStaked.toNat ∧
    (acc'.toNat, carry'.toNat) =
      distributeIndex acc.toNat carry.toNat totalStaked.toNat scaled.toNat := by
  unfold distributeIndexW at h
  by_cases h0 : totalStaked.toNat = 0
  · simp [h0] at h
  · simp only [h0, ↓reduceIte, bind, Option.bind] at h
    cases hnum : checkedAdd128 scaled (widen64 carry) with
    | none => simp [hnum] at h
    | some num =>
      simp only [hnum] at h
      have hnum' := checkedAdd128_some hnum
      rw [toNat_widen64] at hnum'
      let quot := BitVec.ofNat 128 (num.toNat / totalStaked.toNat)
      rw [show BitVec.ofNat 128 (num.toNat / totalStaked.toNat) = quot from rfl] at h
      have hquot : quot.toNat = num.toNat / totalStaked.toNat :=
        toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) num.isLt)
      cases hacc : checkedAdd128 acc quot with
      | none => simp [hacc] at h
      | some a' =>
        simp only [hacc] at h
        have hacc' := checkedAdd128_some hacc
        rw [hquot, hnum'.2] at hacc'
        cases hrem : narrow64? (BitVec.ofNat 128 (num.toNat % totalStaked.toNat)) with
        | none => simp [hrem] at h
        | some r' =>
          simp only [hrem, pure, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hrem' := toU64_eq_some hrem
          have hmod_lt : num.toNat % totalStaked.toNat < u128Limit :=
            Nat.lt_trans (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)) totalStaked.isLt)
              u64_lt_u128
          rw [toNat_ofNat_lt hmod_lt, hnum'.2] at hrem'
          refine ⟨Nat.pos_of_ne_zero h0, ?_⟩
          simp [distributeIndex, h0, hacc'.2, hrem'.2]

private theorem distributeIndexW_complete (acc : U128) (carry totalStaked : U64) (scaled : U128)
    (hT : 0 < totalStaked.toNat)
    (hnum : scaled.toNat + carry.toNat < u128Limit)
    (hacc : acc.toNat + (scaled.toNat + carry.toNat) / totalStaked.toNat < u128Limit) :
    ∃ acc' carry',
      distributeIndexW acc carry totalStaked scaled = some (acc', carry') ∧
      (acc'.toNat, carry'.toNat) =
        distributeIndex acc.toNat carry.toNat totalStaked.toNat scaled.toNat := by
  have hTne : totalStaked.toNat ≠ 0 := by omega
  unfold distributeIndexW
  simp only [hTne, ↓reduceIte, bind, Option.bind]
  have hnum' : scaled.toNat + (widen64 carry).toNat < u128Limit := by
    rw [toNat_widen64]; exact hnum
  unfold checkedAdd128
  rw [toU128_of_lt hnum']
  simp only
  let num := BitVec.ofNat 128 (scaled.toNat + (widen64 carry).toNat)
  rw [show BitVec.ofNat 128 (scaled.toNat + (widen64 carry).toNat) = num from rfl]
  have hnum_val : num.toNat = scaled.toNat + carry.toNat := by
    rw [toNat_ofNat_lt hnum', toNat_widen64]
  let quot := BitVec.ofNat 128 (num.toNat / totalStaked.toNat)
  rw [show BitVec.ofNat 128 (num.toNat / totalStaked.toNat) = quot from rfl]
  have hquot_val : quot.toNat = (scaled.toNat + carry.toNat) / totalStaked.toNat := by
    rw [toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) num.isLt), hnum_val]
  have hacc' : acc.toNat + quot.toNat < u128Limit := by rw [hquot_val]; exact hacc
  rw [toU128_of_lt hacc']
  simp only
  have hrem_lt64 : num.toNat % totalStaked.toNat < u64Limit :=
    Nat.lt_trans (Nat.mod_lt _ hT) totalStaked.isLt
  have hrem_lt128 : num.toNat % totalStaked.toNat < u128Limit :=
    Nat.lt_trans hrem_lt64 u64_lt_u128
  unfold narrow64?
  rw [toNat_ofNat_lt hrem_lt128, toU64_of_lt hrem_lt64]
  refine ⟨BitVec.ofNat 128 (acc.toNat + quot.toNat),
          BitVec.ofNat 64 (num.toNat % totalStaked.toNat), rfl, ?_⟩
  simp only [distributeIndex, hTne, ↓reduceIte, Prod.mk.injEq]
  exact ⟨by rw [toNat_ofNat_lt hacc', hquot_val], by rw [toNat_ofNat_lt hrem_lt64, hnum_val]⟩

private theorem distributeIndexW_reject_zero (acc : U128) (carry totalStaked : U64) (scaled : U128)
    (h0 : totalStaked.toNat = 0) :
    distributeIndexW acc carry totalStaked scaled = none := by
  simp [distributeIndexW, h0]

private theorem distributeIndexW_reject_num_overflow (acc : U128) (carry totalStaked : U64)
    (scaled : U128) (hge : u128Limit ≤ scaled.toNat + carry.toNat) :
    distributeIndexW acc carry totalStaked scaled = none := by
  unfold distributeIndexW
  by_cases h0 : totalStaked.toNat = 0
  · simp [h0]
  · have hnot : ¬ scaled.toNat + (widen64 carry).toNat < u128Limit := by
      rw [toNat_widen64]; omega
    simp [h0, checkedAdd128, toU128?, hnot]

private theorem distributeIndexW_reject_acc_overflow (acc : U128) (carry totalStaked : U64)
    (scaled : U128) (hT : 0 < totalStaked.toNat)
    (hge : u128Limit ≤ acc.toNat + (scaled.toNat + carry.toNat) / totalStaked.toNat) :
    distributeIndexW acc carry totalStaked scaled = none := by
  have hTne : totalStaked.toNat ≠ 0 := by omega
  unfold distributeIndexW
  simp only [hTne, ↓reduceIte, bind, Option.bind]
  by_cases hnum : scaled.toNat + (widen64 carry).toNat < u128Limit
  · unfold checkedAdd128
    rw [toU128_of_lt hnum]
    simp only
    let num := BitVec.ofNat 128 (scaled.toNat + (widen64 carry).toNat)
    rw [show BitVec.ofNat 128 (scaled.toNat + (widen64 carry).toNat) = num from rfl]
    have hnum_val : num.toNat = scaled.toNat + carry.toNat := by
      rw [toNat_ofNat_lt hnum, toNat_widen64]
    have hquot_val : (BitVec.ofNat 128 (num.toNat / totalStaked.toNat)).toNat =
        (scaled.toNat + carry.toNat) / totalStaked.toNat := by
      rw [toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) num.isLt), hnum_val]
    have hnot : ¬ acc.toNat + (BitVec.ofNat 128 (num.toNat / totalStaked.toNat)).toNat < u128Limit := by
      rw [hquot_val]; omega
    rw [toU128?, ite_eq_right hnot]
  · simp [checkedAdd128, toU128?, hnum]

private theorem distributeW_sound (b : BarnW) (scaled : U128) (b' : BarnW)
    (h : distributeW b scaled = some b') :
    b'.toBounty = distribute b.toBounty scaled.toNat := by
  unfold distributeW at h
  cases hd : distributeIndexW b.accPerShare b.carry b.totalStaked scaled with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨a', c'⟩
    simp only [hd, bind, Option.bind, pure, Option.some.injEq] at h
    subst h
    have hspec := (distributeIndexW_sound b.accPerShare b.carry b.totalStaked scaled a' c' hd).2
    have h1 : a'.toNat = (distributeIndex b.accPerShare.toNat b.carry.toNat b.totalStaked.toNat scaled.toNat).1 :=
      congrArg Prod.fst hspec
    have h2 : c'.toNat = (distributeIndex b.accPerShare.toNat b.carry.toNat b.totalStaked.toNat scaled.toNat).2 :=
      congrArg Prod.snd hspec
    simp [BarnW.toBounty, distribute, h1, h2]

-- 3. Clock advance equivalence, non-overflow, and rejects.

private theorem vested_eq_budget_local (s : Stream) (active : Nat) (hb : 0 < s.budget) :
    vested s active = s.budget → s.start + window ≤ active := by
  intro heq
  by_cases hlt : active < s.start + window
  · dsimp only [vested] at heq
    have hmin : Nat.min (active - s.start) window < window := by
      change min (active - s.start) window < window
      have hw : 0 < window := by decide
      omega
    have hmul : s.budget * Nat.min (active - s.start) window < s.budget * window :=
      Nat.mul_lt_mul_of_pos_left hmin hb
    have hdiv : s.budget * Nat.min (active - s.start) window / window < s.budget :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm window s.budget])
    exact False.elim (Nat.ne_of_lt hdiv heq)
  · omega

private theorem promotePendingW_sound (b b' : BarnW)
    (h : promotePendingW b = some b') :
    b'.toBounty = promotePending b.toBounty := by
  unfold promotePendingW at h
  by_cases hcond : b.stream.budget = b.stream.released ∧ 0 < b.stream.pending.toNat
  · rw [ite_eq_left hcond] at h
    have hcond' : b.stream.budget.toNat = b.stream.released.toNat ∧ 0 < b.stream.pending.toNat :=
      ⟨congrArg BitVec.toNat hcond.1, hcond.2⟩
    cases hsum : checkedAdd64 b.stream.start window64 with
    | none => rw [hsum] at h; simp only [bind, Option.bind] at h; cases h
    | some finishSum =>
      rw [hsum] at h; simp only [bind, Option.bind] at h
      have hsum' := checkedAdd64_some hsum
      rw [toNat_window64] at hsum'
      let finish := if finishSum.toNat ≤ b.active.toNat then finishSum else b.active
      rw [show (if finishSum.toNat ≤ b.active.toNat then finishSum else b.active) = finish from rfl] at h
      have hfin_val : finish.toNat = Nat.min (b.stream.start.toNat + window) b.active.toNat := by
        dsimp only [finish]
        split
        · rw [hsum'.2]; change _ = min _ _; omega
        · change _ = min _ _; omega
      let next : StreamW := ⟨finish, b.stream.pending, BitVec.ofNat 64 0, BitVec.ofNat 64 0⟩
      rw [show (⟨finish, b.stream.pending, BitVec.ofNat 64 0, BitVec.ofNat 64 0⟩ : StreamW) = next from rfl] at h
      cases hv : vestedW next b.active with
      | none => rw [hv] at h; simp only at h; cases h
      | some v =>
        rw [hv] at h; simp only at h
        have hv' := vestedW_sound next b.active v hv
        have hnext_eq : next.toBounty =
            ⟨Nat.min (b.stream.start.toNat + window) b.active.toNat, b.stream.pending.toNat, 0, 0⟩ := by
          simp [next, StreamW.toBounty, hfin_val]
        rw [hnext_eq] at hv'
        by_cases hv0 : v.toNat = 0
        · rw [ite_eq_left hv0] at h
          simp only [pure, Option.some.injEq] at h
          subst h
          have hv0' : vested ⟨Nat.min (b.stream.start.toNat + window) b.active.toNat,
              b.stream.pending.toNat, 0, 0⟩ b.active.toNat = 0 := by omega
          unfold promotePending
          simp only [BarnW.toBounty, StreamW.toBounty, hcond'.1, hcond'.2, and_self, ↓reduceIte]
          rw [ite_eq_left hv0']
          simp only [hfin_val, hv0, hv0', show (BitVec.ofNat 64 0).toNat = 0 from rfl]
        · rw [ite_eq_right hv0] at h
          cases hsc : checkedMul128 scale128 (widen64 v) with
          | none => rw [hsc] at h; simp only at h; cases h
          | some scaled =>
            rw [hsc] at h; simp only at h
            have hsc' := checkedMul128_some hsc
            rw [toNat_scale128, toNat_widen64, Nat.mul_comm] at hsc'
            have hdist := distributeW_sound { b with stream := { next with released := v } } scaled b' h
            rw [hdist]
            have hvne' : vested ⟨Nat.min (b.stream.start.toNat + window) b.active.toNat,
                b.stream.pending.toNat, 0, 0⟩ b.active.toNat ≠ 0 := by omega
            unfold promotePending
            simp only [BarnW.toBounty, StreamW.toBounty, hcond'.1, hcond'.2, and_self, ↓reduceIte]
            rw [ite_eq_right hvne']
            simp only [next, hfin_val, hsc'.2, hv', show (BitVec.ofNat 64 0).toNat = 0 from rfl]
  · rw [ite_eq_right hcond] at h
    simp only [pure, Option.some.injEq] at h
    subst h
    have hcond' : ¬ (b.stream.budget.toNat = b.stream.released.toNat ∧ 0 < b.stream.pending.toNat) := by
      intro ⟨heq, hp⟩; exact hcond ⟨BitVec.eq_of_toNat_eq heq, hp⟩
    unfold promotePending
    simp only [BarnW.toBounty, StreamW.toBounty, hcond', ↓reduceIte]

private theorem promotePendingW_complete (b : BarnW)
    (hfin : b.stream.budget = b.stream.released → 0 < b.stream.pending.toNat →
      b.stream.start.toNat + window ≤ b.active.toNat)
    (hT : 0 < b.totalStaked.toNat)
    (hacc : (promotePending b.toBounty).accPerShare < u128Limit) :
    ∃ b', promotePendingW b = some b' ∧ b'.toBounty = promotePending b.toBounty := by
  by_cases hcond : b.stream.budget = b.stream.released ∧ 0 < b.stream.pending.toNat
  · have hcond' : b.stream.budget.toNat = b.stream.released.toNat ∧ 0 < b.stream.pending.toNat :=
      ⟨congrArg BitVec.toNat hcond.1, hcond.2⟩
    have hle_act : b.stream.start.toNat + window ≤ b.active.toNat := hfin hcond.1 hcond.2
    have hsum_lt : b.stream.start.toNat + window64.toNat < u64Limit := by
      rw [toNat_window64]; exact Nat.lt_of_le_of_lt hle_act b.active.isLt
    obtain ⟨finishSum, hsum_eq⟩ : ∃ x, checkedAdd64 b.stream.start window64 = some x :=
      ⟨_, toU64_of_lt hsum_lt⟩
    have hsum_val : finishSum.toNat = b.stream.start.toNat + window := by
      have := (checkedAdd64_some hsum_eq).2; rwa [toNat_window64] at this
    have hle_fs : finishSum.toNat ≤ b.active.toNat := by omega
    let next : StreamW := ⟨finishSum, b.stream.pending, BitVec.ofNat 64 0, BitVec.ofNat 64 0⟩
    obtain ⟨v, hv_eq, hv_val⟩ := vestedW_complete next b.active hle_fs
    have hmin_eq : Nat.min (b.stream.start.toNat + window) b.active.toNat = b.stream.start.toNat + window :=
      Nat.min_eq_left hle_act
    have hnext_b : next.toBounty =
        ⟨Nat.min (b.stream.start.toNat + window) b.active.toNat, b.stream.pending.toNat, 0, 0⟩ := by
      simp [next, StreamW.toBounty, hsum_val, hmin_eq]
    rw [hnext_b] at hv_val
    by_cases hv0 : v.toNat = 0
    · have hok : promotePendingW b =
          some { b with stream := ⟨finishSum, b.stream.pending, v, BitVec.ofNat 64 0⟩ } := by
        unfold promotePendingW
        rw [ite_eq_left hcond, hsum_eq]
        simp only [bind, Option.bind, ite_eq_left hle_fs]
        rw [show (⟨finishSum, b.stream.pending, BitVec.ofNat 64 0, BitVec.ofNat 64 0⟩ : StreamW) = next from rfl, hv_eq]
        simp only [ite_eq_left hv0, pure]
      exact ⟨_, hok, promotePendingW_sound _ _ hok⟩
    · have hvne' : vested ⟨Nat.min (b.stream.start.toNat + window) b.active.toNat,
          b.stream.pending.toNat, 0, 0⟩ b.active.toNat ≠ 0 := by omega
      have hsc_lt : scale128.toNat * (widen64 v).toNat < u128Limit := by
        rw [toNat_scale128, toNat_widen64, Nat.mul_comm]
        have := delta_mul_scale_add_carry_lt_u128 v b.carry
        omega
      obtain ⟨scaled, hsc_eq⟩ : ∃ x, checkedMul128 scale128 (widen64 v) = some x :=
        ⟨_, toU128_of_lt hsc_lt⟩
      have hsc_val : scaled.toNat = v.toNat * scale := by
        have := (checkedMul128_some hsc_eq).2
        rwa [toNat_scale128, toNat_widen64, Nat.mul_comm] at this
      have hnum_lt : scaled.toNat + b.carry.toNat < u128Limit := by
        rw [hsc_val]; exact delta_mul_scale_add_carry_lt_u128 v b.carry
      have hacc_lt : b.accPerShare.toNat + (scaled.toNat + b.carry.toNat) / b.totalStaked.toNat <
          u128Limit := by
        have hTne : b.totalStaked.toNat ≠ 0 := by omega
        have hp_acc : (promotePending b.toBounty).accPerShare =
            b.accPerShare.toNat + (scaled.toNat + b.carry.toNat) / b.totalStaked.toNat := by
          unfold promotePending
          simp only [BarnW.toBounty, StreamW.toBounty, hcond'.1, hcond'.2, and_self, ↓reduceIte]
          rw [ite_eq_right hvne']
          simp only [distribute, distributeIndex, hTne, ↓reduceIte, hsc_val, hv_val]
        rw [← hp_acc]; exact hacc
      obtain ⟨a', c', hdist_eq, _⟩ :=
        distributeIndexW_complete b.accPerShare b.carry b.totalStaked scaled hT hnum_lt hacc_lt
      have hok : promotePendingW b =
          some { b with accPerShare := a', carry := c',
                        stream := ⟨finishSum, b.stream.pending, v, BitVec.ofNat 64 0⟩ } := by
        unfold promotePendingW
        rw [ite_eq_left hcond, hsum_eq]
        simp only [bind, Option.bind, ite_eq_left hle_fs]
        rw [show (⟨finishSum, b.stream.pending, BitVec.ofNat 64 0, BitVec.ofNat 64 0⟩ : StreamW) = next from rfl, hv_eq]
        simp only [ite_eq_right hv0]
        rw [hsc_eq]
        simp only
        unfold distributeW
        rw [hdist_eq]
        simp only [bind, Option.bind, pure]
      exact ⟨_, hok, promotePendingW_sound _ _ hok⟩
  · have hok : promotePendingW b = some b := by
      unfold promotePendingW
      rw [ite_eq_right hcond]
      rfl
    exact ⟨b, hok, promotePendingW_sound _ _ hok⟩

private theorem advanceToW_sound (b : BarnW) (now : U64) (b' : BarnW)
    (h : advanceToW b now = some b') :
    b'.toBounty = advanceTo b.toBounty now.toNat := by
  unfold advanceToW at h
  cases hdt : checkedSub64 now b.last with
  | none => simp [hdt] at h
  | some dt =>
    simp only [hdt, bind, Option.bind] at h
    have hdt' := checkedSub64_some hdt
    split at h
    · rename_i hskip
      simp only [pure, Option.some.injEq] at h
      subst h
      have hskip' : b.totalStaked.toNat = 0 ∨ now.toNat - b.last.toNat = 0 := by
        rw [← hdt'.2]; exact hskip
      simp [advanceTo, BarnW.toBounty, hskip']
    · rename_i hskip
      have hskip' : ¬ (b.totalStaked.toNat = 0 ∨ now.toNat - b.last.toNat = 0) := by
        rw [← hdt'.2]; exact hskip
      cases hact : checkedAdd64 b.active dt with
      | none => simp [hact] at h
      | some active' =>
        simp only [hact] at h
        have hact' := checkedAdd64_some hact
        rw [hdt'.2] at hact'
        by_cases hfull : b.stream.budget = b.stream.released
        · simp only [hfull, ↓reduceIte] at h
          have hprom := promotePendingW_sound { b with last := now, active := active' } b' h
          have hfull' : b.stream.budget.toNat = b.stream.released.toNat := congrArg BitVec.toNat hfull
          rw [hprom]
          simp [advanceTo, BarnW.toBounty, StreamW.toBounty, hskip', hact'.2, hfull']
        · simp only [hfull, ↓reduceIte] at h
          have hfull' : b.stream.budget.toNat ≠ b.stream.released.toNat := by
            intro heq; exact hfull (BitVec.eq_of_toNat_eq heq)
          cases hv : vestedW b.stream active' with
          | none => simp [hv] at h
          | some v =>
            simp only [hv] at h
            have hv' := vestedW_sound b.stream active' v hv
            cases hdel : checkedSub64 v b.stream.released with
            | none => simp [hdel] at h
            | some delta =>
              simp only [hdel] at h
              have hdel' := checkedSub64_some hdel
              have hv_eq : v.toNat =
                  vested b.stream.toBounty (b.active.toNat + (now.toNat - b.last.toNat)) := by
                rw [hv', hact'.2]
              by_cases hd0 : delta.toNat = 0
              · simp only [hd0, ↓reduceIte] at h
                have hprom := promotePendingW_sound
                  { b with last := now, active := active',
                           stream := { b.stream with released := v } } b' h
                have hd0' : vested b.stream.toBounty (b.active.toNat + (now.toNat - b.last.toNat)) -
                    b.stream.released.toNat = 0 := by
                  rw [← hv_eq, ← hdel'.2, hd0]
                rw [hprom]
                simp only [StreamW.toBounty] at hv_eq hd0'
                simp only [advanceTo, BarnW.toBounty, StreamW.toBounty, hskip', hact'.2, hfull', hd0',
                  ↓reduceIte, hv_eq]
              · simp only [hd0, ↓reduceIte] at h
                cases hsc : checkedMul128 scale128 (widen64 delta) with
                | none => simp [hsc] at h
                | some scaled =>
                  simp only [hsc] at h
                  have hsc' := checkedMul128_some hsc
                  rw [toNat_scale128, toNat_widen64, Nat.mul_comm] at hsc'
                  cases hdist : distributeW
                      { b with last := now, active := active',
                               stream := { b.stream with released := v } } scaled with
                  | none => simp [hdist] at h
                  | some b3 =>
                    simp only [hdist] at h
                    have hdist' := distributeW_sound
                      { b with last := now, active := active',
                               stream := { b.stream with released := v } } scaled b3 hdist
                    have hprom := promotePendingW_sound b3 b' h
                    have hdne' : vested b.stream.toBounty (b.active.toNat + (now.toNat - b.last.toNat)) -
                        b.stream.released.toNat ≠ 0 := by
                      rw [← hv_eq, ← hdel'.2]; exact hd0
                    rw [hprom, hdist']
                    simp only [StreamW.toBounty] at hv_eq hdne'
                    simp only [advanceTo, BarnW.toBounty, StreamW.toBounty, hskip', hact'.2, hfull',
                      hdne', ↓reduceIte, hsc'.2, hdel'.2, hv_eq]

private theorem advanceToW_complete (b : BarnW) (now : U64)
    (hval : BarnValid b.toBounty)
    (hnow : b.last.toNat ≤ now.toNat)
    (hacc : (advanceTo b.toBounty now.toNat).accPerShare < u128Limit) :
    ∃ b', advanceToW b now = some b' ∧ b'.toBounty = advanceTo b.toBounty now.toNat := by
  obtain ⟨hla, hsa, hrel, hrb, _, _, hfull_p, _⟩ := hval
  dsimp only [BarnW.toBounty, StreamW.toBounty] at hla hsa hrel hrb hfull_p
  obtain ⟨dt, hdt_eq⟩ : ∃ x, checkedSub64 now b.last = some x := ⟨_, checkedSub64_of_le hnow⟩
  have hdt : dt.toNat = now.toNat - b.last.toNat := (checkedSub64_some hdt_eq).2
  by_cases hskip : b.totalStaked.toNat = 0 ∨ dt.toNat = 0
  · have hok : advanceToW b now = some { b with last := now } := by
      unfold advanceToW
      rw [hdt_eq]
      simp only [bind, Option.bind, hskip, ↓reduceIte, pure]
    exact ⟨_, hok, advanceToW_sound _ _ _ hok⟩
  · have hTpos : 0 < b.totalStaked.toNat := by omega
    have hskip' : ¬ (b.totalStaked.toNat = 0 ∨ now.toNat - b.last.toNat = 0) := by
      rw [← hdt]; exact hskip
    have hact_lt : b.active.toNat + dt.toNat < u64Limit := by
      have : b.active.toNat + dt.toNat ≤ now.toNat := by omega
      exact Nat.lt_of_le_of_lt this now.isLt
    obtain ⟨active', hact_eq⟩ : ∃ x, checkedAdd64 b.active dt = some x := ⟨_, toU64_of_lt hact_lt⟩
    have hact_val : active'.toNat = b.active.toNat + (now.toNat - b.last.toNat) := by
      rw [(checkedAdd64_some hact_eq).2, hdt]
    by_cases hfull : b.stream.budget = b.stream.released
    · have hp0 : b.stream.pending.toNat = 0 := hfull_p (congrArg BitVec.toNat hfull)
      have hcond_f : ¬ (b.stream.budget = b.stream.released ∧ 0 < b.stream.pending.toNat) := by omega
      have hok : advanceToW b now = some { b with last := now, active := active' } := by
        unfold advanceToW
        rw [hdt_eq]
        simp only [bind, Option.bind, hskip, ↓reduceIte]
        rw [hact_eq]
        simp only [hfull, ↓reduceIte, pure]
        unfold promotePendingW
        simp only [hcond_f, ↓reduceIte, pure]
      exact ⟨_, hok, advanceToW_sound _ _ _ hok⟩
    · have hfull' : b.stream.budget.toNat ≠ b.stream.released.toNat := by
        intro heq; exact hfull (BitVec.eq_of_toNat_eq heq)
      have hb_pos : 0 < b.stream.budget.toNat := by omega
      have hstart_le : b.stream.start.toNat ≤ active'.toNat := by omega
      obtain ⟨v, hv_eq, hv_val⟩ := vestedW_complete b.stream active' hstart_le
      have hmono : b.stream.released.toNat ≤ v.toNat := by
        rw [hv_val, hrel]
        exact Solution.target.1.2.1 b.stream.toBounty b.active.toNat active'.toNat (by omega)
      obtain ⟨delta, hdel_eq⟩ : ∃ x, checkedSub64 v b.stream.released = some x := ⟨_, checkedSub64_of_le hmono⟩
      have hdel_val : delta.toNat = v.toNat - b.stream.released.toNat := (checkedSub64_some hdel_eq).2
      have hv_eq' : v.toNat =
          vested b.stream.toBounty (b.active.toNat + (now.toNat - b.last.toNat)) := by
        rw [hv_val, hact_val]
      have hfin_cond : ∀ (b3 : BarnW), b3.stream = { b.stream with released := v } → b3.active = active' →
          b3.stream.budget = b3.stream.released → 0 < b3.stream.pending.toNat →
          b3.stream.start.toNat + window ≤ b3.active.toNat := by
        intro b3 hs ha heq _
        rw [hs] at heq ⊢
        rw [ha]
        have heqv : v.toNat = b.stream.budget.toNat := (congrArg BitVec.toNat heq).symm
        rw [hv_val] at heqv
        exact vested_eq_budget_local b.stream.toBounty active'.toNat hb_pos heqv
      by_cases hd0 : delta.toNat = 0
      · have hd0' : vested b.stream.toBounty (b.active.toNat + (now.toNat - b.last.toNat)) -
            b.stream.released.toNat = 0 := by
          rw [← hv_eq', ← hdel_val, hd0]
        let s3 : BarnW := { b with last := now, active := active', stream := { b.stream with released := v } }
        have hadv_eq : advanceTo b.toBounty now.toNat = promotePending s3.toBounty := by
          simp only [StreamW.toBounty] at hv_eq' hd0'
          simp only [advanceTo, s3, BarnW.toBounty, StreamW.toBounty, hskip', hact_val, hfull', hd0',
            ↓reduceIte, hv_eq']
        obtain ⟨b', hprom_eq, _⟩ := promotePendingW_complete s3
          (hfin_cond s3 rfl rfl) hTpos (by rw [← hadv_eq]; exact hacc)
        have hok : advanceToW b now = some b' := by
          unfold advanceToW
          rw [hdt_eq]
          simp only [bind, Option.bind, hskip, ↓reduceIte]
          rw [hact_eq]
          simp only [hfull, ↓reduceIte]
          rw [hv_eq]
          simp only
          rw [hdel_eq]
          simp only [hd0, ↓reduceIte, pure]
          exact hprom_eq
        exact ⟨b', hok, advanceToW_sound _ _ _ hok⟩
      · have hdne' : vested b.stream.toBounty (b.active.toNat + (now.toNat - b.last.toNat)) -
            b.stream.released.toNat ≠ 0 := by
          rw [← hv_eq', ← hdel_val]; exact hd0
        have hsc_lt : scale128.toNat * (widen64 delta).toNat < u128Limit := by
          rw [toNat_scale128, toNat_widen64, Nat.mul_comm]
          have := delta_mul_scale_add_carry_lt_u128 delta b.carry
          omega
        obtain ⟨scaled, hsc_eq⟩ : ∃ x, checkedMul128 scale128 (widen64 delta) = some x := ⟨_, toU128_of_lt hsc_lt⟩
        have hsc_val : scaled.toNat = delta.toNat * scale := by
          have := (checkedMul128_some hsc_eq).2; rwa [toNat_scale128, toNat_widen64, Nat.mul_comm] at this
        have hnum_lt : scaled.toNat + b.carry.toNat < u128Limit := by
          rw [hsc_val]; exact delta_mul_scale_add_carry_lt_u128 delta b.carry
        have hacc_mono : b.accPerShare.toNat + (scaled.toNat + b.carry.toNat) / b.totalStaked.toNat ≤
            (advanceTo b.toBounty now.toNat).accPerShare := by
          have hTne : b.totalStaked.toNat ≠ 0 := by omega
          have hdt_ne : now.toNat - b.last.toNat ≠ 0 := by omega
          have hstep : ∀ (x : Barn), x.accPerShare ≤ (promotePending x).accPerShare := by
            intro x
            unfold promotePending
            split
            · dsimp only
              split
              · exact Nat.le_refl _
              · by_cases htx : x.totalStaked = 0
                · simp [distribute, distributeIndex, htx]
                · exact (Solution.target.2.2.2.2.1.1 x.accPerShare x.carry x.totalStaked _ (by omega)).1
            · exact Nat.le_refl _
          have hv_s := hv_eq'
          have hdne_s := hdne'
          simp only [StreamW.toBounty] at hv_s hdne_s
          let mid : Barn :=
            distribute
              { b.toBounty with
                last := now.toNat
                active := b.active.toNat + (now.toNat - b.last.toNat)
                stream := { b.stream.toBounty with released := v.toNat } }
              (delta.toNat * scale)
          have hmid_acc : mid.accPerShare =
              b.accPerShare.toNat + (scaled.toNat + b.carry.toNat) / b.totalStaked.toNat := by
            simp [mid, distribute, distributeIndex, BarnW.toBounty, hTne, hsc_val]
          have heq_adv : advanceTo b.toBounty now.toNat = promotePending mid := by
            simp only [advanceTo, mid, BarnW.toBounty, StreamW.toBounty, hTne, hdt_ne, or_self,
              hfull', hdne_s, ↓reduceIte, hdel_val, hv_s]
          rw [heq_adv, ← hmid_acc]
          exact hstep mid
        have hacc_lt : b.accPerShare.toNat + (scaled.toNat + b.carry.toNat) / b.totalStaked.toNat <
            u128Limit := Nat.lt_of_le_of_lt hacc_mono hacc
        obtain ⟨a', c', hdist_eq, hdist_val⟩ :=
          distributeIndexW_complete b.accPerShare b.carry b.totalStaked scaled hTpos hnum_lt hacc_lt
        let b3 : BarnW := { b with last := now, active := active', accPerShare := a', carry := c',
                                   stream := { b.stream with released := v } }
        have h1 : a'.toNat = (distributeIndex b.accPerShare.toNat b.carry.toNat b.totalStaked.toNat scaled.toNat).1 :=
          congrArg Prod.fst hdist_val
        have h2 : c'.toNat = (distributeIndex b.accPerShare.toNat b.carry.toNat b.totalStaked.toNat scaled.toNat).2 :=
          congrArg Prod.snd hdist_val
        have hadv_eq : advanceTo b.toBounty now.toNat = promotePending b3.toBounty := by
          simp only [StreamW.toBounty] at hv_eq' hdne'
          simp only [advanceTo, b3, BarnW.toBounty, StreamW.toBounty, hskip', hact_val, hfull',
            hdne', distribute, ↓reduceIte, h1, h2, hsc_val, hdel_val, hv_eq']
        obtain ⟨b', hprom_eq, _⟩ := promotePendingW_complete b3
          (hfin_cond b3 rfl rfl) hTpos (by rw [← hadv_eq]; exact hacc)
        have hok : advanceToW b now = some b' := by
          unfold advanceToW
          rw [hdt_eq]
          simp only [bind, Option.bind, hskip, ↓reduceIte]
          rw [hact_eq]
          simp only [hfull, ↓reduceIte]
          rw [hv_eq]
          simp only
          rw [hdel_eq]
          simp only [hd0, ↓reduceIte]
          rw [hsc_eq]
          simp only
          unfold distributeW
          rw [hdist_eq]
          simp only [bind, Option.bind, pure]
          exact hprom_eq
        exact ⟨b', hok, advanceToW_sound _ _ _ hok⟩

private theorem advanceToW_reject_lt (b : BarnW) (now : U64)
    (hlt : now.toNat < b.last.toNat) :
    advanceToW b now = none := by
  have hnot : ¬ b.last.toNat ≤ now.toNat := by omega
  simp [advanceToW, checkedSub64, hnot]

-- 4. Fee split and rollover equivalence, non-overflow, and overflow reject.

private theorem creditFeeW_sound (b : BarnW) (fee : U64) (b' : BarnW) (sh wf : U64)
    (h : creditFeeW b fee = some (b', (sh, wf))) :
    (b'.toBounty, (sh.toNat, wf.toNat)) = creditFee b.toBounty fee.toNat := by
  unfold creditFeeW at h
  let share : U64 :=
    if b.totalStaked.toNat = 0 then BitVec.ofNat 64 0 else BitVec.ofNat 64 (fee.toNat / 2)
  rw [show (if b.totalStaked.toNat = 0 then BitVec.ofNat 64 0 else BitVec.ofNat 64 (fee.toNat / 2)) = share from rfl] at h
  have hsh : share.toNat = barnFee b.totalStaked.toNat fee.toNat := by
    dsimp only [share, barnFee]
    split
    · rfl
    · exact toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fee.isLt)
  cases hwf : checkedSub64 fee share with
  | none => simp [hwf] at h
  | some wallet =>
    simp only [hwf, bind, Option.bind] at h
    have hwf' := checkedSub64_some hwf
    by_cases hsh0 : share.toNat = 0
    · simp only [hsh0, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hsh0' : barnFee b.totalStaked.toNat fee.toNat = 0 := by rw [← hsh, hsh0]
      simp [creditFee, BarnW.toBounty, hsh0', hsh, hwf'.2]
    · simp only [hsh0, ↓reduceIte] at h
      have hshne' : barnFee b.totalStaked.toNat fee.toNat ≠ 0 := by rw [← hsh]; exact hsh0
      cases hleft : checkedSub64 b.stream.budget b.stream.released with
      | none => simp [hleft] at h
      | some left =>
        simp only [hleft] at h
        have hleft' := checkedSub64_some hleft
        cases hq : checkedAdd64 b.stream.pending share with
        | none => simp [hq] at h
        | some queued =>
          simp only [hq] at h
          have hq' := checkedAdd64_some hq
          cases hbud : checkedAdd64 left queued with
          | none => simp [hbud] at h
          | some budget =>
            simp only [hbud] at h
            have hbud' := checkedAdd64_some hbud
            cases htot : checkedAdd64 b.totalRewards share with
            | none => simp [htot] at h
            | some totalRewards' =>
              simp only [htot, pure, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have htot' := checkedAdd64_some htot
              have hcond : (queued.toNat ≥ left.toNat / 16) ↔
                  (b.stream.pending.toNat + barnFee b.totalStaked.toNat fee.toNat ≥
                    (b.stream.budget.toNat - b.stream.released.toNat) / 16) := by
                rw [hq'.2, hleft'.2, hsh]
              by_cases hroll : queued.toNat ≥ left.toNat / 16
              · have hroll' := hcond.1 hroll
                simp only [creditFee, BarnW.toBounty, StreamW.toBounty, unreleased,
                  hshne', hsh, hwf'.2, htot'.2, hbud'.2, hq'.2, hleft'.2, hroll',
                  show (BitVec.ofNat 64 0).toNat = 0 from rfl, ↓reduceIte]
              · have hroll' : ¬ (b.stream.pending.toNat + barnFee b.totalStaked.toNat fee.toNat ≥
                    (b.stream.budget.toNat - b.stream.released.toNat) / 16) :=
                  fun hp => hroll (hcond.2 hp)
                simp only [creditFee, BarnW.toBounty, StreamW.toBounty, unreleased,
                  hshne', hsh, hwf'.2, htot'.2, hq'.2, hleft'.2, hroll', ↓reduceIte]

private theorem creditFeeW_complete (b : BarnW) (fee : U64)
    (hval : BarnValid b.toBounty)
    (hfunded : b.totalRewards.toNat + barnFee b.totalStaked.toNat fee.toNat < u64Limit) :
    ∃ b' sh wf,
      creditFeeW b fee = some (b', (sh, wf)) ∧
      (b'.toBounty, (sh.toNat, wf.toNat)) = creditFee b.toBounty fee.toNat := by
  obtain ⟨_, _, _, hrb, hbt, _, _, _⟩ := hval
  dsimp only [BarnW.toBounty, StreamW.toBounty] at hrb hbt
  unfold creditFeeW
  let share : U64 :=
    if b.totalStaked.toNat = 0 then BitVec.ofNat 64 0 else BitVec.ofNat 64 (fee.toNat / 2)
  rw [show (if b.totalStaked.toNat = 0 then BitVec.ofNat 64 0 else BitVec.ofNat 64 (fee.toNat / 2)) = share from rfl]
  dsimp only
  have hsh : share.toNat = barnFee b.totalStaked.toNat fee.toNat := by
    dsimp only [share, barnFee]
    split
    · rfl
    · exact toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fee.isLt)
  have hsh_le_fee : share.toNat ≤ fee.toNat := by
    rw [hsh]; unfold barnFee; split
    · exact Nat.zero_le _
    · exact Nat.div_le_self _ _
  rw [checkedSub64_of_le hsh_le_fee]
  simp only [bind, Option.bind]
  let wallet := BitVec.ofNat 64 (fee.toNat - share.toNat)
  rw [show BitVec.ofNat 64 (fee.toNat - share.toNat) = wallet from rfl]
  have hwf : wallet.toNat = fee.toNat - share.toNat :=
    toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) fee.isLt)
  by_cases hsh0 : share.toNat = 0
  · simp only [hsh0, ↓reduceIte, pure]
    have hsh0' : barnFee b.totalStaked.toNat fee.toNat = 0 := by rw [← hsh, hsh0]
    exact ⟨b, share, wallet, rfl, by simp [creditFee, BarnW.toBounty, hsh0', hsh, hwf]⟩
  · simp only [hsh0, ↓reduceIte]
    have hshne' : barnFee b.totalStaked.toNat fee.toNat ≠ 0 := by rw [← hsh]; exact hsh0
    rw [checkedSub64_of_le hrb]
    simp only
    let left := BitVec.ofNat 64 (b.stream.budget.toNat - b.stream.released.toNat)
    rw [show BitVec.ofNat 64 (b.stream.budget.toNat - b.stream.released.toNat) = left from rfl]
    have hleft : left.toNat = b.stream.budget.toNat - b.stream.released.toNat :=
      toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.stream.budget.isLt)
    have hq_lt : b.stream.pending.toNat + share.toNat < u64Limit := by omega
    unfold checkedAdd64
    rw [toU64_of_lt hq_lt]
    simp only
    let queued := BitVec.ofNat 64 (b.stream.pending.toNat + share.toNat)
    rw [show BitVec.ofNat 64 (b.stream.pending.toNat + share.toNat) = queued from rfl]
    have hq_val : queued.toNat = b.stream.pending.toNat + share.toNat := toNat_ofNat_lt hq_lt
    have hbud_lt : left.toNat + queued.toNat < u64Limit := by omega
    have htot_lt : b.totalRewards.toNat + share.toNat < u64Limit := by omega
    rw [toU64_of_lt hbud_lt]
    simp only
    rw [toU64_of_lt htot_lt]
    simp only [pure]
    let b' : BarnW :=
      if queued.toNat ≥ left.toNat / 16 then
        { b with
          totalRewards := BitVec.ofNat 64 (b.totalRewards.toNat + share.toNat)
          stream := ⟨b.active, BitVec.ofNat 64 (left.toNat + queued.toNat),
                     BitVec.ofNat 64 0, BitVec.ofNat 64 0⟩ }
      else
        { b with
          totalRewards := BitVec.ofNat 64 (b.totalRewards.toNat + share.toNat)
          stream := { b.stream with pending := queued } }
    have hok : creditFeeW b fee = some (b', (share, wallet)) := by
      unfold creditFeeW
      rw [show (if b.totalStaked.toNat = 0 then BitVec.ofNat 64 0 else BitVec.ofNat 64 (fee.toNat / 2)) = share from rfl]
      dsimp only
      rw [checkedSub64_of_le hsh_le_fee]
      simp only [bind, Option.bind]
      rw [show BitVec.ofNat 64 (fee.toNat - share.toNat) = wallet from rfl]
      simp only [hsh0, ↓reduceIte]
      rw [checkedSub64_of_le hrb]
      simp only
      rw [show BitVec.ofNat 64 (b.stream.budget.toNat - b.stream.released.toNat) = left from rfl]
      unfold checkedAdd64
      rw [toU64_of_lt hq_lt]
      simp only
      rw [show BitVec.ofNat 64 (b.stream.pending.toNat + share.toNat) = queued from rfl]
      rw [toU64_of_lt hbud_lt]
      simp only
      rw [toU64_of_lt htot_lt]
      rfl
    exact ⟨b', share, wallet, rfl, creditFeeW_sound b fee b' share wallet hok⟩

private theorem creditFeeW_reject_overflow (b : BarnW) (fee : U64)
    (hT : 0 < b.totalStaked.toNat) (hsh : 0 < fee.toNat / 2)
    (hov : u64Limit ≤ b.totalRewards.toNat + fee.toNat / 2) :
    creditFeeW b fee = none := by
  have hTne : b.totalStaked.toNat ≠ 0 := by omega
  unfold creditFeeW
  simp only [hTne, ↓reduceIte, bind, Option.bind]
  let share := BitVec.ofNat 64 (fee.toNat / 2)
  rw [show BitVec.ofNat 64 (fee.toNat / 2) = share from rfl]
  have hsh_val : share.toNat = fee.toNat / 2 :=
    toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fee.isLt)
  have hsh_le : share.toNat ≤ fee.toNat := by rw [hsh_val]; exact Nat.div_le_self _ _
  have hsh_ne : share.toNat ≠ 0 := by omega
  rw [checkedSub64_of_le hsh_le]
  simp only [hsh_ne, ↓reduceIte]
  cases hleft : checkedSub64 b.stream.budget b.stream.released with
  | none => rfl
  | some left =>
    simp only
    cases hq : checkedAdd64 b.stream.pending share with
    | none => rfl
    | some queued =>
      simp only
      cases hbud : checkedAdd64 left queued with
      | none => rfl
      | some _ =>
        simp only
        have hnot : ¬ b.totalRewards.toNat + share.toNat < u64Limit := by omega
        simp [checkedAdd64, toU64?, hnot]

-- 5. Settlement, stake, unstake, and claim equivalence, non-overflow, and rejects.

private theorem settleOneW_sound (b : BarnW) (pos : PositionW) (b' : BarnW) (pos' : PositionW)
    (h : settleOneW b pos = some (b', pos')) :
    (b'.toBounty, pos'.toBounty) = settleOne b.toBounty pos.toBounty := by
  unfold settleOneW at h
  by_cases hgt : pos.staked.toNat > b.totalStaked.toNat
  · simp [hgt] at h
  · simp only [hgt, ↓reduceIte, bind, Option.bind] at h
    cases hdiff : checkedSub128 b.accPerShare pos.checkpoint with
    | none => simp [hdiff] at h
    | some diff =>
      simp only [hdiff] at h
      have hdiff' := checkedSub128_some hdiff
      cases hcred : checkedMul128 diff (widen64 pos.staked) with
      | none => simp [hcred] at h
      | some credit =>
        simp only [hcred] at h
        have hcred' := checkedMul128_some hcred
        rw [toNat_widen64] at hcred'
        cases hunp : checkedAdd128 pos.unpaidScaled credit with
        | none => simp [hunp] at h
        | some unpaid1 =>
          simp only [hunp] at h
          have hunp' := checkedAdd128_some hunp
          split at h
          · rename_i hsole
            cases hunp2 : checkedAdd128 unpaid1 (widen64 b.carry) with
            | none => simp [hunp2] at h
            | some unpaid2 =>
              simp only [hunp2, pure, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hunp2' := checkedAdd128_some hunp2
              rw [toNat_widen64] at hunp2'
              have hsole' : pos.staked.toNat > 0 ∧ pos.staked.toNat = b.totalStaked.toNat :=
                ⟨hsole.1, congrArg BitVec.toNat hsole.2⟩
              have hTne : b.totalStaked.toNat ≠ 0 := by omega
              simp [settleOne, BarnW.toBounty, PositionW.toBounty, hsole', hTne,
                    hunp2'.2, hunp'.2, hcred'.2, hdiff'.2]
          · rename_i hsole
            simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hsole' : ¬ (pos.staked.toNat > 0 ∧ pos.staked.toNat = b.totalStaked.toNat) := by
              intro ⟨hp, heq⟩; exact hsole ⟨hp, BitVec.eq_of_toNat_eq heq⟩
            simp [settleOne, BarnW.toBounty, PositionW.toBounty, hsole',
                  hunp'.2, hcred'.2, hdiff'.2]

private theorem settleOneW_complete_of_inv {sys : System} (hinv : SystemInvariant sys)
    (b : BarnW) (pos : PositionW)
    (hb : b.toBounty = sys.barn) (hpos : pos.toBounty ∈ sys.positions) :
    (b.accPerShare.toNat - pos.checkpoint.toNat) * pos.staked.toNat < u128Limit ∧
    ∃ b' pos',
      settleOneW b pos = some (b', pos') ∧
      (b'.toBounty, pos'.toBounty) = settleOne b.toBounty pos.toBounty ∧
      pos'.unpaidScaled.toNat + b.totalClaimed.toNat * scale ≤ b.totalRewards.toNat * scale := by
  obtain ⟨_, hclm_eq, hst, hcp, hcons⟩ := hinv
  have hst_le : pos.staked.toNat ≤ b.totalStaked.toNat := by
    have h1 := mem_staked_le_sumStaked hpos
    rw [hst, ← hb] at h1
    exact h1
  have hcp_le : pos.checkpoint.toNat ≤ b.accPerShare.toNat := by
    have h1 := hcp pos.toBounty hpos
    rw [← hb] at h1
    exact h1
  have howed_le : b.totalClaimed.toNat * scale + walletOwedScaled b.accPerShare.toNat pos.toBounty +
      b.carry.toNat ≤ b.totalRewards.toNat * scale := by
    have h1 := mem_walletOwed_le_sumOwed sys.barn.accPerShare hpos
    rw [← hb] at h1 hcons hclm_eq
    dsimp only [BarnW.toBounty] at h1 hcons hclm_eq
    rw [hclm_eq]
    omega
  have hfunded : b.totalRewards.toNat * scale < u128Limit := funded_scaled_lt_u128 b.totalRewards
  have hcred_lt : (b.accPerShare.toNat - pos.checkpoint.toNat) * pos.staked.toNat < u128Limit := by
    dsimp only [walletOwedScaled, PositionW.toBounty] at howed_le
    omega
  refine ⟨hcred_lt, ?_⟩
  have hnot_gt : ¬ pos.staked.toNat > b.totalStaked.toNat := by omega
  unfold settleOneW
  simp only [hnot_gt, ↓reduceIte, bind, Option.bind]
  rw [checkedSub128_of_le hcp_le]
  simp only
  let diff := BitVec.ofNat 128 (b.accPerShare.toNat - pos.checkpoint.toNat)
  rw [show BitVec.ofNat 128 (b.accPerShare.toNat - pos.checkpoint.toNat) = diff from rfl]
  have hdiff : diff.toNat = b.accPerShare.toNat - pos.checkpoint.toNat :=
    toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.accPerShare.isLt)
  have hcred_lt' : diff.toNat * (widen64 pos.staked).toNat < u128Limit := by
    rw [hdiff, toNat_widen64]; exact hcred_lt
  unfold checkedMul128
  rw [toU128_of_lt hcred_lt']
  simp only
  let credit := BitVec.ofNat 128 (diff.toNat * (widen64 pos.staked).toNat)
  rw [show BitVec.ofNat 128 (diff.toNat * (widen64 pos.staked).toNat) = credit from rfl]
  have hcred : credit.toNat = (b.accPerShare.toNat - pos.checkpoint.toNat) * pos.staked.toNat := by
    rw [toNat_ofNat_lt hcred_lt', hdiff, toNat_widen64]
  have hunp1_le : pos.unpaidScaled.toNat + credit.toNat + b.totalClaimed.toNat * scale ≤
      b.totalRewards.toNat * scale := by
    rw [hcred]
    dsimp only [walletOwedScaled, PositionW.toBounty] at howed_le
    omega
  have hunp1_lt : pos.unpaidScaled.toNat + credit.toNat < u128Limit := by omega
  unfold checkedAdd128
  rw [toU128_of_lt hunp1_lt]
  simp only
  let unpaid1 := BitVec.ofNat 128 (pos.unpaidScaled.toNat + credit.toNat)
  rw [show BitVec.ofNat 128 (pos.unpaidScaled.toNat + credit.toNat) = unpaid1 from rfl]
  have hunp1 : unpaid1.toNat = pos.unpaidScaled.toNat + credit.toNat := toNat_ofNat_lt hunp1_lt
  by_cases hsole : pos.staked.toNat > 0 ∧ pos.staked = b.totalStaked
  · rw [ite_eq_left hsole]
    have hunp2_le : unpaid1.toNat + (widen64 b.carry).toNat + b.totalClaimed.toNat * scale ≤
        b.totalRewards.toNat * scale := by
      rw [hunp1, hcred, toNat_widen64]
      dsimp only [walletOwedScaled, PositionW.toBounty] at howed_le
      omega
    have hunp2_lt : unpaid1.toNat + (widen64 b.carry).toNat < u128Limit := by omega
    rw [toU128_of_lt hunp2_lt]
    simp only [pure]
    have hsole' : pos.staked.toNat > 0 ∧ pos.staked.toNat = b.totalStaked.toNat :=
      ⟨hsole.1, congrArg BitVec.toNat hsole.2⟩
    refine ⟨{ b with carry := BitVec.ofNat 64 0 },
            { pos with unpaidScaled := BitVec.ofNat 128 (unpaid1.toNat + (widen64 b.carry).toNat),
                       checkpoint := b.accPerShare },
            rfl, ?_, ?_⟩
    · have hpos_st : 0 < b.totalStaked.toNat := by omega
      have hmod_lt : pos.unpaidScaled.toNat + (b.accPerShare.toNat - pos.checkpoint.toNat) *
          b.totalStaked.toNat + b.carry.toNat < 2 ^ 128 := by
        have heq := congrArg BitVec.toNat hsole.2
        rw [hunp1, hcred, toNat_widen64, heq] at hunp2_lt
        exact hunp2_lt
      simp [settleOne, BarnW.toBounty, PositionW.toBounty, hsole', hpos_st,
            hunp1, hcred, toNat_widen64, Nat.mod_eq_of_lt hmod_lt]
    · rw [toNat_ofNat_lt hunp2_lt]; exact hunp2_le
  · rw [ite_eq_right hsole]
    simp only [pure]
    have hsole' : ¬ (pos.staked.toNat > 0 ∧ pos.staked.toNat = b.totalStaked.toNat) := by
      intro ⟨hp, heq⟩; exact hsole ⟨hp, BitVec.eq_of_toNat_eq heq⟩
    refine ⟨b, { pos with unpaidScaled := unpaid1, checkpoint := b.accPerShare }, rfl, ?_, ?_⟩
    · simp [settleOne, BarnW.toBounty, PositionW.toBounty, hsole', hunp1, hcred]
    · rw [hunp1]; exact hunp1_le

private theorem settleOneW_reject_credit_overflow (b : BarnW) (pos : PositionW)
    (hcp : pos.checkpoint.toNat ≤ b.accPerShare.toNat)
    (hov : u128Limit ≤ (b.accPerShare.toNat - pos.checkpoint.toNat) * pos.staked.toNat) :
    settleOneW b pos = none := by
  unfold settleOneW
  by_cases hgt : pos.staked.toNat > b.totalStaked.toNat
  · simp [hgt]
  · simp only [hgt, ↓reduceIte, bind, Option.bind]
    rw [checkedSub128_of_le hcp]
    simp only
    have hdiff : (BitVec.ofNat 128 (b.accPerShare.toNat - pos.checkpoint.toNat)).toNat =
        b.accPerShare.toNat - pos.checkpoint.toNat :=
      toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.accPerShare.isLt)
    have hnot : ¬ (BitVec.ofNat 128 (b.accPerShare.toNat - pos.checkpoint.toNat)).toNat *
        (widen64 pos.staked).toNat < u128Limit := by
      rw [hdiff, toNat_widen64]; omega
    rw [checkedMul128, toU128?, ite_eq_right hnot]

private theorem claimOneW_sound (b : BarnW) (pos : PositionW) (b' : BarnW) (pos' : PositionW)
    (due : U64) (h : claimOneW b pos = some (b', pos', due)) :
    (b'.toBounty, pos'.toBounty, due.toNat) = claimOne b.toBounty pos.toBounty := by
  unfold claimOneW at h
  cases hset : settleOneW b pos with
  | none => simp [hset] at h
  | some p =>
    rcases p with ⟨b1, pos1⟩
    simp only [hset, bind, Option.bind] at h
    have hset' := settleOneW_sound b pos b1 pos1 hset
    cases hdue : narrow64? (BitVec.ofNat 128 (pos1.unpaidScaled.toNat / scale)) with
    | none => simp [hdue] at h
    | some d =>
      simp only [hdue] at h
      cases hclm : checkedAdd64 b1.totalClaimed d with
      | none => simp [hclm] at h
      | some tc' =>
        simp only [hclm, pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hdue' := toU64_eq_some hdue
        have hclm' := checkedAdd64_some hclm
        have hdiv_lt : pos1.unpaidScaled.toNat / scale < u128Limit :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) pos1.unpaidScaled.isLt
        rw [toNat_ofNat_lt hdiv_lt] at hdue'
        have hrem_lt : pos1.unpaidScaled.toNat % scale < u128Limit :=
          Nat.lt_trans (Nat.mod_lt _ scale_pos) scale_lt_u128
        have hb1 : b1.toBounty = (settleOne b.toBounty pos.toBounty).1 := congrArg Prod.fst hset'
        have hp1 : pos1.toBounty = (settleOne b.toBounty pos.toBounty).2 := congrArg Prod.snd hset'
        unfold claimOne
        dsimp only
        rw [← hb1, ← hp1]
        simp only [BarnW.toBounty, PositionW.toBounty, hclm'.2, hdue'.2, toNat_ofNat_lt hrem_lt]

private theorem claimOneW_complete_of_inv {sys : System} (hinv : SystemInvariant sys)
    (b : BarnW) (pos : PositionW)
    (hb : b.toBounty = sys.barn) (hpos : pos.toBounty ∈ sys.positions) :
    ∃ b' pos' due,
      claimOneW b pos = some (b', pos', due) ∧
      (b'.toBounty, pos'.toBounty, due.toNat) = claimOne b.toBounty pos.toBounty := by
  obtain ⟨_, b1, pos1, hset_eq, hset_val, hunp_le⟩ := settleOneW_complete_of_inv hinv b pos hb hpos
  unfold claimOneW
  rw [hset_eq]
  simp only [bind, Option.bind]
  have hsum_le : pos1.unpaidScaled.toNat / scale + b.totalClaimed.toNat ≤ b.totalRewards.toNat := by
    have hmul : (pos1.unpaidScaled.toNat / scale + b.totalClaimed.toNat) * scale ≤
        b.totalRewards.toNat * scale := by
      have hdm := Nat.div_mul_le_self pos1.unpaidScaled.toNat scale
      rw [Nat.add_mul]
      omega
    exact Nat.le_of_mul_le_mul_right hmul scale_pos
  have hb1_clm : b1.totalClaimed.toNat = b.totalClaimed.toNat := by
    have h1 : b1.toBounty.totalClaimed = (settleOne b.toBounty pos.toBounty).1.totalClaimed :=
      congrArg (fun p => p.1.totalClaimed) hset_val
    have h2 : (settleOne b.toBounty pos.toBounty).1.totalClaimed = b.totalClaimed.toNat := by
      unfold settleOne; split <;> rfl
    rw [← h2, ← h1]; rfl
  have hdue_lt64 : pos1.unpaidScaled.toNat / scale < u64Limit :=
    Nat.lt_of_le_of_lt (by omega) b.totalRewards.isLt
  have hdue_lt128 : pos1.unpaidScaled.toNat / scale < u128Limit :=
    Nat.lt_trans hdue_lt64 u64_lt_u128
  unfold narrow64?
  rw [toNat_ofNat_lt hdue_lt128, toU64_of_lt hdue_lt64]
  simp only
  let due := BitVec.ofNat 64 (pos1.unpaidScaled.toNat / scale)
  have hdue_val : due.toNat = pos1.unpaidScaled.toNat / scale := toNat_ofNat_lt hdue_lt64
  have htc_lt : b1.totalClaimed.toNat + due.toNat < u64Limit := by
    rw [hb1_clm, hdue_val]; exact Nat.lt_of_le_of_lt (by omega) b.totalRewards.isLt
  unfold checkedAdd64
  rw [toU64_of_lt htc_lt]
  simp only [pure]
  let tc' := BitVec.ofNat 64 (b1.totalClaimed.toNat + due.toNat)
  let rem := BitVec.ofNat 128 (pos1.unpaidScaled.toNat % scale)
  refine ⟨{ b1 with totalClaimed := tc' }, { pos1 with unpaidScaled := rem }, due, rfl, ?_⟩
  exact claimOneW_sound b pos { b1 with totalClaimed := tc' } { pos1 with unpaidScaled := rem } due (by
    unfold claimOneW
    rw [hset_eq]
    simp only [bind, Option.bind]
    unfold narrow64?
    rw [toNat_ofNat_lt hdue_lt128, toU64_of_lt hdue_lt64]
    simp only
    unfold checkedAdd64
    rw [toU64_of_lt htc_lt]
    rfl)

private theorem claimOneW_reject_due_overflow (b : BarnW) (pos : PositionW) (b1 : BarnW)
    (pos1 : PositionW) (hset : settleOneW b pos = some (b1, pos1))
    (hov : u64Limit ≤ pos1.unpaidScaled.toNat / scale) :
    claimOneW b pos = none := by
  unfold claimOneW
  rw [hset]
  simp only [bind, Option.bind]
  have hdiv_lt : pos1.unpaidScaled.toNat / scale < u128Limit :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) pos1.unpaidScaled.isLt
  have hnot : ¬ pos1.unpaidScaled.toNat / scale < u64Limit := by omega
  simp [narrow64?, toNat_ofNat_lt hdiv_lt, toU64?, hnot]

private theorem stakeOneW_sound (b : BarnW) (pos : PositionW) (amount : U64)
    (b' : BarnW) (pos' : PositionW)
    (h : stakeOneW b pos amount = some (b', pos')) :
    0 < amount.toNat ∧
    (b'.toBounty, pos'.toBounty) = stakeOne b.toBounty pos.toBounty amount.toNat := by
  unfold stakeOneW at h
  by_cases h0 : amount.toNat = 0
  · simp [h0] at h
  · simp only [h0, ↓reduceIte, bind, Option.bind] at h
    cases htot : checkedAdd64 b.totalStaked amount with
    | none => simp [htot] at h
    | some total' =>
      simp only [htot] at h
      have htot' := checkedAdd64_some htot
      cases hset : settleOneW b pos with
      | none => simp [hset] at h
      | some p =>
        rcases p with ⟨b1, pos1⟩
        simp only [hset] at h
        have hset' := settleOneW_sound b pos b1 pos1 hset
        cases hst : checkedAdd64 pos1.staked amount with
        | none => simp [hst] at h
        | some staked' =>
          simp only [hst, pure, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hst' := checkedAdd64_some hst
          have hb1 : b1.toBounty = (settleOne b.toBounty pos.toBounty).1 := congrArg Prod.fst hset'
          have hp1 : pos1.toBounty = (settleOne b.toBounty pos.toBounty).2 := congrArg Prod.snd hset'
          have hts_eq : (settleOne b.toBounty pos.toBounty).1.totalStaked = b.totalStaked.toNat := by
            unfold settleOne; split <;> rfl
          refine ⟨Nat.pos_of_ne_zero h0, ?_⟩
          have h1 : ({ b1 with totalStaked := total' } : BarnW).toBounty =
              { (settleOne b.toBounty pos.toBounty).1 with
                totalStaked := (settleOne b.toBounty pos.toBounty).1.totalStaked + amount.toNat } := by
            rw [← hb1]
            have hb1_ts : b1.totalStaked.toNat = b.totalStaked.toNat := by
              have : b1.toBounty.totalStaked = b.totalStaked.toNat := by rw [hb1, hts_eq]
              exact this
            simp [BarnW.toBounty, htot'.2, hb1_ts]
          have h2 : ({ pos1 with staked := staked' } : PositionW).toBounty =
              { (settleOne b.toBounty pos.toBounty).2 with
                staked := (settleOne b.toBounty pos.toBounty).2.staked + amount.toNat } := by
            rw [← hp1]
            simp [PositionW.toBounty, hst'.2]
          exact Prod.ext h1 h2

private theorem unstakeOneW_sound (b : BarnW) (pos : PositionW) (amount : U64)
    (b' : BarnW) (pos' : PositionW)
    (h : unstakeOneW b pos amount = some (b', pos')) :
    0 < amount.toNat ∧ amount.toNat ≤ pos.staked.toNat ∧
    (b'.toBounty, pos'.toBounty) = unstakeOne b.toBounty pos.toBounty amount.toNat := by
  unfold unstakeOneW at h
  split at h
  · simp at h
  · rename_i hbad
    simp only [bind, Option.bind] at h
    have hpos : 0 < amount.toNat := by omega
    have hle : amount.toNat ≤ pos.staked.toNat := by omega
    cases hset : settleOneW b pos with
    | none => simp [hset] at h
    | some p =>
      rcases p with ⟨b1, pos1⟩
      simp only [hset] at h
      have hset' := settleOneW_sound b pos b1 pos1 hset
      have hb1 : b1.toBounty = (settleOne b.toBounty pos.toBounty).1 := congrArg Prod.fst hset'
      have hp1 : pos1.toBounty = (settleOne b.toBounty pos.toBounty).2 := congrArg Prod.snd hset'
      cases hst : checkedSub64 pos1.staked amount with
      | none => simp [hst] at h
      | some staked' =>
        simp only [hst] at h
        have hst' := checkedSub64_some hst
        cases htot : checkedSub64 b1.totalStaked amount with
        | none => simp [htot] at h
        | some total' =>
          simp only [htot] at h
          have htot' := checkedSub64_some htot
          let pos2 : PositionW := { pos1 with staked := staked' }
          let b2 : BarnW := { b1 with totalStaked := total' }
          have hb2_eq : b2.toBounty =
              { (settleOne b.toBounty pos.toBounty).1 with
                totalStaked := (settleOne b.toBounty pos.toBounty).1.totalStaked - amount.toNat } := by
            rw [← hb1]; simp [b2, BarnW.toBounty, htot'.2]
          have hp2_eq : pos2.toBounty =
              { (settleOne b.toBounty pos.toBounty).2 with
                staked := (settleOne b.toBounty pos.toBounty).2.staked - amount.toNat } := by
            rw [← hp1]; simp [pos2, PositionW.toBounty, hst'.2]
          split at h
          · rename_i hrem
            let fraction : U128 :=
              if pos2.staked.toNat = 0 then BitVec.ofNat 128 (pos2.unpaidScaled.toNat % scale)
              else BitVec.ofNat 128 0
            have hfrac_fold :
                (if staked'.toNat = 0 then BitVec.ofNat 128 (pos1.unpaidScaled.toNat % scale)
                 else BitVec.ofNat 128 0) = fraction := rfl
            rw [hfrac_fold] at h
            have hfrac_val : fraction.toNat =
                if pos2.staked.toNat = 0 then pos2.unpaidScaled.toNat % scale else 0 := by
              dsimp only [fraction]
              split
              · exact toNat_ofNat_lt (Nat.lt_trans (Nat.mod_lt _ scale_pos) scale_lt_u128)
              · rfl
            cases hunp : checkedSub128 pos1.unpaidScaled fraction with
            | none => simp [hunp] at h
            | some unpaid' =>
              simp only [hunp] at h
              have hunp' := checkedSub128_some hunp
              cases hdist : distributeW b2 fraction with
              | none => simp [b2, hdist] at h
              | some b3 =>
                simp only [b2, hdist, pure, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hdist' := distributeW_sound b2 fraction b3 hdist
                have hrem' : (settleOne b.toBounty pos.toBounty).1.totalStaked - amount.toNat > 0 := by
                  have : b2.toBounty.totalStaked =
                      (settleOne b.toBounty pos.toBounty).1.totalStaked - amount.toNat :=
                    congrArg Barn.totalStaked hb2_eq
                  rw [← this]; exact hrem
                have hp2_st : pos2.staked.toNat =
                    (settleOne b.toBounty pos.toBounty).2.staked - amount.toNat :=
                  congrArg Position.staked hp2_eq
                have hp2_unp : pos2.unpaidScaled.toNat =
                    (settleOne b.toBounty pos.toBounty).2.unpaidScaled :=
                  congrArg Position.unpaidScaled hp2_eq
                refine ⟨hpos, hle, ?_⟩
                unfold unstakeOne
                simp only [hrem', ↓reduceIte]
                refine Prod.ext ?_ ?_
                · rw [hdist', hb2_eq, hfrac_val, hp2_st, hp2_unp]
                · have : ({ pos2 with unpaidScaled := unpaid' } : PositionW).toBounty =
                      { pos2.toBounty with unpaidScaled := pos2.unpaidScaled.toNat - fraction.toNat } := by
                    simp [PositionW.toBounty, hunp'.2]; rfl
                  rw [this, hp2_eq, hfrac_val, hp2_st, hp2_unp]
          · rename_i hrem
            simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hrem' : ¬ ((settleOne b.toBounty pos.toBounty).1.totalStaked - amount.toNat > 0) := by
              have : b2.toBounty.totalStaked =
                  (settleOne b.toBounty pos.toBounty).1.totalStaked - amount.toNat :=
                congrArg Barn.totalStaked hb2_eq
              rw [← this]; exact hrem
            refine ⟨hpos, hle, ?_⟩
            unfold unstakeOne
            simp only [hrem', ↓reduceIte]
            exact Prod.ext hb2_eq hp2_eq

-- Master specification summarizing fixed-width soundness, overflow-freedom, and legitimate rejects.

def FixedTarget : Prop :=
  -- 1. General soundness: every successful checked operation agrees with Bounty.
  (∀ s active v, vestedW s active = some v → v.toNat = vested s.toBounty active.toNat) ∧
  (∀ acc carry totalStaked scaled acc' carry',
    distributeIndexW acc carry totalStaked scaled = some (acc', carry') →
    0 < totalStaked.toNat ∧
    (acc'.toNat, carry'.toNat) =
      distributeIndex acc.toNat carry.toNat totalStaked.toNat scaled.toNat) ∧
  (∀ b scaled b', distributeW b scaled = some b' → b'.toBounty = distribute b.toBounty scaled.toNat) ∧
  (∀ b now b', advanceToW b now = some b' → b'.toBounty = advanceTo b.toBounty now.toNat) ∧
  (∀ b fee b' sh wf, creditFeeW b fee = some (b', (sh, wf)) →
    (b'.toBounty, (sh.toNat, wf.toNat)) = creditFee b.toBounty fee.toNat) ∧
  (∀ b pos b' pos', settleOneW b pos = some (b', pos') →
    (b'.toBounty, pos'.toBounty) = settleOne b.toBounty pos.toBounty) ∧
  (∀ b pos amount b' pos', stakeOneW b pos amount = some (b', pos') →
    0 < amount.toNat ∧
    (b'.toBounty, pos'.toBounty) = stakeOne b.toBounty pos.toBounty amount.toNat) ∧
  (∀ b pos amount b' pos', unstakeOneW b pos amount = some (b', pos') →
    0 < amount.toNat ∧ amount.toNat ≤ pos.staked.toNat ∧
    (b'.toBounty, pos'.toBounty) = unstakeOne b.toBounty pos.toBounty amount.toNat) ∧
  (∀ b pos b' pos' due, claimOneW b pos = some (b', pos', due) →
    (b'.toBounty, pos'.toBounty, due.toNat) = claimOne b.toBounty pos.toBounty) ∧
  -- 2. Proven absence of overflow where justified.
  (∀ s active, s.start.toNat ≤ active.toNat →
    s.budget.toNat * Nat.min (active.toNat - s.start.toNat) window < u128Limit ∧
    ∃ v, vestedW s active = some v ∧ v.toNat = vested s.toBounty active.toNat) ∧
  (∀ delta carry : U64, delta.toNat * scale + carry.toNat < u128Limit) ∧
  (∀ acc carry totalStaked scaled,
    0 < totalStaked.toNat →
    scaled.toNat + carry.toNat < u128Limit →
    acc.toNat + (scaled.toNat + carry.toNat) / totalStaked.toNat < u128Limit →
    ∃ acc' carry',
      distributeIndexW acc carry totalStaked scaled = some (acc', carry') ∧
      (acc'.toNat, carry'.toNat) =
        distributeIndex acc.toNat carry.toNat totalStaked.toNat scaled.toNat) ∧
  (∀ b now, BarnValid b.toBounty → b.last.toNat ≤ now.toNat →
    (advanceTo b.toBounty now.toNat).accPerShare < u128Limit →
    ∃ b', advanceToW b now = some b' ∧ b'.toBounty = advanceTo b.toBounty now.toNat) ∧
  (∀ b fee, BarnValid b.toBounty →
    b.totalRewards.toNat + barnFee b.totalStaked.toNat fee.toNat < u64Limit →
    ∃ b' sh wf, creditFeeW b fee = some (b', (sh, wf)) ∧
      (b'.toBounty, (sh.toNat, wf.toNat)) = creditFee b.toBounty fee.toNat) ∧
  (∀ sys b pos, SystemInvariant sys → b.toBounty = sys.barn → pos.toBounty ∈ sys.positions →
    (b.accPerShare.toNat - pos.checkpoint.toNat) * pos.staked.toNat < u128Limit ∧
    (∃ b' pos', settleOneW b pos = some (b', pos') ∧
      (b'.toBounty, pos'.toBounty) = settleOne b.toBounty pos.toBounty) ∧
    (∃ b' pos' due, claimOneW b pos = some (b', pos', due) ∧
      (b'.toBounty, pos'.toBounty, due.toNat) = claimOne b.toBounty pos.toBounty)) ∧
  -- 3. Legitimate overflow/underflow/precondition rejects.
  (∀ s active, active.toNat < s.start.toNat → vestedW s active = none) ∧
  (∀ acc carry totalStaked scaled,
    totalStaked.toNat = 0 ∨
    u128Limit ≤ scaled.toNat + carry.toNat ∨
    (0 < totalStaked.toNat ∧
      u128Limit ≤ acc.toNat + (scaled.toNat + carry.toNat) / totalStaked.toNat) →
    distributeIndexW acc carry totalStaked scaled = none) ∧
  (∀ b now, now.toNat < b.last.toNat → advanceToW b now = none) ∧
  (∀ b fee, 0 < b.totalStaked.toNat → 0 < fee.toNat / 2 →
    u64Limit ≤ b.totalRewards.toNat + fee.toNat / 2 →
    creditFeeW b fee = none) ∧
  (∀ b pos, pos.checkpoint.toNat ≤ b.accPerShare.toNat →
    u128Limit ≤ (b.accPerShare.toNat - pos.checkpoint.toNat) * pos.staked.toNat →
    settleOneW b pos = none) ∧
  (∀ b pos b1 pos1, settleOneW b pos = some (b1, pos1) →
    u64Limit ≤ pos1.unpaidScaled.toNat / scale →
    claimOneW b pos = none)

theorem target : FixedTarget := by
  refine ⟨vestedW_sound, distributeIndexW_sound, distributeW_sound, advanceToW_sound,
          creditFeeW_sound, settleOneW_sound, stakeOneW_sound, unstakeOneW_sound, claimOneW_sound,
          ?_, delta_mul_scale_add_carry_lt_u128, distributeIndexW_complete,
          advanceToW_complete, creditFeeW_complete, ?_,
          vestedW_reject_lt, ?_, advanceToW_reject_lt, creditFeeW_reject_overflow,
          settleOneW_reject_credit_overflow, claimOneW_reject_due_overflow⟩
  · intro s active hle
    exact ⟨budget_mul_elapsed_lt_u128 s.budget.toNat _ s.budget.isLt (Nat.min_le_right _ _),
           vestedW_complete s active hle⟩
  · intro sys b pos hinv hb hpos
    obtain ⟨hcred, b', pos', hset_eq, hset_val, _⟩ :=
      settleOneW_complete_of_inv hinv b pos hb hpos
    exact ⟨hcred, ⟨b', pos', hset_eq, hset_val⟩,
           claimOneW_complete_of_inv hinv b pos hb hpos⟩
  · intro acc carry totalStaked scaled h
    rcases h with h0 | hnum | ⟨hT, hacc⟩
    · exact distributeIndexW_reject_zero acc carry totalStaked scaled h0
    · exact distributeIndexW_reject_num_overflow acc carry totalStaked scaled hnum
    · exact distributeIndexW_reject_acc_overflow acc carry totalStaked scaled hT hacc

end Fixed

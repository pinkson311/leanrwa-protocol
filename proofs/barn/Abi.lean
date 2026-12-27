import Std
import Bounty

namespace Abi
open Bounty

-- Exact v3 Barn & v2 BarnPosition layout constants matching barn.rs.
def poolCount : Nat := 8
def barnTag : UInt8 := 3
def barnPosTag : UInt8 := 2
def historyOffset : Nat := 25 + poolCount * 72
def snapshotSize : Nat := 8 + poolCount * 16
def barnLen : Nat := historyOffset + 8 * snapshotSize
def barnPosLen : Nat := 9 + poolCount * 32

def u64Bound : Nat := 2 ^ 64
def u128Bound : Nat := 2 ^ 128

-- Little-endian byte encoding and decoding on functional byte buffers.
private theorem uint8_toNat_lt (b : UInt8) : b.toNat < 256 := b.toBitVec.isLt

private theorem uint8_toNat_ofNat {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b :=
  UInt8.ofNat_toNat

def leByte (val k : Nat) : UInt8 :=
  UInt8.ofNat ((val / 256 ^ k) % 256)

def decodeLE : Nat → (Nat → UInt8) → Nat → Nat
  | 0, _, _ => 0
  | w + 1, buf, off => (buf off).toNat + 256 * decodeLE w buf (off + 1)

def readU64 (buf : Nat → UInt8) (off : Nat) : Nat := decodeLE 8 buf off
def readU128 (buf : Nat → UInt8) (off : Nat) : Nat := decodeLE 16 buf off

private theorem pow256_succ (w : Nat) : 256 ^ (w + 1) = 256 * 256 ^ w := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem decodeLE_lt (w : Nat) (buf : Nat → UInt8) (off : Nat) :
    decodeLE w buf off < 256 ^ w := by
  induction w generalizing off with
  | zero => simp [decodeLE]
  | succ w ih =>
    simp only [decodeLE, pow256_succ]
    have hb := uint8_toNat_lt (buf off)
    have hr := ih (off + 1)
    omega

theorem decodeLE_congr (w : Nat) {buf₁ buf₂ : Nat → UInt8} (off : Nat)
    (h : ∀ k < w, buf₁ (off + k) = buf₂ (off + k)) :
    decodeLE w buf₁ off = decodeLE w buf₂ off := by
  induction w generalizing off with
  | zero => rfl
  | succ w ih =>
    simp only [decodeLE]
    have h0 : buf₁ off = buf₂ off := by simpa using h 0 (Nat.zero_lt_succ w)
    have hrest : decodeLE w buf₁ (off + 1) = decodeLE w buf₂ (off + 1) :=
      ih (off + 1) (fun k hk => by
        have := h (k + 1) (Nat.succ_lt_succ hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
    rw [h0, hrest]

theorem decodeLE_leByte (w : Nat) (buf : Nat → UInt8) (off val : Nat)
    (hval : val < 256 ^ w) (hbuf : ∀ k < w, buf (off + k) = leByte val k) :
    decodeLE w buf off = val := by
  induction w generalizing off val with
  | zero =>
    simp only [Nat.pow_zero] at hval
    simp [decodeLE]; omega
  | succ w ih =>
    simp only [decodeLE]
    have h0 : (buf off).toNat = val % 256 := by
      have hb := hbuf 0 (Nat.zero_lt_succ w)
      simp only [Nat.add_zero, leByte, Nat.pow_zero, Nat.div_one] at hb
      rw [hb, uint8_toNat_ofNat (Nat.mod_lt val (by decide))]
    have hlt : val / 256 < 256 ^ w := by
      rw [pow256_succ] at hval
      exact Nat.div_lt_of_lt_mul hval
    have hrest : decodeLE w buf (off + 1) = val / 256 :=
      ih (off + 1) (val / 256) hlt (fun k hk => by
        have hb := hbuf (k + 1) (Nat.succ_lt_succ hk)
        have hoff : off + (k + 1) = off + 1 + k := by omega
        rw [← hoff, hb]
        simp only [leByte, pow256_succ, Nat.div_div_eq_div_mul])
    rw [h0, hrest]
    exact Nat.mod_add_div val 256

theorem leByte_decodeLE (w : Nat) (buf : Nat → UInt8) (off k : Nat) (hk : k < w) :
    leByte (decodeLE w buf off) k = buf (off + k) := by
  induction w generalizing off k with
  | zero => omega
  | succ w ih =>
    cases k with
    | zero =>
      simp only [decodeLE, leByte, Nat.pow_zero, Nat.div_one, Nat.add_zero]
      have hb := uint8_toNat_lt (buf off)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, uint8_ofNat_toNat]
    | succ k =>
      have hk' : k < w := Nat.lt_of_succ_lt_succ hk
      simp only [decodeLE, leByte]
      have hdiv : ((buf off).toNat + 256 * decodeLE w buf (off + 1)) / 256 ^ (k + 1) =
          decodeLE w buf (off + 1) / 256 ^ k := by
        rw [pow256_succ, ← Nat.div_div_eq_div_mul]
        have hb := uint8_toNat_lt (buf off)
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hb, Nat.zero_add]
      rw [hdiv]
      have hoff : off + (k + 1) = off + 1 + k := by omega
      rw [hoff]
      exact ih (off + 1) k hk'

theorem u64_pow : 256 ^ 8 = u64Bound := by decide
theorem u128_pow : 256 ^ 16 = u128Bound := by decide

private theorem readU64_lt (buf : Nat → UInt8) (off : Nat) : readU64 buf off < u64Bound := by
  rw [← u64_pow]; exact decodeLE_lt 8 buf off

private theorem readU128_lt (buf : Nat → UInt8) (off : Nat) : readU128 buf off < u128Bound := by
  rw [← u128_pow]; exact decodeLE_lt 16 buf off

private theorem readU64_leByte (buf : Nat → UInt8) (off val : Nat)
    (hval : val < u64Bound) (hbuf : ∀ k < 8, buf (off + k) = leByte val k) :
    readU64 buf off = val :=
  decodeLE_leByte 8 buf off val (by rw [u64_pow]; exact hval) hbuf

private theorem readU128_leByte (buf : Nat → UInt8) (off val : Nat)
    (hval : val < u128Bound) (hbuf : ∀ k < 16, buf (off + k) = leByte val k) :
    readU128 buf off = val :=
  decodeLE_leByte 16 buf off val (by rw [u128_pow]; exact hval) hbuf

private theorem readU64_congr {buf₁ buf₂ : Nat → UInt8} (off : Nat)
    (h : ∀ k < 8, buf₁ (off + k) = buf₂ (off + k)) : readU64 buf₁ off = readU64 buf₂ off :=
  decodeLE_congr 8 off h

private theorem readU128_congr {buf₁ buf₂ : Nat → UInt8} (off : Nat)
    (h : ∀ k < 16, buf₁ (off + k) = buf₂ (off + k)) : readU128 buf₁ off = readU128 buf₂ off :=
  decodeLE_congr 16 off h

private theorem leByte_readU64 (buf : Nat → UInt8) (off k : Nat) (hk : k < 8) :
    leByte (readU64 buf off) k = buf (off + k) :=
  leByte_decodeLE 8 buf off k hk

private theorem leByte_readU128 (buf : Nat → UInt8) (off k : Nat) (hk : k < 16) :
    leByte (readU128 buf off) k = buf (off + k) :=
  leByte_decodeLE 16 buf off k hk

-- Field offsets, sizes, and range disjointness helpers.
def Disjoint (off₁ len₁ off₂ len₂ : Nat) : Prop :=
  off₁ + len₁ ≤ off₂ ∨ off₂ + len₂ ≤ off₁

def InBounds (off len total : Nat) : Prop :=
  off + len ≤ total

def posCheckpointOffset (i : Fin 8) : Nat := 9 + 16 * i.val
def posUnpaidOffset (i : Fin 8) : Nat := 137 + 16 * i.val
def mintOffset (i : Fin 8) : Nat := 25 + i.val * 72
def snapshotOffset (slot : Fin 8) : Nat := historyOffset + slot.val * snapshotSize
def snapshotAccOffset (slot i : Fin 8) : Nat := snapshotOffset slot + 8 + 16 * i.val
def snapshotSlot (d : Nat) : Fin 8 := ⟨d % 8, Nat.mod_lt d (by decide)⟩

-- v2 BarnPosition model and functional codec.
structure PosState where
  staked : Nat
  checkpoints : Fin 8 → Nat
  unpaidScaled : Fin 8 → Nat

private theorem PosState.ext {a b : PosState}
    (h1 : a.staked = b.staked)
    (h2 : ∀ i, a.checkpoints i = b.checkpoints i)
    (h3 : ∀ i, a.unpaidScaled i = b.unpaidScaled i) : a = b := by
  cases a; cases b
  simp only [PosState.mk.injEq]
  exact ⟨h1, funext h2, funext h3⟩

def PosState.toBounty (p : PosState) (i : Fin 8) : Bounty.Position :=
  ⟨p.staked, p.checkpoints i, p.unpaidScaled i⟩

def PosBounded (p : PosState) : Prop :=
  p.staked < u64Bound ∧
  (∀ i : Fin 8, p.checkpoints i < u128Bound) ∧
  (∀ i : Fin 8, p.unpaidScaled i < u128Bound)

def packPos (pos : PosState) (k : Nat) : UInt8 :=
  if k = 0 then barnPosTag
  else if k < 9 then leByte pos.staked (k - 1)
  else if _ : k < 137 then
    leByte (pos.checkpoints ⟨(k - 9) / 16, by omega⟩) ((k - 9) % 16)
  else if _ : k < barnPosLen then
    leByte (pos.unpaidScaled ⟨(k - 137) / 16, by unfold barnPosLen poolCount at *; omega⟩)
      ((k - 137) % 16)
  else 0

def unpackPos (len : Nat) (buf : Nat → UInt8) : Option PosState :=
  if len ≠ barnPosLen ∨ buf 0 ≠ barnPosTag then none
  else
    some {
      staked := readU64 buf 1
      checkpoints := fun i => readU128 buf (posCheckpointOffset i)
      unpaidScaled := fun i => readU128 buf (posUnpaidOffset i)
    }

private theorem packPos_tag (pos : PosState) : packPos pos 0 = barnPosTag := rfl

private theorem packPos_staked (pos : PosState) {j : Nat} (hj : j < 8) :
    packPos pos (1 + j) = leByte pos.staked j := by
  unfold packPos
  have h2 : 1 + j < 9 := by omega
  simp [h2]

private theorem packPos_checkpoint (pos : PosState) (i : Fin 8) {j : Nat} (hj : j < 16) :
    packPos pos (posCheckpointOffset i + j) = leByte (pos.checkpoints i) j := by
  unfold packPos posCheckpointOffset
  have hi := i.isLt
  have h1 : 9 + 16 * i.val + j ≠ 0 := by omega
  have h2 : ¬ (9 + 16 * i.val + j < 9) := by omega
  have h3 : 9 + 16 * i.val + j < 137 := by omega
  have hdiv : (9 + 16 * i.val + j - 9) / 16 = i.val := by omega
  have hmod : (9 + 16 * i.val + j - 9) % 16 = j := by omega
  rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
  have hfin : (⟨(9 + 16 * i.val + j - 9) / 16, by omega⟩ : Fin 8) = i := Fin.ext hdiv
  rw [hfin, hmod]

private theorem packPos_unpaid (pos : PosState) (i : Fin 8) {j : Nat} (hj : j < 16) :
    packPos pos (posUnpaidOffset i + j) = leByte (pos.unpaidScaled i) j := by
  unfold packPos posUnpaidOffset
  have hi := i.isLt
  have h1 : 137 + 16 * i.val + j ≠ 0 := by omega
  have h2 : ¬ (137 + 16 * i.val + j < 9) := by omega
  have h3 : ¬ (137 + 16 * i.val + j < 137) := by omega
  have h4 : 137 + 16 * i.val + j < barnPosLen := by unfold barnPosLen poolCount; omega
  have hdiv : (137 + 16 * i.val + j - 137) / 16 = i.val := by omega
  have hmod : (137 + 16 * i.val + j - 137) % 16 = j := by omega
  rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
  have hfin : (⟨(137 + 16 * i.val + j - 137) / 16, by unfold barnPosLen poolCount at *; omega⟩ : Fin 8) = i :=
    Fin.ext hdiv
  rw [hfin, hmod]

-- v3 Barn & 8 UTC daily snapshots model and functional codecs.
structure BarnState where
  totalStaked : Nat
  last : Nat
  active : Nat
  accPerShare : Fin 8 → Nat
  totalRewards : Fin 8 → Nat
  totalClaimed : Fin 8 → Nat
  carry : Fin 8 → Nat
  streams : Fin 8 → Bounty.Stream

private theorem BarnState.ext {a b : BarnState}
    (h1 : a.totalStaked = b.totalStaked)
    (h2 : a.last = b.last)
    (h3 : a.active = b.active)
    (h4 : ∀ i, a.accPerShare i = b.accPerShare i)
    (h5 : ∀ i, a.totalRewards i = b.totalRewards i)
    (h6 : ∀ i, a.totalClaimed i = b.totalClaimed i)
    (h7 : ∀ i, a.carry i = b.carry i)
    (h8 : ∀ i, (a.streams i).start = (b.streams i).start)
    (h9 : ∀ i, (a.streams i).budget = (b.streams i).budget)
    (h10 : ∀ i, (a.streams i).released = (b.streams i).released)
    (h11 : ∀ i, (a.streams i).pending = (b.streams i).pending) : a = b := by
  cases a with
  | mk ts1 la1 ac1 acc1 rew1 clm1 car1 st1 =>
    cases b with
    | mk ts2 la2 ac2 acc2 rew2 clm2 car2 st2 =>
      simp only [BarnState.mk.injEq]
      refine ⟨h1, h2, h3, funext h4, funext h5, funext h6, funext h7, funext (fun i => ?_)⟩
      have hs := h8 i; have hb := h9 i; have hr := h10 i; have hp := h11 i
      cases hsi1 : st1 i
      cases hsi2 : st2 i
      simp only [hsi1, hsi2] at hs hb hr hp
      simp [hs, hb, hr, hp]

def BarnState.toBounty (b : BarnState) (i : Fin 8) : Bounty.Barn :=
  ⟨b.totalStaked, b.last, b.active, b.accPerShare i, b.totalRewards i, b.totalClaimed i,
   b.carry i, b.streams i⟩

def BarnBounded (b : BarnState) : Prop :=
  b.totalStaked < u64Bound ∧
  b.last < u64Bound ∧
  b.active < u64Bound ∧
  (∀ i : Fin 8, b.accPerShare i < u128Bound) ∧
  (∀ i : Fin 8, b.totalRewards i < u64Bound) ∧
  (∀ i : Fin 8, b.totalClaimed i < u64Bound) ∧
  (∀ i : Fin 8, b.carry i < u64Bound) ∧
  (∀ i : Fin 8, (b.streams i).start < u64Bound) ∧
  (∀ i : Fin 8, (b.streams i).budget < u64Bound) ∧
  (∀ i : Fin 8, (b.streams i).released < u64Bound) ∧
  (∀ i : Fin 8, (b.streams i).pending < u64Bound)

def BarnUnpackValid (startCap : Nat) (b : BarnState) : Prop :=
  b.totalStaked ≤ startCap ∧
  b.active ≤ b.last ∧
  ∀ i : Fin 8,
    (b.streams i).start ≤ b.active ∧
    b.totalClaimed i ≤ b.totalRewards i ∧
    (b.streams i).budget + (b.streams i).pending ≤ b.totalRewards i ∧
    (b.streams i).released = Bounty.vested (b.streams i) b.active ∧
    ((b.streams i).budget = (b.streams i).released → (b.streams i).pending = 0) ∧
    b.carry i < Nat.max b.totalStaked 1

instance instDecidableBarnUnpackValid (startCap : Nat) (b : BarnState) :
    Decidable (BarnUnpackValid startCap b) := by
  unfold BarnUnpackValid
  infer_instance

def packBarn (b : BarnState) (prev : Nat → UInt8) (k : Nat) : UInt8 :=
  if k = 0 then barnTag
  else if k < 9 then leByte b.totalStaked (k - 1)
  else if k < 17 then leByte b.last (k - 9)
  else if k < 25 then leByte b.active (k - 17)
  else if _ : k < historyOffset then
    let i : Fin 8 := ⟨(k - 25) / 72, by unfold historyOffset poolCount at *; omega⟩
    let r := (k - 25) % 72
    if r < 16 then leByte (b.accPerShare i) r
    else if r < 24 then leByte (b.totalRewards i) (r - 16)
    else if r < 32 then leByte (b.totalClaimed i) (r - 24)
    else if r < 40 then leByte (b.carry i) (r - 32)
    else if r < 48 then leByte (b.streams i).start (r - 40)
    else if r < 56 then leByte (b.streams i).budget (r - 48)
    else if r < 64 then leByte (b.streams i).released (r - 56)
    else leByte (b.streams i).pending (r - 64)
  else prev k

def unpackBarnRaw (buf : Nat → UInt8) : BarnState where
  totalStaked := readU64 buf 1
  last := readU64 buf 9
  active := readU64 buf 17
  accPerShare := fun i => readU128 buf (mintOffset i)
  totalRewards := fun i => readU64 buf (mintOffset i + 16)
  totalClaimed := fun i => readU64 buf (mintOffset i + 24)
  carry := fun i => readU64 buf (mintOffset i + 32)
  streams := fun i =>
    { start := readU64 buf (mintOffset i + 40)
      budget := readU64 buf (mintOffset i + 48)
      released := readU64 buf (mintOffset i + 56)
      pending := readU64 buf (mintOffset i + 64) }

def unpackBarn (startCap len : Nat) (buf : Nat → UInt8) : Option BarnState :=
  if len ≠ barnLen ∨ buf 0 ≠ barnTag then none
  else
    let b := unpackBarnRaw buf
    if BarnUnpackValid startCap b then some b else none

structure Snapshot where
  day : Nat
  accPerShare : Fin 8 → Nat

private theorem Snapshot.ext {a b : Snapshot}
    (h1 : a.day = b.day)
    (h2 : ∀ i, a.accPerShare i = b.accPerShare i) : a = b := by
  cases a; cases b
  simp only [Snapshot.mk.injEq]
  exact ⟨h1, funext h2⟩

def SnapshotBounded (s : Snapshot) : Prop :=
  s.day < u64Bound ∧ ∀ i : Fin 8, s.accPerShare i < u128Bound

def readSnapshot (buf : Nat → UInt8) (slot : Fin 8) : Snapshot where
  day := readU64 buf (snapshotOffset slot)
  accPerShare := fun i => readU128 buf (snapshotAccOffset slot i)

def writeSnapshot (slot : Fin 8) (snap : Snapshot) (buf : Nat → UInt8) (k : Nat) : UInt8 :=
  if _ : snapshotOffset slot ≤ k ∧ k < snapshotOffset slot + snapshotSize then
    let r := k - snapshotOffset slot
    if r < 8 then leByte snap.day r
    else
      let i : Fin 8 := ⟨(r - 8) / 16, by dsimp only [r]; unfold snapshotSize poolCount at *; omega⟩
      leByte (snap.accPerShare i) ((r - 8) % 16)
  else buf k

def writeDaySnapshot (d : Nat) (acc : Fin 8 → Nat) (buf : Nat → UInt8) : Nat → UInt8 :=
  writeSnapshot (snapshotSlot d) ⟨d, acc⟩ buf

def packBarnWithSnapshots (b : BarnState) (snaps : Fin 8 → Snapshot) (k : Nat) : UInt8 :=
  if k < historyOffset then packBarn b (fun _ => 0) k
  else if _ : k < barnLen then
    let slot : Fin 8 := ⟨(k - historyOffset) / snapshotSize, by
      unfold barnLen historyOffset snapshotSize poolCount at *; omega⟩
    let r := (k - historyOffset) % snapshotSize
    if r < 8 then leByte (snaps slot).day r
    else
      let i : Fin 8 := ⟨(r - 8) / 16, by
        dsimp only [r]; unfold snapshotSize poolCount; omega⟩
      leByte ((snaps slot).accPerShare i) ((r - 8) % 16)
  else 0

-- Readback lemmas for packBarn and writeSnapshot.
private theorem packBarn_tag (b : BarnState) (prev : Nat → UInt8) :
    packBarn b prev 0 = barnTag := rfl

private theorem packBarn_totalStaked (b : BarnState) (prev : Nat → UInt8) {j : Nat} (hj : j < 8) :
    packBarn b prev (1 + j) = leByte b.totalStaked j := by
  unfold packBarn
  have h2 : 1 + j < 9 := by omega
  simp [h2]

private theorem packBarn_last (b : BarnState) (prev : Nat → UInt8) {j : Nat} (hj : j < 8) :
    packBarn b prev (9 + j) = leByte b.last j := by
  unfold packBarn
  have h2 : ¬ (9 + j < 9) := by omega
  have h3 : 9 + j < 17 := by omega
  simp [h2, h3]

private theorem packBarn_active (b : BarnState) (prev : Nat → UInt8) {j : Nat} (hj : j < 8) :
    packBarn b prev (17 + j) = leByte b.active j := by
  unfold packBarn
  have h2 : ¬ (17 + j < 9) := by omega
  have h3 : ¬ (17 + j < 17) := by omega
  have h4 : 17 + j < 25 := by omega
  simp [h2, h3, h4]

private theorem packBarn_mint (b : BarnState) (prev : Nat → UInt8) (i : Fin 8) {r : Nat} (hr : r < 72) :
    packBarn b prev (mintOffset i + r) =
      if r < 16 then leByte (b.accPerShare i) r
      else if r < 24 then leByte (b.totalRewards i) (r - 16)
      else if r < 32 then leByte (b.totalClaimed i) (r - 24)
      else if r < 40 then leByte (b.carry i) (r - 32)
      else if r < 48 then leByte (b.streams i).start (r - 40)
      else if r < 56 then leByte (b.streams i).budget (r - 48)
      else if r < 64 then leByte (b.streams i).released (r - 56)
      else leByte (b.streams i).pending (r - 64) := by
  unfold packBarn mintOffset
  have hi := i.isLt
  have h1 : 25 + i.val * 72 + r ≠ 0 := by omega
  have h2 : ¬ (25 + i.val * 72 + r < 9) := by omega
  have h3 : ¬ (25 + i.val * 72 + r < 17) := by omega
  have h4 : ¬ (25 + i.val * 72 + r < 25) := by omega
  have h5 : 25 + i.val * 72 + r < historyOffset := by unfold historyOffset poolCount; omega
  have hdiv : (25 + i.val * 72 + r - 25) / 72 = i.val := by omega
  have hmod : (25 + i.val * 72 + r - 25) % 72 = r := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, dite_eq_left h5]
  dsimp only
  have hfin : (⟨(25 + i.val * 72 + r - 25) / 72, by unfold historyOffset poolCount at *; omega⟩ : Fin 8) = i :=
    Fin.ext hdiv
  rw [hfin, hmod]

private theorem packBarn_preserves_history (b : BarnState) (prev : Nat → UInt8)
    {k : Nat} (hk : historyOffset ≤ k) :
    packBarn b prev k = prev k := by
  unfold packBarn
  have h1 : k ≠ 0 := by unfold historyOffset poolCount at hk; omega
  have h2 : ¬ (k < 9) := by unfold historyOffset poolCount at hk; omega
  have h3 : ¬ (k < 17) := by unfold historyOffset poolCount at hk; omega
  have h4 : ¬ (k < 25) := by unfold historyOffset poolCount at hk; omega
  have h5 : ¬ (k < historyOffset) := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, dite_eq_right h5]

private theorem writeSnapshot_day (slot : Fin 8) (snap : Snapshot) (buf : Nat → UInt8)
    {j : Nat} (hj : j < 8) :
    writeSnapshot slot snap buf (snapshotOffset slot + j) = leByte snap.day j := by
  unfold writeSnapshot
  have h1 : snapshotOffset slot ≤ snapshotOffset slot + j ∧
      snapshotOffset slot + j < snapshotOffset slot + snapshotSize := by
    unfold snapshotSize poolCount; omega
  rw [dite_eq_left h1]
  dsimp only
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem writeSnapshot_acc (slot i : Fin 8) (snap : Snapshot) (buf : Nat → UInt8)
    {j : Nat} (hj : j < 16) :
    writeSnapshot slot snap buf (snapshotAccOffset slot i + j) = leByte (snap.accPerShare i) j := by
  unfold writeSnapshot snapshotAccOffset
  have hi := i.isLt
  have h1 : snapshotOffset slot ≤ snapshotOffset slot + 8 + 16 * i.val + j ∧
      snapshotOffset slot + 8 + 16 * i.val + j < snapshotOffset slot + snapshotSize := by
    unfold snapshotSize poolCount; omega
  rw [dite_eq_left h1]
  dsimp only
  rw [ite_eq_right (by omega)]
  have hfin : (⟨(snapshotOffset slot + 8 + 16 * i.val + j - snapshotOffset slot - 8) / 16,
      by unfold snapshotSize poolCount at *; omega⟩ : Fin 8) = i := Fin.ext (by dsimp only; omega)
  have hmod : (snapshotOffset slot + 8 + 16 * i.val + j - snapshotOffset slot - 8) % 16 = j := by
    omega
  rw [hfin, hmod]

private theorem writeSnapshot_outside (slot : Fin 8) (snap : Snapshot) (buf : Nat → UInt8)
    {k : Nat} (hk : k < snapshotOffset slot ∨ snapshotOffset slot + snapshotSize ≤ k) :
    writeSnapshot slot snap buf k = buf k := by
  unfold writeSnapshot
  have h : ¬ (snapshotOffset slot ≤ k ∧ k < snapshotOffset slot + snapshotSize) := by omega
  rw [dite_eq_right h]

private theorem packBarnWithSnapshots_lt_history (b : BarnState) (snaps : Fin 8 → Snapshot)
    {k : Nat} (hk : k < historyOffset) :
    packBarnWithSnapshots b snaps k = packBarn b (fun _ => 0) k := by
  unfold packBarnWithSnapshots
  rw [ite_eq_left hk]

private theorem packBarnWithSnapshots_day (b : BarnState) (snaps : Fin 8 → Snapshot)
    (slot : Fin 8) {j : Nat} (hj : j < 8) :
    packBarnWithSnapshots b snaps (snapshotOffset slot + j) = leByte (snaps slot).day j := by
  unfold packBarnWithSnapshots snapshotOffset
  have hs := slot.isLt
  have h1 : ¬ (historyOffset + slot.val * snapshotSize + j < historyOffset) := by omega
  have h2 : historyOffset + slot.val * snapshotSize + j < barnLen := by
    unfold barnLen historyOffset snapshotSize poolCount; omega
  rw [ite_eq_right h1, dite_eq_left h2]
  dsimp only
  rw [ite_eq_left (by unfold snapshotSize poolCount; omega)]
  have hfin : (⟨(historyOffset + slot.val * snapshotSize + j - historyOffset) / snapshotSize, by
    unfold barnLen historyOffset snapshotSize poolCount at *; omega⟩ : Fin 8) = slot :=
    Fin.ext (by dsimp only; unfold snapshotSize poolCount; omega)
  have hmod : (historyOffset + slot.val * snapshotSize + j - historyOffset) % snapshotSize = j := by
    unfold snapshotSize poolCount; omega
  rw [hfin, hmod]

private theorem packBarnWithSnapshots_acc (b : BarnState) (snaps : Fin 8 → Snapshot)
    (slot i : Fin 8) {j : Nat} (hj : j < 16) :
    packBarnWithSnapshots b snaps (snapshotAccOffset slot i + j) = leByte ((snaps slot).accPerShare i) j := by
  unfold packBarnWithSnapshots snapshotAccOffset snapshotOffset
  have hs := slot.isLt
  have hi := i.isLt
  have h1 : ¬ (historyOffset + slot.val * snapshotSize + 8 + 16 * i.val + j < historyOffset) := by omega
  have h2 : historyOffset + slot.val * snapshotSize + 8 + 16 * i.val + j < barnLen := by
    unfold barnLen historyOffset snapshotSize poolCount; omega
  have hsub : historyOffset + slot.val * snapshotSize + 8 + 16 * i.val + j - historyOffset =
      slot.val * 136 + 8 + 16 * i.val + j := by
    unfold snapshotSize poolCount; omega
  have hmod1 : (historyOffset + slot.val * snapshotSize + 8 + 16 * i.val + j - historyOffset) % snapshotSize =
      8 + 16 * i.val + j := by
    rw [hsub]; unfold snapshotSize poolCount; omega
  rw [ite_eq_right h1, dite_eq_left h2]
  dsimp only
  rw [ite_eq_right (by rw [hmod1]; omega)]
  have hfin : (⟨(historyOffset + slot.val * snapshotSize + 8 + 16 * i.val + j - historyOffset) / snapshotSize, by
    unfold barnLen historyOffset snapshotSize poolCount at *; omega⟩ : Fin 8) = slot :=
    Fin.ext (by dsimp only; rw [hsub]; unfold snapshotSize poolCount; omega)
  have hfin2 : (⟨((historyOffset + slot.val * snapshotSize + 8 + 16 * i.val + j - historyOffset) % snapshotSize - 8) / 16, by
    unfold snapshotSize poolCount; omega⟩ : Fin 8) = i :=
    Fin.ext (by dsimp only; rw [hmod1]; omega)
  have hmod2 : ((historyOffset + slot.val * snapshotSize + 8 + 16 * i.val + j - historyOffset) % snapshotSize - 8) % 16 = j := by
    rw [hmod1]; omega
  rw [hfin, hfin2, hmod2]

-- Specification propositions.
def LittleEndianSpec : Prop :=
  (∀ w buf off, decodeLE w buf off < 256 ^ w) ∧
  (∀ w buf off val, val < 256 ^ w →
    (∀ k < w, buf (off + k) = leByte val k) → decodeLE w buf off = val) ∧
  (∀ w buf off k, k < w → leByte (decodeLE w buf off) k = buf (off + k)) ∧
  (∀ buf off val, val < u64Bound →
    (∀ k < 8, buf (off + k) = leByte val k) → readU64 buf off = val) ∧
  (∀ buf off val, val < u128Bound →
    (∀ k < 16, buf (off + k) = leByte val k) → readU128 buf off = val)

def OffsetsAndSizes : Prop :=
  (historyOffset = 601 ∧ snapshotSize = 136 ∧ barnLen = 1689 ∧ barnPosLen = 265) ∧
  (InBounds 0 1 barnPosLen ∧ InBounds 1 8 barnPosLen ∧ Disjoint 0 1 1 8 ∧
   (∀ i : Fin 8, InBounds (posCheckpointOffset i) 16 barnPosLen ∧
     InBounds (posUnpaidOffset i) 16 barnPosLen ∧
     Disjoint 0 1 (posCheckpointOffset i) 16 ∧ Disjoint 1 8 (posCheckpointOffset i) 16 ∧
     Disjoint 0 1 (posUnpaidOffset i) 16 ∧ Disjoint 1 8 (posUnpaidOffset i) 16) ∧
   (∀ i j : Fin 8, Disjoint (posCheckpointOffset i) 16 (posUnpaidOffset j) 16) ∧
   (∀ i j : Fin 8, i ≠ j →
     Disjoint (posCheckpointOffset i) 16 (posCheckpointOffset j) 16 ∧
     Disjoint (posUnpaidOffset i) 16 (posUnpaidOffset j) 16)) ∧
  (InBounds 0 1 historyOffset ∧ InBounds 1 8 historyOffset ∧
   InBounds 9 8 historyOffset ∧ InBounds 17 8 historyOffset ∧
   Disjoint 0 1 1 8 ∧ Disjoint 1 8 9 8 ∧ Disjoint 9 8 17 8 ∧
   (∀ i : Fin 8, InBounds (mintOffset i) 72 historyOffset ∧ Disjoint 0 25 (mintOffset i) 72 ∧
     Disjoint (mintOffset i) 16 (mintOffset i + 16) 8 ∧
     Disjoint (mintOffset i + 16) 8 (mintOffset i + 24) 8 ∧
     Disjoint (mintOffset i + 24) 8 (mintOffset i + 32) 8 ∧
     Disjoint (mintOffset i + 32) 8 (mintOffset i + 40) 8 ∧
     Disjoint (mintOffset i + 40) 8 (mintOffset i + 48) 8 ∧
     Disjoint (mintOffset i + 48) 8 (mintOffset i + 56) 8 ∧
     Disjoint (mintOffset i + 56) 8 (mintOffset i + 64) 8 ∧
     mintOffset i + 64 + 8 = mintOffset i + 72) ∧
   (∀ i j : Fin 8, i ≠ j → Disjoint (mintOffset i) 72 (mintOffset j) 72)) ∧
  ((∀ s : Fin 8, InBounds (snapshotOffset s) snapshotSize barnLen ∧
     Disjoint 0 historyOffset (snapshotOffset s) snapshotSize ∧
     InBounds (snapshotOffset s) 8 (snapshotOffset s + snapshotSize) ∧
     (∀ i : Fin 8, InBounds (snapshotAccOffset s i) 16 (snapshotOffset s + snapshotSize) ∧
       Disjoint (snapshotOffset s) 8 (snapshotAccOffset s i) 16) ∧
     (∀ i j : Fin 8, i ≠ j → Disjoint (snapshotAccOffset s i) 16 (snapshotAccOffset s j) 16)) ∧
   (∀ s₁ s₂ : Fin 8, s₁ ≠ s₂ →
     Disjoint (snapshotOffset s₁) snapshotSize (snapshotOffset s₂) snapshotSize) ∧
   (∀ d₁ d₂ : Nat, d₁ < d₂ → d₂ - d₁ < 8 → snapshotSlot d₁ ≠ snapshotSlot d₂))

def PosRoundTrip : Prop :=
  (∀ pos : PosState, PosBounded pos →
    unpackPos barnPosLen (packPos pos) = some pos ∧
    ∀ i : Fin 8, (unpackPos barnPosLen (packPos pos)).map (·.toBounty i) = some (pos.toBounty i)) ∧
  (∀ len buf pos, unpackPos len buf = some pos →
    len = barnPosLen ∧ buf 0 = barnPosTag ∧ PosBounded pos ∧
    ∀ k < barnPosLen, packPos pos k = buf k) ∧
  (∀ len buf, (len ≠ barnPosLen ∨ buf 0 ≠ barnPosTag) → unpackPos len buf = none)

def BarnRoundTrip : Prop :=
  (∀ startCap b prev, BarnBounded b → BarnUnpackValid startCap b →
    unpackBarn startCap barnLen (packBarn b prev) = some b ∧
    ∀ i : Fin 8, (unpackBarn startCap barnLen (packBarn b prev)).map (·.toBounty i) = some (b.toBounty i)) ∧
  (∀ startCap len buf b prev, unpackBarn startCap len buf = some b →
    len = barnLen ∧ buf 0 = barnTag ∧ BarnBounded b ∧ BarnUnpackValid startCap b ∧
    (∀ i : Fin 8, BarnValid (b.toBounty i)) ∧
    ∀ k < historyOffset, packBarn b prev k = buf k) ∧
  (∀ startCap len buf, (len ≠ barnLen ∨ buf 0 ≠ barnTag) → unpackBarn startCap len buf = none) ∧
  (∀ startCap b prev, BarnBounded b → ¬ BarnUnpackValid startCap b →
    unpackBarn startCap barnLen (packBarn b prev) = none)

def SnapshotRoundTrip : Prop :=
  (∀ slot snap buf, SnapshotBounded snap →
    readSnapshot (writeSnapshot slot snap buf) slot = snap) ∧
  (∀ buf slot, SnapshotBounded (readSnapshot buf slot) ∧
    ∀ k, writeSnapshot slot (readSnapshot buf slot) buf k = buf k) ∧
  (∀ slot₁ slot₂ snap buf, slot₁ ≠ slot₂ →
    readSnapshot (writeSnapshot slot₁ snap buf) slot₂ = readSnapshot buf slot₂) ∧
  (∀ b buf slot, readSnapshot (packBarn b buf) slot = readSnapshot buf slot) ∧
  (∀ startCap len slot snap buf,
    unpackBarn startCap len (writeSnapshot slot snap buf) = unpackBarn startCap len buf) ∧
  (∀ d acc buf, d < u64Bound → (∀ i, acc i < u128Bound) →
    readSnapshot (writeDaySnapshot d acc buf) (snapshotSlot d) = ⟨d, acc⟩) ∧
  (∀ startCap b snaps, BarnBounded b → BarnUnpackValid startCap b →
    (∀ s, SnapshotBounded (snaps s)) →
    let buf := packBarnWithSnapshots b snaps
    unpackBarn startCap barnLen buf = some b ∧
    (∀ s, readSnapshot buf s = snaps s)) ∧
  (∀ startCap len buf b, unpackBarn startCap len buf = some b →
    ∀ k < barnLen, packBarnWithSnapshots b (readSnapshot buf) k = buf k)

def Target : Prop :=
  LittleEndianSpec ∧
  OffsetsAndSizes ∧
  PosRoundTrip ∧
  BarnRoundTrip ∧
  SnapshotRoundTrip

-- Proofs.
private theorem little_endian_proof : LittleEndianSpec :=
  ⟨decodeLE_lt, decodeLE_leByte, leByte_decodeLE, readU64_leByte, readU128_leByte⟩

private theorem offsets_and_sizes_proof : OffsetsAndSizes := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold InBounds barnPosLen poolCount; omega
    · unfold InBounds barnPosLen poolCount; omega
    · unfold Disjoint; omega
    · intro i
      have hi := i.isLt
      unfold InBounds Disjoint posCheckpointOffset posUnpaidOffset barnPosLen poolCount
      omega
    · intro i j
      have hi := i.isLt; have hj := j.isLt
      unfold Disjoint posCheckpointOffset posUnpaidOffset
      omega
    · intro i j hne
      have hi := i.isLt; have hj := j.isLt
      have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
      unfold Disjoint posCheckpointOffset posUnpaidOffset
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold InBounds historyOffset poolCount; omega
    · unfold InBounds historyOffset poolCount; omega
    · unfold InBounds historyOffset poolCount; omega
    · unfold InBounds historyOffset poolCount; omega
    · unfold Disjoint; omega
    · unfold Disjoint; omega
    · unfold Disjoint; omega
    · intro i
      have hi := i.isLt
      unfold InBounds Disjoint mintOffset historyOffset poolCount
      omega
    · intro i j hne
      have hi := i.isLt; have hj := j.isLt
      have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
      unfold Disjoint mintOffset
      omega
  · refine ⟨?_, ?_, ?_⟩
    · intro s
      have hs := s.isLt
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold InBounds snapshotOffset barnLen historyOffset snapshotSize poolCount; omega
      · unfold Disjoint snapshotOffset historyOffset snapshotSize poolCount; omega
      · unfold InBounds snapshotSize poolCount; omega
      · intro i
        have hi := i.isLt
        unfold InBounds Disjoint snapshotAccOffset snapshotSize poolCount
        omega
      · intro i j hne
        have hi := i.isLt; have hj := j.isLt
        have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
        unfold Disjoint snapshotAccOffset
        omega
    · intro s₁ s₂ hne
      have h1 := s₁.isLt; have h2 := s₂.isLt
      have hval : s₁.val ≠ s₂.val := fun h => hne (Fin.ext h)
      unfold Disjoint snapshotOffset snapshotSize poolCount
      omega
    · intro d₁ d₂ hlt hdiff heq
      have hmod : d₁ % 8 = d₂ % 8 := congrArg Fin.val heq
      omega

private theorem pos_round_trip_proof : PosRoundTrip := by
  refine ⟨?_, ?_, ?_⟩
  · intro pos ⟨hst, hcp, hunp⟩
    have hunpack : unpackPos barnPosLen (packPos pos) = some pos := by
      unfold unpackPos
      simp only [ne_eq, not_true_eq_false, packPos_tag, or_self, ↓reduceIte, Option.some.injEq]
      refine PosState.ext ?_ ?_ ?_
      · exact readU64_leByte (packPos pos) 1 pos.staked hst (fun k hk => packPos_staked pos hk)
      · intro i
        exact readU128_leByte (packPos pos) (posCheckpointOffset i) (pos.checkpoints i) (hcp i)
          (fun k hk => packPos_checkpoint pos i hk)
      · intro i
        exact readU128_leByte (packPos pos) (posUnpaidOffset i) (pos.unpaidScaled i) (hunp i)
          (fun k hk => packPos_unpaid pos i hk)
    exact ⟨hunpack, fun i => by rw [hunpack]; rfl⟩
  · intro len buf pos hunp
    unfold unpackPos at hunp
    by_cases hbad : len ≠ barnPosLen ∨ buf 0 ≠ barnPosTag
    · simp [hbad] at hunp
    · simp only [hbad, ↓reduceIte, Option.some.injEq] at hunp
      have hlen : len = barnPosLen := by omega
      have htag : buf 0 = barnPosTag := by
        cases Decidable.em (buf 0 = barnPosTag) with
        | inl h => exact h
        | inr h => exact False.elim (hbad (Or.inr h))
      subst hunp
      refine ⟨hlen, htag, ?_, ?_⟩
      · exact ⟨readU64_lt buf 1, fun i => readU128_lt buf (posCheckpointOffset i),
          fun i => readU128_lt buf (posUnpaidOffset i)⟩
      · intro k hk
        unfold packPos
        by_cases h0 : k = 0
        · subst h0; rw [ite_eq_left rfl]; exact htag.symm
        · rw [ite_eq_right h0]
          by_cases h9 : k < 9
          · rw [ite_eq_left h9]
            have h := leByte_readU64 buf 1 (k - 1) (by omega)
            rwa [show 1 + (k - 1) = k by omega] at h
          · rw [ite_eq_right h9]
            by_cases h137 : k < 137
            · rw [dite_eq_left h137]
              let i : Fin 8 := ⟨(k - 9) / 16, by omega⟩
              have h := leByte_readU128 buf (posCheckpointOffset i) ((k - 9) % 16) (by omega)
              have hoff : posCheckpointOffset i + (k - 9) % 16 = k := by
                unfold posCheckpointOffset; dsimp [i]; omega
              rwa [hoff] at h
            · rw [dite_eq_right h137, dite_eq_left hk]
              let i : Fin 8 := ⟨(k - 137) / 16, by unfold barnPosLen poolCount at *; omega⟩
              have h := leByte_readU128 buf (posUnpaidOffset i) ((k - 137) % 16) (by omega)
              have hoff : posUnpaidOffset i + (k - 137) % 16 = k := by
                unfold posUnpaidOffset; dsimp [i]; omega
              rwa [hoff] at h
  · intro len buf hbad
    unfold unpackPos
    rw [ite_eq_left hbad]

private theorem unpackBarnRaw_packBarn (b : BarnState) (prev : Nat → UInt8) (hb : BarnBounded b) :
    unpackBarnRaw (packBarn b prev) = b := by
  obtain ⟨hst, hlast, hact, hacc, hrew, hclm, hcar, hstart, hbud, hrel, hpnd⟩ := hb
  refine BarnState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact readU64_leByte _ 1 b.totalStaked hst (fun k hk => packBarn_totalStaked b prev hk)
  · exact readU64_leByte _ 9 b.last hlast (fun k hk => packBarn_last b prev hk)
  · exact readU64_leByte _ 17 b.active hact (fun k hk => packBarn_active b prev hk)
  · intro i
    exact readU128_leByte _ (mintOffset i) (b.accPerShare i) (hacc i) (fun k hk => by
      rw [packBarn_mint b prev i (by omega), ite_eq_left hk])
  · intro i
    exact readU64_leByte _ (mintOffset i + 16) (b.totalRewards i) (hrew i) (fun k hk => by
      rw [Nat.add_assoc, packBarn_mint b prev i (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left])
  · intro i
    exact readU64_leByte _ (mintOffset i + 24) (b.totalClaimed i) (hclm i) (fun k hk => by
      rw [Nat.add_assoc, packBarn_mint b prev i (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left])
  · intro i
    exact readU64_leByte _ (mintOffset i + 32) (b.carry i) (hcar i) (fun k hk => by
      rw [Nat.add_assoc, packBarn_mint b prev i (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel_left])
  · intro i
    exact readU64_leByte _ (mintOffset i + 40) (b.streams i).start (hstart i) (fun k hk => by
      rw [Nat.add_assoc, packBarn_mint b prev i (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left])
  · intro i
    exact readU64_leByte _ (mintOffset i + 48) (b.streams i).budget (hbud i) (fun k hk => by
      rw [Nat.add_assoc, packBarn_mint b prev i (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left])
  · intro i
    exact readU64_leByte _ (mintOffset i + 56) (b.streams i).released (hrel i) (fun k hk => by
      rw [Nat.add_assoc, packBarn_mint b prev i (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel_left])
  · intro i
    exact readU64_leByte _ (mintOffset i + 64) (b.streams i).pending (hpnd i) (fun k hk => by
      rw [Nat.add_assoc, packBarn_mint b prev i (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.add_sub_cancel_left])

private theorem vested_le_budget_local (s : Bounty.Stream) (active : Nat) :
    Bounty.vested s active ≤ s.budget := by
  dsimp only [Bounty.vested]
  have hmin : Nat.min (active - s.start) Bounty.window ≤ Bounty.window := Nat.min_le_right _ _
  have hmul := Nat.mul_le_mul_left s.budget hmin
  have hdiv := Nat.div_le_div_right (c := Bounty.window) hmul
  rw [Nat.mul_div_cancel s.budget (by decide : 0 < Bounty.window)] at hdiv
  exact hdiv

private theorem packBarn_unpackBarnRaw_eq (buf prev : Nat → UInt8) (htag : buf 0 = barnTag)
    {k : Nat} (hk : k < historyOffset) :
    packBarn (unpackBarnRaw buf) prev k = buf k := by
  unfold packBarn
  by_cases h0 : k = 0
  · subst h0; rw [ite_eq_left rfl]; exact htag.symm
  · rw [ite_eq_right h0]
    by_cases h9 : k < 9
    · rw [ite_eq_left h9]
      have h := leByte_readU64 buf 1 (k - 1) (by omega)
      rwa [show 1 + (k - 1) = k by omega] at h
    · rw [ite_eq_right h9]
      by_cases h17 : k < 17
      · rw [ite_eq_left h17]
        have h := leByte_readU64 buf 9 (k - 9) (by omega)
        rwa [show 9 + (k - 9) = k by omega] at h
      · rw [ite_eq_right h17]
        by_cases h25 : k < 25
        · rw [ite_eq_left h25]
          have h := leByte_readU64 buf 17 (k - 17) (by omega)
          rwa [show 17 + (k - 17) = k by omega] at h
        · rw [ite_eq_right h25, dite_eq_left hk]
          dsimp only
          let i : Fin 8 := ⟨(k - 25) / 72, by unfold historyOffset poolCount at *; omega⟩
          let r := (k - 25) % 72
          have hbase : mintOffset i + r = k := by
            unfold mintOffset; dsimp [i, r]; omega
          by_cases hr16 : r < 16
          · rw [ite_eq_left hr16]
            have h := leByte_readU128 buf (mintOffset i) r hr16
            rwa [hbase] at h
          · rw [ite_eq_right hr16]
            by_cases hr24 : r < 24
            · rw [ite_eq_left hr24]
              have h := leByte_readU64 buf (mintOffset i + 16) (r - 16) (by omega)
              rwa [show mintOffset i + 16 + (r - 16) = k by omega] at h
            · rw [ite_eq_right hr24]
              by_cases hr32 : r < 32
              · rw [ite_eq_left hr32]
                have h := leByte_readU64 buf (mintOffset i + 24) (r - 24) (by omega)
                rwa [show mintOffset i + 24 + (r - 24) = k by omega] at h
              · rw [ite_eq_right hr32]
                by_cases hr40 : r < 40
                · rw [ite_eq_left hr40]
                  have h := leByte_readU64 buf (mintOffset i + 32) (r - 32) (by omega)
                  rwa [show mintOffset i + 32 + (r - 32) = k by omega] at h
                · rw [ite_eq_right hr40]
                  by_cases hr48 : r < 48
                  · rw [ite_eq_left hr48]
                    have h := leByte_readU64 buf (mintOffset i + 40) (r - 40) (by omega)
                    rwa [show mintOffset i + 40 + (r - 40) = k by omega] at h
                  · rw [ite_eq_right hr48]
                    by_cases hr56 : r < 56
                    · rw [ite_eq_left hr56]
                      have h := leByte_readU64 buf (mintOffset i + 48) (r - 48) (by omega)
                      rwa [show mintOffset i + 48 + (r - 48) = k by omega] at h
                    · rw [ite_eq_right hr56]
                      by_cases hr64 : r < 64
                      · rw [ite_eq_left hr64]
                        have h := leByte_readU64 buf (mintOffset i + 56) (r - 56) (by omega)
                        rwa [show mintOffset i + 56 + (r - 56) = k by omega] at h
                      · rw [ite_eq_right hr64]
                        have h := leByte_readU64 buf (mintOffset i + 64) (r - 64) (by dsimp [r]; omega)
                        rwa [show mintOffset i + 64 + (r - 64) = k by omega] at h

private theorem barn_round_trip_proof : BarnRoundTrip := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro startCap b prev hb hv
    have hunpack : unpackBarn startCap barnLen (packBarn b prev) = some b := by
      unfold unpackBarn
      simp only [ne_eq, not_true_eq_false, packBarn_tag, or_self, ↓reduceIte]
      rw [unpackBarnRaw_packBarn b prev hb, ite_eq_left hv]
    exact ⟨hunpack, fun i => by rw [hunpack]; rfl⟩
  · intro startCap len buf b prev hunp
    unfold unpackBarn at hunp
    by_cases hbad : len ≠ barnLen ∨ buf 0 ≠ barnTag
    · rw [ite_eq_left hbad] at hunp; cases hunp
    · rw [ite_eq_right hbad] at hunp
      dsimp only at hunp
      split at hunp
      · rename_i hv
        injection hunp with hb
        subst hb
        have hlen : len = barnLen := by omega
        have htag : buf 0 = barnTag := by
          cases Decidable.em (buf 0 = barnTag) with
          | inl h => exact h
          | inr h => exact False.elim (hbad (Or.inr h))
        refine ⟨hlen, htag, ?_, hv, ?_, ?_⟩
        · exact ⟨readU64_lt buf 1, readU64_lt buf 9, readU64_lt buf 17,
            fun i => readU128_lt buf (mintOffset i),
            fun i => readU64_lt buf (mintOffset i + 16),
            fun i => readU64_lt buf (mintOffset i + 24),
            fun i => readU64_lt buf (mintOffset i + 32),
            fun i => readU64_lt buf (mintOffset i + 40),
            fun i => readU64_lt buf (mintOffset i + 48),
            fun i => readU64_lt buf (mintOffset i + 56),
            fun i => readU64_lt buf (mintOffset i + 64)⟩
        · intro i
          obtain ⟨_, hact, hi⟩ := hv
          obtain ⟨hstart, hclm, hbp, hrel, hfull, hcar⟩ := hi i
          refine ⟨hact, hstart, hrel, ?_, hbp, hclm, hfull, hcar⟩
          dsimp only [BarnState.toBounty]
          rw [hrel]
          exact vested_le_budget_local _ _
        · intro k hk
          exact packBarn_unpackBarnRaw_eq buf prev htag hk
      · cases hunp
  · intro startCap len buf hbad
    unfold unpackBarn
    rw [ite_eq_left hbad]
  · intro startCap b prev hb hnv
    unfold unpackBarn
    simp only [ne_eq, not_true_eq_false, packBarn_tag, or_self, ↓reduceIte]
    rw [unpackBarnRaw_packBarn b prev hb, ite_eq_right hnv]

private theorem unpackBarnRaw_congr {buf₁ buf₂ : Nat → UInt8}
    (h : ∀ k < historyOffset, buf₁ k = buf₂ k) :
    unpackBarnRaw buf₁ = unpackBarnRaw buf₂ := by
  refine BarnState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact readU64_congr 1 (fun k hk => h _ (by unfold historyOffset poolCount; omega))
  · exact readU64_congr 9 (fun k hk => h _ (by unfold historyOffset poolCount; omega))
  · exact readU64_congr 17 (fun k hk => h _ (by unfold historyOffset poolCount; omega))
  · intro i
    exact readU128_congr (mintOffset i) (fun k hk =>
      h _ (by have := i.isLt; unfold mintOffset historyOffset poolCount; omega))
  · intro i
    exact readU64_congr (mintOffset i + 16) (fun k hk =>
      h _ (by have := i.isLt; unfold mintOffset historyOffset poolCount; omega))
  · intro i
    exact readU64_congr (mintOffset i + 24) (fun k hk =>
      h _ (by have := i.isLt; unfold mintOffset historyOffset poolCount; omega))
  · intro i
    exact readU64_congr (mintOffset i + 32) (fun k hk =>
      h _ (by have := i.isLt; unfold mintOffset historyOffset poolCount; omega))
  · intro i
    exact readU64_congr (mintOffset i + 40) (fun k hk =>
      h _ (by have := i.isLt; unfold mintOffset historyOffset poolCount; omega))
  · intro i
    exact readU64_congr (mintOffset i + 48) (fun k hk =>
      h _ (by have := i.isLt; unfold mintOffset historyOffset poolCount; omega))
  · intro i
    exact readU64_congr (mintOffset i + 56) (fun k hk =>
      h _ (by have := i.isLt; unfold mintOffset historyOffset poolCount; omega))
  · intro i
    exact readU64_congr (mintOffset i + 64) (fun k hk =>
      h _ (by have := i.isLt; unfold mintOffset historyOffset poolCount; omega))

private theorem readSnapshot_congr {buf₁ buf₂ : Nat → UInt8} (slot : Fin 8)
    (h : ∀ k, snapshotOffset slot ≤ k → k < snapshotOffset slot + snapshotSize → buf₁ k = buf₂ k) :
    readSnapshot buf₁ slot = readSnapshot buf₂ slot := by
  refine Snapshot.ext ?_ ?_
  · exact readU64_congr (snapshotOffset slot) (fun k hk =>
      h _ (by omega) (by unfold snapshotSize poolCount; omega))
  · intro i
    exact readU128_congr (snapshotAccOffset slot i) (fun k hk =>
      h _ (by unfold snapshotAccOffset; omega)
        (by have := i.isLt; unfold snapshotAccOffset snapshotSize poolCount; omega))

private theorem snapshot_round_trip_proof : SnapshotRoundTrip := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro slot snap buf ⟨hday, hacc⟩
    refine Snapshot.ext ?_ ?_
    · exact readU64_leByte _ (snapshotOffset slot) snap.day hday
        (fun k hk => writeSnapshot_day slot snap buf hk)
    · intro i
      exact readU128_leByte _ (snapshotAccOffset slot i) (snap.accPerShare i) (hacc i)
        (fun k hk => writeSnapshot_acc slot i snap buf hk)
  · intro buf slot
    refine ⟨⟨readU64_lt buf (snapshotOffset slot),
        fun i => readU128_lt buf (snapshotAccOffset slot i)⟩, ?_⟩
    intro k
    unfold writeSnapshot
    by_cases h : snapshotOffset slot ≤ k ∧ k < snapshotOffset slot + snapshotSize
    · rw [dite_eq_left h]
      dsimp only
      let r := k - snapshotOffset slot
      by_cases hr8 : r < 8
      · rw [ite_eq_left hr8]
        have heq := leByte_readU64 buf (snapshotOffset slot) r hr8
        rwa [show snapshotOffset slot + r = k by dsimp [r]; omega] at heq
      · rw [ite_eq_right hr8]
        let i : Fin 8 := ⟨(r - 8) / 16, by unfold snapshotSize poolCount at *; dsimp [r]; omega⟩
        have heq := leByte_readU128 buf (snapshotAccOffset slot i) ((r - 8) % 16) (by omega)
        have hoff : snapshotAccOffset slot i + (r - 8) % 16 = k := by
          unfold snapshotAccOffset; dsimp [i, r]; omega
        rwa [hoff] at heq
    · rw [dite_eq_right h]
  · intro slot₁ slot₂ snap buf hne
    have hval : slot₁.val ≠ slot₂.val := fun h => hne (Fin.ext h)
    exact readSnapshot_congr slot₂ (fun k hk1 hk2 =>
      writeSnapshot_outside slot₁ snap buf (by
        unfold snapshotOffset snapshotSize poolCount at *; omega))
  · intro b buf slot
    exact readSnapshot_congr slot (fun k hk1 _ =>
      packBarn_preserves_history b buf (by unfold snapshotOffset at hk1; omega))
  · intro startCap len slot snap buf
    have hlt : ∀ k < historyOffset, writeSnapshot slot snap buf k = buf k := fun k hk =>
      writeSnapshot_outside slot snap buf (Or.inl (by unfold snapshotOffset; omega))
    unfold unpackBarn
    have h0 : writeSnapshot slot snap buf 0 = buf 0 := hlt 0 (by decide)
    rw [h0, unpackBarnRaw_congr hlt]
  · intro d acc buf hd hacc
    refine Snapshot.ext ?_ ?_
    · exact readU64_leByte _ (snapshotOffset (snapshotSlot d)) d hd
        (fun k hk => writeSnapshot_day (snapshotSlot d) ⟨d, acc⟩ buf hk)
    · intro i
      exact readU128_leByte _ (snapshotAccOffset (snapshotSlot d) i) (acc i) (hacc i)
        (fun k hk => writeSnapshot_acc (snapshotSlot d) i ⟨d, acc⟩ buf hk)
  · intro startCap b snaps hb hv hsnaps
    refine ⟨?_, ?_⟩
    · have hcongr : ∀ k < historyOffset,
          packBarnWithSnapshots b snaps k = packBarn b (fun _ => 0) k :=
        fun k hk => packBarnWithSnapshots_lt_history b snaps hk
      unfold unpackBarn
      rw [hcongr 0 (by decide), unpackBarnRaw_congr hcongr]
      simp only [ne_eq, not_true_eq_false, packBarn_tag, or_self, ↓reduceIte]
      rw [unpackBarnRaw_packBarn b (fun _ => 0) hb, ite_eq_left hv]
    · intro s
      obtain ⟨hday, hacc⟩ := hsnaps s
      refine Snapshot.ext ?_ ?_
      · exact readU64_leByte _ (snapshotOffset s) (snaps s).day hday
          (fun k hk => packBarnWithSnapshots_day b snaps s hk)
      · intro i
        exact readU128_leByte _ (snapshotAccOffset s i) ((snaps s).accPerShare i) (hacc i)
          (fun k hk => packBarnWithSnapshots_acc b snaps s i hk)
  · intro startCap len buf b hunp k hk
    have hpart := barn_round_trip_proof.2.1 startCap len buf b (fun _ => 0) hunp
    obtain ⟨_, _, _, _, _, hpack⟩ := hpart
    by_cases hlt : k < historyOffset
    · rw [packBarnWithSnapshots_lt_history b (readSnapshot buf) hlt]
      exact hpack k hlt
    · unfold packBarnWithSnapshots
      rw [ite_eq_right hlt, dite_eq_left hk]
      dsimp only
      let slot : Fin 8 := ⟨(k - historyOffset) / snapshotSize, by
        unfold barnLen historyOffset snapshotSize poolCount at *; omega⟩
      let r := (k - historyOffset) % snapshotSize
      have hbase : snapshotOffset slot + r = k := by
        unfold snapshotOffset; dsimp [slot, r]; unfold snapshotSize poolCount; omega
      by_cases hr8 : r < 8
      · rw [ite_eq_left hr8]
        have heq := leByte_readU64 buf (snapshotOffset slot) r hr8
        rwa [hbase] at heq
      · rw [ite_eq_right hr8]
        let i : Fin 8 := ⟨(r - 8) / 16, by dsimp [r]; unfold snapshotSize poolCount; omega⟩
        have heq := leByte_readU128 buf (snapshotAccOffset slot i) ((r - 8) % 16) (by omega)
        have hoff : snapshotAccOffset slot i + (r - 8) % 16 = k := by
          unfold snapshotAccOffset; dsimp [i, r]; omega
        rwa [hoff] at heq

theorem target : Target :=
  ⟨little_endian_proof,
   offsets_and_sizes_proof,
   pos_round_trip_proof,
   barn_round_trip_proof,
   snapshot_round_trip_proof⟩

end Abi

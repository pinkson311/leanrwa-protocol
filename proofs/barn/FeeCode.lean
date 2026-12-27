import Fixed

/-! Semantics of the straight-line, call-free Barn::split_and_credit_fee routine (v3).
    `verify_elf.py` checks these 77 words against `.text` and an internal call
    in each compiled ELF (`market.so`, `market_localnet.so`, mainnet `market.so`).
    Addresses occupy three pairwise-disjoint regions:
      - Barn struct:   `[0, 600)`
      - Rust Result:   `[640, 664)` (`r1 = 640`)
      - Stack spills:  `[1024, 5120)` (`r10 = 5120`, spills at `1024, 1032, 1040`)
    This is the temporary Rust struct layout, distinct from the serialized PDA.
    Registers and loads are unsigned 64-bit. Only the instruction forms actually
    present in this routine are modeled. Unrecognized instructions, out-of-frame
    loads and reads overlapping previous stores are rejected. -/
namespace FeeCode
open Bounty

def modulus : Nat := 18446744073709551616

def code : List Nat := [
  0x00000007000303b5, 0x0000000100040162, 0x00000001000002b7, 0x0000000000440005, 0x0000000002402079,
  0x00000000000005b7, 0x0000000000020015, 0x00000000000045bf, 0x0000000100000577, 0x00000000003a0515,
  0x00000000000036bf, 0x0000000500000667, 0x00000000000020bf, 0x000000000000600f, 0x0000000000100779,
  0x0000000000080679, 0x000000000003763d, 0x000000030004017a, 0x00000001000002b7, 0x0000000000340005,
  0x00000000f0107a7b, 0x0000000000180779, 0x00000000f0087a7b, 0x000000000000570f, 0x00000001000009b7,
  0x00000000f0007a7b, 0x00000000f008a879, 0x00000000000187ad, 0x00000000000009b7, 0x0000000100000957,
  0x00000000002b0955, 0x00000000f010a779, 0x000000000000761f, 0x00000000f000a779, 0x00000000000078bf,
  0x000000000000680f, 0x00000001000009b7, 0x00000000f0088a7b, 0x00000000000178ad, 0x00000000000009b7,
  0x0000000100000957, 0x0000000000200955, 0x0000000300000367, 0x00000000000029bf, 0x000000000000390f,
  0x0000000001809779, 0x00000000000073bf, 0x000000000000530f, 0x00000001000008b7, 0x00000000000173ad,
  0x00000000000008b7, 0x0000000100000857, 0x0000000000150855, 0x0000018000000907, 0x000000000000397b,
  0x0000000400000677, 0x00000000f000a379, 0x000000000002633d, 0x000000000018307b, 0x0000000000080005,
  0x00000000000003bf, 0x0000001000000307, 0x0000000002502279, 0x00000000f008a679, 0x000000000008607b,
  0x000000000000207b, 0x000000000008037a, 0x000000000000037a, 0x000000000008517b, 0x000000000000541f,
  0x000000000010417b, 0x00000000000002b7, 0x0000000000002163, 0x0000000000000095, 0x000000170004017a,
  0x00000001000002b7, 0x00000000fffb0005]

abbrev Write := Nat × Nat × Nat
abbrev Stores := List Write
abbrev Regs := Nat → Nat
abbrev Stack := Nat → Option Nat
def put (r : Regs) (k v : Nat) : Regs := fun j => if j = k then v else r j
def putStk (stk : Stack) (a v : Nat) : Stack := fun j => if j = a then some v else stk j

def effAddr (base off : Nat) : Option Nat :=
  if off < 32768 then some (base + off)
  else if 65536 - off ≤ base then some (base - (65536 - off))
  else none

def read (b : Barn) (i a : Nat) : Option Nat :=
  if a = 576 then some b.totalStaked else
  if a = 592 then some b.active else
  if a = 384 + i * 8 then some b.totalRewards else
  if a = 8 + i * 32 then some b.stream.budget else
  if a = 16 + i * 32 then some b.stream.released else
  if a = 24 + i * 32 then some b.stream.pending else none

def independent (a : Nat) : Stores → Bool
  | [] => true
  | (p, n, _) :: ws => ((a + 8 ≤ p) || (p + n ≤ a)) && independent a ws

-- Log non-stack stores newest first, including width, address and value.
-- Stack spill slots in [1024, 5120) live in `stk`, disjoint from Barn and Result.
def run (b : Barn) (i : Nat) : Nat → Nat → Regs → Stack → Stores → Option Stores
  | 0, _, _, _, _ => none
  | fuel + 1, pc, r, stk, ws =>
    let inst := code[pc]?.getD 0
    let dst := inst / 256 % 16
    let src := inst / 4096 % 16
    let off := inst / 65536 % 65536
    let imm := inst / 4294967296
    let jump := if off < 32768 then pc + 1 + off else pc + 1 + off - 65536
    let next := run b i fuel (pc + 1)
    let write := fun v => next (put r dst v) stk ws
    let branch := fun (target : Nat) => run b i fuel target r stk ws
    match inst % 256 with
    | 0xb5 => if r dst ≤ imm then branch jump else next r stk ws
    | 0x15 => if r dst = imm then branch jump else next r stk ws
    | 0x55 => if r dst ≠ imm then branch jump else next r stk ws
    | 0x3d => if r src ≤ r dst then branch jump else next r stk ws
    | 0xad => if r dst < r src then branch jump else next r stk ws
    | 0x05 => branch jump
    | 0xb7 => write imm
    | 0xbf => write (r src)
    | 0x77 => write (r dst / 2 ^ imm)
    | 0x67 => write (r dst * 2 ^ imm % modulus)
    | 0x57 => write (r dst &&& imm)
    | 0x27 => write (r dst * imm % modulus)
    | 0x07 => write ((r dst + imm) % modulus)
    | 0x0f => write ((r dst + r src) % modulus)
    | 0x1f => write ((r dst + modulus - r src) % modulus)
    | 0x79 =>
        match effAddr (r src) off with
        | none => none
        | some a =>
            if 1024 ≤ a ∧ a + 8 ≤ 5120 then
              match stk a with
              | some x => write x
              | none => none
            else if independent a ws then
              match read b i a with
              | some x => write x
              | none => none
            else none
    | 0x62 =>
        match effAddr (r dst) off with
        | none => none
        | some a => next r stk ((a, 4, imm) :: ws)
    | 0x63 =>
        match effAddr (r dst) off with
        | none => none
        | some a => next r stk ((a, 4, r src % 4294967296) :: ws)
    | 0x7a =>
        match effAddr (r dst) off with
        | none => none
        | some a => next r stk ((a, 8, imm) :: ws)
    | 0x7b =>
        match effAddr (r dst) off with
        | none => none
        | some a =>
            if 1024 ≤ a ∧ a + 8 ≤ 5120 then
              next r (putStk stk a (r src)) ws
            else
              next r stk ((a, 8, r src) :: ws)
    | 0x95 => some ws
    | _ => none

def invoke (b : Barn) (i fee : Nat) (other : Regs) :=
  run b i 77 0 (fun r => match r with
    | 1 => 640
    | 2 => 0
    | 3 => i
    | 4 => fee
    | 10 => 5120
    | k => other k) (fun _ => none) []

def err (n width : Nat) : Option Stores := some [(640, 4, 1), (644, width, n)]
def success (share wallet : Nat) (updates : Stores) : Option Stores :=
  some ((640, 4, 0) :: (656, 8, wallet) :: (648, 8, share) :: updates)
def rolloverUpdates (i active budget total : Nat) : Stores :=
  [(16 + i * 32, 8, 0), (24 + i * 32, 8, 0), (i * 32, 8, active),
   (8 + i * 32, 8, budget), (384 + i * 8, 8, total)]
def queueUpdates (i queued total : Nat) : Stores :=
  [(24 + i * 32, 8, queued), (384 + i * 8, 8, total)]

def paths (b : Barn) (i fee : Nat) : Option Stores :=
  if 7 < i then err 1 4
  else
    let share := fee / 2
    let left := (b.stream.budget + modulus - b.stream.released) % modulus
    let queued := (b.stream.pending + share) % modulus
    let budget := (queued + left) % modulus
    let total := (b.totalRewards + share) % modulus
    if b.totalStaked = 0 then success 0 ((fee + modulus - 0) % modulus) []
    else if share = 0 then success share ((fee + modulus - share) % modulus) []
    else if b.stream.released ≤ b.stream.budget then
      if queued < b.stream.pending then err 23 8
      else if budget < queued then err 23 8
      else if total < b.totalRewards then err 23 8
      else if left / 16 ≤ queued then
        success share ((fee + modulus - share) % modulus) (rolloverUpdates i b.active budget total)
      else
        success share ((fee + modulus - share) % modulus) (queueUpdates i queued total)
    else err 3 8

-- Basic-block step lemmas (working backward from the exit tails).

private theorem modulus_eq : modulus = Fixed.u64Limit := by decide

private theorem put_eq (r : Regs) (k v : Nat) : put r k v k = v := by simp [put]

private theorem put_ne (r : Regs) {k j v : Nat} (h : j ≠ k) : put r k v j = r j := by
  simp [put, h]

private theorem putStk_eq (stk : Stack) (a v : Nat) : putStk stk a v a = some v := by
  simp [putStk]

private theorem putStk_ne (stk : Stack) {a j v : Nat} (h : j ≠ a) : putStk stk a v j = stk j := by
  simp [putStk, h]

private theorem read_576 (b : Barn) (i : Nat) : read b i 576 = some b.totalStaked := by
  simp [read]

private theorem read_592 (b : Barn) (i : Nat) : read b i 592 = some b.active := by
  simp [read]

private theorem read_totalRewards (b : Barn) (i : Nat) (hi : i ≤ 7) :
    read b i (384 + i * 8) = some b.totalRewards := by
  unfold read
  have h1 : 384 + i * 8 ≠ 576 := by omega
  have h2 : 384 + i * 8 ≠ 592 := by omega
  simp [h1, h2]

private theorem read_budget (b : Barn) (i : Nat) (hi : i ≤ 7) :
    read b i (8 + i * 32) = some b.stream.budget := by
  unfold read
  have h1 : 8 + i * 32 ≠ 576 := by omega
  have h2 : 8 + i * 32 ≠ 592 := by omega
  have h3 : 8 + i * 32 ≠ 384 + i * 8 := by omega
  simp [h1, h2, h3]

private theorem read_released (b : Barn) (i : Nat) (hi : i ≤ 7) :
    read b i (16 + i * 32) = some b.stream.released := by
  unfold read
  have h1 : 16 + i * 32 ≠ 576 := by omega
  have h2 : 16 + i * 32 ≠ 592 := by omega
  have h3 : 16 + i * 32 ≠ 384 + i * 8 := by omega
  simp [h1, h2, h3]

private theorem read_pending (b : Barn) (i : Nat) (hi : i ≤ 7) :
    read b i (24 + i * 32) = some b.stream.pending := by
  unfold read
  have h1 : 24 + i * 32 ≠ 576 := by omega
  have h2 : 24 + i * 32 ≠ 592 := by omega
  have h3 : 24 + i * 32 ≠ 384 + i * 8 := by omega
  simp [h1, h2, h3]

private theorem run_pc72 (b : Barn) (i f : Nat) (r : Regs) (stk : Stack) (ws : Stores)
    (hr1 : r 1 = 640) (hmod : r 2 % 4294967296 = r 2) :
    run b i (f + 2) 72 r stk ws = some ((640, 4, r 2) :: ws) := by
  rw [run]
  simp only [show code[72]? = some 0x0000000000002163 by rfl, Option.getD_some,
    show (0x0000000000002163 : Nat) % 256 = 0x63 by decide,
    show (0x0000000000002163 : Nat) / 256 % 16 = 1 by decide,
    show (0x0000000000002163 : Nat) / 4096 % 16 = 2 by decide,
    show (0x0000000000002163 : Nat) / 65536 % 65536 = 0 by decide,
    hr1, effAddr, show (0 : Nat) < 32768 by decide, ↓reduceIte, Nat.add_zero, hmod]
  rw [run]
  simp only [show code[73]? = some 0x0000000000000095 by rfl, Option.getD_some,
    show (0x0000000000000095 : Nat) % 256 = 0x95 by decide]

private theorem run_pc74 (b : Barn) (i f : Nat) (r : Regs) (stk : Stack) (ws : Stores)
    (hr1 : r 1 = 640) :
    run b i (f + 5) 74 r stk ws = some ((640, 4, 1) :: (644, 8, 23) :: ws) := by
  rw [run]
  simp only [show code[74]? = some 0x000000170004017a by rfl, Option.getD_some,
    show (0x000000170004017a : Nat) % 256 = 0x7a by decide,
    show (0x000000170004017a : Nat) / 256 % 16 = 1 by decide,
    show (0x000000170004017a : Nat) / 65536 % 65536 = 4 by decide,
    show (0x000000170004017a : Nat) / 4294967296 = 23 by decide,
    hr1, effAddr, show (4 : Nat) < 32768 by decide, ↓reduceIte]
  rw [run]
  simp only [show code[75]? = some 0x00000001000002b7 by rfl, Option.getD_some,
    show (0x00000001000002b7 : Nat) % 256 = 0xb7 by decide,
    show (0x00000001000002b7 : Nat) / 256 % 16 = 2 by decide,
    show (0x00000001000002b7 : Nat) / 4294967296 = 1 by decide]
  rw [run]
  simp only [show code[76]? = some 0x00000000fffb0005 by rfl, Option.getD_some,
    show (0x00000000fffb0005 : Nat) % 256 = 0x05 by decide,
    show (0x00000000fffb0005 : Nat) / 65536 % 65536 = 65531 by decide,
    show (if (65531 : Nat) < 32768 then 76 + 1 + 65531 else 76 + 1 + 65531 - 65536) = 72 by decide]
  exact run_pc72 b i f _ stk _ (by simp [put, hr1]) (by simp [put])

private theorem run_pc68 (b : Barn) (i f : Nat) (r : Regs) (stk : Stack) (ws : Stores)
    (hr1 : r 1 = 640) :
    run b i (f + 6) 68 r stk ws =
      success (r 5) ((r 4 + modulus - r 5) % modulus) ws := by
  rw [run]
  simp only [show code[68]? = some 0x000000000008517b by rfl, Option.getD_some,
    show (0x000000000008517b : Nat) % 256 = 0x7b by decide,
    show (0x000000000008517b : Nat) / 256 % 16 = 1 by decide,
    show (0x000000000008517b : Nat) / 4096 % 16 = 5 by decide,
    show (0x000000000008517b : Nat) / 65536 % 65536 = 8 by decide,
    hr1, effAddr, show (8 : Nat) < 32768 by decide, ↓reduceIte,
    show ¬ (1024 ≤ 640 + 8 ∧ 640 + 8 + 8 ≤ 5120) by decide]
  rw [run]
  simp only [show code[69]? = some 0x000000000000541f by rfl, Option.getD_some,
    show (0x000000000000541f : Nat) % 256 = 0x1f by decide,
    show (0x000000000000541f : Nat) / 256 % 16 = 4 by decide,
    show (0x000000000000541f : Nat) / 4096 % 16 = 5 by decide]
  rw [run]
  simp only [show code[70]? = some 0x000000000010417b by rfl, Option.getD_some,
    show (0x000000000010417b : Nat) % 256 = 0x7b by decide,
    show (0x000000000010417b : Nat) / 256 % 16 = 1 by decide,
    show (0x000000000010417b : Nat) / 4096 % 16 = 4 by decide,
    show (0x000000000010417b : Nat) / 65536 % 65536 = 16 by decide,
    put_ne r (by decide : 1 ≠ 4), hr1, put_eq,
    effAddr, show (16 : Nat) < 32768 by decide, ↓reduceIte,
    show ¬ (1024 ≤ 640 + 16 ∧ 640 + 16 + 8 ≤ 5120) by decide]
  rw [run]
  simp only [show code[71]? = some 0x00000000000002b7 by rfl, Option.getD_some,
    show (0x00000000000002b7 : Nat) % 256 = 0xb7 by decide,
    show (0x00000000000002b7 : Nat) / 256 % 16 = 2 by decide,
    show (0x00000000000002b7 : Nat) / 4294967296 = 0 by decide]
  have h72 := run_pc72 b i f (put (put r 4 ((r 4 + modulus - r 5) % modulus)) 2 0) stk
    ((656, 8, (r 4 + modulus - r 5) % modulus) :: (648, 8, r 5) :: ws)
    (by simp [put, hr1]) (by simp [put])
  simpa [put, success] using h72

private theorem run_pc60 (b : Barn) (i f : Nat) (hi : i ≤ 7) (r : Regs) (stk : Stack)
    (hr0 : r 0 = i * 32) (hr1 : r 1 = 640) (hr2 : r 2 = 0) (hr10 : r 10 = 5120)
    (hnb : ∃ v, stk 1032 = some v) (total : Nat) :
    ∀ nbudget, stk 1032 = some nbudget →
    run b i (f + 14) 60 r stk [(384 + i * 8, 8, total)] =
      success (r 5) ((r 4 + modulus - r 5) % modulus)
        (rolloverUpdates i b.active nbudget total) := by
  intro nbudget hstk
  have _ := hnb
  rw [run]
  simp only [show code[60]? = some 0x00000000000003bf by rfl, Option.getD_some,
    show (0x00000000000003bf : Nat) % 256 = 0xbf by decide,
    show (0x00000000000003bf : Nat) / 256 % 16 = 3 by decide,
    show (0x00000000000003bf : Nat) / 4096 % 16 = 0 by decide, hr0]
  rw [run]
  simp only [show code[61]? = some 0x0000001000000307 by rfl, Option.getD_some,
    show (0x0000001000000307 : Nat) % 256 = 0x07 by decide,
    show (0x0000001000000307 : Nat) / 256 % 16 = 3 by decide,
    show (0x0000001000000307 : Nat) / 4294967296 = 16 by decide, put_eq,
    show (i * 32 + 16) % modulus = 16 + i * 32 by unfold modulus; omega]
  rw [run]
  have hind : independent 592 [(384 + i * 8, 8, total)] = true := by
    unfold independent
    have hdisj : 384 + i * 8 + 8 ≤ 592 := by omega
    simp [hdisj, independent]
  simp only [show code[62]? = some 0x0000000002502279 by rfl, Option.getD_some,
    show (0x0000000002502279 : Nat) % 256 = 0x79 by decide,
    show (0x0000000002502279 : Nat) / 256 % 16 = 2 by decide,
    show (0x0000000002502279 : Nat) / 65536 % 65536 = 592 by decide,
    put_ne _ (by decide : 2 ≠ 3), hr2,
    effAddr, show (592 : Nat) < 32768 by decide, ↓reduceIte, Nat.zero_add,
    show ¬ (1024 ≤ 592 ∧ 592 + 8 ≤ 5120) by decide,
    hind, read_592]
  rw [run]
  simp only [show code[63]? = some 0x00000000f008a679 by rfl, Option.getD_some,
    show (0x00000000f008a679 : Nat) % 256 = 0x79 by decide,
    show (0x00000000f008a679 : Nat) / 256 % 16 = 6 by decide,
    show (0x00000000f008a679 : Nat) / 4096 % 16 = 10 by decide,
    show (0x00000000f008a679 : Nat) / 65536 % 65536 = 0xf008 by decide,
    put_ne _ (by decide : 10 ≠ 2), put_ne _ (by decide : 10 ≠ 3), hr10,
    effAddr, show ¬ (0xf008 : Nat) < 32768 by decide,
    show 65536 - 0xf008 ≤ 5120 by decide,
    show 5120 - (65536 - 0xf008) = 1032 by decide,
    show (1024 ≤ 1032 ∧ 1032 + 8 ≤ 5120) by decide, ↓reduceIte, hstk]
  rw [run]
  simp only [show code[64]? = some 0x000000000008607b by rfl, Option.getD_some,
    show (0x000000000008607b : Nat) % 256 = 0x7b by decide,
    show (0x000000000008607b : Nat) / 256 % 16 = 0 by decide,
    show (0x000000000008607b : Nat) / 4096 % 16 = 6 by decide,
    show (0x000000000008607b : Nat) / 65536 % 65536 = 8 by decide,
    put_ne _ (by decide : 0 ≠ 6), put_ne _ (by decide : 0 ≠ 2), put_ne _ (by decide : 0 ≠ 3),
    hr0, put_eq, effAddr, show (8 : Nat) < 32768 by decide, ↓reduceIte,
    show ¬ (1024 ≤ 8 + i * 32 ∧ 8 + i * 32 + 8 ≤ 5120) by omega,
    show i * 32 + 8 = 8 + i * 32 by omega]
  rw [run]
  simp only [show code[65]? = some 0x000000000000207b by rfl, Option.getD_some,
    show (0x000000000000207b : Nat) % 256 = 0x7b by decide,
    show (0x000000000000207b : Nat) / 256 % 16 = 0 by decide,
    show (0x000000000000207b : Nat) / 4096 % 16 = 2 by decide,
    put_ne _ (by decide : 0 ≠ 6), put_ne _ (by decide : 0 ≠ 2), put_ne _ (by decide : 0 ≠ 3),
    hr0, put_ne _ (by decide : 2 ≠ 6), put_eq,
    effAddr, show (0 : Nat) < 32768 by decide, ↓reduceIte, Nat.add_zero,
    show ¬ (1024 ≤ i * 32 ∧ i * 32 + 8 ≤ 5120) by omega]
  rw [run]
  simp only [show code[66]? = some 0x000000000008037a by rfl, Option.getD_some,
    show (0x000000000008037a : Nat) % 256 = 0x7a by decide,
    show (0x000000000008037a : Nat) / 256 % 16 = 3 by decide,
    show (0x000000000008037a : Nat) / 65536 % 65536 = 8 by decide,
    show (0x000000000008037a : Nat) / 4294967296 = 0 by decide,
    put_ne _ (by decide : 3 ≠ 6), put_ne _ (by decide : 3 ≠ 2), put_eq,
    effAddr, show (8 : Nat) < 32768 by decide, ↓reduceIte,
    show 16 + i * 32 + 8 = 24 + i * 32 by omega]
  rw [run]
  simp only [show code[67]? = some 0x000000000000037a by rfl, Option.getD_some,
    show (0x000000000000037a : Nat) % 256 = 0x7a by decide,
    show (0x000000000000037a : Nat) / 256 % 16 = 3 by decide,
    show (0x000000000000037a : Nat) / 65536 % 65536 = 0 by decide,
    show (0x000000000000037a : Nat) / 4294967296 = 0 by decide,
    put_ne _ (by decide : 3 ≠ 6), put_ne _ (by decide : 3 ≠ 2), put_eq,
    effAddr, show (0 : Nat) < 32768 by decide, ↓reduceIte, Nat.add_zero]
  have h68 := run_pc68 b i f
    (put (put (put (put r 3 (i * 32)) 3 (16 + i * 32)) 2 b.active) 6 nbudget) stk
    (rolloverUpdates i b.active nbudget total)
    (by simp [put, hr1])
  simpa [put, rolloverUpdates] using h68

private theorem run_pc53 (b : Barn) (i f : Nat) (hi : i ≤ 7) (r : Regs) (stk : Stack)
    (hr0 : r 0 = i * 32) (hr1 : r 1 = 640) (hr2 : r 2 = 0) (hr9 : r 9 = i * 8)
    (hr10 : r 10 = 5120) (queued nbudget : Nat)
    (hstk_q : stk 1024 = some queued) (hstk_b : stk 1032 = some nbudget) :
    run b i (f + 21) 53 r stk [] =
      if r 6 / 16 ≤ queued then
        success (r 5) ((r 4 + modulus - r 5) % modulus)
          (rolloverUpdates i b.active nbudget (r 3))
      else
        success (r 5) ((r 4 + modulus - r 5) % modulus)
          (queueUpdates i queued (r 3)) := by
  rw [run]
  simp only [show code[53]? = some 0x0000018000000907 by rfl, Option.getD_some,
    show (0x0000018000000907 : Nat) % 256 = 0x07 by decide,
    show (0x0000018000000907 : Nat) / 256 % 16 = 9 by decide,
    show (0x0000018000000907 : Nat) / 4294967296 = 384 by decide, hr9,
    show (i * 8 + 384) % modulus = 384 + i * 8 by unfold modulus; omega]
  rw [run]
  simp only [show code[54]? = some 0x000000000000397b by rfl, Option.getD_some,
    show (0x000000000000397b : Nat) % 256 = 0x7b by decide,
    show (0x000000000000397b : Nat) / 256 % 16 = 9 by decide,
    show (0x000000000000397b : Nat) / 4096 % 16 = 3 by decide,
    show (0x000000000000397b : Nat) / 65536 % 65536 = 0 by decide,
    put_eq, put_ne _ (by decide : 3 ≠ 9),
    effAddr, show (0 : Nat) < 32768 by decide, ↓reduceIte, Nat.add_zero,
    show ¬ (1024 ≤ 384 + i * 8 ∧ 384 + i * 8 + 8 ≤ 5120) by omega]
  rw [run]
  simp only [show code[55]? = some 0x0000000400000677 by rfl, Option.getD_some,
    show (0x0000000400000677 : Nat) % 256 = 0x77 by decide,
    show (0x0000000400000677 : Nat) / 256 % 16 = 6 by decide,
    show (0x0000000400000677 : Nat) / 4294967296 = 4 by decide,
    put_ne _ (by decide : 6 ≠ 9), show (2 : Nat) ^ 4 = 16 by decide]
  rw [run]
  simp only [show code[56]? = some 0x00000000f000a379 by rfl, Option.getD_some,
    show (0x00000000f000a379 : Nat) % 256 = 0x79 by decide,
    show (0x00000000f000a379 : Nat) / 256 % 16 = 3 by decide,
    show (0x00000000f000a379 : Nat) / 4096 % 16 = 10 by decide,
    show (0x00000000f000a379 : Nat) / 65536 % 65536 = 0xf000 by decide,
    put_ne _ (by decide : 10 ≠ 6), put_ne _ (by decide : 10 ≠ 9), hr10,
    effAddr, show ¬ (0xf000 : Nat) < 32768 by decide,
    show 65536 - 0xf000 ≤ 5120 by decide,
    show 5120 - (65536 - 0xf000) = 1024 by decide,
    show (1024 ≤ 1024 ∧ 1024 + 8 ≤ 5120) by decide, ↓reduceIte, hstk_q]
  rw [run]
  simp only [show code[57]? = some 0x000000000002633d by rfl, Option.getD_some,
    show (0x000000000002633d : Nat) % 256 = 0x3d by decide,
    show (0x000000000002633d : Nat) / 256 % 16 = 3 by decide,
    show (0x000000000002633d : Nat) / 4096 % 16 = 6 by decide,
    show (0x000000000002633d : Nat) / 65536 % 65536 = 2 by decide,
    show (if (2 : Nat) < 32768 then 57 + 1 + 2 else 57 + 1 + 2 - 65536) = 60 by decide,
    put_eq, put_ne _ (by decide : 6 ≠ 3)]
  by_cases hroll : r 6 / 16 ≤ queued
  · simp only [hroll, ↓reduceIte]
    have h60 := run_pc60 b i (f + 2) hi
      (put (put (put r 9 (384 + i * 8)) 6 (r 6 / 16)) 3 queued) stk
      (by simp [put, hr0]) (by simp [put, hr1]) (by simp [put, hr2]) (by simp [put, hr10])
      ⟨nbudget, hstk_b⟩ (r 3) nbudget hstk_b
    simpa [put, show f + 2 + 14 = f + 16 by omega] using h60
  · simp only [hroll, ↓reduceIte]
    rw [run]
    simp only [show code[58]? = some 0x000000000018307b by rfl, Option.getD_some,
      show (0x000000000018307b : Nat) % 256 = 0x7b by decide,
      show (0x000000000018307b : Nat) / 256 % 16 = 0 by decide,
      show (0x000000000018307b : Nat) / 4096 % 16 = 3 by decide,
      show (0x000000000018307b : Nat) / 65536 % 65536 = 24 by decide,
      put_ne _ (by decide : 0 ≠ 3), put_ne _ (by decide : 0 ≠ 6), put_ne _ (by decide : 0 ≠ 9),
      hr0, put_eq, effAddr, show (24 : Nat) < 32768 by decide, ↓reduceIte,
      show ¬ (1024 ≤ 24 + i * 32 ∧ 24 + i * 32 + 8 ≤ 5120) by omega,
      show i * 32 + 24 = 24 + i * 32 by omega]
    rw [run]
    simp only [show code[59]? = some 0x0000000000080005 by rfl, Option.getD_some,
      show (0x0000000000080005 : Nat) % 256 = 0x05 by decide,
      show (0x0000000000080005 : Nat) / 65536 % 65536 = 8 by decide,
      show (if (8 : Nat) < 32768 then 59 + 1 + 8 else 59 + 1 + 8 - 65536) = 68 by decide]
    have h68 := run_pc68 b i (f + 8)
      (put (put (put r 9 (384 + i * 8)) 6 (r 6 / 16)) 3 queued) stk
      (queueUpdates i queued (r 3))
      (by simp [put, hr1])
    simpa [put, queueUpdates, show f + 8 + 6 = f + 14 by omega] using h68

private theorem run_pc42 (b : Barn) (i f : Nat) (hi : i ≤ 7) (r : Regs) (stk : Stack)
    (hr0 : r 0 = i * 32) (hr1 : r 1 = 640) (hr2 : r 2 = 0) (hr3 : r 3 = i) (hr10 : r 10 = 5120)
    (queued nbudget : Nat)
    (hstk_q : stk 1024 = some queued) (hstk_b : stk 1032 = some nbudget) :
    run b i (f + 32) 42 r stk [] =
      let total := (b.totalRewards + r 5) % modulus
      if total < b.totalRewards then err 23 8
      else if r 6 / 16 ≤ queued then
        success (r 5) ((r 4 + modulus - r 5) % modulus)
          (rolloverUpdates i b.active nbudget total)
      else
        success (r 5) ((r 4 + modulus - r 5) % modulus)
          (queueUpdates i queued total) := by
  rw [run]
  simp only [show code[42]? = some 0x0000000300000367 by rfl, Option.getD_some,
    show (0x0000000300000367 : Nat) % 256 = 0x67 by decide,
    show (0x0000000300000367 : Nat) / 256 % 16 = 3 by decide,
    show (0x0000000300000367 : Nat) / 4294967296 = 3 by decide, hr3,
    show i * 2 ^ 3 % modulus = i * 8 by unfold modulus; omega]
  rw [run]
  simp only [show code[43]? = some 0x00000000000029bf by rfl, Option.getD_some,
    show (0x00000000000029bf : Nat) % 256 = 0xbf by decide,
    show (0x00000000000029bf : Nat) / 256 % 16 = 9 by decide,
    show (0x00000000000029bf : Nat) / 4096 % 16 = 2 by decide,
    put_ne _ (by decide : 2 ≠ 3), hr2]
  rw [run]
  simp only [show code[44]? = some 0x000000000000390f by rfl, Option.getD_some,
    show (0x000000000000390f : Nat) % 256 = 0x0f by decide,
    show (0x000000000000390f : Nat) / 256 % 16 = 9 by decide,
    show (0x000000000000390f : Nat) / 4096 % 16 = 3 by decide,
    put_eq, put_ne _ (by decide : 3 ≠ 9), Nat.zero_add,
    show i * 8 % modulus = i * 8 by unfold modulus; omega]
  rw [run]
  simp only [show code[45]? = some 0x0000000001809779 by rfl, Option.getD_some,
    show (0x0000000001809779 : Nat) % 256 = 0x79 by decide,
    show (0x0000000001809779 : Nat) / 256 % 16 = 7 by decide,
    show (0x0000000001809779 : Nat) / 4096 % 16 = 9 by decide,
    show (0x0000000001809779 : Nat) / 65536 % 65536 = 384 by decide,
    put_eq, effAddr, show (384 : Nat) < 32768 by decide, ↓reduceIte,
    show ¬ (1024 ≤ 384 + i * 8 ∧ 384 + i * 8 + 8 ≤ 5120) by omega,
    independent, show i * 8 + 384 = 384 + i * 8 by omega,
    read_totalRewards b i hi]
  rw [run]
  simp only [show code[46]? = some 0x00000000000073bf by rfl, Option.getD_some,
    show (0x00000000000073bf : Nat) % 256 = 0xbf by decide,
    show (0x00000000000073bf : Nat) / 256 % 16 = 3 by decide,
    show (0x00000000000073bf : Nat) / 4096 % 16 = 7 by decide, put_eq]
  rw [run]
  simp only [show code[47]? = some 0x000000000000530f by rfl, Option.getD_some,
    show (0x000000000000530f : Nat) % 256 = 0x0f by decide,
    show (0x000000000000530f : Nat) / 256 % 16 = 3 by decide,
    show (0x000000000000530f : Nat) / 4096 % 16 = 5 by decide,
    put_eq, put_ne _ (by decide : 5 ≠ 3), put_ne _ (by decide : 5 ≠ 7),
    put_ne _ (by decide : 5 ≠ 9)]
  rw [run]
  simp only [show code[48]? = some 0x00000001000008b7 by rfl, Option.getD_some,
    show (0x00000001000008b7 : Nat) % 256 = 0xb7 by decide,
    show (0x00000001000008b7 : Nat) / 256 % 16 = 8 by decide,
    show (0x00000001000008b7 : Nat) / 4294967296 = 1 by decide]
  rw [run]
  simp only [show code[49]? = some 0x00000000000173ad by rfl, Option.getD_some,
    show (0x00000000000173ad : Nat) % 256 = 0xad by decide,
    show (0x00000000000173ad : Nat) / 256 % 16 = 3 by decide,
    show (0x00000000000173ad : Nat) / 4096 % 16 = 7 by decide,
    show (0x00000000000173ad : Nat) / 65536 % 65536 = 1 by decide,
    show (if (1 : Nat) < 32768 then 49 + 1 + 1 else 49 + 1 + 1 - 65536) = 51 by decide,
    put_ne _ (by decide : 3 ≠ 8), put_eq,
    put_ne _ (by decide : 7 ≠ 8), put_ne _ (by decide : 7 ≠ 3), put_eq]
  by_cases htot : (b.totalRewards + r 5) % modulus < b.totalRewards
  · simp only [htot, ↓reduceIte]
    rw [run]
    simp only [show code[51]? = some 0x0000000100000857 by rfl, Option.getD_some,
      show (0x0000000100000857 : Nat) % 256 = 0x57 by decide,
      show (0x0000000100000857 : Nat) / 256 % 16 = 8 by decide,
      show (0x0000000100000857 : Nat) / 4294967296 = 1 by decide, put_eq,
      show (1 : Nat) &&& 1 = 1 by decide]
    rw [run]
    simp only [show code[52]? = some 0x0000000000150855 by rfl, Option.getD_some,
      show (0x0000000000150855 : Nat) % 256 = 0x55 by decide,
      show (0x0000000000150855 : Nat) / 256 % 16 = 8 by decide,
      show (0x0000000000150855 : Nat) / 65536 % 65536 = 21 by decide,
      show (0x0000000000150855 : Nat) / 4294967296 = 0 by decide,
      show (if (21 : Nat) < 32768 then 52 + 1 + 21 else 52 + 1 + 21 - 65536) = 74 by decide,
      put_eq]
    have h74 := run_pc74 b i (f + 17)
      (put (put (put (put (put (put (put (put r 3 (i * 8)) 9 0) 9 (i * 8)) 7 b.totalRewards)
        3 b.totalRewards) 3 ((b.totalRewards + r 5) % modulus)) 8 1) 8 1)
      stk [] (by simp [put, hr1])
    simpa [err, show f + 17 + 5 = f + 22 by omega] using h74
  · simp only [htot, ↓reduceIte]
    rw [run]
    simp only [show code[50]? = some 0x00000000000008b7 by rfl, Option.getD_some,
      show (0x00000000000008b7 : Nat) % 256 = 0xb7 by decide,
      show (0x00000000000008b7 : Nat) / 256 % 16 = 8 by decide,
      show (0x00000000000008b7 : Nat) / 4294967296 = 0 by decide]
    rw [run]
    simp only [show code[51]? = some 0x0000000100000857 by rfl, Option.getD_some,
      show (0x0000000100000857 : Nat) % 256 = 0x57 by decide,
      show (0x0000000100000857 : Nat) / 256 % 16 = 8 by decide,
      show (0x0000000100000857 : Nat) / 4294967296 = 1 by decide, put_eq,
      show (0 : Nat) &&& 1 = 0 by decide]
    rw [run]
    simp only [show code[52]? = some 0x0000000000150855 by rfl, Option.getD_some,
      show (0x0000000000150855 : Nat) % 256 = 0x55 by decide,
      show (0x0000000000150855 : Nat) / 256 % 16 = 8 by decide,
      show (0x0000000000150855 : Nat) / 4294967296 = 0 by decide,
      put_eq]
    have h53 := run_pc53 b i f hi
      (put (put (put (put (put (put (put (put (put r 3 (i * 8)) 9 0) 9 (i * 8)) 7 b.totalRewards)
        3 b.totalRewards) 3 ((b.totalRewards + r 5) % modulus)) 8 1) 8 0) 8 0)
      stk (by simp [put, hr0]) (by simp [put, hr1]) (by simp [put, hr2])
      (by simp [put]) (by simp [put, hr10]) queued nbudget hstk_q hstk_b
    simpa [put] using h53

private theorem run_pc31 (b : Barn) (i f : Nat) (hi : i ≤ 7) (r : Regs) (stk : Stack)
    (hr0 : r 0 = i * 32) (hr1 : r 1 = 640) (hr2 : r 2 = 0) (hr3 : r 3 = i) (hr10 : r 10 = 5120)
    (queued rel : Nat) (hstk_q : stk 1024 = some queued) (hstk_r : stk 1040 = some rel) :
    run b i (f + 43) 31 r stk [] =
      let left := (r 6 + modulus - rel) % modulus
      let budget := (queued + left) % modulus
      let total := (b.totalRewards + r 5) % modulus
      if budget < queued then err 23 8
      else if total < b.totalRewards then err 23 8
      else if left / 16 ≤ queued then
        success (r 5) ((r 4 + modulus - r 5) % modulus)
          (rolloverUpdates i b.active budget total)
      else
        success (r 5) ((r 4 + modulus - r 5) % modulus)
          (queueUpdates i queued total) := by
  rw [run]
  simp only [show code[31]? = some 0x00000000f010a779 by rfl, Option.getD_some,
    show (0x00000000f010a779 : Nat) % 256 = 0x79 by decide,
    show (0x00000000f010a779 : Nat) / 256 % 16 = 7 by decide,
    show (0x00000000f010a779 : Nat) / 4096 % 16 = 10 by decide,
    show (0x00000000f010a779 : Nat) / 65536 % 65536 = 0xf010 by decide,
    hr10, effAddr, show ¬ (0xf010 : Nat) < 32768 by decide,
    show 65536 - 0xf010 ≤ 5120 by decide,
    show 5120 - (65536 - 0xf010) = 1040 by decide,
    show (1024 ≤ 1040 ∧ 1040 + 8 ≤ 5120) by decide, ↓reduceIte, hstk_r]
  rw [run]
  simp only [show code[32]? = some 0x000000000000761f by rfl, Option.getD_some,
    show (0x000000000000761f : Nat) % 256 = 0x1f by decide,
    show (0x000000000000761f : Nat) / 256 % 16 = 6 by decide,
    show (0x000000000000761f : Nat) / 4096 % 16 = 7 by decide,
    put_ne _ (by decide : 6 ≠ 7), put_eq]
  rw [run]
  simp only [show code[33]? = some 0x00000000f000a779 by rfl, Option.getD_some,
    show (0x00000000f000a779 : Nat) % 256 = 0x79 by decide,
    show (0x00000000f000a779 : Nat) / 256 % 16 = 7 by decide,
    show (0x00000000f000a779 : Nat) / 4096 % 16 = 10 by decide,
    show (0x00000000f000a779 : Nat) / 65536 % 65536 = 0xf000 by decide,
    put_ne _ (by decide : 10 ≠ 6), put_ne _ (by decide : 10 ≠ 7), hr10,
    effAddr, show ¬ (0xf000 : Nat) < 32768 by decide,
    show 65536 - 0xf000 ≤ 5120 by decide,
    show 5120 - (65536 - 0xf000) = 1024 by decide,
    show (1024 ≤ 1024 ∧ 1024 + 8 ≤ 5120) by decide, ↓reduceIte, hstk_q]
  rw [run]
  simp only [show code[34]? = some 0x00000000000078bf by rfl, Option.getD_some,
    show (0x00000000000078bf : Nat) % 256 = 0xbf by decide,
    show (0x00000000000078bf : Nat) / 256 % 16 = 8 by decide,
    show (0x00000000000078bf : Nat) / 4096 % 16 = 7 by decide, put_eq]
  rw [run]
  simp only [show code[35]? = some 0x000000000000680f by rfl, Option.getD_some,
    show (0x000000000000680f : Nat) % 256 = 0x0f by decide,
    show (0x000000000000680f : Nat) / 256 % 16 = 8 by decide,
    show (0x000000000000680f : Nat) / 4096 % 16 = 6 by decide,
    put_eq, put_ne _ (by decide : 6 ≠ 8), put_ne _ (by decide : 6 ≠ 7), put_eq]
  rw [run]
  simp only [show code[36]? = some 0x00000001000009b7 by rfl, Option.getD_some,
    show (0x00000001000009b7 : Nat) % 256 = 0xb7 by decide,
    show (0x00000001000009b7 : Nat) / 256 % 16 = 9 by decide,
    show (0x00000001000009b7 : Nat) / 4294967296 = 1 by decide]
  rw [run]
  simp only [show code[37]? = some 0x00000000f0088a7b by rfl, Option.getD_some,
    show (0x00000000f0088a7b : Nat) % 256 = 0x7b by decide,
    show (0x00000000f0088a7b : Nat) / 256 % 16 = 10 by decide,
    show (0x00000000f0088a7b : Nat) / 4096 % 16 = 8 by decide,
    show (0x00000000f0088a7b : Nat) / 65536 % 65536 = 0xf008 by decide,
    put_ne _ (by decide : 10 ≠ 9), put_ne _ (by decide : 10 ≠ 8),
    put_ne _ (by decide : 10 ≠ 7), put_ne _ (by decide : 10 ≠ 6), hr10,
    put_ne _ (by decide : 8 ≠ 9), put_eq,
    effAddr, show ¬ (0xf008 : Nat) < 32768 by decide,
    show 65536 - 0xf008 ≤ 5120 by decide,
    show 5120 - (65536 - 0xf008) = 1032 by decide,
    show (1024 ≤ 1032 ∧ 1032 + 8 ≤ 5120) by decide, ↓reduceIte]
  rw [run]
  simp only [show code[38]? = some 0x00000000000178ad by rfl, Option.getD_some,
    show (0x00000000000178ad : Nat) % 256 = 0xad by decide,
    show (0x00000000000178ad : Nat) / 256 % 16 = 8 by decide,
    show (0x00000000000178ad : Nat) / 4096 % 16 = 7 by decide,
    show (0x00000000000178ad : Nat) / 65536 % 65536 = 1 by decide,
    show (if (1 : Nat) < 32768 then 38 + 1 + 1 else 38 + 1 + 1 - 65536) = 40 by decide,
    put_ne _ (by decide : 8 ≠ 9), put_eq,
    put_ne _ (by decide : 7 ≠ 9), put_ne _ (by decide : 7 ≠ 8), put_eq]
  let left := (r 6 + modulus - rel) % modulus
  let nbudget := (queued + left) % modulus
  let stk' := putStk stk 1032 nbudget
  by_cases hbud : nbudget < queued
  · have hbud' : (queued + (r 6 + modulus - rel) % modulus) % modulus < queued := hbud
    simp only [hbud', ↓reduceIte]
    rw [run]
    simp only [show code[40]? = some 0x0000000100000957 by rfl, Option.getD_some,
      show (0x0000000100000957 : Nat) % 256 = 0x57 by decide,
      show (0x0000000100000957 : Nat) / 256 % 16 = 9 by decide,
      show (0x0000000100000957 : Nat) / 4294967296 = 1 by decide, put_eq,
      show (1 : Nat) &&& 1 = 1 by decide]
    rw [run]
    simp only [show code[41]? = some 0x0000000000200955 by rfl, Option.getD_some,
      show (0x0000000000200955 : Nat) % 256 = 0x55 by decide,
      show (0x0000000000200955 : Nat) / 256 % 16 = 9 by decide,
      show (0x0000000000200955 : Nat) / 65536 % 65536 = 32 by decide,
      show (0x0000000000200955 : Nat) / 4294967296 = 0 by decide,
      show (if (32 : Nat) < 32768 then 41 + 1 + 32 else 41 + 1 + 32 - 65536) = 74 by decide,
      put_eq]
    rw [show f + 33 = (f + 28) + 5 by omega, run_pc74 b i (f + 28) _ stk' [] (by simp [put, hr1])]
    rfl
  · have hbud' : ¬ (queued + (r 6 + modulus - rel) % modulus) % modulus < queued := hbud
    simp only [hbud', ↓reduceIte]
    rw [run]
    simp only [show code[39]? = some 0x00000000000009b7 by rfl, Option.getD_some,
      show (0x00000000000009b7 : Nat) % 256 = 0xb7 by decide,
      show (0x00000000000009b7 : Nat) / 256 % 16 = 9 by decide,
      show (0x00000000000009b7 : Nat) / 4294967296 = 0 by decide]
    rw [run]
    simp only [show code[40]? = some 0x0000000100000957 by rfl, Option.getD_some,
      show (0x0000000100000957 : Nat) % 256 = 0x57 by decide,
      show (0x0000000100000957 : Nat) / 256 % 16 = 9 by decide,
      show (0x0000000100000957 : Nat) / 4294967296 = 1 by decide, put_eq,
      show (0 : Nat) &&& 1 = 0 by decide]
    rw [run]
    simp only [show code[41]? = some 0x0000000000200955 by rfl, Option.getD_some,
      show (0x0000000000200955 : Nat) % 256 = 0x55 by decide,
      show (0x0000000000200955 : Nat) / 256 % 16 = 9 by decide,
      show (0x0000000000200955 : Nat) / 4294967296 = 0 by decide,
      put_eq]
    let r' := put (put (put (put (put (put (put (put r 7 rel) 6 left) 7 queued)
        8 queued) 8 nbudget) 9 1) 9 0) 9 0
    have h42 := run_pc42 b i f hi r'
      stk' (by simp [r', put, hr0]) (by simp [r', put, hr1]) (by simp [r', put, hr2])
      (by simp [r', put, hr3]) (by simp [r', put, hr10]) queued nbudget
      (by simp [stk', putStk_ne _ (by decide : 1024 ≠ 1032), hstk_q])
      (by simp [stk', putStk_eq])
    have hr4' : r' 4 = r 4 := by simp [r', put]
    have hr5' : r' 5 = r 5 := by simp [r', put]
    have hr6' : r' 6 = left := by simp [r', put]
    rw [h42, hr4', hr5', hr6']
    simp only [and_self, ne_eq, not_true_eq_false, ↓reduceIte]
    rfl

private theorem run_pc20 (b : Barn) (i f : Nat) (hi : i ≤ 7) (r : Regs) (stk : Stack)
    (hr0 : r 0 = i * 32) (hr1 : r 1 = 640) (hr2 : r 2 = 0) (hr3 : r 3 = i) (hr10 : r 10 = 5120) :
    run b i (f + 54) 20 r stk [] =
      let left := (r 6 + modulus - r 7) % modulus
      let queued := (b.stream.pending + r 5) % modulus
      let budget := (queued + left) % modulus
      let total := (b.totalRewards + r 5) % modulus
      if queued < b.stream.pending then err 23 8
      else if budget < queued then err 23 8
      else if total < b.totalRewards then err 23 8
      else if left / 16 ≤ queued then
        success (r 5) ((r 4 + modulus - r 5) % modulus)
          (rolloverUpdates i b.active budget total)
      else
        success (r 5) ((r 4 + modulus - r 5) % modulus)
          (queueUpdates i queued total) := by
  rw [run]
  simp only [show code[20]? = some 0x00000000f0107a7b by rfl, Option.getD_some,
    show (0x00000000f0107a7b : Nat) % 256 = 0x7b by decide,
    show (0x00000000f0107a7b : Nat) / 256 % 16 = 10 by decide,
    show (0x00000000f0107a7b : Nat) / 4096 % 16 = 7 by decide,
    show (0x00000000f0107a7b : Nat) / 65536 % 65536 = 0xf010 by decide,
    hr10, effAddr, show ¬ (0xf010 : Nat) < 32768 by decide,
    show 65536 - 0xf010 ≤ 5120 by decide,
    show 5120 - (65536 - 0xf010) = 1040 by decide,
    show (1024 ≤ 1040 ∧ 1040 + 8 ≤ 5120) by decide, ↓reduceIte]
  rw [run]
  simp only [show code[21]? = some 0x0000000000180779 by rfl, Option.getD_some,
    show (0x0000000000180779 : Nat) % 256 = 0x79 by decide,
    show (0x0000000000180779 : Nat) / 256 % 16 = 7 by decide,
    show (0x0000000000180779 : Nat) / 4096 % 16 = 0 by decide,
    show (0x0000000000180779 : Nat) / 65536 % 65536 = 24 by decide,
    hr0, effAddr, show (24 : Nat) < 32768 by decide, ↓reduceIte,
    show ¬ (1024 ≤ 24 + i * 32 ∧ 24 + i * 32 + 8 ≤ 5120) by omega,
    independent, show i * 32 + 24 = 24 + i * 32 by omega, read_pending b i hi]
  rw [run]
  simp only [show code[22]? = some 0x00000000f0087a7b by rfl, Option.getD_some,
    show (0x00000000f0087a7b : Nat) % 256 = 0x7b by decide,
    show (0x00000000f0087a7b : Nat) / 256 % 16 = 10 by decide,
    show (0x00000000f0087a7b : Nat) / 4096 % 16 = 7 by decide,
    show (0x00000000f0087a7b : Nat) / 65536 % 65536 = 0xf008 by decide,
    put_ne _ (by decide : 10 ≠ 7), hr10, put_eq,
    effAddr, show ¬ (0xf008 : Nat) < 32768 by decide,
    show 65536 - 0xf008 ≤ 5120 by decide,
    show 5120 - (65536 - 0xf008) = 1032 by decide,
    show (1024 ≤ 1032 ∧ 1032 + 8 ≤ 5120) by decide, ↓reduceIte]
  rw [run]
  simp only [show code[23]? = some 0x000000000000570f by rfl, Option.getD_some,
    show (0x000000000000570f : Nat) % 256 = 0x0f by decide,
    show (0x000000000000570f : Nat) / 256 % 16 = 7 by decide,
    show (0x000000000000570f : Nat) / 4096 % 16 = 5 by decide,
    put_eq, put_ne _ (by decide : 5 ≠ 7)]
  rw [run]
  simp only [show code[24]? = some 0x00000001000009b7 by rfl, Option.getD_some,
    show (0x00000001000009b7 : Nat) % 256 = 0xb7 by decide,
    show (0x00000001000009b7 : Nat) / 256 % 16 = 9 by decide,
    show (0x00000001000009b7 : Nat) / 4294967296 = 1 by decide]
  let queued := (b.stream.pending + r 5) % modulus
  let stk1 := putStk (putStk stk 1040 (r 7)) 1032 b.stream.pending
  let stk2 := putStk stk1 1024 queued
  rw [run]
  simp only [show code[25]? = some 0x00000000f0007a7b by rfl, Option.getD_some,
    show (0x00000000f0007a7b : Nat) % 256 = 0x7b by decide,
    show (0x00000000f0007a7b : Nat) / 256 % 16 = 10 by decide,
    show (0x00000000f0007a7b : Nat) / 4096 % 16 = 7 by decide,
    show (0x00000000f0007a7b : Nat) / 65536 % 65536 = 0xf000 by decide,
    put_ne _ (by decide : 10 ≠ 9), put_ne _ (by decide : 10 ≠ 7), hr10,
    put_ne _ (by decide : 7 ≠ 9), put_eq,
    effAddr, show ¬ (0xf000 : Nat) < 32768 by decide,
    show 65536 - 0xf000 ≤ 5120 by decide,
    show 5120 - (65536 - 0xf000) = 1024 by decide,
    show (1024 ≤ 1024 ∧ 1024 + 8 ≤ 5120) by decide, ↓reduceIte]
  rw [run]
  simp only [show code[26]? = some 0x00000000f008a879 by rfl, Option.getD_some,
    show (0x00000000f008a879 : Nat) % 256 = 0x79 by decide,
    show (0x00000000f008a879 : Nat) / 256 % 16 = 8 by decide,
    show (0x00000000f008a879 : Nat) / 4096 % 16 = 10 by decide,
    show (0x00000000f008a879 : Nat) / 65536 % 65536 = 0xf008 by decide,
    put_ne _ (by decide : 10 ≠ 9), put_ne _ (by decide : 10 ≠ 7), hr10,
    effAddr, show ¬ (0xf008 : Nat) < 32768 by decide,
    show 65536 - 0xf008 ≤ 5120 by decide,
    show 5120 - (65536 - 0xf008) = 1032 by decide,
    show (1024 ≤ 1032 ∧ 1032 + 8 ≤ 5120) by decide, ↓reduceIte,
    show putStk (putStk (putStk stk 1040 (r 7)) 1032 b.stream.pending) 1024
        ((b.stream.pending + r 5) % modulus) 1032 = some b.stream.pending by
      simp [putStk_ne _ (by decide : 1032 ≠ 1024), putStk_eq]]
  rw [run]
  simp only [show code[27]? = some 0x00000000000187ad by rfl, Option.getD_some,
    show (0x00000000000187ad : Nat) % 256 = 0xad by decide,
    show (0x00000000000187ad : Nat) / 256 % 16 = 7 by decide,
    show (0x00000000000187ad : Nat) / 4096 % 16 = 8 by decide,
    show (0x00000000000187ad : Nat) / 65536 % 65536 = 1 by decide,
    show (if (1 : Nat) < 32768 then 27 + 1 + 1 else 27 + 1 + 1 - 65536) = 29 by decide,
    put_ne _ (by decide : 7 ≠ 8), put_ne _ (by decide : 7 ≠ 9), put_eq]
  by_cases hq : queued < b.stream.pending
  · simp only [show (b.stream.pending + r 5) % modulus = queued from rfl, hq, ↓reduceIte]
    rw [run]
    simp only [show code[29]? = some 0x0000000100000957 by rfl, Option.getD_some,
      show (0x0000000100000957 : Nat) % 256 = 0x57 by decide,
      show (0x0000000100000957 : Nat) / 256 % 16 = 9 by decide,
      show (0x0000000100000957 : Nat) / 4294967296 = 1 by decide,
      put_ne _ (by decide : 9 ≠ 8), put_eq, show (1 : Nat) &&& 1 = 1 by decide]
    rw [run]
    simp only [show code[30]? = some 0x00000000002b0955 by rfl, Option.getD_some,
      show (0x00000000002b0955 : Nat) % 256 = 0x55 by decide,
      show (0x00000000002b0955 : Nat) / 256 % 16 = 9 by decide,
      show (0x00000000002b0955 : Nat) / 65536 % 65536 = 43 by decide,
      show (0x00000000002b0955 : Nat) / 4294967296 = 0 by decide,
      show (if (43 : Nat) < 32768 then 30 + 1 + 43 else 30 + 1 + 43 - 65536) = 74 by decide,
      put_eq]
    rw [show f + 44 = (f + 39) + 5 by omega, run_pc74 b i (f + 39) _ stk2 [] (by simp [put, hr1])]
    rfl
  · simp only [show (b.stream.pending + r 5) % modulus = queued from rfl, hq, ↓reduceIte]
    rw [run]
    simp only [show code[28]? = some 0x00000000000009b7 by rfl, Option.getD_some,
      show (0x00000000000009b7 : Nat) % 256 = 0xb7 by decide,
      show (0x00000000000009b7 : Nat) / 256 % 16 = 9 by decide,
      show (0x00000000000009b7 : Nat) / 4294967296 = 0 by decide]
    rw [run]
    simp only [show code[29]? = some 0x0000000100000957 by rfl, Option.getD_some,
      show (0x0000000100000957 : Nat) % 256 = 0x57 by decide,
      show (0x0000000100000957 : Nat) / 256 % 16 = 9 by decide,
      show (0x0000000100000957 : Nat) / 4294967296 = 1 by decide, put_eq,
      show (0 : Nat) &&& 1 = 0 by decide]
    rw [run]
    simp only [show code[30]? = some 0x00000000002b0955 by rfl, Option.getD_some,
      show (0x00000000002b0955 : Nat) % 256 = 0x55 by decide,
      show (0x00000000002b0955 : Nat) / 256 % 16 = 9 by decide,
      show (0x00000000002b0955 : Nat) / 4294967296 = 0 by decide, put_eq]
    let r31 := put (put (put (put (put (put r 7 b.stream.pending) 7 queued) 9 1)
        8 b.stream.pending) 9 0) 9 0
    have h31 := run_pc31 b i f hi r31
      stk2 (by simp [r31, put, hr0]) (by simp [r31, put, hr1]) (by simp [r31, put, hr2])
      (by simp [r31, put, hr3]) (by simp [r31, put, hr10]) queued (r 7)
      (by simp [stk2, putStk_eq])
      (by simp [stk2, stk1, putStk_ne _ (by decide : 1040 ≠ 1024),
        putStk_ne _ (by decide : 1040 ≠ 1032), putStk_eq])
    have hr4 : r31 4 = r 4 := by simp [r31, put]
    have hr5 : r31 5 = r 5 := by simp [r31, put]
    have hr6 : r31 6 = r 6 := by simp [r31, put]
    rw [h31, hr4, hr5, hr6]
    simp only [and_self, ne_eq, not_true_eq_false, ↓reduceIte]

private theorem run_pc10 (b : Barn) (i f : Nat) (hi : i ≤ 7) (r : Regs) (stk : Stack)
    (hr1 : r 1 = 640) (hr2 : r 2 = 0) (hr3 : r 3 = i) (hr10 : r 10 = 5120) :
    run b i (f + 61) 10 r stk [] =
      let left := (b.stream.budget + modulus - b.stream.released) % modulus
      let queued := (b.stream.pending + r 5) % modulus
      let budget := (queued + left) % modulus
      let total := (b.totalRewards + r 5) % modulus
      if b.stream.released ≤ b.stream.budget then
        if queued < b.stream.pending then err 23 8
        else if budget < queued then err 23 8
        else if total < b.totalRewards then err 23 8
        else if left / 16 ≤ queued then
          success (r 5) ((r 4 + modulus - r 5) % modulus)
            (rolloverUpdates i b.active budget total)
        else
          success (r 5) ((r 4 + modulus - r 5) % modulus)
            (queueUpdates i queued total)
      else err 3 8 := by
  rw [run]
  simp only [show code[10]? = some 0x00000000000036bf by rfl, Option.getD_some,
    show (0x00000000000036bf : Nat) % 256 = 0xbf by decide,
    show (0x00000000000036bf : Nat) / 256 % 16 = 6 by decide,
    show (0x00000000000036bf : Nat) / 4096 % 16 = 3 by decide, hr3]
  rw [run]
  simp only [show code[11]? = some 0x0000000500000667 by rfl, Option.getD_some,
    show (0x0000000500000667 : Nat) % 256 = 0x67 by decide,
    show (0x0000000500000667 : Nat) / 256 % 16 = 6 by decide,
    show (0x0000000500000667 : Nat) / 4294967296 = 5 by decide, put_eq,
    show i * 2 ^ 5 % modulus = i * 32 by unfold modulus; omega]
  rw [run]
  simp only [show code[12]? = some 0x00000000000020bf by rfl, Option.getD_some,
    show (0x00000000000020bf : Nat) % 256 = 0xbf by decide,
    show (0x00000000000020bf : Nat) / 256 % 16 = 0 by decide,
    show (0x00000000000020bf : Nat) / 4096 % 16 = 2 by decide,
    put_ne _ (by decide : 2 ≠ 6), hr2]
  rw [run]
  simp only [show code[13]? = some 0x000000000000600f by rfl, Option.getD_some,
    show (0x000000000000600f : Nat) % 256 = 0x0f by decide,
    show (0x000000000000600f : Nat) / 256 % 16 = 0 by decide,
    show (0x000000000000600f : Nat) / 4096 % 16 = 6 by decide,
    put_eq, put_ne _ (by decide : 6 ≠ 0), Nat.zero_add,
    show i * 32 % modulus = i * 32 by unfold modulus; omega]
  rw [run]
  simp only [show code[14]? = some 0x0000000000100779 by rfl, Option.getD_some,
    show (0x0000000000100779 : Nat) % 256 = 0x79 by decide,
    show (0x0000000000100779 : Nat) / 256 % 16 = 7 by decide,
    show (0x0000000000100779 : Nat) / 4096 % 16 = 0 by decide,
    show (0x0000000000100779 : Nat) / 65536 % 65536 = 16 by decide,
    put_eq, effAddr, show (16 : Nat) < 32768 by decide, ↓reduceIte,
    show ¬ (1024 ≤ 16 + i * 32 ∧ 16 + i * 32 + 8 ≤ 5120) by omega,
    independent, show i * 32 + 16 = 16 + i * 32 by omega, read_released b i hi]
  rw [run]
  simp only [show code[15]? = some 0x0000000000080679 by rfl, Option.getD_some,
    show (0x0000000000080679 : Nat) % 256 = 0x79 by decide,
    show (0x0000000000080679 : Nat) / 256 % 16 = 6 by decide,
    show (0x0000000000080679 : Nat) / 4096 % 16 = 0 by decide,
    show (0x0000000000080679 : Nat) / 65536 % 65536 = 8 by decide,
    put_ne _ (by decide : 0 ≠ 7), put_eq, effAddr, show (8 : Nat) < 32768 by decide, ↓reduceIte,
    show ¬ (1024 ≤ 8 + i * 32 ∧ 8 + i * 32 + 8 ≤ 5120) by omega,
    independent, show i * 32 + 8 = 8 + i * 32 by omega, read_budget b i hi]
  rw [run]
  simp only [show code[16]? = some 0x000000000003763d by rfl, Option.getD_some,
    show (0x000000000003763d : Nat) % 256 = 0x3d by decide,
    show (0x000000000003763d : Nat) / 256 % 16 = 6 by decide,
    show (0x000000000003763d : Nat) / 4096 % 16 = 7 by decide,
    show (0x000000000003763d : Nat) / 65536 % 65536 = 3 by decide,
    show (if (3 : Nat) < 32768 then 16 + 1 + 3 else 16 + 1 + 3 - 65536) = 20 by decide,
    put_eq, put_ne _ (by decide : 7 ≠ 6)]
  by_cases hle : b.stream.released ≤ b.stream.budget
  · simp only [hle, ↓reduceIte]
    have h20 := run_pc20 b i f hi
      (put (put (put (put (put (put r 6 i) 6 (i * 32)) 0 0) 0 (i * 32)) 7 b.stream.released)
        6 b.stream.budget)
      stk (by simp [put]) (by simp [put, hr1]) (by simp [put, hr2]) (by simp [put, hr3])
      (by simp [put, hr10])
    simpa [put] using h20
  · simp only [hle, ↓reduceIte]
    rw [run]
    simp only [show code[17]? = some 0x000000030004017a by rfl, Option.getD_some,
      show (0x000000030004017a : Nat) % 256 = 0x7a by decide,
      show (0x000000030004017a : Nat) / 256 % 16 = 1 by decide,
      show (0x000000030004017a : Nat) / 65536 % 65536 = 4 by decide,
      show (0x000000030004017a : Nat) / 4294967296 = 3 by decide,
      show (put (put (put (put (put (put r 6 i) 6 (i * 32)) 0 0) 0 (i * 32)) 7 b.stream.released)
        6 b.stream.budget) 1 = 640 by simp [put, hr1],
      effAddr, show (4 : Nat) < 32768 by decide, ↓reduceIte]
    rw [run]
    simp only [show code[18]? = some 0x00000001000002b7 by rfl, Option.getD_some,
      show (0x00000001000002b7 : Nat) % 256 = 0xb7 by decide,
      show (0x00000001000002b7 : Nat) / 256 % 16 = 2 by decide,
      show (0x00000001000002b7 : Nat) / 4294967296 = 1 by decide]
    rw [run]
    simp only [show code[19]? = some 0x0000000000340005 by rfl, Option.getD_some,
      show (0x0000000000340005 : Nat) % 256 = 0x05 by decide,
      show (0x0000000000340005 : Nat) / 65536 % 65536 = 52 by decide,
      show (if (52 : Nat) < 32768 then 19 + 1 + 52 else 19 + 1 + 52 - 65536) = 72 by decide]
    rw [run_pc72 b i (f + 49) _ stk [(644, 8, 3)] (by simp [put, hr1]) (by simp [put])]
    simp [put, err]

theorem invoke_eq_paths (b : Barn) (i fee : Nat) (other : Regs) :
    invoke b i fee other = paths b i fee := by
  unfold invoke paths
  rw [run]
  simp only [show code[0]? = some 0x00000007000303b5 by rfl, Option.getD_some,
    show (0x00000007000303b5 : Nat) % 256 = 0xb5 by decide,
    show (0x00000007000303b5 : Nat) / 256 % 16 = 3 by decide,
    show (0x00000007000303b5 : Nat) / 4294967296 = 7 by decide,
    show (if (3 : Nat) < 32768 then 0 + 1 + 3 else 0 + 1 + 3 - 65536) = 4 by decide]
  by_cases hi : i ≤ 7
  · have hnot : ¬ 7 < i := by omega
    simp only [hi, hnot, ↓reduceIte]
    rw [run]
    simp only [show code[4]? = some 0x0000000002402079 by rfl, Option.getD_some,
      show (0x0000000002402079 : Nat) % 256 = 0x79 by decide,
      show (0x0000000002402079 : Nat) / 256 % 16 = 0 by decide,
      show (0x0000000002402079 : Nat) / 4096 % 16 = 2 by decide,
      show (0x0000000002402079 : Nat) / 65536 % 65536 = 576 by decide,
      effAddr, show (576 : Nat) < 32768 by decide, ↓reduceIte, Nat.zero_add,
      show ¬ (1024 ≤ 576 ∧ 576 + 8 ≤ 5120) by decide,
      independent, read_576]
    rw [run]
    simp only [show code[5]? = some 0x00000000000005b7 by rfl, Option.getD_some,
      show (0x00000000000005b7 : Nat) % 256 = 0xb7 by decide,
      show (0x00000000000005b7 : Nat) / 256 % 16 = 5 by decide,
      show (0x00000000000005b7 : Nat) / 4294967296 = 0 by decide]
    rw [run]
    simp only [show code[6]? = some 0x0000000000020015 by rfl, Option.getD_some,
      show (0x0000000000020015 : Nat) % 256 = 0x15 by decide,
      show (0x0000000000020015 : Nat) / 256 % 16 = 0 by decide,
      show (0x0000000000020015 : Nat) / 65536 % 65536 = 2 by decide,
      show (0x0000000000020015 : Nat) / 4294967296 = 0 by decide,
      show (if (2 : Nat) < 32768 then 6 + 1 + 2 else 6 + 1 + 2 - 65536) = 9 by decide,
      put_ne _ (by decide : 0 ≠ 5), put_eq]
    by_cases hst : b.totalStaked = 0
    · simp only [hst, ↓reduceIte]
      rw [run]
      simp only [show code[9]? = some 0x00000000003a0515 by rfl, Option.getD_some,
        show (0x00000000003a0515 : Nat) % 256 = 0x15 by decide,
        show (0x00000000003a0515 : Nat) / 256 % 16 = 5 by decide,
        show (0x00000000003a0515 : Nat) / 65536 % 65536 = 58 by decide,
        show (0x00000000003a0515 : Nat) / 4294967296 = 0 by decide,
        show (if (58 : Nat) < 32768 then 9 + 1 + 58 else 9 + 1 + 58 - 65536) = 68 by decide,
        put_eq, ↓reduceIte]
      rw [run_pc68 b i 66 _ (fun _ => none) [] (by simp [put])]
      simp [put]
    · simp only [hst, ↓reduceIte]
      rw [run]
      simp only [show code[7]? = some 0x00000000000045bf by rfl, Option.getD_some,
        show (0x00000000000045bf : Nat) % 256 = 0xbf by decide,
        show (0x00000000000045bf : Nat) / 256 % 16 = 5 by decide,
        show (0x00000000000045bf : Nat) / 4096 % 16 = 4 by decide,
        show (put (put (fun r => match r with | 1 => 640 | 2 => 0 | 3 => i | 4 => fee | 10 => 5120 | k => other k)
          0 b.totalStaked) 5 0) 4 = fee by simp [put]]
      rw [run]
      simp only [show code[8]? = some 0x0000000100000577 by rfl, Option.getD_some,
        show (0x0000000100000577 : Nat) % 256 = 0x77 by decide,
        show (0x0000000100000577 : Nat) / 256 % 16 = 5 by decide,
        show (0x0000000100000577 : Nat) / 4294967296 = 1 by decide, put_eq,
        show (2 : Nat) ^ 1 = 2 by decide]
      rw [run]
      simp only [show code[9]? = some 0x00000000003a0515 by rfl, Option.getD_some,
        show (0x00000000003a0515 : Nat) % 256 = 0x15 by decide,
        show (0x00000000003a0515 : Nat) / 256 % 16 = 5 by decide,
        show (0x00000000003a0515 : Nat) / 65536 % 65536 = 58 by decide,
        show (0x00000000003a0515 : Nat) / 4294967296 = 0 by decide,
        show (if (58 : Nat) < 32768 then 9 + 1 + 58 else 9 + 1 + 58 - 65536) = 68 by decide,
        put_eq]
      by_cases hsh : fee / 2 = 0
      · simp only [hsh, ↓reduceIte]
        rw [show (70 : Nat) = 64 + 6 by decide, run_pc68 b i 64 _ (fun _ => none) [] (by simp [put])]
        simp [put]
      · simp only [hsh, ↓reduceIte]
        rw [show (70 : Nat) = 9 + 61 by decide,
          show (4 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 10 by decide,
          run_pc10 b i 9 hi _ (fun _ => none) (by simp [put]) (by simp [put]) (by simp [put]) (by simp [put])]
        simp [put]
  · have hgt : 7 < i := by omega
    simp only [hi, hgt, ↓reduceIte]
    rw [run]
    simp only [show code[1]? = some 0x0000000100040162 by rfl, Option.getD_some,
      show (0x0000000100040162 : Nat) % 256 = 0x62 by decide,
      show (0x0000000100040162 : Nat) / 256 % 16 = 1 by decide,
      show (0x0000000100040162 : Nat) / 65536 % 65536 = 4 by decide,
      show (0x0000000100040162 : Nat) / 4294967296 = 1 by decide,
      effAddr, show (4 : Nat) < 32768 by decide, ↓reduceIte]
    rw [run]
    simp only [show code[2]? = some 0x00000001000002b7 by rfl, Option.getD_some,
      show (0x00000001000002b7 : Nat) % 256 = 0xb7 by decide,
      show (0x00000001000002b7 : Nat) / 256 % 16 = 2 by decide,
      show (0x00000001000002b7 : Nat) / 4294967296 = 1 by decide]
    rw [run]
    simp only [show code[3]? = some 0x0000000000440005 by rfl, Option.getD_some,
      show (0x0000000000440005 : Nat) % 256 = 0x05 by decide,
      show (0x0000000000440005 : Nat) / 65536 % 65536 = 68 by decide,
      show (if (68 : Nat) < 32768 then 3 + 1 + 68 else 3 + 1 + 68 - 65536) = 72 by decide]
    rw [show (73 : Nat) = 71 + 2 by decide, show (640 + 4 : Nat) = 644 by decide,
      run_pc72 b i 71 _ (fun _ => none) [(644, 4, 1)] (by simp [put]) (by simp [put])]
    simp [put, err]

-- Wrapping u64 arithmetic helper lemmas linking `paths` to `Fixed.creditFeeW`.

private theorem wrap_sub_eq {x y : Nat} (hx : x < modulus) (hle : y ≤ x) :
    (x + modulus - y) % modulus = x - y := by
  have h1 : x + modulus - y = (x - y) + modulus := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem wrap_add_lt_iff {x y : Nat} (hx : x < modulus) (hy : y < modulus) :
    (x + y) % modulus < x ↔ modulus ≤ x + y := by
  constructor
  · intro hlt
    by_cases h : x + y < modulus
    · rw [Nat.mod_eq_of_lt h] at hlt; omega
    · omega
  · intro hge
    have hsub : x + y - modulus < modulus := by omega
    have heq : x + y = (x + y - modulus) + modulus := by omega
    have hmod : (x + y) % modulus = x + y - modulus :=
      calc (x + y) % modulus
        _ = ((x + y - modulus) + modulus) % modulus := congrArg (· % modulus) heq
        _ = (x + y - modulus) % modulus := Nat.add_mod_right _ _
        _ = x + y - modulus := Nat.mod_eq_of_lt hsub
    rw [hmod]
    omega

private theorem toNat_ofNat64_lt {n : Nat} (h : n < Fixed.u64Limit) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

private theorem creditFee_success_eq (b : Fixed.BarnW) (i : Nat) (fee : Fixed.U64) (r : Regs)
    (hi : i < 8) (b' : Fixed.BarnW) (sh wf : Fixed.U64)
    (h : Fixed.creditFeeW b fee = some (b', (sh, wf))) :
    (if sh.toNat = 0 then
       invoke b.toBounty i fee.toNat r = success sh.toNat wf.toNat [] ∧ b' = b
     else if b.stream.pending.toNat + sh.toNat ≥ (b.stream.budget.toNat - b.stream.released.toNat) / 16 then
       invoke b.toBounty i fee.toNat r =
         success sh.toNat wf.toNat
           (rolloverUpdates i b'.stream.start.toNat b'.stream.budget.toNat b'.totalRewards.toNat) ∧
       b'.stream.released.toNat = 0 ∧ b'.stream.pending.toNat = 0
     else
       invoke b.toBounty i fee.toNat r =
         success sh.toNat wf.toNat
           (queueUpdates i b'.stream.pending.toNat b'.totalRewards.toNat) ∧
       b'.stream.start = b.stream.start ∧ b'.stream.budget = b.stream.budget ∧
       b'.stream.released = b.stream.released) ∧
    (b'.toBounty, (sh.toNat, wf.toNat)) = Bounty.creditFee b.toBounty fee.toNat := by
  have hsound : (b'.toBounty, (sh.toNat, wf.toNat)) = Bounty.creditFee b.toBounty fee.toNat :=
    Fixed.target.2.2.2.2.1 b fee b' sh wf h
  refine ⟨?_, hsound⟩
  rw [invoke_eq_paths]
  unfold paths
  have hnotgt : ¬ 7 < i := by omega
  simp only [hnotgt, ↓reduceIte, Fixed.BarnW.toBounty, Fixed.StreamW.toBounty]
  have hfee_lt : fee.toNat < modulus := by rw [modulus_eq]; exact fee.isLt
  have hbud_lt : b.stream.budget.toNat < modulus := by rw [modulus_eq]; exact b.stream.budget.isLt
  have hpnd_lt : b.stream.pending.toNat < modulus := by rw [modulus_eq]; exact b.stream.pending.isLt
  have htot_lt : b.totalRewards.toNat < modulus := by rw [modulus_eq]; exact b.totalRewards.isLt
  unfold Fixed.creditFeeW at h
  let share : Fixed.U64 :=
    if b.totalStaked.toNat = 0 then BitVec.ofNat 64 0 else BitVec.ofNat 64 (fee.toNat / 2)
  have hsh_eq : share.toNat = if b.totalStaked.toNat = 0 then 0 else fee.toNat / 2 := by
    dsimp only [share]
    split
    · rfl
    · exact toNat_ofNat64_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fee.isLt)
  have hsh_le : share.toNat ≤ fee.toNat := by
    rw [hsh_eq]; split
    · exact Nat.zero_le _
    · exact Nat.div_le_self _ _
  have hwf_some : Fixed.checkedSub64 fee share = some (BitVec.ofNat 64 (fee.toNat - share.toNat)) := by
    simp [Fixed.checkedSub64, hsh_le]
  rw [show (if b.totalStaked.toNat = 0 then BitVec.ofNat 64 0 else BitVec.ofNat 64 (fee.toNat / 2)) = share from rfl] at h
  simp only [hwf_some, bind, Option.bind] at h
  have hwf_val : (BitVec.ofNat 64 (fee.toNat - share.toNat)).toNat = fee.toNat - share.toNat :=
    toNat_ofNat64_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) fee.isLt)
  by_cases hst : b.totalStaked.toNat = 0
  · have hsh0 : share.toNat = 0 := by simp [hsh_eq, hst]
    simp only [hsh0, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [hsh0, hst, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt hfee_lt, toNat_ofNat64_lt fee.isLt, and_self]
  · have hsh_div : share.toNat = fee.toNat / 2 := by simp [hsh_eq, hst]
    by_cases hzero : share.toNat = 0
    · simp only [hzero, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hd0 : fee.toNat / 2 = 0 := by omega
      simp only [hzero, hst, hd0, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right,
        Nat.mod_eq_of_lt hfee_lt, toNat_ofNat64_lt fee.isLt, and_self]
    · simp only [hzero, ↓reduceIte] at h
      have hdne : fee.toNat / 2 ≠ 0 := by omega
      cases hleft : Fixed.checkedSub64 b.stream.budget b.stream.released with
      | none => simp [hleft] at h
      | some left =>
        simp only [hleft] at h
        unfold Fixed.checkedSub64 at hleft
        split at hleft
        · rename_i hrel_le
          injection hleft with hleft_eq
          have hleft_val : left.toNat = b.stream.budget.toNat - b.stream.released.toNat := by
            rw [← hleft_eq]
            exact toNat_ofNat64_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.stream.budget.isLt)
          cases hqueued : Fixed.checkedAdd64 b.stream.pending share with
          | none => simp [hqueued] at h
          | some queued =>
            simp only [hqueued] at h
            unfold Fixed.checkedAdd64 Fixed.toU64? at hqueued
            split at hqueued
            · rename_i hq_ok
              injection hqueued with hq_eq
              have hq_val : queued.toNat = b.stream.pending.toNat + share.toNat := by
                rw [← hq_eq]; exact toNat_ofNat64_lt hq_ok
              cases hbud : Fixed.checkedAdd64 left queued with
              | none => simp [hbud] at h
              | some budget =>
                simp only [hbud] at h
                unfold Fixed.checkedAdd64 Fixed.toU64? at hbud
                split at hbud
                · rename_i hbud_ok
                  injection hbud with hbud_eq
                  have hbud_val : budget.toNat = left.toNat + queued.toNat := by
                    rw [← hbud_eq]; exact toNat_ofNat64_lt hbud_ok
                  cases htot : Fixed.checkedAdd64 b.totalRewards share with
                  | none => simp [htot] at h
                  | some totalRewards' =>
                    simp only [htot] at h
                    unfold Fixed.checkedAdd64 Fixed.toU64? at htot
                    split at htot
                    · rename_i htot_ok
                      injection htot with htot_eq
                      have htot_val : totalRewards'.toNat = b.totalRewards.toNat + share.toNat := by
                        rw [← htot_eq]; exact toNat_ofNat64_lt htot_ok
                      have hleft_wrap :
                          (b.stream.budget.toNat + modulus - b.stream.released.toNat) % modulus =
                          left.toNat := by
                        rw [wrap_sub_eq hbud_lt hrel_le, hleft_val]
                      have hq_wrap : (b.stream.pending.toNat + fee.toNat / 2) % modulus = queued.toNat := by
                        rw [← hsh_div, Nat.mod_eq_of_lt (by rw [modulus_eq]; exact hq_ok), hq_val]
                      have hq_not_lt : ¬ queued.toNat < b.stream.pending.toNat := by omega
                      have hbud_wrap : (queued.toNat + left.toNat) % modulus = budget.toNat := by
                        rw [Nat.add_comm, Nat.mod_eq_of_lt (by rw [modulus_eq]; exact hbud_ok), hbud_val]
                      have hbud_not_lt : ¬ budget.toNat < queued.toNat := by omega
                      have htot_wrap :
                          (b.totalRewards.toNat + fee.toNat / 2) % modulus = totalRewards'.toNat := by
                        rw [← hsh_div, Nat.mod_eq_of_lt (by rw [modulus_eq]; exact htot_ok), htot_val]
                      have htot_not_lt : ¬ totalRewards'.toNat < b.totalRewards.toNat := by omega
                      have hwf_wrap' : (fee.toNat + modulus - fee.toNat / 2) % modulus =
                          fee.toNat - fee.toNat / 2 := by
                        rw [← hsh_div, wrap_sub_eq hfee_lt hsh_le]
                      have hwf_val' :
                          (BitVec.ofNat 64 (fee.toNat - fee.toNat / 2)).toNat =
                          fee.toNat - fee.toNat / 2 :=
                        toNat_ofNat64_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) fee.isLt)
                      have hcond_eq :
                          (queued.toNat ≥ left.toNat / 16) ↔
                          (b.stream.pending.toNat + share.toNat ≥
                            (b.stream.budget.toNat - b.stream.released.toNat) / 16) := by
                        rw [hq_val, hleft_val]
                      by_cases hroll : queued.toNat ≥ left.toNat / 16
                      · simp only [hroll, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl, rfl⟩
                        have hroll' : b.stream.pending.toNat + share.toNat ≥
                            (b.stream.budget.toNat - b.stream.released.toNat) / 16 :=
                          hcond_eq.1 hroll
                        have hroll_le : left.toNat / 16 ≤ queued.toNat := hroll
                        simp only [hzero, hroll', ↓reduceIte]
                        refine ⟨?_, rfl, rfl⟩
                        simp only [hst, hdne, hrel_le, hleft_wrap, hq_wrap, hq_not_lt,
                          hbud_wrap, hbud_not_lt, htot_wrap, htot_not_lt, hroll_le,
                          hwf_wrap', hsh_div, hwf_val', ↓reduceIte]
                      · simp only [hroll, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl, rfl⟩
                        have hroll' : ¬ (b.stream.pending.toNat + share.toNat ≥
                            (b.stream.budget.toNat - b.stream.released.toNat) / 16) :=
                          fun hp => hroll (hcond_eq.2 hp)
                        have hnot_le : ¬ left.toNat / 16 ≤ queued.toNat := hroll
                        simp only [hzero, hroll', ↓reduceIte, and_true]
                        simp only [hst, hdne, hrel_le, hleft_wrap, hq_wrap, hq_not_lt,
                          hbud_wrap, hbud_not_lt, htot_wrap, htot_not_lt, hnot_le,
                          hwf_wrap', hsh_div, hwf_val', ↓reduceIte]
                    · cases htot
                · cases hbud
            · cases hqueued
        · cases hleft

private theorem creditFee_error_eq (b : Fixed.BarnW) (i : Nat) (fee : Fixed.U64) (r : Regs)
    (hi : i < 8) (h : Fixed.creditFeeW b fee = none) :
    if b.stream.budget.toNat < b.stream.released.toNat then
      invoke b.toBounty i fee.toNat r = err 3 8
    else
      invoke b.toBounty i fee.toNat r = err 23 8 := by
  rw [invoke_eq_paths]
  unfold paths
  have hnotgt : ¬ 7 < i := by omega
  simp only [hnotgt, ↓reduceIte, Fixed.BarnW.toBounty, Fixed.StreamW.toBounty]
  have hbud_lt : b.stream.budget.toNat < modulus := by rw [modulus_eq]; exact b.stream.budget.isLt
  have hpnd_lt : b.stream.pending.toNat < modulus := by rw [modulus_eq]; exact b.stream.pending.isLt
  have htot_lt : b.totalRewards.toNat < modulus := by rw [modulus_eq]; exact b.totalRewards.isLt
  unfold Fixed.creditFeeW at h
  let share : Fixed.U64 :=
    if b.totalStaked.toNat = 0 then BitVec.ofNat 64 0 else BitVec.ofNat 64 (fee.toNat / 2)
  have hsh_eq : share.toNat = if b.totalStaked.toNat = 0 then 0 else fee.toNat / 2 := by
    dsimp only [share]
    split
    · rfl
    · exact toNat_ofNat64_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fee.isLt)
  have hsh_le : share.toNat ≤ fee.toNat := by
    rw [hsh_eq]; split
    · exact Nat.zero_le _
    · exact Nat.div_le_self _ _
  have hwf_some : Fixed.checkedSub64 fee share = some (BitVec.ofNat 64 (fee.toNat - share.toNat)) := by
    simp [Fixed.checkedSub64, hsh_le]
  rw [show (if b.totalStaked.toNat = 0 then BitVec.ofNat 64 0 else BitVec.ofNat 64 (fee.toNat / 2)) = share from rfl] at h
  simp only [hwf_some, bind, Option.bind] at h
  by_cases hst : b.totalStaked.toNat = 0
  · have hsh0 : share.toNat = 0 := by simp [hsh_eq, hst]
    simp [hsh0] at h
  · have hsh_div : share.toNat = fee.toNat / 2 := by simp [hsh_eq, hst]
    have hsh_lt : fee.toNat / 2 < modulus := by
      rw [modulus_eq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fee.isLt
    by_cases hzero : share.toNat = 0
    · simp [hzero] at h
    · simp only [hzero, ↓reduceIte] at h
      have hdne : fee.toNat / 2 ≠ 0 := by omega
      by_cases hrel_lt : b.stream.budget.toNat < b.stream.released.toNat
      · have hnotle : ¬ b.stream.released.toNat ≤ b.stream.budget.toNat := by omega
        simp [hrel_lt, hst, hdne, hnotle]
      · have hrel_le : b.stream.released.toNat ≤ b.stream.budget.toNat := by omega
        have hleft_some : Fixed.checkedSub64 b.stream.budget b.stream.released =
            some (BitVec.ofNat 64 (b.stream.budget.toNat - b.stream.released.toNat)) := by
          simp [Fixed.checkedSub64, hrel_le]
        rw [hleft_some] at h
        simp only at h
        have hleft_val : (BitVec.ofNat 64 (b.stream.budget.toNat - b.stream.released.toNat)).toNat =
            b.stream.budget.toNat - b.stream.released.toNat :=
          toNat_ofNat64_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.stream.budget.isLt)
        have hleft_lt : b.stream.budget.toNat - b.stream.released.toNat < modulus := by omega
        have hleft_wrap :
            (b.stream.budget.toNat + modulus - b.stream.released.toNat) % modulus =
            b.stream.budget.toNat - b.stream.released.toNat :=
          wrap_sub_eq hbud_lt hrel_le
        simp only [hrel_lt, hst, hdne, hrel_le, hleft_wrap, ↓reduceIte]
        by_cases hq_ov : modulus ≤ b.stream.pending.toNat + fee.toNat / 2
        · have hlt := (wrap_add_lt_iff hpnd_lt hsh_lt).2 hq_ov
          simp [hlt]
        · have hq_ok : b.stream.pending.toNat + share.toNat < Fixed.u64Limit := by
            rw [hsh_div, ← modulus_eq]; omega
          have hq_some : Fixed.checkedAdd64 b.stream.pending share =
              some (BitVec.ofNat 64 (b.stream.pending.toNat + share.toNat)) := by
            rw [Fixed.checkedAdd64, Fixed.toU64?, ite_eq_left hq_ok]
          rw [hq_some] at h
          simp only at h
          have hq_val : (BitVec.ofNat 64 (b.stream.pending.toNat + share.toNat)).toNat =
              b.stream.pending.toNat + fee.toNat / 2 := by
            rw [toNat_ofNat64_lt hq_ok, hsh_div]
          have hq_mod : (b.stream.pending.toNat + fee.toNat / 2) % modulus =
              b.stream.pending.toNat + fee.toNat / 2 :=
            Nat.mod_eq_of_lt (by omega)
          simp only [hq_mod]
          by_cases hbud_ov : modulus ≤ (b.stream.pending.toNat + fee.toNat / 2) +
              (b.stream.budget.toNat - b.stream.released.toNat)
          · have hlt := (wrap_add_lt_iff (by omega : b.stream.pending.toNat + fee.toNat / 2 < modulus)
              hleft_lt).2 hbud_ov
            simp [hlt]
          · have hbud_ok : (BitVec.ofNat 64 (b.stream.budget.toNat - b.stream.released.toNat)).toNat +
                (BitVec.ofNat 64 (b.stream.pending.toNat + share.toNat)).toNat < Fixed.u64Limit := by
              rw [hleft_val, hq_val, ← modulus_eq]; omega
            have hbud_some : Fixed.checkedAdd64
                (BitVec.ofNat 64 (b.stream.budget.toNat - b.stream.released.toNat))
                (BitVec.ofNat 64 (b.stream.pending.toNat + share.toNat)) =
                some (BitVec.ofNat 64
                  ((BitVec.ofNat 64 (b.stream.budget.toNat - b.stream.released.toNat)).toNat +
                   (BitVec.ofNat 64 (b.stream.pending.toNat + share.toNat)).toNat)) := by
              rw [Fixed.checkedAdd64, Fixed.toU64?, ite_eq_left hbud_ok]
            rw [hbud_some] at h
            simp only at h
            have hnot_lt_bud : ¬ ((b.stream.pending.toNat + fee.toNat / 2) +
                (b.stream.budget.toNat - b.stream.released.toNat)) % modulus <
                b.stream.pending.toNat + fee.toNat / 2 := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hnot_lt_bud, ↓reduceIte]
            by_cases htot_ov : modulus ≤ b.totalRewards.toNat + fee.toNat / 2
            · have hlt := (wrap_add_lt_iff htot_lt hsh_lt).2 htot_ov
              simp [hlt]
            · have htot_ok : b.totalRewards.toNat + share.toNat < Fixed.u64Limit := by
                rw [hsh_div, ← modulus_eq]; omega
              have htot_some : Fixed.checkedAdd64 b.totalRewards share =
                  some (BitVec.ofNat 64 (b.totalRewards.toNat + share.toNat)) := by
                rw [Fixed.checkedAdd64, Fixed.toU64?, ite_eq_left htot_ok]
              rw [htot_some] at h
              simp only at h
              split at h <;> cases h

private theorem updates_safe (i : Nat) (hi : i < 8) (active budget queued total : Nat) :
    (∀ w ∈ rolloverUpdates i active budget total,
      w.2.1 = 8 ∧ w.1 + 8 ≤ 600 ∧ (w.1 + 8 ≤ 640 ∨ 664 ≤ w.1) ∧ (w.1 + 8 ≤ 1024 ∨ 5120 ≤ w.1)) ∧
    (∀ w ∈ queueUpdates i queued total,
      w.2.1 = 8 ∧ w.1 + 8 ≤ 600 ∧ (w.1 + 8 ≤ 640 ∨ 664 ≤ w.1) ∧ (w.1 + 8 ≤ 1024 ∨ 5120 ≤ w.1)) ∧
    (i * 32 + 8 ≤ 8 + i * 32) ∧
    (8 + i * 32 + 8 ≤ 16 + i * 32) ∧
    (16 + i * 32 + 8 ≤ 24 + i * 32) ∧
    (24 + i * 32 + 8 ≤ 384 + i * 8) := by
  refine ⟨?_, ?_, by omega, by omega, by omega, by omega⟩
  · intro w hw
    simp only [rolloverUpdates, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by omega, Or.inl (by omega), Or.inl (by omega)⟩
  · intro w hw
    simp only [queueUpdates, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;>
      exact ⟨rfl, by omega, Or.inl (by omega), Or.inl (by omega)⟩

def Target : Prop :=
  (∀ b i fee other, invoke b i fee other = paths b i fee) ∧
  (∀ (b : Fixed.BarnW) (i : Nat) (fee : Fixed.U64) (r : Regs), i < 8 →
    (∀ b' sh wf, Fixed.creditFeeW b fee = some (b', (sh, wf)) →
      (if sh.toNat = 0 then
         invoke b.toBounty i fee.toNat r = success sh.toNat wf.toNat [] ∧ b' = b
       else if b.stream.pending.toNat + sh.toNat ≥ (b.stream.budget.toNat - b.stream.released.toNat) / 16 then
         invoke b.toBounty i fee.toNat r =
           success sh.toNat wf.toNat
             (rolloverUpdates i b'.stream.start.toNat b'.stream.budget.toNat b'.totalRewards.toNat) ∧
         b'.stream.released.toNat = 0 ∧ b'.stream.pending.toNat = 0
       else
         invoke b.toBounty i fee.toNat r =
           success sh.toNat wf.toNat
             (queueUpdates i b'.stream.pending.toNat b'.totalRewards.toNat) ∧
         b'.stream.start = b.stream.start ∧ b'.stream.budget = b.stream.budget ∧
         b'.stream.released = b.stream.released) ∧
      (b'.toBounty, (sh.toNat, wf.toNat)) = Bounty.creditFee b.toBounty fee.toNat) ∧
    (Fixed.creditFeeW b fee = none →
      if b.stream.budget.toNat < b.stream.released.toNat then
        invoke b.toBounty i fee.toNat r = err 3 8
      else
        invoke b.toBounty i fee.toNat r = err 23 8) ∧
    (BarnValid b.toBounty →
      b.totalRewards.toNat + barnFee b.totalStaked.toNat fee.toNat < Fixed.u64Limit →
      ∃ b' sh wf,
        Fixed.creditFeeW b fee = some (b', (sh, wf)) ∧
        (b'.toBounty, (sh.toNat, wf.toNat)) = Bounty.creditFee b.toBounty fee.toNat ∧
        (if sh.toNat = 0 then
           invoke b.toBounty i fee.toNat r = success sh.toNat wf.toNat [] ∧ b' = b
         else if b.stream.pending.toNat + sh.toNat ≥ (b.stream.budget.toNat - b.stream.released.toNat) / 16 then
           invoke b.toBounty i fee.toNat r =
             success sh.toNat wf.toNat
               (rolloverUpdates i b'.stream.start.toNat b'.stream.budget.toNat b'.totalRewards.toNat) ∧
           b'.stream.released.toNat = 0 ∧ b'.stream.pending.toNat = 0
         else
           invoke b.toBounty i fee.toNat r =
             success sh.toNat wf.toNat
               (queueUpdates i b'.stream.pending.toNat b'.totalRewards.toNat) ∧
           b'.stream.start = b.stream.start ∧ b'.stream.budget = b.stream.budget ∧
           b'.stream.released = b.stream.released))) ∧
  (∀ i, i < 8 → ∀ active budget queued total,
    (∀ w ∈ rolloverUpdates i active budget total,
      w.2.1 = 8 ∧ w.1 + 8 ≤ 600 ∧ (w.1 + 8 ≤ 640 ∨ 664 ≤ w.1) ∧ (w.1 + 8 ≤ 1024 ∨ 5120 ≤ w.1)) ∧
    (∀ w ∈ queueUpdates i queued total,
      w.2.1 = 8 ∧ w.1 + 8 ≤ 600 ∧ (w.1 + 8 ≤ 640 ∨ 664 ≤ w.1) ∧ (w.1 + 8 ≤ 1024 ∨ 5120 ≤ w.1)) ∧
    (i * 32 + 8 ≤ 8 + i * 32) ∧
    (8 + i * 32 + 8 ≤ 16 + i * 32) ∧
    (16 + i * 32 + 8 ≤ 24 + i * 32) ∧
    (24 + i * 32 + 8 ≤ 384 + i * 8))

theorem target : Target := by
  refine ⟨invoke_eq_paths, ?_, updates_safe⟩
  intro b i fee r hi
  refine ⟨creditFee_success_eq b i fee r hi, creditFee_error_eq b i fee r hi, ?_⟩
  intro hval hfunded
  obtain ⟨b', sh, wf, hok, hmodel⟩ := Fixed.target.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b fee hval hfunded
  have hbridge := (creditFee_success_eq b i fee r hi b' sh wf hok).1
  exact ⟨b', sh, wf, hok, hmodel, hbridge⟩

end FeeCode

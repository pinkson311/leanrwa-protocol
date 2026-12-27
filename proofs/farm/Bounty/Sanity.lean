import Bounty

namespace Bounty.Sanity

def venue : Venue := ⟨10, 20, 30, 40⟩
def sale : Receipt := ⟨false, 744, true, 2, 10, 20, 30, 50, true, true, true⟩
def custody : Custody := ⟨20, 50, 50, 40, 1, false, false, 1⟩

def accepted : Prop :=
  bindPosition venue sale custody true = some 50

def rejected : Prop :=
  bindPosition venue {sale with creatorFor := 31} custody true = none ∧
  bindPosition venue {sale with status := 1} custody true = none ∧
  bindPosition venue {sale with nft := 51} custody true = none ∧
  bindPosition venue {sale with pair := 21} custody true = none ∧
  bindPosition venue {sale with token := 11} custody true = none ∧
  bindPosition venue {sale with ownerIsInstant := false} custody true = none ∧
  bindPosition venue {sale with validTerms := false} custody true = none ∧
  bindPosition venue {sale with validFees := false} custody true = none ∧
  bindPosition venue sale {custody with owner := 41} true = none ∧
  bindPosition venue sale {custody with delegated := true} true = none ∧
  bindPosition venue sale {custody with closeAuthority := true} true = none ∧
  bindPosition venue sale custody false = none

-- Concrete witnesses for LeanRWA v2 economics.
def earlyCheck : Prop :=
  harvestSettlement (1_000 * 10 ^ 6) (earlyHarvestSecs - 1) farmReserve =
    (850 * 10 ^ 6, 150 * 10 ^ 6)

def growingCheck : Prop :=
  harvestSettlement (1_000 * 10 ^ 6) growingSecs farmReserve =
    (1_500 * 10 ^ 6, 0)

def goldenCheck : Prop :=
  harvestSettlement (1_000 * 10 ^ 6) goldenSecs farmReserve =
    (2_000 * 10 ^ 6, 0)

def barnSplitCheck : Prop :=
  barnFee (50_000 * 10 ^ 6) (10 * 10 ^ 6) = 5 * 10 ^ 6 ∧
  walletFee (50_000 * 10 ^ 6) (10 * 10 ^ 6) = 5 * 10 ^ 6 ∧
  barnFee 0 (10 * 10 ^ 6) = 0 ∧
  walletFee 0 (10 * 10 ^ 6) = 10 * 10 ^ 6

def perPoolCheck : Prop :=
  perPoolDailyBase = 150 * 10 ^ 6 ∧ perPoolDailyBase * 2 = 300 * 10 ^ 6

theorem satisfiable :
    accepted ∧ earlyCheck ∧ growingCheck ∧ goldenCheck ∧ barnSplitCheck ∧ perPoolCheck := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold accepted; decide
  · unfold earlyCheck; decide
  · unfold growingCheck; decide
  · unfold goldenCheck; decide
  · unfold barnSplitCheck; decide
  · unfold perPoolCheck; decide

-- A broken settlement that forgets the 15% early-harvest burn must fail `earlyCheck`.
def buggyHarvest (baseDue _age vault : Nat) : Nat × Nat :=
  (Nat.min baseDue vault, 0)

theorem discriminates :
    rejected ∧
    earlyCheck ∧
    buggyHarvest (1_000 * 10 ^ 6) (earlyHarvestSecs - 1) farmReserve ≠
      (850 * 10 ^ 6, 150 * 10 ^ 6) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rejected
    repeat' (first | constructor | decide)
  · unfold earlyCheck; decide
  · decide

end Bounty.Sanity

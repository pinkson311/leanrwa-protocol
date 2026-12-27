import Bounty

namespace Solution
open Bounty

private theorem binding_proof : Binding := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v r c f k
    unfold bindPosition selectNft
    by_cases h1 : r.executable = false ∧ r.len = 744 ∧ r.creatorFor = v.creator ∧
        r.launchTag = true ∧ r.status = 2 ∧ r.token = v.token ∧ r.pair = v.pair ∧
        r.ownerIsInstant = true ∧ r.validTerms = true ∧ r.validFees = true
    · simp [h1]
      by_cases h2 : f = true ∧ c.pair = v.pair ∧ c.positionMint = r.nft ∧ c.tokenMint = r.nft ∧
          c.owner = v.issuer ∧ c.amount = 1 ∧ c.delegated = false ∧
          c.state = 1 ∧ c.closeAuthority = false
      · simp [h2, eq_comm]
      · simp [h2]
        intro hf hcp hk hpm htm ho ha hd hca hst
        exact h2 ⟨hf, h1.2.2.2.2.2.2.1 ▸ hcp, hk ▸ hpm, hk ▸ (htm.trans hpm), ho, ha, hd, hst, hca⟩
    · simp [h1]
      intro _ he hl hlt hs hc ht hp hi hvt hvf
      exact False.elim (h1 ⟨he, hl, hc, hlt, hs, ht, hp, hi, hvt, hvf⟩)
  · intro v r c f h; simp [bindPosition, selectNft, h]
  · intro v r c f h; simp [bindPosition, selectNft, h]
  · intro v r c f h; simp [bindPosition, selectNft, h]

private theorem deposit_conservation_proof : DepositConservation := by
  intro gross bps h
  obtain ⟨hgross, rfl⟩ := h
  unfold net fee
  have hfee : gross * 500 / 10_000 = gross / 20 := by
    have : (10_000 : Nat) = 500 * 20 := by decide
    rw [this, Nat.mul_comm gross 500, Nat.mul_div_mul_left _ _ (by decide : 0 < 500)]
  rw [hfee]
  omega

private theorem fixed_vault_and_crop_growth_proof : FixedVaultAndCropGrowth := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- payout + burn <= vault
    intro baseDue age vault
    unfold harvestSettlement
    split
    · simp
    · split
      · dsimp only
        have hburn : Nat.min baseDue vault * earlyBurnBps / 10_000 ≤ Nat.min baseDue vault := by
          have : Nat.min baseDue vault * earlyBurnBps ≤ Nat.min baseDue vault * 10_000 :=
            Nat.mul_le_mul_left _ (by decide : earlyBurnBps ≤ 10_000)
          have hdiv := Nat.div_le_div_right (c := 10_000) this
          rw [Nat.mul_div_cancel _ (by decide : 0 < 10_000)] at hdiv
          exact hdiv
        have hmin : Nat.min baseDue vault ≤ vault := Nat.min_le_right _ _
        omega
      · dsimp only
        have hmin : Nat.min
            (if age ≥ goldenSecs then baseDue * 2
             else if age ≥ growingSecs then baseDue + baseDue / 2
             else baseDue) vault ≤ vault := Nat.min_le_right _ _
        omega
  · -- Early harvest (<48h) exact conservation
    intro baseDue age vault hbase hvault hage
    unfold harvestSettlement
    have hnot0 : ¬(baseDue = 0 ∨ vault = 0) := by omega
    simp only [hnot0, hage, ↓reduceIte]
    have hburn : Nat.min baseDue vault * earlyBurnBps / 10_000 ≤ Nat.min baseDue vault := by
      have : Nat.min baseDue vault * earlyBurnBps ≤ Nat.min baseDue vault * 10_000 :=
        Nat.mul_le_mul_left _ (by decide : earlyBurnBps ≤ 10_000)
      have hdiv := Nat.div_le_div_right (c := 10_000) this
      rw [Nat.mul_div_cancel _ (by decide : 0 < 10_000)] at hdiv
      exact hdiv
    exact ⟨by omega, trivial⟩
  · -- Mature harvests (>=48h) burn zero LRWA
    intro baseDue age vault hage
    unfold harvestSettlement
    split
    · rfl
    · have hnot : ¬(age < earlyHarvestSecs) := by omega
      simp [hnot]
  · -- Fixed supply non-increasing
    intro supply burn hsup
    unfold supplyAfterExit
    omega

private theorem full_payment (b : Budget) (base age : Nat) (h : backed b)
    (due : base ≤ outstanding b) :
    let res := harvestSettlement base age (farmReserve - b.claimed)
    res.1 + res.2 = (if age ≥ goldenSecs then 2 * base else if age ≥ growingSecs then base + base / 2 else base) ∧
    res.2 = (if age < earlyHarvestSecs then base * earlyBurnBps / 10_000 else 0) := by
  unfold backed committed outstanding at h
  unfold outstanding at due
  have enough : 2 * base < farmReserve - b.claimed := by omega
  have nz : farmReserve - b.claimed ≠ 0 := by omega
  have h1 : Nat.min base (farmReserve - b.claimed) = base := Nat.min_eq_left (by omega)
  have h2 : Nat.min (base * 2) (farmReserve - b.claimed) = base * 2 := Nat.min_eq_left (by omega)
  have h3 : Nat.min (base + base / 2) (farmReserve - b.claimed) = base + base / 2 := Nat.min_eq_left (by omega)
  by_cases z : base = 0
  · simp [z, harvestSettlement]
  by_cases early : age < earlyHarvestSecs
  · have ng : ¬age ≥ goldenSecs := by unfold goldenSecs; unfold earlyHarvestSecs at early; omega
    have nm : ¬age ≥ growingSecs := by unfold growingSecs; unfold earlyHarvestSecs at early; omega
    simp [harvestSettlement, z, nz, early, ng, nm, h1, earlyBurnBps]
    omega
  by_cases gold : age ≥ goldenSecs
  · simp [harvestSettlement, z, nz, early, gold, h2]; omega
  by_cases grow : age ≥ growingSecs
  · simp [harvestSettlement, z, nz, early, gold, grow, h3]
  · simp [harvestSettlement, z, nz, early, gold, grow, h1]

private theorem spend_ok (b : Budget) (base age : Nat) (h : backed b)
    (due : base ≤ outstanding b) :
    backed (spend b base age) ∧
    outstanding (spend b base age) + base = outstanding b ∧
    committed (spend b base age) ≤ committed b := by
  have pay := (full_payment b base age h due).1
  have limit : (harvestSettlement base age (farmReserve - b.claimed)).1 +
       (harvestSettlement base age (farmReserve - b.claimed)).2 ≤ 2 * base := by
    rw [pay]
    split <;> first | omega | (split <;> omega)
  unfold backed committed outstanding at h
  unfold outstanding at due
  dsimp only [backed, committed, outstanding, spend]
  omega

private theorem reserve_law : ReserveLaw := by
  constructor
  · intro b path
    have h : backed b := by
      induction path with
      | initial => unfold backed committed outstanding farmReserve; decide
      | accrue threshold base _ cap ih =>
        unfold capacity committed outstanding at cap
        unfold backed committed outstanding at ih
        dsimp only [backed, committed, outstanding, grant]
        omega
      | exit base age _ due ih => exact (spend_ok _ base age ih due).1
    refine ⟨h, ?_⟩
    unfold backed committed outstanding at h
    unfold outstanding
    omega
  · intro b base age h due
    have payment := full_payment b base age h due
    exact ⟨payment.1, payment.2, rfl, (spend_ok b base age h due).2⟩

private theorem weighted_timestamp_safe_proof : WeightedTimestampSafe := by
  intro oldBal oldTs added now hbal hts hle
  unfold weightedStakedAt
  have hne : ¬(oldBal = 0 ∨ oldTs = 0) := by omega
  simp only [hne, ↓reduceIte]
  have hpos : 0 < oldBal + added := by omega
  constructor
  · have h1 : oldTs * (oldBal + added) ≤ oldBal * oldTs + added * now := by
      rw [Nat.mul_add, Nat.mul_comm oldTs oldBal]
      have : oldTs * added ≤ added * now := by
        rw [Nat.mul_comm oldTs added]
        exact Nat.mul_le_mul_left added hle
      omega
    exact (Nat.le_div_iff_mul_le hpos).2 h1
  · have h2 : oldBal * oldTs + added * now ≤ now * (oldBal + added) := by
      rw [Nat.mul_add, Nat.mul_comm now added]
      have : oldBal * oldTs ≤ now * oldBal := by
        rw [Nat.mul_comm now oldBal]
        exact Nat.mul_le_mul_left oldBal hle
      omega
    have hdiv := Nat.div_le_div_right (c := oldBal + added) h2
    rw [Nat.mul_div_cancel _ hpos] at hdiv
    exact hdiv

private theorem barn_conservation_proof : BarnConservation := by
  refine ⟨?_, ?_, ?_⟩
  · intro totalStaked feeAmt
    unfold walletFee barnFee
    split
    · simp
    · have : feeAmt / 2 ≤ feeAmt := Nat.div_le_self feeAmt 2
      omega
  · intro feeAmt
    unfold walletFee barnFee
    simp
  · intro totalStaked feeAmt hpos
    unfold walletFee barnFee
    have hne : totalStaked ≠ 0 := by omega
    simp [hne]

private theorem halving_bounded_proof : HalvingBounded := by
  intro t
  cases t with
  | zero =>
    unfold halvingThreshold
    exact Nat.div_le_self farmReserve 2
  | succ k =>
    unfold halvingThreshold
    exact Nat.min_le_right _ _

theorem target : Target :=
  ⟨binding_proof, deposit_conservation_proof, fixed_vault_and_crop_growth_proof,
   weighted_timestamp_safe_proof, barn_conservation_proof, halving_bounded_proof, reserve_law⟩

end Solution

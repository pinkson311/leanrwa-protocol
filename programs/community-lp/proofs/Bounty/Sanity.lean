import Bounty

namespace Bounty.Sanity
open Bounty

def s0 : State :=
  { vaultLocked := minPosition
    vaultUnlocked := 0
    vaultVested := 0
    vaultPending := 0
    feeWalletPaid := 0
    memberPaid := 0
    compoundY := 0
    compoundedWsol := 0
    rescuedWsol := 0
    totalToCompound := 0
    totalDirectCompoundY := 0
    totalLockedAdded := minPosition
    lastVaultClaim := 1000
    lastCompound := 1000
    poolY := 50000000000
    poolSpot := 1000000
    poolHealthy := true
    memberUnlocked := minPosition
    memberLocked := 0
    memberPending := 0
    memberLastClaim := 1000
    memberClosed := false }

def s1 : State :=
  { s0 with
    lastVaultClaim := 1300
    feeWalletPaid := 150000
    compoundY := 150000
    totalToCompound := 150000 }

def s2 : State :=
  { s1 with
    compoundY := 250000
    totalDirectCompoundY := 100000 }

def s3 : State :=
  { s2 with
    memberUnlocked := 0
    memberLocked := minPosition }

def s4 : State :=
  { s3 with
    memberLastClaim := 1300
    memberPaid := 50000
    compoundY := 300000
    totalToCompound := 200000 }

def s5 : State :=
  { s4 with
    vaultLocked := minPosition + 1000000
    compoundY := 0
    compoundedWsol := 300000
    totalLockedAdded := minPosition + 1000000
    poolSpot := 1005000
    lastCompound := 1300 }

def s6 : State :=
  { s5 with
    compoundY := 100000
    totalDirectCompoundY := 200000 }

def s7 : State :=
  { s6 with poolHealthy := false }

def s8 : State :=
  { s7 with
    compoundY := 0
    rescuedWsol := 100000
    feeWalletPaid := 250000
    lastCompound := 1300 + rescueDelay }

theorem non_vacuous :
    ∃ a b : State, InitOk a ∧ Reachable a b ∧
      a.vaultLocked < b.vaultLocked ∧
      a.memberLocked < b.memberLocked ∧
      0 < b.feeWalletPaid ∧
      0 < b.memberPaid ∧
      0 < b.totalDirectCompoundY ∧
      0 < b.compoundedWsol ∧
      0 < b.rescuedWsol := by
  have hInit : InitOk s0 :=
    { unlockedZero := rfl
      vestedZero := rfl
      lockedPos := Nat.pos_of_ne_zero (by simp [s0, minPosition])
      lockedMin := Nat.le_refl _
      lockedTracked := rfl
      feeConserved := rfl
      healthy := rfl
      spotPos := by simp [s0] }
  have h1 : Step s0 (.claimVault true 1300 300000) s1 :=
    Step.claimVault s0 s1 true 1300 300000 rfl (by simp [claimDue, claimCooldown, s0]) (by decide) (by rfl)
  have h2 : Step s1 (.donateCompoundY 100000) s2 :=
    Step.donateCompoundY s1 s2 100000 (by decide) (by simp [s2, s1, s0])
  have h3 : Step s2 (.lockMember true minPosition minPosition) s3 :=
    Step.lockMember s2 s3 true minPosition minPosition rfl rfl rfl (Nat.le_refl _) (by simp [s2, s1, s0])
      (Or.inl (by simp [s2, s1, s0])) (by simp [s3, s2, s1, s0])
  have h4 : Step s3 (.claimMember 1300 100000) s4 :=
    Step.claimMember s3 s4 1300 100000 rfl (by simp [claimDue, claimCooldown, s3, s2, s1, s0]) (by decide) (by rfl)
  have h5 : Step s4 (.compound 1300 300000 1000000 1005000) s5 :=
    Step.compound s4 s5 1300 300000 1000000 1005000
      rfl
      (by simp [compoundDue, compoundCooldown, s4, s3, s2, s1, s0])
      (by simp [postSpotWithinCap, s4, s3, s2, s1, s0])
      (by simp [minCompoundWsol, compoundCap, s4, s3, s2, s1, s0])
      (by decide)
      (by simp [compoundCap, s4, s3, s2, s1, s0])
      (by decide)
      (by rfl)
  have h6 : Step s5 (.donateCompoundY 100000) s6 :=
    Step.donateCompoundY s5 s6 100000 (by decide) (by rfl)
  have h7 : Step s6 .disablePool s7 :=
    Step.disablePool s6 s7 rfl
  have h8 : Step s7 (.rescueCompound true (1300 + rescueDelay)) s8 :=
    Step.rescueCompound s7 s8 true (1300 + rescueDelay) rfl rfl
      (by show 1300 + rescueDelay ≤ 1300 + rescueDelay; exact Nat.le_refl _)
      (by show 0 < 100000; decide)
      (by rfl)
  refine ⟨s0, s8, hInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Reachable.step (Reachable.step (Reachable.step (Reachable.step (Reachable.step
      (Reachable.step (Reachable.step (Reachable.step (Reachable.refl s0) h1) h2) h3) h4) h5) h6) h7) h8
  · show minPosition < minPosition + 1000000
    exact Nat.lt_add_of_pos_right (by decide)
  · show 0 < minPosition
    exact Nat.pos_of_ne_zero (by simp [minPosition])
  · show 0 < 250000; decide
  · show 0 < 50000; decide
  · show 0 < 200000; decide
  · show 0 < 300000; decide
  · show 0 < 100000; decide

end Bounty.Sanity

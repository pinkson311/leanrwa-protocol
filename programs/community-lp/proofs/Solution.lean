import Bounty

namespace Solution
open Bounty

theorem split_conservation_law : SplitConservationLaw := by
  intro due
  unfold splitFee
  omega

theorem permanent_lock_law : PermanentLockLaw := by
  intro s s' hInit hReach
  induction hReach with
  | refl =>
    exact ⟨hInit.unlockedZero, hInit.vestedZero, Nat.le_refl _, hInit.lockedTracked, Nat.le_refl _⟩
  | step _ hStep ih =>
    obtain ⟨hU, hV, hLe, hTr, hMemLk⟩ := ih
    cases hStep with
    | addMember _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hU, hV, hLe, hTr, hMemLk⟩
    | removeMember _ _ _ _ _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hU, hV, hLe, hTr, hMemLk⟩
    | claimMember _ _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hU, hV, hLe, hTr, hMemLk⟩
    | closeMember _ _ _ _ _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hU, hV, hLe, hTr, hMemLk⟩
    | lockMember _ _ _ _ _ _ _ _ _ _ hNext =>
      subst hNext
      dsimp only
      exact ⟨hU, hV, hLe, hTr, Nat.le_trans hMemLk (Nat.le_add_right _ _)⟩
    | claimVault _ _ _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hU, hV, hLe, hTr, hMemLk⟩
    | donateCompoundY _ _ _ hNext =>
      subst hNext
      exact ⟨hU, hV, hLe, hTr, hMemLk⟩
    | compound _ _ _ _ _ _ _ _ _ _ _ hAddPos hNext =>
      subst hNext
      dsimp only
      exact ⟨rfl, rfl, Nat.le_trans hLe (Nat.le_add_right _ _), by omega, hMemLk⟩
    | addPermanent _ _ _ _ _ _ hNext =>
      subst hNext
      dsimp only
      exact ⟨rfl, rfl, Nat.le_trans hLe (Nat.le_add_right _ _), by omega, hMemLk⟩
    | disablePool _ hNext =>
      subst hNext
      exact ⟨hU, hV, hLe, hTr, hMemLk⟩
    | rescueCompound _ _ _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hU, hV, hLe, hTr, hMemLk⟩

theorem fee_conservation_law : FeeConservationLaw := by
  intro s s' hInit hReach
  induction hReach with
  | refl =>
    exact ⟨hInit.feeConserved, Nat.le_refl _, Nat.le_refl _⟩
  | step _ hStep ih =>
    obtain ⟨hCons, hFw, hMem⟩ := ih
    cases hStep with
    | addMember _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hCons, hFw, hMem⟩
    | removeMember _ _ _ _ _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hCons, hFw, hMem⟩
    | claimMember _ _ _ _ _ _ hNext =>
      subst hNext
      dsimp only
      exact ⟨by omega, hFw, Nat.le_trans hMem (Nat.le_add_right _ _)⟩
    | closeMember _ _ _ _ _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hCons, hFw, hMem⟩
    | lockMember _ _ _ _ _ _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hCons, hFw, hMem⟩
    | claimVault _ _ _ _ _ _ _ hNext =>
      subst hNext
      dsimp only
      exact ⟨by omega, Nat.le_trans hFw (Nat.le_add_right _ _), hMem⟩
    | donateCompoundY _ _ _ hNext =>
      subst hNext
      dsimp only
      exact ⟨by omega, hFw, hMem⟩
    | compound _ _ _ _ _ _ _ _ _ _ hUsedCap _ hNext =>
      subst hNext
      dsimp only
      have hUseLe : _ ≤ _ := Nat.le_trans hUsedCap (Nat.min_le_left _ _)
      exact ⟨by omega, hFw, hMem⟩
    | addPermanent _ _ _ _ _ _ hNext =>
      subst hNext
      exact ⟨hCons, hFw, hMem⟩
    | disablePool _ hNext =>
      subst hNext
      exact ⟨hCons, hFw, hMem⟩
    | rescueCompound _ _ _ _ _ _ _ hNext =>
      subst hNext
      dsimp only
      exact ⟨by omega, Nat.le_trans hFw (Nat.le_add_right _ _), hMem⟩

theorem auth_and_close_law : AuthAndCloseLaw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s s' isOwner delta accrued hStep
    cases hStep with
    | removeMember _ _ _ _ hOwner => exact hOwner
  · intro s s' isOwner delta expectedUnlocked hStep
    cases hStep with
    | lockMember _ _ _ _ hOwner _ hSnap => exact ⟨hOwner, hSnap⟩
  · intro s s' destIsFeeWallet now due hStep
    cases hStep with
    | claimVault _ _ _ _ hDst => exact hDst
  · intro s s' isOwner accrued hStep
    cases hStep with
    | closeMember _ _ _ hOwner _ hEmpty hLockedZero hPend hAcc hNext =>
      subst hNext
      exact ⟨hOwner, hEmpty, hLockedZero, hPend, hAcc, rfl⟩

theorem compound_cap_and_rescue_law : CompoundCapAndRescueLaw := by
  refine ⟨?_, ?_⟩
  · intro s s' now usedWsol addedL postSpot hStep
    cases hStep with
    | compound _ _ _ _ _ hHealthy _ hPostGuard hMinUse _ hUsedCap hAddPos hNext =>
      subst hNext
      dsimp only
      exact ⟨hHealthy, hPostGuard, hMinUse, Nat.le_trans hUsedCap (Nat.min_le_right _ _), by omega⟩
  · intro s s' destIsFeeWallet now hStep
    cases hStep with
    | rescueCompound _ _ _ hDst hUnhealthy hDelay _ hNext =>
      subst hNext
      exact ⟨hDst, hUnhealthy, hDelay, rfl⟩

theorem target : Bounty.Target :=
  ⟨split_conservation_law, permanent_lock_law, fee_conservation_law,
   auth_and_close_law, compound_cap_and_rescue_law⟩

end Solution

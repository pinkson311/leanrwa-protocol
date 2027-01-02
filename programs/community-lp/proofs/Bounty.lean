import Std

namespace Bounty

def minPosition : Nat := 2 * 2^64
def claimCooldown : Nat := 300
def compoundCooldown : Nat := 120
def rescueDelay : Nat := 30 * 86400
def minCompoundWsol : Nat := 100000

/-- Split claimed fees 50/50: (compoundShare, recipientPayout). Odd lamport favors recipient. -/
def splitFee (due : Nat) : Nat × Nat :=
  (due / 2, due - due / 2)

def claimDue (now last : Nat) : Prop :=
  last + claimCooldown ≤ now

def compoundDue (now last : Nat) : Prop :=
  last + compoundCooldown ≤ now

def rescueDue (now lastCompound : Nat) : Prop :=
  lastCompound + rescueDelay ≤ now

/-- Pool #1-independent post-swap spot impact cap (<= +3% spot rise from pre-swap spot). -/
def postSpotWithinCap (preSpot postSpot : Nat) : Prop :=
  0 < preSpot ∧ preSpot ≤ postSpot ∧ 100 * postSpot ≤ 103 * preSpot

/-- Cap compound wSOL usage per tx at 1% of active Pool #2 wSOL. -/
def compoundCap (availY poolY : Nat) : Nat :=
  min availY (poolY / 100)

/-- Abstract state of the Pool #1-independent Hybrid Permanent Community LP Vault and one tracked member. -/
structure State where
  vaultLocked : Nat
  vaultUnlocked : Nat
  vaultVested : Nat
  vaultPending : Nat
  feeWalletPaid : Nat
  memberPaid : Nat
  compoundY : Nat
  compoundedWsol : Nat
  rescuedWsol : Nat
  totalToCompound : Nat
  totalDirectCompoundY : Nat
  totalLockedAdded : Nat
  lastVaultClaim : Nat
  lastCompound : Nat
  poolY : Nat
  poolSpot : Nat
  poolHealthy : Bool
  memberUnlocked : Nat
  memberLocked : Nat
  memberPending : Nat
  memberLastClaim : Nat
  memberClosed : Bool

structure InitOk (s : State) : Prop where
  unlockedZero : s.vaultUnlocked = 0
  vestedZero : s.vaultVested = 0
  lockedPos : 0 < s.vaultLocked
  lockedMin : minPosition ≤ s.vaultLocked
  lockedTracked : s.totalLockedAdded = s.vaultLocked
  feeConserved :
    s.compoundY + s.compoundedWsol + s.rescuedWsol =
      s.totalToCompound + s.totalDirectCompoundY
  healthy : s.poolHealthy = true
  spotPos : 0 < s.poolSpot

inductive Action where
  | addMember (isOwner : Bool) (delta : Nat)
  | removeMember (isOwner : Bool) (delta : Nat) (accrued : Nat)
  | claimMember (now due : Nat)
  | closeMember (isOwner : Bool) (accrued : Nat)
  | lockMember (isOwner : Bool) (delta expectedUnlocked : Nat)
  | claimVault (destIsFeeWallet : Bool) (now due : Nat)
  | donateCompoundY (amount : Nat)
  | compound (now usedWsol addedL postSpot : Nat)
  | addPermanent (isOwner : Bool) (addedL : Nat)
  | disablePool
  | rescueCompound (destIsFeeWallet : Bool) (now : Nat)

/-- Transition relation mirroring `programs/community-lp/src/lib.rs` invariants (abstract Nat model). -/
inductive Step : State → Action → State → Prop where
  | addMember (s s' : State) (isOwner : Bool) (delta : Nat)
      (hOwner : isOwner = true)
      (hMin : minPosition ≤ s.memberUnlocked + s.memberLocked + delta)
      (hNext : s' = { s with
        memberUnlocked := s.memberUnlocked + delta
        memberClosed := false }) :
      Step s (.addMember isOwner delta) s'

  | removeMember (s s' : State) (isOwner : Bool) (delta accrued : Nat)
      (hOwner : isOwner = true)
      (hOpen : s.memberClosed = false)
      (hPos : 0 < delta)
      (hLe : delta ≤ s.memberUnlocked)
      (hRem : s.memberUnlocked - delta = 0 ∨ minPosition ≤ s.memberUnlocked - delta)
      (hNext : s' = { s with
        memberUnlocked := s.memberUnlocked - delta
        memberPending := accrued }) :
      Step s (.removeMember isOwner delta accrued) s'

  | claimMember (s s' : State) (now due : Nat)
      (hOpen : s.memberClosed = false)
      (hCd : claimDue now s.memberLastClaim)
      (hPos : 0 < due)
      (hNext : s' = { s with
        memberPending := 0
        memberLastClaim := now
        memberPaid := s.memberPaid + (splitFee due).2
        compoundY := s.compoundY + (splitFee due).1
        totalToCompound := s.totalToCompound + (splitFee due).1 }) :
      Step s (.claimMember now due) s'

  | closeMember (s s' : State) (isOwner : Bool) (accrued : Nat)
      (hOwner : isOwner = true)
      (hOpen : s.memberClosed = false)
      (hEmpty : s.memberUnlocked = 0)
      (hLockedZero : s.memberLocked = 0)
      (hPending : s.memberPending = 0)
      (hAccrued : accrued = 0)
      (hNext : s' = { s with memberClosed := true }) :
      Step s (.closeMember isOwner accrued) s'

  | lockMember (s s' : State) (isOwner : Bool) (delta expectedUnlocked : Nat)
      (hOwner : isOwner = true)
      (hOpen : s.memberClosed = false)
      (hSnap : s.memberUnlocked = expectedUnlocked)
      (hMin : minPosition ≤ delta)
      (hLe : delta ≤ s.memberUnlocked)
      (hRem : s.memberUnlocked - delta = 0 ∨ minPosition ≤ s.memberUnlocked - delta)
      (hNext : s' = { s with
        memberUnlocked := s.memberUnlocked - delta
        memberLocked := s.memberLocked + delta }) :
      Step s (.lockMember isOwner delta expectedUnlocked) s'

  | claimVault (s s' : State) (destIsFeeWallet : Bool) (now due : Nat)
      (hDst : destIsFeeWallet = true)
      (hCd : claimDue now s.lastVaultClaim)
      (hPos : 0 < due)
      (hNext : s' = { s with
        vaultPending := 0
        lastVaultClaim := now
        feeWalletPaid := s.feeWalletPaid + (splitFee due).2
        compoundY := s.compoundY + (splitFee due).1
        totalToCompound := s.totalToCompound + (splitFee due).1 }) :
      Step s (.claimVault destIsFeeWallet now due) s'

  | donateCompoundY (s s' : State) (amount : Nat)
      (hPos : 0 < amount)
      (hNext : s' = { s with
        compoundY := s.compoundY + amount
        totalDirectCompoundY := s.totalDirectCompoundY + amount }) :
      Step s (.donateCompoundY amount) s'

  | compound (s s' : State) (now usedWsol addedL postSpot : Nat)
      (hHealthy : s.poolHealthy = true)
      (hCd : compoundDue now s.lastCompound)
      (hPostGuard : postSpotWithinCap s.poolSpot postSpot)
      (hMinUse : minCompoundWsol ≤ compoundCap s.compoundY s.poolY)
      (hUsedPos : 0 < usedWsol)
      (hUsedCap : usedWsol ≤ compoundCap s.compoundY s.poolY)
      (hAddPos : 0 < addedL)
      (hNext : s' = { s with
        vaultLocked := s.vaultLocked + addedL
        vaultUnlocked := 0
        vaultVested := 0
        compoundY := s.compoundY - usedWsol
        compoundedWsol := s.compoundedWsol + usedWsol
        totalLockedAdded := s.totalLockedAdded + addedL
        poolSpot := postSpot
        lastCompound := now }) :
      Step s (.compound now usedWsol addedL postSpot) s'

  | addPermanent (s s' : State) (isOwner : Bool) (addedL : Nat)
      (hHealthy : s.poolHealthy = true)
      (hOwner : isOwner = true)
      (hMin : minPosition ≤ addedL)
      (hNext : s' = { s with
        vaultLocked := s.vaultLocked + addedL
        vaultUnlocked := 0
        vaultVested := 0
        totalLockedAdded := s.totalLockedAdded + addedL }) :
      Step s (.addPermanent isOwner addedL) s'

  | disablePool (s s' : State)
      (hNext : s' = { s with poolHealthy := false }) :
      Step s .disablePool s'

  | rescueCompound (s s' : State) (destIsFeeWallet : Bool) (now : Nat)
      (hDst : destIsFeeWallet = true)
      (hUnhealthy : s.poolHealthy = false)
      (hDelay : rescueDue now s.lastCompound)
      (hPos : 0 < s.compoundY)
      (hNext : s' = { s with
        compoundY := 0
        rescuedWsol := s.rescuedWsol + s.compoundY
        feeWalletPaid := s.feeWalletPaid + s.compoundY
        lastCompound := now }) :
      Step s (.rescueCompound destIsFeeWallet now) s'

inductive Reachable : State → State → Prop where
  | refl (s : State) : Reachable s s
  | step {s m s' : State} {a : Action} :
      Reachable s m → Step m a s' → Reachable s s'

def SplitConservationLaw : Prop :=
  ∀ due : Nat,
    (splitFee due).1 + (splitFee due).2 = due ∧
    (splitFee due).1 ≤ (splitFee due).2 ∧
    (splitFee due).2 ≤ (splitFee due).1 + 1

def PermanentLockLaw : Prop :=
  ∀ s s' : State, InitOk s → Reachable s s' →
    s'.vaultUnlocked = 0 ∧
    s'.vaultVested = 0 ∧
    s.vaultLocked ≤ s'.vaultLocked ∧
    s'.totalLockedAdded = s'.vaultLocked ∧
    s.memberLocked ≤ s'.memberLocked

def FeeConservationLaw : Prop :=
  ∀ s s' : State, InitOk s → Reachable s s' →
    s'.compoundY + s'.compoundedWsol + s'.rescuedWsol =
      s'.totalToCompound + s'.totalDirectCompoundY ∧
    s.feeWalletPaid ≤ s'.feeWalletPaid ∧
    s.memberPaid ≤ s'.memberPaid

def AuthAndCloseLaw : Prop :=
  (∀ s s' isOwner delta accrued,
    Step s (.removeMember isOwner delta accrued) s' → isOwner = true) ∧
  (∀ s s' isOwner delta expectedUnlocked,
    Step s (.lockMember isOwner delta expectedUnlocked) s' →
      isOwner = true ∧ s.memberUnlocked = expectedUnlocked) ∧
  (∀ s s' destIsFeeWallet now due,
    Step s (.claimVault destIsFeeWallet now due) s' → destIsFeeWallet = true) ∧
  (∀ s s' isOwner accrued,
    Step s (.closeMember isOwner accrued) s' →
      isOwner = true ∧ s.memberUnlocked = 0 ∧ s.memberLocked = 0 ∧ s.memberPending = 0 ∧ accrued = 0 ∧ s'.memberClosed = true)

def CompoundCapAndRescueLaw : Prop :=
  (∀ s s' now usedWsol addedL postSpot,
    Step s (.compound now usedWsol addedL postSpot) s' →
      s.poolHealthy = true ∧
      postSpotWithinCap s.poolSpot s'.poolSpot ∧
      minCompoundWsol ≤ compoundCap s.compoundY s.poolY ∧
      usedWsol ≤ s.poolY / 100 ∧
      s.vaultLocked < s'.vaultLocked) ∧
  (∀ s s' destIsFeeWallet now,
    Step s (.rescueCompound destIsFeeWallet now) s' →
      destIsFeeWallet = true ∧
      s.poolHealthy = false ∧
      rescueDue now s.lastCompound ∧
      s'.compoundY = 0)

def Target : Prop :=
  SplitConservationLaw ∧
  PermanentLockLaw ∧
  FeeConservationLaw ∧
  AuthAndCloseLaw ∧
  CompoundCapAndRescueLaw

end Bounty

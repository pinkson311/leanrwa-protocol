import Std

namespace Bounty

-- LeanRWA v2 Fixed-Supply (1,000,000 LRWA, Mint Revoked) + 8-Pool xStocks Farm + Real Yield Barn.
def startSupply : Nat := 1_000_000 * 10 ^ 6
def farmReserve : Nat := 250_000 * 10 ^ 6
def liquidityReserve : Nat := 150_000 * 10 ^ 6
def poolCount : Nat := 8
def day : Nat := 86_400
def poolDenom : Nat := day * poolCount
def rewardTier0 : Nat := 1_200 * 10 ^ 6
def perPoolDailyBase : Nat := rewardTier0 / poolCount

-- Crop Growth thresholds (seconds) & early-harvest burn rate (15% = 1500 bps).
def earlyHarvestSecs : Nat := 48 * 3_600
def growingSecs : Nat := 72 * 3_600
def goldenSecs : Nat := 11 * 86_400
def earlyBurnBps : Nat := 1_500

-- Decoded fields for original_nft launch handover binding (mainnet Lean Instant pin).
structure Receipt where
  executable : Bool
  len : Nat
  launchTag : Bool
  status : Nat
  token : Nat
  pair : Nat
  creatorFor : Nat
  nft : Nat
  ownerIsInstant : Bool
  validTerms : Bool
  validFees : Bool

structure Venue where
  token : Nat
  pair : Nat
  creator : Nat
  issuer : Nat

structure Custody where
  pair : Nat
  positionMint : Nat
  tokenMint : Nat
  owner : Nat
  amount : Nat
  delegated : Bool
  closeAuthority : Bool
  state : Nat

def selectNft (v : Venue) (r : Receipt) : Option Nat :=
  if r.executable = false ∧ r.len = 744 ∧ r.creatorFor = v.creator ∧
    r.launchTag = true ∧ r.status = 2 ∧ r.token = v.token ∧ r.pair = v.pair ∧
    r.ownerIsInstant = true ∧ r.validTerms = true ∧ r.validFees = true
  then some r.nft else none

def bindPosition (v : Venue) (r : Receipt) (c : Custody) (fresh : Bool) : Option Nat :=
  match selectNft v r with
  | none => none
  | some k =>
    if fresh = true ∧ c.pair = v.pair ∧ c.positionMint = k ∧ c.tokenMint = k ∧
       c.owner = v.issuer ∧ c.amount = 1 ∧ c.delegated = false ∧
       c.state = 1 ∧ c.closeAuthority = false then some k else none

-- Minimum deposit of 0.01 xStock (1,000,000 raw units at 8 decimals) deters dust sniping.
def acceptsDeposit (gross bps : Nat) : Prop := 1_000_000 ≤ gross ∧ bps = 500
def fee (gross bps : Nat) : Nat := gross * bps / 10_000
def net (gross bps : Nat) : Nat := gross - fee gross bps

-- Stake-weighted average timestamp on top-up (anti-gaming Crop Growth).
def weightedStakedAt (oldBal oldTs added now : Nat) : Nat :=
  if oldBal = 0 ∨ oldTs = 0 then now
  else (oldBal * oldTs + added * now) / (oldBal + added)

-- Crop Growth harvest settlement: returns (userPayout, earlyBurn).
def harvestSettlement (baseDue ageSecs vaultAvailable : Nat) : Nat × Nat :=
  if baseDue = 0 ∨ vaultAvailable = 0 then
    (0, 0)
  else if ageSecs < earlyHarvestSecs then
    let capped := Nat.min baseDue vaultAvailable
    let burn := capped * earlyBurnBps / 10_000
    (capped - burn, burn)
  else
    let boosted :=
      if ageSecs ≥ goldenSecs then baseDue * 2
      else if ageSecs ≥ growingSecs then baseDue + baseDue / 2
      else baseDue
    (Nat.min boosted vaultAvailable, 0)

-- Post-exit supply & asymptotic halving issuance booking.
def supplyAfterExit (supply burn : Nat) : Nat := supply - burn
-- Raw units. 'claimed' includes early burns. The difference between issued
-- and claimed covers pending base, including index rounding dust.
structure Budget where
  issued : Nat
  claimed : Nat
  peak : Nat

def outstanding (b : Budget) := b.issued - b.claimed
def committed (b : Budget) := b.issued + outstanding b
def backed (b : Budget) : Prop :=
  b.claimed ≤ b.issued ∧ committed b ≤ b.peak ∧ b.peak < farmReserve

def capacity (b : Budget) (threshold : Nat) :=
  min ((threshold - committed b + 1) / 2) ((farmReserve - 1 - committed b) / 2)

def grant (b : Budget) (base : Nat) : Budget :=
  ⟨b.issued + base, b.claimed, max b.peak (committed b + 2 * base)⟩

def spend (b : Budget) (base age : Nat) : Budget :=
  let res := harvestSettlement base age (farmReserve - b.claimed)
  let paid := b.claimed + (res.1 + res.2)
  ⟨paid + (outstanding b - base), paid, b.peak⟩

inductive Reachable : Budget → Prop where
  | initial : Reachable ⟨0, 0, 0⟩
  | accrue {b : Budget} (threshold base : Nat) : Reachable b →
      base ≤ capacity b threshold → Reachable (grant b base)
  | exit {b : Budget} (base age : Nat) : Reachable b →
      base ≤ outstanding b → Reachable (spend b base age)

def ReserveLaw : Prop :=
  (∀ b, Reachable b → backed b ∧ b.claimed + 2 * outstanding b < farmReserve) ∧
  (∀ b base age, backed b → base ≤ outstanding b →
    let res := harvestSettlement base age (farmReserve - b.claimed)
    let total := res.1 + res.2
    total = (if age ≥ goldenSecs then 2 * base else if age ≥ growingSecs then base + base / 2 else base) ∧
    res.2 = (if age < earlyHarvestSecs then base * earlyBurnBps / 10_000 else 0) ∧
    (spend b base age).claimed = b.claimed + total ∧
    outstanding (spend b base age) + base = outstanding b ∧
    committed (spend b base age) ≤ committed b)

-- Real Yield Barn 50/50 deposit fee split across 8 xStocks.
def barnFee (totalStaked feeAmt : Nat) : Nat :=
  if totalStaked = 0 then 0 else feeAmt / 2

def walletFee (totalStaked feeAmt : Nat) : Nat :=
  feeAmt - barnFee totalStaked feeAmt

-- Asymptotic halving step function for the 250,000 LRWA fixed farm vault.
def halvingThreshold : Nat → Nat
  | 0 => farmReserve / 2
  | t + 1 => Nat.min (halvingThreshold t + farmReserve / (2 ^ (t + 2))) farmReserve

def Binding : Prop :=
  (∀ v r c f k, bindPosition v r c f = some k ↔
    f = true ∧ r.executable = false ∧ r.len = 744 ∧ r.launchTag = true ∧
    r.status = 2 ∧ r.creatorFor = v.creator ∧ r.token = v.token ∧
    r.pair = v.pair ∧ r.ownerIsInstant = true ∧ r.validTerms = true ∧
    r.validFees = true ∧ c.pair = r.pair ∧ k = r.nft ∧ c.positionMint = k ∧
    c.tokenMint = c.positionMint ∧ c.owner = v.issuer ∧ c.amount = 1 ∧
    c.delegated = false ∧ c.closeAuthority = false ∧ c.state = 1) ∧
  (∀ v r c f, r.ownerIsInstant = false → bindPosition v r c f = none) ∧
  (∀ v r c f, r.validTerms = false → bindPosition v r c f = none) ∧
  (∀ v r c f, r.validFees = false → bindPosition v r c f = none)

def DepositConservation : Prop :=
  ∀ gross bps, acceptsDeposit gross bps →
    0 < net gross bps ∧ net gross bps + fee gross bps = gross ∧
    0 < fee gross bps ∧ fee gross bps = gross / 20

def FixedVaultAndCropGrowth : Prop :=
  -- Payout + burn never exceeds available farm vault balance.
  (∀ baseDue age vault,
    let res := harvestSettlement baseDue age vault
    res.1 + res.2 ≤ vault) ∧
  -- Early harvest (<48h Sprout) conserves capped base into 85% payout + 15% permanent burn.
  (∀ baseDue age vault, 0 < baseDue → 0 < vault → age < earlyHarvestSecs →
    let res := harvestSettlement baseDue age vault
    let capped := Nat.min baseDue vault
    res.1 + res.2 = capped ∧ res.2 = capped * earlyBurnBps / 10_000) ∧
  -- Mature harvests (>=48h) burn zero LRWA.
  (∀ baseDue age vault, age ≥ earlyHarvestSecs →
    (harvestSettlement baseDue age vault).2 = 0) ∧
  -- Fixed supply is strictly non-increasing under any burn.
  (∀ supply burn, supply ≤ startSupply →
    supplyAfterExit supply burn ≤ supply ∧ supplyAfterExit supply burn ≤ startSupply)

def WeightedTimestampSafe : Prop :=
  ∀ oldBal oldTs added now, 0 < oldBal → 0 < oldTs → oldTs ≤ now →
    oldTs ≤ weightedStakedAt oldBal oldTs added now ∧
    weightedStakedAt oldBal oldTs added now ≤ now

def BarnConservation : Prop :=
  (∀ totalStaked feeAmt, barnFee totalStaked feeAmt + walletFee totalStaked feeAmt = feeAmt) ∧
  (∀ feeAmt, barnFee 0 feeAmt = 0 ∧ walletFee 0 feeAmt = feeAmt) ∧
  (∀ totalStaked feeAmt, 0 < totalStaked →
    barnFee totalStaked feeAmt = feeAmt / 2 ∧
    walletFee totalStaked feeAmt = feeAmt - feeAmt / 2)

def HalvingBounded : Prop :=
  ∀ t, halvingThreshold t ≤ farmReserve

def Target : Prop :=
  Binding ∧ DepositConservation ∧ FixedVaultAndCropGrowth ∧
  WeightedTimestampSafe ∧ BarnConservation ∧ HalvingBounded ∧ ReserveLaw

end Bounty

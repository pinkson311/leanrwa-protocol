import Std

namespace Bounty

/- DAMM v2. Q64.64 root, prices in lamports per whole X.
   Arithmetic model adapted from web/public/verification/Phase3.lean. -/
def low : Nat := 4_295_048_016
def high : Nat := 79_226_673_521_066_979_257_578_248_091
def Q : Nat := 2 ^ 64
def K : Nat := 2 ^ 32
def top : Nat := 1_000_000 * 2 ^ 96

def direct (s : Nat) :=
  let n := s * 1000
  let h := n / Q
  let l := n % Q
  h * h + (2 * h * l + l * l / Q) / Q

def joinQuotient (s : Nat) :=
  let q := top / s
  let rem := top - q * s
  q * K + rem * K / s

def reciprocal (s : Nat) := joinQuotient s / s

def fits (p : Nat) : Prop := 0 < p ∧ p < Q

def quote (wsolFirst : Bool) (s : Nat) : Option Nat :=
  let p := if wsolFirst then reciprocal s else direct s
  if low ≤ s ∧ s ≤ high ∧ 0 < p ∧ p < Q then some p else none

def PriceMath : Prop :=
  (∀ s, low ≤ s → s ≤ high →
    let n := s * 1000
    let h := n / Q
    let l := n % Q
    let q := top / s
    let rem := top - q * s
    n < 2^106 ∧ l*l < 2^128 ∧ 2*h*l + l*l/Q < 2^107 ∧ direct s < 2^128 ∧
    q * s ≤ top ∧ top < 2^128 ∧ rem * K < 2^128 ∧
    rem * K / s < K ∧ joinQuotient s < 2^128 ∧
    direct s = s*s*1_000_000 / 2^128 ∧ reciprocal s = 2^128 * 1_000_000 / (s*s)) ∧
  (∀ s p,
    (quote false s = some p ↔ low ≤ s ∧ s ≤ high ∧
      2^128 ≤ s*s*1_000_000 ∧ s*s*1_000_000 < 2^192 ∧ p = s*s*1_000_000 / 2^128) ∧
    (quote true s = some p ↔ low ≤ s ∧ s ≤ high ∧
      2^64 * 1_000_000 < s*s ∧ s*s ≤ 2^128 * 1_000_000 ∧
      p = 2^128 * 1_000_000 / (s*s)))

/- Equal-weight 60s intervals (DAMMOBS2), newest first. -/
structure Bucket where
  price : Nat
  seconds : Nat

def Good (xs : List Bucket) : Prop :=
  ∀ b ∈ xs, fits b.price ∧ b.seconds = 60

def weight : List Bucket → Nat
  | [] => 0
  | b :: bs => b.seconds + weight bs

def keep (need : Nat) : List Bucket → List Bucket
  | [] => []
  | b :: bs => if need = 0 then [] else b :: keep (need - b.seconds) bs

def Minimal (need : Nat) (xs : List Bucket) : Prop :=
  ∀ left b right, xs = left ++ b :: right → weight left < need

def Window (input kept : List Bucket) : Prop :=
  (∃ tail, input = kept ++ tail) ∧ Minimal 900 kept ∧ Good kept ∧
  kept.length ≤ 15 ∧ weight kept ≤ 900 ∧
  (weight kept < 900 → kept = input) ∧ (900 ≤ weight kept → kept.length = 15)

-- Stable price order. Earlier equal-price entries precede later ones.
def ins (b : Bucket) : List Bucket → List Bucket
  | [] => [b]
  | c :: cs => if b.price ≤ c.price then b :: c :: cs else c :: ins b cs

def order : List Bucket → List Bucket
  | [] => []
  | b :: bs => ins b (order bs)

-- The zero fallback is unreachable on a full valid window.
def scan (total acc : Nat) : List Bucket → Nat
  | [] => 0
  | b :: bs =>
    if total ≤ 2 * (acc + b.seconds) then b.price
    else scan total (acc + b.seconds) bs

def median (xs : List Bucket) := scan (weight xs) 0 (order xs)

def atMost (q : Nat) : List Bucket → Nat
  | [] => 0
  | b :: bs => (if b.price ≤ q then b.seconds else 0) + atMost q bs

-- Characterize the lower weighted median in the original, unsorted data.
def LowerMedian (xs : List Bucket) (p : Nat) : Prop :=
  (∃ b ∈ xs, b.price = p) ∧
  ∀ q, p ≤ q ↔ weight xs ≤ 2 * atMost q xs

def FilterMath : Prop :=
  (∀ xs, Good xs → Window xs (keep 900 xs)) ∧
  (∀ xs, 0 < weight xs → LowerMedian xs (median xs))

/- ATHREF03. Equal-weight 60s buckets, ±20% per-sample clamp, 24h warmup,
   and 12-row confirmed ATH (11 prior gap-free rows required to raise high). -/
structure Row where
  stamp : Nat
  price : Nat
  ath : Nat
  prior : Nat
  ref : Nat

abbrev Feed := List Row

def stamp : Feed → Nat | [] => 0 | r :: _ => r.stamp
def price : Feed → Nat | [] => 0 | r :: _ => r.price
def peak : Feed → Nat | [] => 0 | r :: _ => r.ath
def lastRef : Feed → Nat | [] => 0 | r :: _ => r.ref

def reference (p h previous : Nat) :=
  if previous = 0 ∨ 20*p ≤ 17*h then h else previous

def clampSample (published mean : Nat) : Nat :=
  if published = 0 then mean
  else
    let lo := Nat.max 1 (Nat.min (published * 4 / 5) (published - 1))
    let hi := Nat.min (Q - 1) (Nat.max (published * 6 / 5) (published + 1))
    Nat.max lo (Nat.min mean hi)

def minPrices : List Row → Nat → Nat
  | [], acc => acc
  | r :: rs, acc => minPrices rs (Nat.min acc r.price)

def confirmedHigh (f : Feed) (t prior p : Nat) : Nat :=
  if stamp f = 0 ∨ stamp f + 240 < t ∨ f.length < 11 then prior
  else Nat.max prior (minPrices (f.take 11) p)

def publishWarmup (t p : Nat) : Feed :=
  [⟨t, p, p, p, p⟩]

def newRow (f : Feed) (t p : Nat) : Row :=
  let prior := if peak f = 0 then p else peak f
  let h := confirmedHigh f t prior p
  ⟨t, p, h, prior, reference p h (lastRef f)⟩

def publish (f : Feed) (t p : Nat) : Feed :=
  newRow f t p :: (if stamp f = 0 ∨ 240 < t - stamp f then [] else f.take 11)

-- Unconfirmed spikes may have `r.ath < r.price` until 12 consecutive rows confirm them.
def RowOk (r : Row) : Prop :=
  fits r.stamp ∧ fits r.price ∧ fits r.prior ∧ r.prior ≤ r.ath ∧ r.ath ≤ max r.prior r.price ∧
  0 < r.ref ∧ r.ref ≤ r.prior ∧ (20*r.price ≤ 17*r.ath → r.ref = r.ath)

def Follows (r : Row) : Feed → Prop
  | [] => True
  | old :: _ =>
    old.stamp + 60 ≤ r.stamp ∧ r.stamp ≤ old.stamp + 240 ∧
    r.prior = old.ath ∧ r.ref = reference r.price r.ath old.ref

def Chain : Feed → Prop
  | [] => True
  | r :: rs => RowOk r ∧ Follows r rs ∧ Chain rs

def FeedOk (f : Feed) : Prop := f.length ≤ 12 ∧ Chain f

-- Independent specification using the confirmed ATH and exact 85% reset test.
def confirmed (h r p nextHigh : Nat) :=
  if h = 0 then p else if 20*p ≤ 17*nextHigh then nextHigh else r

def Published (f : Feed) (t p : Nat) (g : Feed) : Prop :=
  let nextHigh := if f.isEmpty then p else confirmedHigh f t (peak f) p
  stamp g = t ∧ price g = p ∧ peak g = nextHigh ∧
  lastRef g = confirmed (peak f) (lastRef f) p nextHigh ∧
  (∃ r tail, g = r :: tail ∧
    r.prior = (if f.isEmpty then p else peak f) ∧
    tail = (if stamp f = 0 ∨ stamp f + 240 < t then [] else f.take 11)) ∧
  (f = [] → peak g = p ∧ lastRef g = p) ∧
  (f ≠ [] →
    peak f ≤ peak g ∧ peak g ≤ max (peak f) p ∧
    (f.length < 11 ∨ stamp f + 240 < t → peak g = peak f) ∧
    lastRef f ≤ lastRef g ∧ lastRef g ≤ peak f ∧
    (20*p ≤ 17*peak g → lastRef g = peak g))

def ClampLaw : Prop :=
  ∀ published mean, (published = 0 ∨ fits published) → fits mean →
    fits (clampSample published mean) ∧
    (published = 0 → clampSample published mean = mean) ∧
    (0 < published → published * 4 / 5 ≤ clampSample published mean ∧
      clampSample published mean ≤ max (published * 6 / 5) (published + 1))

def PublicationLaw : Prop :=
  (∀ p h, fits p → fits h → 20*p < 2^128 ∧ 17*h < 2^128) ∧
  ClampLaw ∧
  ∀ f t p, FeedOk f → fits t → fits p → stamp f + 60 ≤ t →
    FeedOk (publish f t p) ∧ Published f t p (publish f t p)

/- Hardened DAMM v2 observation state (60s-240s, equal weight 60s, 24h warmup). -/
structure State where
  start : Nat
  seen : Nat
  spot : Nat
  warmupEnd : Nat
  buckets : List Bucket
  feed : Feed

def anchor (t p warmupEnd : Nat) (f : Feed) : State := ⟨t, t, p, warmupEnd, [], f⟩

def incoming (s : State) (_t : Nat) : List Bucket :=
  ⟨clampSample (price s.feed) s.spot, 60⟩ :: s.buckets

-- Non-initial observations after decoding, validation and the time check.
def advance (s : State) (t p : Nat) : State :=
  let dt := t - s.seen
  if dt < 60 then s
  else if 240 < dt then anchor t p s.warmupEnd s.feed
  else
    let xs := keep 900 (incoming s t)
    let f :=
      if 900 ≤ weight xs ∧ 900 ≤ t - s.start then
        if t < s.warmupEnd ∨ stamp s.feed < s.warmupEnd then publishWarmup t (median xs)
        else publish s.feed t (median xs)
      else s.feed
    ⟨s.start, t, p, s.warmupEnd, xs, f⟩

def Valid (s : State) : Prop :=
  0 < s.start ∧ s.start ≤ s.seen ∧ s.seen < Q ∧ fits s.spot ∧
  Good s.buckets ∧ Minimal 900 s.buckets ∧ s.buckets.length ≤ 15 ∧
  weight s.buckets ≤ s.seen - s.start ∧ FeedOk s.feed ∧
  (weight s.buckets < 900 → stamp s.feed ≤ s.start) ∧
  (900 ≤ weight s.buckets → stamp s.feed = s.seen)

def StepLaw : Prop :=
  (∀ t p w, fits t → fits p → Valid (anchor t p w [])) ∧
  (∀ s t p q, (advance s t p).feed = (advance s t q).feed ∧
              (advance s t p).buckets = (advance s t q).buckets) ∧
  ∀ s t p, Valid s → s.seen ≤ t → fits t → fits p →
    let z := advance s t p
    Valid z ∧
    (stamp s.feed < stamp z.feed ↔
      s.seen + 60 ≤ t ∧ t ≤ s.seen + 240 ∧ s.start + 900 ≤ t ∧
      (z.buckets.length = 15))

def Target : Prop :=
  PriceMath ∧ FilterMath ∧ PublicationLaw ∧ StepLaw

end Bounty

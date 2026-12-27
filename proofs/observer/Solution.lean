import Bounty

namespace Solution

open Bounty

/- Split-square carry and two-stage division, adapted from Phase3.lean. -/
theorem direct_spot_exact (s : Nat) :
    direct s = s * s * 1_000_000 / 2 ^ 128 := by
  let n := s * 1000
  let h := n / Q
  let l := n % Q
  have expand : s * s * 1_000_000 = Q * (Q * (h*h) + 2*h*l) + l*l := by
    calc
      _ = n * n := by unfold n; rw [show 1_000_000 = 1000 * 1000 by decide]; ac_rfl
      _ = (Q*h+l) * (Q*h+l) := by rw [show Q*h+l = n from Nat.div_add_mod n Q]
      _ = _ := by
        rw [show 2*h = h+h by omega]
        simp only [Nat.add_mul, Nat.mul_add]
        ac_rfl
  have pos : 0 < Q := by decide
  rw [expand, show 2 ^ 128 = Q * Q by decide, ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div pos, Nat.add_assoc, Nat.mul_add_div pos]
  rfl

theorem direct_spot_width (s : Nat) (hs : s ≤ high) :
    let n := s * 1000
    let h := n / Q
    let l := n % Q
    n < 2 ^ 106 ∧ l*l < 2^128 ∧ 2*h*l + l*l/Q < 2^107 ∧ direct s < 2^128 := by
  have hn : s * 1000 < 2^106 := by unfold high at hs; omega
  have hh : s * 1000 / Q ≤ 2^42 - 1 := by unfold Q; omega
  have hl : s * 1000 % Q ≤ 2^64 - 1 := by unfold Q; omega
  have ll := Nat.mul_le_mul hl hl
  have cross := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hh) hl
  have square := Nat.mul_le_mul hh hh
  unfold direct
  dsimp only
  unfold Q at *
  omega

-- The lower quotient digit uses the original remainder. Truncating a
-- reciprocal square root before squaring loses that information.
theorem reciprocal_spot_exact (s : Nat) (pos : 0 < s) :
    reciprocal s = 2^128 * 1_000_000 / (s*s) := by
  have eq : top = s * (top / s) + (top - top / s * s) := by
    have h := Nat.div_mul_le_self top s
    rw [Nat.mul_comm s]
    omega
  have num : 2^128 * 1_000_000 = s * (top / s * K) + (top - top / s * s) * K := by
    calc
      _ = top * K := by decide
      _ = _ := by conv => lhs; rw [eq, Nat.add_mul, Nat.mul_assoc]
  rw [num, ← Nat.div_div_eq_div_mul, Nat.mul_add_div pos]
  rfl

theorem reciprocal_spot_width (s : Nat) (inside : low ≤ s ∧ s ≤ high) :
    let q := top / s
    let rem := top - q * s
    q * s ≤ top ∧ top < 2^128 ∧ rem * K < 2^128 ∧
      rem * K / s < K ∧ joinQuotient s < 2^128 := by
  unfold low high at inside
  have pos : 0 < s := by omega
  have prod := Nat.div_mul_le_self top s
  have bound : top / s < 2^84 := by
    rw [Nat.div_lt_iff_lt_mul pos]
    unfold top
    omega
  have next := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (top / s))
  rw [Nat.succ_mul] at next
  have digit : (top - top / s * s) * K / s < K := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm K]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
  unfold joinQuotient
  dsimp only
  unfold top K at *
  omega

theorem spot_domain (s : Nat) (pos : 0 < s) :
    (fits (direct s) ↔ 2^128 ≤ s*s*1_000_000 ∧ s*s*1_000_000 < 2^192) ∧
    (fits (reciprocal s) ↔ 2^64 * 1_000_000 < s*s ∧ s*s ≤ 2^128 * 1_000_000) := by
  rw [direct_spot_exact, reciprocal_spot_exact s pos]
  constructor
  · unfold fits Q
    omega
  · have den := Nat.mul_pos pos pos
    unfold fits
    change (1 ≤ _ ∧ _) ↔ _
    rw [Nat.le_div_iff_mul_le den, Nat.div_lt_iff_lt_mul den,
      Nat.one_mul]
    unfold Q
    omega

theorem price_math : PriceMath := by
  constructor
  · intro s lo hi
    have pos : 0 < s := Nat.lt_of_lt_of_le (by decide : 0 < low) lo
    obtain ⟨a,b,c,d⟩ := direct_spot_width s hi
    obtain ⟨e,f,g,h,i⟩ := reciprocal_spot_width s ⟨lo,hi⟩
    exact ⟨a,b,c,d,e,f,g,h,i,direct_spot_exact s,reciprocal_spot_exact s pos⟩
  · intro s p
    by_cases lo : low ≤ s
    · have pos := Nat.lt_of_lt_of_le (by decide : 0 < low) lo
      obtain ⟨d,r⟩ := spot_domain s pos
      have checked (w : Bool) : quote w s = some p ↔
          let v := if w then reciprocal s else direct s
          low ≤ s ∧ s ≤ high ∧ fits v ∧ p = v := by
        simp [quote,fits,and_assoc,eq_comm]
      simp only [checked, Bool.false_eq_true, ↓reduceIte, d, r]
      simp only [direct_spot_exact, reciprocal_spot_exact s pos, and_assoc, and_self]
    · simp [quote,lo]

/- Whole intervals through the first crossing of the window. -/
theorem keep_front (xs : List Bucket) (n : Nat) :
    ∃ tail, xs = keep n xs ++ tail := by
  induction xs generalizing n with
  | nil => exact ⟨[],rfl⟩
  | cons b bs ih =>
    rw [keep]
    split
    · exact ⟨b::bs,rfl⟩
    · obtain ⟨tail,eq⟩ := ih (n - b.seconds)
      exact ⟨tail,congrArg (List.cons b) eq⟩

theorem keep_minimal (xs : List Bucket) (n : Nat) : Minimal n (keep n xs) := by
  induction xs generalizing n with
  | nil => simp [Minimal,keep]
  | cons b bs ih =>
    intro pre c post eq
    rw [keep] at eq
    split at eq
    · simp at eq
    · cases pre with
      | nil => rw [weight]; omega
      | cons a pre =>
        simp only [List.cons_append,List.cons.injEq] at eq
        have := ih _ pre c post eq.2
        rw [weight,← eq.1]
        omega

theorem keep_short (xs : List Bucket) (n : Nat) (short : weight (keep n xs) < n) :
    keep n xs = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    rw [keep] at short ⊢
    split
    · omega
    · next h =>
      rw [ite_eq_right h,weight] at short
      rw [ih (n - b.seconds) (by omega)]

theorem weight_limits (xs : List Bucket) (ok : Good xs) :
    weight xs = xs.length * 60 := by
  induction xs with
  | nil => simp [weight]
  | cons b bs ih =>
    simp only [Good,List.forall_mem_cons] at ok
    have := ih ok.2
    rw [List.length_cons,weight]
    omega

theorem weight_append (xs ys : List Bucket) :
    weight (xs ++ ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons b bs ih => rw [List.cons_append,weight,ih,weight,Nat.add_assoc]

theorem split_last (b : Bucket) (bs : List Bucket) :
    ∃ pre last, b :: bs = pre ++ [last] := by
  induction bs generalizing b with
  | nil => exact ⟨[],b,rfl⟩
  | cons c cs ih =>
    obtain ⟨pre,last,eq⟩ := ih c
    exact ⟨b::pre,last,congrArg (List.cons b) eq⟩

theorem window_bounds (xs : List Bucket) (ok : Good xs) (shortest : Minimal 900 xs) :
    xs.length ≤ 15 ∧ weight xs ≤ 900 := by
  cases xs with
  | nil => simp [weight]
  | cons c cs =>
    obtain ⟨pre,b,eq⟩ := split_last c cs
    rw [eq] at ok shortest ⊢
    have small := shortest pre b [] rfl
    simp only [Good,List.forall_mem_append,List.forall_mem_singleton] at ok
    have hpre := weight_limits pre ok.1
    simp only [List.length_append,List.length_singleton,weight_append,weight]
    have hb : b.seconds = 60 := ok.2.2
    omega

theorem window_spec (xs : List Bucket) (ok : Good xs) : Window xs (keep 900 xs) := by
  obtain ⟨tail,eq⟩ := keep_front xs 900
  have good : Good (keep 900 xs) := fun b hb => ok b (by
    have m := List.mem_append_left tail hb
    rwa [← eq] at m)
  have minimal := keep_minimal xs 900
  obtain ⟨len,span⟩ := window_bounds _ good minimal
  have hw := weight_limits _ good
  exact ⟨⟨tail,eq⟩,minimal,good,len,span,keep_short xs 900,by omega⟩

/- Connect the scan to threshold weights in the input before sorting. -/
theorem ins_perm (b : Bucket) (xs : List Bucket) : (ins b xs).Perm (b :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons c cs ih =>
    rw [ins]
    split
    · exact List.Perm.refl _
    · exact (ih.cons c).trans (List.Perm.swap _ _ _)

theorem order_perm (xs : List Bucket) : (order xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b bs ih => exact (ins_perm b (order bs)).trans (ih.cons b)

def Ascending (xs : List Bucket) := xs.Pairwise (fun a b => a.price ≤ b.price)

theorem ins_sorted (b : Bucket) (xs : List Bucket) (sorted : Ascending xs) :
    Ascending (ins b xs) := by
  induction xs with
  | nil => simp [ins,Ascending]
  | cons c cs ih =>
    have ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    rw [ins]
    split
    · next le =>
      apply List.pairwise_cons.mpr
      exact ⟨List.forall_mem_cons.mpr ⟨le,fun a ha => Nat.le_trans le (head a ha)⟩,sorted⟩
    · next gt =>
      refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
      intro a ha
      have m := (ins_perm b cs).mem_iff.mp ha
      rcases List.mem_cons.mp m with eq | mem
      · rw [eq]; omega
      · exact head a mem

theorem order_sorted (xs : List Bucket) : Ascending (order xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons b bs ih => exact ins_sorted b _ ih

theorem perm_mass {xs ys : List Bucket} (perm : xs.Perm ys) (q : Nat) :
    weight xs = weight ys ∧ atMost q xs = atMost q ys := by
  induction perm with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp only [weight,atMost,ih.1,ih.2,and_self]
  | swap => simp only [weight,atMost]; omega
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.trans jh.2⟩

theorem no_mass (q : Nat) (xs : List Bucket) (above : ∀ b ∈ xs, q < b.price) :
    atMost q xs = 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.forall_mem_cons] at above
    simp [atMost,Nat.not_le.mpr above.1,ih above.2]

theorem crossing (xs : List Bucket) (total acc : Nat) (sorted : Ascending xs)
    (below : 2 * acc < total) (enough : total ≤ 2 * (acc + weight xs)) :
    (∃ b ∈ xs, b.price = scan total acc xs) ∧
    ∀ q, scan total acc xs ≤ q ↔ total ≤ 2 * (acc + atMost q xs) := by
  induction xs generalizing acc with
  | nil => rw [weight] at enough; omega
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    rw [weight] at enough
    simp only [scan]
    split
    · refine ⟨⟨b,List.mem_cons_self,rfl⟩,?_⟩
      intro q
      rw [atMost]
      split
      · omega
      · next gt =>
        have zero := no_mass q bs (fun c hc => Nat.lt_of_lt_of_le (by omega) (head c hc))
        omega
    · obtain ⟨⟨c,hc,eq⟩,spec⟩ := ih (acc + b.seconds) tail (by omega) (by omega)
      refine ⟨⟨c,List.mem_cons_of_mem _ hc,eq⟩,?_⟩
      intro q
      rw [atMost]
      split
      · rw [spec,Nat.add_assoc]
      · next gt =>
        have zero := no_mass q bs (fun a ha => Nat.lt_of_lt_of_le (by omega) (head a ha))
        have le := head c hc
        omega

theorem median_spec (xs : List Bucket) (pos : 0 < weight xs) : LowerMedian xs (median xs) := by
  have perm := order_perm xs
  have w := (perm_mass perm 0).1
  obtain ⟨⟨b,hb,eq⟩,spec⟩ := crossing _ (weight xs) 0 (order_sorted xs) (by omega) (by omega)
  refine ⟨⟨b,perm.mem_iff.mp hb,eq⟩,?_⟩
  intro q
  simpa only [median,Nat.zero_add,(perm_mass perm q).2] using spec q

/- The elapsed rows can roll off without changing the head's ATH or reference. -/
theorem follows_take (r : Row) (f : Feed) (n : Nat) (link : Follows r f) :
    Follows r (f.take n) := by
  cases f <;> cases n <;> simp_all [Follows]

theorem chain_take (f : Feed) (n : Nat) (ok : Chain f) : Chain (f.take n) := by
  induction f generalizing n with
  | nil => simp [Chain]
  | cons r rs ih =>
    rw [Chain] at ok
    cases n with
    | zero => simp [Chain]
    | succ n =>
      rw [List.take_succ_cons,Chain]
      exact ⟨ok.1,follows_take r rs n ok.2.1,ih n ok.2.2⟩

theorem push_ok (r : Row) (f : Feed) (row : RowOk r) (link : Follows r f) (ok : Chain f) :
    FeedOk (r :: f.take 11) := by
  constructor
  · rw [List.length_cons,List.length_take]; omega
  · rw [Chain]
    exact ⟨row,follows_take r f 11 link,chain_take f 11 ok⟩

theorem singleton_ok (r : Row) (row : RowOk r) : FeedOk [r] := by
  exact ⟨by simp,by simp [Chain,row,Follows]⟩

theorem minPrices_le_acc (rs : List Row) (acc : Nat) : minPrices rs acc ≤ acc := by
  induction rs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    dsimp only [minPrices]
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

theorem confirmedHigh_bounds (f : Feed) (t prior p : Nat) :
    prior ≤ confirmedHigh f t prior p ∧
    confirmedHigh f t prior p ≤ max prior p ∧
    (prior < confirmedHigh f t prior p → confirmedHigh f t prior p ≤ p) := by
  unfold confirmedHigh
  split
  · exact ⟨Nat.le_refl _, Nat.le_max_left _ _, by omega⟩
  · have hm := minPrices_le_acc (f.take 11) p
    exact ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hm (Nat.le_max_right _ _)⟩,
      fun hlt => by
        rw [show Nat.max prior (minPrices (f.take 11) p) = max prior (minPrices (f.take 11) p) from rfl] at hlt ⊢
        omega⟩

theorem clamp_law : ClampLaw := by
  intro published mean hpub hmean
  unfold clampSample
  by_cases hz : published = 0
  · simp [hz, hmean]
  · have hpf : fits published := hpub.resolve_left hz
    simp only [hz, ↓reduceIte]
    unfold fits Q at hpf hmean ⊢
    refine ⟨?_, False.elim, fun _ => ?_⟩
    · change 1 ≤ max (max 1 (min (published * 4 / 5) (published - 1)))
          (min mean (min (2 ^ 64 - 1) (max (published * 6 / 5) (published + 1)))) ∧
        max (max 1 (min (published * 4 / 5) (published - 1)))
          (min mean (min (2 ^ 64 - 1) (max (published * 6 / 5) (published + 1)))) < 2 ^ 64
      omega
    · change published * 4 / 5 ≤ max (max 1 (min (published * 4 / 5) (published - 1)))
          (min mean (min (2 ^ 64 - 1) (max (published * 6 / 5) (published + 1)))) ∧
        max (max 1 (min (published * 4 / 5) (published - 1)))
          (min mean (min (2 ^ 64 - 1) (max (published * 6 / 5) (published + 1)))) ≤
          max (published * 6 / 5) (published + 1)
      omega

theorem publication (f : Feed) (t p : Nat) (ok : FeedOk f) (time : fits t) (spot : fits p)
    (later : stamp f + 60 ≤ t) : FeedOk (publish f t p) ∧ Published f t p (publish f t p) := by
  cases f with
  | nil =>
    have eq : publish [] t p = [⟨t,p,p,p,p⟩] := by
      simp [publish,newRow,peak,reference,lastRef,stamp,confirmedHigh]
    rw [eq]
    constructor
    · apply singleton_ok
      exact ⟨time,spot,spot,Nat.le_refl _,Nat.le_max_left _ _,spot.1,Nat.le_refl _,fun _ => rfl⟩
    · simp [Published,stamp,price,peak,lastRef,confirmed]
  | cons old rs =>
    obtain ⟨_,chain⟩ := ok
    have data := chain
    rw [Chain] at data
    obtain ⟨_,hp,hb,hpl,hpu,hr,hcap,_⟩ := data.1
    have hath_fit : fits old.ath := by unfold fits at hp hb ⊢; omega
    have ne : old.ath ≠ 0 := Nat.ne_of_gt hath_fit.1
    obtain ⟨hnh_ge, hnh_le, hnh_p⟩ := confirmedHigh_bounds (old :: rs) t old.ath p
    let nh := confirmedHigh (old :: rs) t old.ath p
    have hdip_eq : 20 * p ≤ 17 * nh → nh = old.ath := by
      intro hdip
      rcases Nat.lt_or_eq_of_le hnh_ge with hlt | heq
      · have hge := hnh_p hlt; omega
      · exact heq.symm
    have href_le_prior : reference p nh old.ref ≤ old.ath := by
      unfold reference
      split
      · next hc =>
        rcases hc with hz | hdip
        · omega
        · rw [hdip_eq hdip]; exact Nat.le_refl _
      · omega
    have hrow : RowOk (newRow (old :: rs) t p) := by
      simp only [RowOk,newRow,peak,ne,↓reduceIte,lastRef]
      exact ⟨time,spot,hath_fit,hnh_ge,hnh_le,
        by unfold reference; split <;> omega,
        href_le_prior,
        fun hdip => by simp [reference, hdip]⟩
    rw [stamp] at later
    constructor
    · rw [publish]
      split
      · exact singleton_ok _ hrow
      · next close =>
        rw [stamp] at close
        apply push_ok _ _ hrow _ chain
        simp only [Follows,newRow,peak,lastRef,ne,↓reduceIte]
        exact ⟨later,by omega,True.intro,True.intro⟩
    · have gap : 240 < t - old.stamp ↔ old.stamp + 240 < t := by omega
      refine ⟨rfl,rfl,?_,?_,?_,by simp,fun _ => ?_⟩
      · simp [publish,newRow,peak,ne]
      · simp only [publish,newRow,peak,lastRef,ne,↓reduceIte,confirmed,reference,
          show old.ref ≠ 0 by omega, false_or]
        rfl
      · refine ⟨newRow (old :: rs) t p,_,rfl,?_,?_⟩
        · simp [newRow,peak,ne]
        · simp only [stamp,gap]; rfl
      · simp only [publish,newRow,peak,lastRef,ne,↓reduceIte,reference,
          show old.ref ≠ 0 by omega, false_or]
        refine ⟨hnh_ge, hnh_le, ?_, ?_, ?_, ?_⟩
        · intro hcond
          unfold confirmedHigh
          split
          · rfl
          · next hnot =>
            rcases hcond with hlen | hgap
            · exact absurd (.inr (.inr hlen)) hnot
            · exact absurd (.inr (.inl hgap)) hnot
        · split <;> omega
        · split
          · exact Nat.le_of_eq (hdip_eq ‹_›)
          · omega
        · intro hdip; simp [hdip]

theorem publication_law : PublicationLaw := by
  refine ⟨?_,clamp_law,publication⟩
  intro p h hp hh
  unfold fits Q at hp hh
  omega

/- History and feed invariants across a hardened DAMM observation. -/
theorem stamp_bound (s : State) (v : Valid s) : stamp s.feed ≤ s.seen := by
  obtain ⟨_,ordered,_,_,_,_,_,_,_,warm,full⟩ := v
  rcases Nat.lt_or_ge (weight s.buckets) 900 with h | h
  · exact Nat.le_trans (warm h) ordered
  · exact Nat.le_of_eq (full h)

theorem anchor_valid (t p w : Nat) (f : Feed) (time : fits t) (spot : fits p)
    (feed : FeedOk f) (past : stamp f ≤ t) : Valid (anchor t p w f) := by
  refine ⟨time.1,Nat.le_refl _,time.2,spot,?_,?_,by simp [anchor],?_,feed,?_,?_⟩
  · simp [anchor,Good]
  · simp [anchor,Minimal]
  · simp [anchor,weight]
  · exact fun _ => past
  · simp [anchor,weight]

theorem init_valid (t p w : Nat) (time : fits t) (spot : fits p) : Valid (anchor t p w []) :=
  anchor_valid t p w [] time spot ⟨by simp,by rw [Chain]; trivial⟩ (Nat.zero_le _)

theorem independent (s : State) (t p q : Nat) :
    (advance s t p).feed = (advance s t q).feed ∧
    (advance s t p).buckets = (advance s t q).buckets := by
  unfold advance
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  · split <;> exact ⟨rfl,rfl⟩

theorem extend_window (s : State) (t : Nat) (v : Valid s) (lo : s.seen + 60 ≤ t)
    (hi : t ≤ s.seen + 240) :
    let xs := keep 900 (incoming s t)
    Window (incoming s t) xs ∧ weight xs ≤ t - s.start ∧
    (weight xs < 900 → stamp s.feed ≤ s.start) := by
  obtain ⟨_,ordered,_,spot,good,_,_,bound,feedOk,warm,_⟩ := v
  have hpub : price s.feed = 0 ∨ fits (price s.feed) := by
    cases hf : s.feed with
    | nil => left; rfl
    | cons r rs =>
      right
      rw [hf] at feedOk
      have ch := feedOk.2
      rw [Chain] at ch
      exact ch.1.2.1
  have hcl : fits (clampSample (price s.feed) s.spot) := (clamp_law (price s.feed) s.spot hpub spot).1
  have ok : Good (incoming s t) := by
    rw [incoming,Good,List.forall_mem_cons]
    exact ⟨⟨hcl,rfl⟩,good⟩
  have win := window_spec _ ok
  have elapsed : weight (incoming s t) = 60 + weight s.buckets := rfl
  obtain ⟨tail,eq⟩ := win.1
  have total := congrArg weight eq
  rw [weight_append] at total
  refine ⟨win,by omega,?_⟩
  intro short
  have same := win.2.2.2.2.2.1 short
  rw [same] at short
  exact warm (by omega)

theorem publishWarmup_ok (t p : Nat) (time : fits t) (spot : fits p) :
    FeedOk (publishWarmup t p) :=
  singleton_ok _ ⟨time,spot,spot,Nat.le_refl _,Nat.le_max_left _ _,spot.1,Nat.le_refl _,fun _ => rfl⟩

theorem step (s : State) (t p : Nat) (v : Valid s) (clock : s.seen ≤ t)
    (time : fits t) (spot : fits p) :
    let z := advance s t p
    Valid z ∧
    (stamp s.feed < stamp z.feed ↔
      s.seen + 60 ≤ t ∧ t ≤ s.seen + 240 ∧ s.start + 900 ≤ t ∧
      z.buckets.length = 15) := by
  have past := stamp_bound s v
  have valid := v
  obtain ⟨start,ordered,_,_,_,_,_,_,feed,_,_⟩ := valid
  dsimp only
  by_cases soon : t < s.seen + 60
  · have small : t - s.seen < 60 := by omega
    have eq : advance s t p = s := by simp [advance,small]
    rw [eq]
    exact ⟨v,by omega⟩
  by_cases late : s.seen + 240 < t
  · have big : 240 < t - s.seen := by omega
    have eq : advance s t p = anchor t p s.warmupEnd s.feed := by
      simp [advance,big,show ¬ t - s.seen < 60 by omega]
    rw [eq]
    exact ⟨anchor_valid _ _ _ _ time spot feed (by omega),by dsimp [anchor]; omega⟩
  let xs := keep 900 (incoming s t)
  have ext := extend_window s t v (by omega) (by omega)
  change Window (incoming s t) xs ∧ weight xs ≤ t - s.start ∧
    (weight xs < 900 → stamp s.feed ≤ s.start) at ext
  obtain ⟨win,bound,warm⟩ := ext
  have fields := win
  obtain ⟨_,minimal,good,len,_,_,fullLen⟩ := fields
  have eq : advance s t p = ⟨s.start,t,p,s.warmupEnd,xs,
      if 900 ≤ weight xs ∧ 900 ≤ t - s.start then
        if t < s.warmupEnd ∨ stamp s.feed < s.warmupEnd then publishWarmup t (median xs)
        else publish s.feed t (median xs)
      else s.feed⟩ := by
    simp only [advance,show ¬ t - s.seen < 60 by omega,show ¬ 240 < t - s.seen by omega,
      ↓reduceIte]
    rfl
  rw [eq]
  by_cases ready : 900 ≤ weight xs ∧ 900 ≤ t - s.start
  · rw [ite_eq_left ready]
    have med := median_spec xs (by omega)
    obtain ⟨b,hb,hit⟩ := med.1
    have fitsMed : fits (median xs) := hit ▸ (good b hb).1
    have hlen15 : xs.length = 15 := fullLen ready.1
    by_cases wu : t < s.warmupEnd ∨ stamp s.feed < s.warmupEnd
    · rw [ite_eq_left wu]
      have ok := publishWarmup_ok t (median xs) time fitsMed
      refine ⟨⟨start,by dsimp; omega,time.2,spot,good,minimal,len,bound,ok,?_,fun _ => rfl⟩,?_⟩
      · intro h; exact absurd ready.1 (Nat.not_le.mpr h)
      · change stamp s.feed < t ↔ _
        exact ⟨fun _ => ⟨by omega,by omega,by omega,hlen15⟩,fun _ => by omega⟩
    · rw [ite_eq_right wu]
      obtain ⟨ok,pub⟩ := publication _ _ _ feed time fitsMed (by omega)
      refine ⟨⟨start,by dsimp; omega,time.2,spot,good,minimal,len,bound,ok,?_,fun _ => pub.1⟩,?_⟩
      · intro h; exact absurd ready.1 (Nat.not_le.mpr h)
      · dsimp only
        rw [pub.1]
        exact ⟨fun _ => ⟨by omega,by omega,by omega,hlen15⟩,fun _ => by omega⟩
  · rw [ite_eq_right ready]
    have hw : weight xs < 900 → stamp s.feed ≤ s.start := warm
    refine ⟨⟨start,by dsimp; omega,time.2,spot,good,minimal,len,bound,feed,hw,?_⟩,?_⟩
    · intro h900
      exact absurd ⟨h900, Nat.le_trans h900 bound⟩ ready
    · dsimp only
      exact ⟨by omega,fun ⟨_,_,_,hlen15⟩ => by
        have hw900 : 900 ≤ weight xs := by rw [weight_limits xs good, hlen15]; decide
        exact absurd ⟨hw900,by omega⟩ ready⟩

theorem target : Bounty.Target := by
  exact ⟨price_math,⟨window_spec,median_spec⟩,publication_law,
    ⟨init_valid,independent,step⟩⟩

end Solution

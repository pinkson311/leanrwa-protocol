import Std
import Bounty

namespace Solution
open Bounty

private theorem window_pos : 0 < window := by
  decide

private theorem scale_pos : 0 < scale := by
  decide

private theorem max_one_of_pos {n : Nat} (h : 0 < n) : Nat.max n 1 = n := by
  change max n 1 = n
  omega

private theorem max_one_zero : Nat.max 0 1 = 1 := by
  decide

private theorem eq_of_mul_add_eq {T q₁ r₁ q₂ r₂ : Nat}
    (hr₁ : r₁ < T) (hr₂ : r₂ < T) (h : q₁ * T + r₁ = q₂ * T + r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    by_cases hlt : q₁ < q₂
    · have hle : q₁ + 1 ≤ q₂ := hlt
      have hmul : (q₁ + 1) * T ≤ q₂ * T := Nat.mul_le_mul_right T hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · by_cases hgt : q₂ < q₁
      · have hle : q₂ + 1 ≤ q₁ := hgt
        have hmul : (q₂ + 1) * T ≤ q₁ * T := Nat.mul_le_mul_right T hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · omega
  subst hq
  exact ⟨rfl, by omega⟩

private theorem vested_le_budget (s : Stream) (active : Nat) :
    vested s active ≤ s.budget := by
  dsimp only [vested]
  have hmin : Nat.min (active - s.start) window ≤ window := Nat.min_le_right _ _
  have hmul : s.budget * Nat.min (active - s.start) window ≤ s.budget * window :=
    Nat.mul_le_mul_left s.budget hmin
  have hdiv := Nat.div_le_div_right (c := window) hmul
  rw [Nat.mul_div_cancel s.budget window_pos] at hdiv
  exact hdiv

private theorem vested_mono (s : Stream) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    vested s t₁ ≤ vested s t₂ := by
  dsimp only [vested]
  have hsub : t₁ - s.start ≤ t₂ - s.start := Nat.sub_le_sub_right hle s.start
  have hmin : Nat.min (t₁ - s.start) window ≤ Nat.min (t₂ - s.start) window := by
    change min (t₁ - s.start) window ≤ min (t₂ - s.start) window
    omega
  exact Nat.div_le_div_right (Nat.mul_le_mul_left s.budget hmin)

private theorem vested_zero (s : Stream) {active : Nat} (hle : active ≤ s.start) :
    vested s active = 0 := by
  dsimp only [vested]
  have hsub : active - s.start = 0 := Nat.sub_eq_zero_of_le hle
  simp [hsub]

private theorem vested_full (s : Stream) {active : Nat} (hge : s.start + window ≤ active) :
    vested s active = s.budget := by
  dsimp only [vested]
  have hmin : Nat.min (active - s.start) window = window := by
    change min (active - s.start) window = window
    omega
  rw [hmin, Nat.mul_div_cancel s.budget window_pos]

private theorem vested_eq_budget_iff (s : Stream) (active : Nat) (hb : 0 < s.budget) :
    vested s active = s.budget ↔ s.start + window ≤ active := by
  constructor
  · intro heq
    by_cases hlt : active < s.start + window
    · dsimp only [vested] at heq
      have hmin : Nat.min (active - s.start) window < window := by
        change min (active - s.start) window < window
        have hw := window_pos
        omega
      have hmul : s.budget * Nat.min (active - s.start) window < s.budget * window :=
        Nat.mul_lt_mul_of_pos_left hmin hb
      have hdiv : s.budget * Nat.min (active - s.start) window / window < s.budget :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm window s.budget])
      exact False.elim (Nat.ne_of_lt hdiv heq)
    · omega
  · exact vested_full s

private theorem vested_with_released (s : Stream) (r active : Nat) :
    vested { s with released := r } active = vested s active := by
  dsimp only [vested]

private theorem budget_pos_of_pending_pos {b : Barn}
    (hrel : b.stream.released = vested b.stream b.active)
    (hfull : b.stream.budget = b.stream.released → b.stream.pending = 0)
    (hp : 0 < b.stream.pending) : 0 < b.stream.budget := by
  by_cases h0 : b.stream.budget = 0
  · have hr0 : b.stream.released = 0 := by
      rw [hrel]; have := vested_le_budget b.stream b.active; omega
    have := hfull (by omega)
    omega
  · omega

private theorem linear_vesting_proof : LinearVesting := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s active
    dsimp only [vested]
    have hdm : window * (s.budget * Nat.min (active - s.start) window / window) +
        (s.budget * Nat.min (active - s.start) window) % window =
        s.budget * Nat.min (active - s.start) window :=
      Nat.div_add_mod _ window
    have hmod : (s.budget * Nat.min (active - s.start) window) % window < window :=
      Nat.mod_lt _ window_pos
    have hcomm : window * (s.budget * Nat.min (active - s.start) window / window) =
        (s.budget * Nat.min (active - s.start) window / window) * window :=
      Nat.mul_comm _ _
    have hsucc : (s.budget * Nat.min (active - s.start) window / window + 1) * window =
        (s.budget * Nat.min (active - s.start) window / window) * window + window := by
      rw [Nat.add_mul, Nat.one_mul]
    refine ⟨vested_le_budget s active, ?_, ?_, ?_⟩
    · rw [← hcomm]; exact hdm
    · omega
    · rw [hsucc]; omega
  · intro s t₁ t₂ hle
    exact vested_mono s hle
  · intro s active hle
    exact vested_zero s hle
  · intro s active hge
    have hv := vested_full s hge
    exact ⟨hv, by unfold unreleased; rw [hv]; exact Nat.sub_self s.budget⟩

private theorem distributeIndex_spec (acc carry totalStaked scaled : Nat) (hT : 0 < totalStaked) :
    let res := distributeIndex acc carry totalStaked scaled
    acc ≤ res.1 ∧
    res.2 < totalStaked ∧
    res.1 * totalStaked + res.2 = acc * totalStaked + carry + scaled ∧
    (res.1 - acc) * totalStaked + res.2 = scaled + carry := by
  have hne : totalStaked ≠ 0 := by omega
  dsimp only [distributeIndex]
  simp only [hne, ↓reduceIte]
  have hdm : totalStaked * ((scaled + carry) / totalStaked) +
      (scaled + carry) % totalStaked = scaled + carry :=
    Nat.div_add_mod (scaled + carry) totalStaked
  have hmod : (scaled + carry) % totalStaked < totalStaked :=
    Nat.mod_lt (scaled + carry) hT
  have hmul : (acc + (scaled + carry) / totalStaked) * totalStaked =
      acc * totalStaked + totalStaked * ((scaled + carry) / totalStaked) := by
    rw [Nat.add_mul, Nat.mul_comm ((scaled + carry) / totalStaked) totalStaked]
  have hsub : acc + (scaled + carry) / totalStaked - acc = (scaled + carry) / totalStaked :=
    Nat.add_sub_cancel_left acc _
  refine ⟨Nat.le_add_right acc _, hmod, ?_, ?_⟩
  · rw [hmul]; omega
  · rw [hsub, Nat.mul_comm ((scaled + carry) / totalStaked) totalStaked]; exact hdm

private theorem distributeIndex_zero (acc carry totalStaked : Nat)
    (hT : 0 < totalStaked) (hc : carry < totalStaked) :
    distributeIndex acc carry totalStaked 0 = (acc, carry) := by
  have hne : totalStaked ≠ 0 := by omega
  dsimp only [distributeIndex]
  simp only [hne, ↓reduceIte, Nat.zero_add, Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mod_eq_of_lt hc]

private theorem distributeIndex_add (acc carry totalStaked s₁ s₂ : Nat)
    (hT : 0 < totalStaked) :
    let r₁ := distributeIndex acc carry totalStaked s₁
    distributeIndex r₁.1 r₁.2 totalStaked s₂ = distributeIndex acc carry totalStaked (s₁ + s₂) := by
  dsimp only
  have h1 := distributeIndex_spec acc carry totalStaked s₁ hT
  have h2 := distributeIndex_spec (distributeIndex acc carry totalStaked s₁).1
    (distributeIndex acc carry totalStaked s₁).2 totalStaked s₂ hT
  have h12 := distributeIndex_spec acc carry totalStaked (s₁ + s₂) hT
  dsimp only at h1 h2 h12
  have heq : (distributeIndex (distributeIndex acc carry totalStaked s₁).1
      (distributeIndex acc carry totalStaked s₁).2 totalStaked s₂).1 * totalStaked +
      (distributeIndex (distributeIndex acc carry totalStaked s₁).1
      (distributeIndex acc carry totalStaked s₁).2 totalStaked s₂).2 =
      (distributeIndex acc carry totalStaked (s₁ + s₂)).1 * totalStaked +
      (distributeIndex acc carry totalStaked (s₁ + s₂)).2 := by
    omega
  have hpair := eq_of_mul_add_eq h2.2.1 h12.2.1 heq
  exact Prod.ext hpair.1 hpair.2

private theorem index_quotient_remainder_proof : IndexQuotientRemainder := by
  refine ⟨?_, ?_⟩
  · intro acc carry totalStaked scaled hT
    exact distributeIndex_spec acc carry totalStaked scaled hT
  · intro acc carry totalStaked s₁ s₂ hT
    exact distributeIndex_add acc carry totalStaked s₁ s₂ hT

private theorem sortedFrom_le_lastTime (prev : Nat) (xs : List Nat) (h : SortedFrom prev xs) :
    prev ≤ lastTime prev xs := by
  induction xs generalizing prev with
  | nil => exact Nat.le_refl prev
  | cons x xs ih => exact Nat.le_trans h.1 (ih x h.2)

private theorem releaseAlong_spec (s : Stream) (t₀ : Nat) (ts : List Nat)
    (hrel : s.released = vested s t₀) (hsorted : SortedFrom t₀ ts) :
    let res := releaseAlong s ts
    res.1 = { s with released := vested s (lastTime t₀ ts) } ∧
    res.2 = vested s (lastTime t₀ ts) - vested s t₀ := by
  induction ts generalizing s t₀ with
  | nil =>
    simp only [releaseAlong, lastTime]
    rw [← hrel]
    exact ⟨rfl, (Nat.sub_self _).symm⟩
  | cons t ts ih =>
    obtain ⟨hle, hrest⟩ := hsorted
    have hmono : vested s t₀ ≤ vested s t := vested_mono s hle
    have hmono2 : vested s t ≤ vested s (lastTime t ts) :=
      vested_mono s (sortedFrom_le_lastTime t ts hrest)
    have hstep : releaseStep s t = ({ s with released := vested s t }, vested s t - vested s t₀) := by
      simp [releaseStep, hrel]
    have hvest : ∀ a, vested { s with released := vested s t } a = vested s a := fun _ => rfl
    have ih' := ih { s with released := vested s t } t rfl hrest
    dsimp only [releaseAlong, lastTime]
    rw [hstep]
    dsimp only
    rw [hvest] at ih'
    refine ⟨ih'.1, ?_⟩
    rw [ih'.2, hvest]
    omega

private theorem advanceTo_no_promote (b : Barn) (now : Nat)
    (hT : 0 < b.totalStaked)
    (hrel : b.stream.released = vested b.stream b.active)
    (hfull : b.stream.budget = b.stream.released → b.stream.pending = 0)
    (hcarry : b.carry < b.totalStaked)
    (hnop : b.stream.pending = 0 ∨ b.active + (now - b.last) < b.stream.start + window) :
    let active' := b.active + (now - b.last)
    let v := vested b.stream active'
    let delta := v - b.stream.released
    let r := distributeIndex b.accPerShare b.carry b.totalStaked (delta * scale)
    advanceTo b now =
      { b with
        last := now
        active := active'
        accPerShare := r.1
        carry := r.2
        stream := { b.stream with released := v } } := by
  dsimp only [advanceTo, promotePending]
  have hTne : b.totalStaked ≠ 0 := by omega
  have hprom_noop : ∀ (b3 : Barn),
      b3.active = b.active + (now - b.last) →
      b3.stream.start = b.stream.start →
      b3.stream.budget = b.stream.budget →
      b3.stream.pending = b.stream.pending →
      b3.stream.released = vested b.stream (b.active + (now - b.last)) →
      ¬ (b3.stream.budget = b3.stream.released ∧ 0 < b3.stream.pending) := by
    intro b3 ha hs hb hp hr ⟨hbr, hpp⟩
    rcases hnop with hp0 | hlt
    · omega
    · have hbpos := budget_pos_of_pending_pos hrel hfull (by omega)
      have hv_eq : vested b.stream (b.active + (now - b.last)) = b.stream.budget := by omega
      have hge := (vested_eq_budget_iff b.stream (b.active + (now - b.last)) hbpos).1 hv_eq
      omega
  by_cases hdt : now - b.last = 0
  · simp only [hTne, hdt, or_true, ↓reduceIte, Nat.add_zero]
    have hdelta : vested b.stream b.active - b.stream.released = 0 := by omega
    rw [hdelta, Nat.zero_mul, distributeIndex_zero b.accPerShare b.carry b.totalStaked hT hcarry]
    rw [← hrel]
  · simp only [hTne, hdt, or_self, ↓reduceIte]
    have hmono : b.stream.released ≤ vested b.stream (b.active + (now - b.last)) := by
      rw [hrel]
      exact vested_mono b.stream (Nat.le_add_right _ _)
    have hleB : vested b.stream (b.active + (now - b.last)) ≤ b.stream.budget :=
      vested_le_budget b.stream _
    by_cases hbr : b.stream.budget = b.stream.released
    · rw [ite_eq_left hbr]
      have hv : vested b.stream (b.active + (now - b.last)) = b.stream.released := by omega
      have hp0 : b.stream.pending = 0 := hfull hbr
      have hcond : ¬ (b.stream.budget = b.stream.released ∧ 0 < b.stream.pending) := by omega
      simp only [hcond, ↓reduceIte, hv, Nat.sub_self, Nat.zero_mul,
        distributeIndex_zero b.accPerShare b.carry b.totalStaked hT hcarry]
    · simp only [hbr, ↓reduceIte]
      by_cases hd0 : vested b.stream (b.active + (now - b.last)) - b.stream.released = 0
      · simp only [hd0, ↓reduceIte]
        have hcond := hprom_noop
          { b with last := now, active := b.active + (now - b.last),
                   stream := { b.stream with released := vested b.stream (b.active + (now - b.last)) } }
          rfl rfl rfl rfl rfl
        simp only [hcond, ↓reduceIte, Nat.zero_mul,
          distributeIndex_zero b.accPerShare b.carry b.totalStaked hT hcarry]
      · simp only [hd0, ↓reduceIte, distribute]
        have hcond := hprom_noop
          (let r := distributeIndex b.accPerShare b.carry b.totalStaked
            ((vested b.stream (b.active + (now - b.last)) - b.stream.released) * scale)
           { b with last := now, active := b.active + (now - b.last),
                    accPerShare := r.1, carry := r.2,
                    stream := { b.stream with released := vested b.stream (b.active + (now - b.last)) } })
          rfl rfl rfl rfl rfl
        simp only [hcond, ↓reduceIte]

private theorem advanceTo_promote (b : Barn) (now : Nat)
    (hT : 0 < b.totalStaked)
    (hrel : b.stream.released = vested b.stream b.active)
    (hfull : b.stream.budget = b.stream.released → b.stream.pending = 0)
    (_hcarry : b.carry < b.totalStaked)
    (hp : 0 < b.stream.pending)
    (hge : b.stream.start + window ≤ b.active + (now - b.last)) :
    let active' := b.active + (now - b.last)
    let finish := b.stream.start + window
    let next : Stream := ⟨finish, b.stream.pending, 0, 0⟩
    let v2 := vested next active'
    let totalDelta := (b.stream.budget - b.stream.released) + v2
    let r := distributeIndex b.accPerShare b.carry b.totalStaked (totalDelta * scale)
    advanceTo b now =
      { b with
        last := now
        active := active'
        accPerShare := r.1
        carry := r.2
        stream := { next with released := v2 } } := by
  dsimp only [advanceTo, promotePending]
  have hTne : b.totalStaked ≠ 0 := by omega
  have hbr : b.stream.budget ≠ b.stream.released := by
    intro heq; have := hfull heq; omega
  have hrel_le : b.stream.released ≤ b.stream.budget := by
    rw [hrel]; exact vested_le_budget b.stream b.active
  have hdt_ne : now - b.last ≠ 0 := by
    intro h0
    have hv := vested_full b.stream (by omega : b.stream.start + window ≤ b.active)
    omega
  simp only [hTne, hdt_ne, or_self, ↓reduceIte, hbr]
  have hv1 : vested b.stream (b.active + (now - b.last)) = b.stream.budget :=
    vested_full b.stream hge
  have hmin : Nat.min (b.stream.start + window) (b.active + (now - b.last)) =
      b.stream.start + window := by
    change min (b.stream.start + window) (b.active + (now - b.last)) = b.stream.start + window
    omega
  have hd1_ne : b.stream.budget - b.stream.released ≠ 0 := by omega
  simp only [hv1, hd1_ne, ↓reduceIte, and_self, hp, hmin, distribute]
  let r1 := distributeIndex b.accPerShare b.carry b.totalStaked
    ((b.stream.budget - b.stream.released) * scale)
  let next : Stream := ⟨b.stream.start + window, b.stream.pending, 0, 0⟩
  let v2 := vested next (b.active + (now - b.last))
  have hr1 := distributeIndex_spec b.accPerShare b.carry b.totalStaked
    ((b.stream.budget - b.stream.released) * scale) hT
  dsimp only at hr1
  by_cases hv20 : v2 = 0
  · have hv2_eq : vested ⟨b.stream.start + window, b.stream.pending, 0, 0⟩
        (b.active + (now - b.last)) = 0 := hv20
    simp only [hv2_eq, ↓reduceIte, Nat.add_zero]
  · have hv2_ne : vested ⟨b.stream.start + window, b.stream.pending, 0, 0⟩
        (b.active + (now - b.last)) ≠ 0 := hv20
    simp only [hv2_ne, ↓reduceIte]
    have hdist := distributeIndex_add b.accPerShare b.carry b.totalStaked
      ((b.stream.budget - b.stream.released) * scale) (v2 * scale) hT
    dsimp only at hdist
    rw [← Nat.add_mul] at hdist
    change ({ b with
      last := now
      active := b.active + (now - b.last)
      accPerShare := (distributeIndex r1.1 r1.2 b.totalStaked (v2 * scale)).1
      carry := (distributeIndex r1.1 r1.2 b.totalStaked (v2 * scale)).2
      stream := { next with released := v2 } } : Barn) = _
    rw [show distributeIndex r1.1 r1.2 b.totalStaked (v2 * scale) =
        distributeIndex b.accPerShare b.carry b.totalStaked
          (((b.stream.budget - b.stream.released) + v2) * scale) from hdist]

private theorem advanceTo_trans (b : Barn) (t₁ t₂ : Nat)
    (_hstart : b.stream.start ≤ b.active)
    (hrel : b.stream.released = vested b.stream b.active)
    (hfull : b.stream.budget = b.stream.released → b.stream.pending = 0)
    (hcarry : b.carry < Nat.max b.totalStaked 1)
    (h1 : b.last ≤ t₁) (h2 : t₁ ≤ t₂) :
    advanceTo (advanceTo b t₁) t₂ = advanceTo b t₂ := by
  by_cases hT : b.totalStaked = 0
  · dsimp only [advanceTo]
    simp [hT]
  · have hTpos : 0 < b.totalStaked := by omega
    have hcarryT : b.carry < b.totalStaked := by rwa [max_one_of_pos hTpos] at hcarry
    let a₁ := b.active + (t₁ - b.last)
    let a₂ := b.active + (t₂ - b.last)
    have ha : a₁ + (t₂ - t₁) = a₂ := by dsimp only [a₁, a₂]; omega
    by_cases hprom1 : 0 < b.stream.pending ∧ b.stream.start + window ≤ a₁
    · have hprom2 : 0 < b.stream.pending ∧ b.stream.start + window ≤ a₂ :=
        ⟨hprom1.1, by omega⟩
      have hb1 := advanceTo_promote b t₁ hTpos hrel hfull hcarryT hprom1.1 hprom1.2
      have hb2 := advanceTo_promote b t₂ hTpos hrel hfull hcarryT hprom2.1 hprom2.2
      dsimp only at hb1 hb2
      rw [hb1, hb2]
      have hstep : ∀ (next : Stream) (v₁ v₂ : Nat) (r₁ : Nat × Nat),
          next.pending = 0 →
          v₁ = vested next a₁ →
          v₂ = vested next a₂ →
          r₁ = distributeIndex b.accPerShare b.carry b.totalStaked
            (((b.stream.budget - b.stream.released) + v₁) * scale) →
          advanceTo
            { b with last := t₁, active := a₁, accPerShare := r₁.1, carry := r₁.2,
                     stream := { next with released := v₁ } }
            t₂ =
          { b with last := t₂, active := a₂,
                   accPerShare := (distributeIndex b.accPerShare b.carry b.totalStaked
                     (((b.stream.budget - b.stream.released) + v₂) * scale)).1,
                   carry := (distributeIndex b.accPerShare b.carry b.totalStaked
                     (((b.stream.budget - b.stream.released) + v₂) * scale)).2,
                   stream := { next with released := v₂ } } := by
        intro next v₁ v₂ r₁ hnp hv1 hv2 hr1eq
        have hr₁ := distributeIndex_spec b.accPerShare b.carry b.totalStaked
          (((b.stream.budget - b.stream.released) + v₁) * scale) hTpos
        dsimp only at hr₁
        rw [← hr1eq] at hr₁
        have hb12 := advanceTo_no_promote
          { b with last := t₁, active := a₁, accPerShare := r₁.1, carry := r₁.2,
                   stream := { next with released := v₁ } }
          t₂ hTpos (by dsimp only; rw [vested_with_released, hv1]) (fun _ => hnp) hr₁.2.1 (Or.inl hnp)
        dsimp only at hb12
        rw [hb12, ha, vested_with_released, ← hv2]
        have hmono : v₁ ≤ v₂ := by rw [hv1, hv2]; exact vested_mono next (by omega)
        have hrel_le : b.stream.released ≤ b.stream.budget := by
          rw [hrel]; exact vested_le_budget b.stream b.active
        have hsum : ((b.stream.budget - b.stream.released) + v₁) + (v₂ - v₁) =
            (b.stream.budget - b.stream.released) + v₂ := by omega
        have hdist := distributeIndex_add b.accPerShare b.carry b.totalStaked
          (((b.stream.budget - b.stream.released) + v₁) * scale) ((v₂ - v₁) * scale) hTpos
        dsimp only at hdist
        rw [← hr1eq, ← Nat.add_mul, hsum] at hdist
        rw [hdist]
      exact hstep ⟨b.stream.start + window, b.stream.pending, 0, 0⟩ _ _ _ rfl rfl rfl rfl
    · have hnop1 : b.stream.pending = 0 ∨ a₁ < b.stream.start + window := by omega
      have hb1 := advanceTo_no_promote b t₁ hTpos hrel hfull hcarryT hnop1
      dsimp only at hb1
      rw [hb1]
      let v₁ := vested b.stream a₁
      let d₁ := v₁ - b.stream.released
      let r₁ := distributeIndex b.accPerShare b.carry b.totalStaked (d₁ * scale)
      have hr₁ := distributeIndex_spec b.accPerShare b.carry b.totalStaked (d₁ * scale) hTpos
      dsimp only at hr₁
      have hmono01 : b.stream.released ≤ v₁ := by
        rw [hrel]; exact vested_mono b.stream (Nat.le_add_right _ _)
      have hfull1 : ({ b.stream with released := v₁ } : Stream).budget =
          ({ b.stream with released := v₁ } : Stream).released →
          ({ b.stream with released := v₁ } : Stream).pending = 0 := by
        intro heq
        rcases hnop1 with hp0 | hlt
        · exact hp0
        · by_cases hp0 : b.stream.pending = 0
          · exact hp0
          · have hbpos := budget_pos_of_pending_pos hrel hfull (by omega)
            have hge := (vested_eq_budget_iff b.stream a₁ hbpos).1 heq.symm
            omega
      by_cases hprom2 : 0 < b.stream.pending ∧ b.stream.start + window ≤ a₂
      · have hb2 := advanceTo_promote b t₂ hTpos hrel hfull hcarryT hprom2.1 hprom2.2
        have hb12 := advanceTo_promote
          { b with last := t₁, active := a₁, accPerShare := r₁.1, carry := r₁.2,
                   stream := { b.stream with released := v₁ } }
          t₂ hTpos (vested_with_released _ _ _).symm hfull1 hr₁.2.1 hprom2.1 (by dsimp only; omega)
        dsimp only at hb2 hb12
        rw [hb12, hb2]
        let next : Stream := ⟨b.stream.start + window, b.stream.pending, 0, 0⟩
        have hv1_le : v₁ ≤ b.stream.budget := vested_le_budget b.stream a₁
        have hsum : d₁ + ((b.stream.budget - v₁) + vested next a₂) =
            (b.stream.budget - b.stream.released) + vested next a₂ := by
          dsimp only [d₁]; omega
        have hdist := distributeIndex_add b.accPerShare b.carry b.totalStaked
          (d₁ * scale) (((b.stream.budget - v₁) + vested next a₂) * scale) hTpos
        dsimp only at hdist
        rw [← Nat.add_mul, hsum] at hdist
        simp only [ha]
        exact congrArg
          (fun r : Nat × Nat =>
            ({ b with
              last := t₂
              active := a₂
              accPerShare := r.1
              carry := r.2
              stream := { next with released := vested next a₂ } } : Barn))
          hdist
      · have hnop2 : b.stream.pending = 0 ∨ a₂ < b.stream.start + window := by omega
        have hb2 := advanceTo_no_promote b t₂ hTpos hrel hfull hcarryT hnop2
        have hb12 := advanceTo_no_promote
          { b with last := t₁, active := a₁, accPerShare := r₁.1, carry := r₁.2,
                   stream := { b.stream with released := v₁ } }
          t₂ hTpos (vested_with_released _ _ _).symm hfull1 hr₁.2.1 (by dsimp only; rcases hnop2 with hp0 | hlt; exact Or.inl hp0; exact Or.inr (by omega))
        dsimp only at hb2 hb12
        rw [hb12, hb2]
        have hmono12 : v₁ ≤ vested b.stream a₂ := vested_mono b.stream (by omega)
        have hsum : d₁ + (vested b.stream a₂ - v₁) = vested b.stream a₂ - b.stream.released := by
          dsimp only [d₁]; omega
        have hdist := distributeIndex_add b.accPerShare b.carry b.totalStaked
          (d₁ * scale) ((vested b.stream a₂ - v₁) * scale) hTpos
        dsimp only at hdist
        rw [← Nat.add_mul, hsum] at hdist
        simp only [ha]
        exact congrArg
          (fun r : Nat × Nat =>
            ({ b with
              last := t₂
              active := a₂
              accPerShare := r.1
              carry := r.2
              stream := { b.stream with released := vested b.stream a₂ } } : Barn))
          hdist

private theorem advanceTo_preserves_rel_carry (b : Barn) (now : Nat)
    (hstart : b.stream.start ≤ b.active)
    (hrel : b.stream.released = vested b.stream b.active)
    (hfull : b.stream.budget = b.stream.released → b.stream.pending = 0)
    (hcarry : b.carry < Nat.max b.totalStaked 1) :
    (advanceTo b now).stream.start ≤ (advanceTo b now).active ∧
    (advanceTo b now).stream.released = vested (advanceTo b now).stream (advanceTo b now).active ∧
    ((advanceTo b now).stream.budget = (advanceTo b now).stream.released →
      (advanceTo b now).stream.pending = 0) ∧
    (advanceTo b now).carry < Nat.max (advanceTo b now).totalStaked 1 ∧
    (advanceTo b now).last = now := by
  by_cases hT : b.totalStaked = 0
  · have hadv : advanceTo b now = { b with last := now } := by
      dsimp only [advanceTo]
      simp [hT]
    rw [hadv]
    exact ⟨hstart, hrel, hfull, hcarry, rfl⟩
  · have hTpos : 0 < b.totalStaked := by omega
    have hcarryT : b.carry < b.totalStaked := by rwa [max_one_of_pos hTpos] at hcarry
    let a' := b.active + (now - b.last)
    by_cases hprom : 0 < b.stream.pending ∧ b.stream.start + window ≤ a'
    · have hb := advanceTo_promote b now hTpos hrel hfull hcarryT hprom.1 hprom.2
      dsimp only at hb
      rw [hb]
      have hspec := distributeIndex_spec b.accPerShare b.carry b.totalStaked
        (((b.stream.budget - b.stream.released) +
          vested ⟨b.stream.start + window, b.stream.pending, 0, 0⟩ a') * scale) hTpos
      dsimp only at hspec
      refine ⟨hprom.2, (vested_with_released _ _ _).symm, fun _ => rfl, ?_, rfl⟩
      rw [max_one_of_pos hTpos]
      exact hspec.2.1
    · have hnop : b.stream.pending = 0 ∨ a' < b.stream.start + window := by omega
      have hb := advanceTo_no_promote b now hTpos hrel hfull hcarryT hnop
      dsimp only at hb
      rw [hb]
      have hspec := distributeIndex_spec b.accPerShare b.carry b.totalStaked
        ((vested b.stream a' - b.stream.released) * scale) hTpos
      dsimp only at hspec
      refine ⟨by dsimp only; omega, (vested_with_released _ _ _).symm, ?_, ?_, rfl⟩
      · intro heq
        rcases hnop with hp0 | hlt
        · exact hp0
        · by_cases hp0 : b.stream.pending = 0
          · exact hp0
          · have hbpos := budget_pos_of_pending_pos hrel hfull (by omega)
            have hge := (vested_eq_budget_iff b.stream a' hbpos).1 heq.symm
            omega
      · rw [max_one_of_pos hTpos]
        exact hspec.2.1

private theorem checkpoint_telescoping_proof : CheckpointTelescoping := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t₀ ts hrel hsorted
    exact releaseAlong_spec s t₀ ts hrel hsorted
  · intro s ts hrel hsorted
    have h0 : s.released = vested s s.start := by
      rw [hrel, vested_zero s (Nat.le_refl _)]
    have h := (releaseAlong_spec s s.start ts h0 hsorted).2
    rw [vested_zero s (Nat.le_refl _), Nat.sub_zero] at h
    exact h
  · intro b ts hstart hrel hfull hcarry hsorted
    induction ts generalizing b with
    | nil =>
      simp only [advanceAlong, List.foldl, lastTime]
      by_cases hT : b.totalStaked = 0
      · have hadv : advanceTo b b.last = b := by
          dsimp only [advanceTo]
          simp [hT]
          rw [← hT]
        rw [hadv]
      · have hTpos : 0 < b.totalStaked := by omega
        have hcarryT : b.carry < b.totalStaked := by rwa [max_one_of_pos hTpos] at hcarry
        have hnop : b.stream.pending = 0 ∨ b.active + (b.last - b.last) < b.stream.start + window := by
          by_cases hp : b.stream.pending = 0
          · exact Or.inl hp
          · right
            by_cases hlt : b.active + (b.last - b.last) < b.stream.start + window
            · exact hlt
            · have hv := vested_full b.stream (by omega : b.stream.start + window ≤ b.active)
              have := hfull (by omega)
              omega
        have hb := advanceTo_no_promote b b.last hTpos hrel hfull hcarryT hnop
        dsimp only at hb
        rw [hb, Nat.sub_self, Nat.add_zero]
        have hd : vested b.stream b.active - b.stream.released = 0 := by omega
        rw [hd, Nat.zero_mul, distributeIndex_zero b.accPerShare b.carry b.totalStaked hTpos hcarryT]
        rw [← hrel]
    | cons t ts ih =>
      obtain ⟨hle, hrest⟩ := hsorted
      simp only [advanceAlong, List.foldl, lastTime]
      have hpres := advanceTo_preserves_rel_carry b t hstart hrel hfull hcarry
      have hrest' : SortedFrom (advanceTo b t).last ts := by
        rw [hpres.2.2.2.2]; exact hrest
      have ih' := ih (advanceTo b t) hpres.1 hpres.2.1 hpres.2.2.1 hpres.2.2.2.1 hrest'
      rw [hpres.2.2.2.2] at ih'
      dsimp only [advanceAlong] at ih'
      rw [ih']
      exact advanceTo_trans b t (lastTime t ts) hstart hrel hfull hcarry hle
        (sortedFrom_le_lastTime t ts hrest)

private theorem zero_stake_pause_and_no_claim_reset_proof : ZeroStakePauseAndNoClaimReset := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b now h0 _
    dsimp only [advanceTo, promotePending]
    simp [h0]
  · intro b ts h0 hsorted
    induction ts generalizing b with
    | nil =>
      simp only [advanceAlong, List.foldl, lastTime]
    | cons t ts ih =>
      simp only [advanceAlong, List.foldl, lastTime]
      have hstep : advanceTo b t = { b with last := t } := by
        dsimp only [advanceTo, promotePending]; simp [h0]
      rw [hstep]
      exact ih { b with last := t } h0 hsorted.2
  · intro b pos
    dsimp only [claimOne, settleOne]
    split <;> simp
  · intro sys idx
    dsimp only [sysClaim, claimOne, settleOne]
    split <;> simp

private theorem fee_split_and_rollover_proof : FeeSplitAndRollover := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro totalStaked fee
    dsimp only [walletFee, barnFee]
    by_cases h : totalStaked = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have : fee / 2 ≤ fee := Nat.div_le_self fee 2
      omega
  · intro b fee h0
    dsimp only [creditFee, barnFee]
    simp [h0]
  · intro b fee hpos
    dsimp only [creditFee, barnFee]
    have hne : b.totalStaked ≠ 0 := by omega
    simp [hne]
  · intro b fee hpos hshare hrb
    dsimp only [creditFee, barnFee]
    have hne : b.totalStaked ≠ 0 := by omega
    have hshne : fee / 2 ≠ 0 := by omega
    have hle : fee / 2 ≤ fee := Nat.div_le_self fee 2
    by_cases hroll : b.stream.pending + fee / 2 ≥ unreleased b.stream / 16
    · simp only [hne, hshne, hroll, ↓reduceIte, true_and, and_true]
      exact ⟨by omega,
             ⟨by dsimp only [unreleased]; omega,
              vested_zero ⟨b.active, unreleased b.stream + (b.stream.pending + fee / 2), 0, 0⟩
                (Nat.le_refl _)⟩,
             by dsimp only [unreleased]; omega⟩
    · simp only [hne, hshne, hroll, ↓reduceIte, true_and, and_true]
      dsimp only [unreleased]; omega

private theorem wallet_claim_and_exit_proof : WalletClaimAndExit := by
  refine ⟨?_, ?_, ?_⟩
  · intro b pos _
    dsimp only [claimOne]
    let s := (settleOne b pos).2
    have hdm : scale * (s.unpaidScaled / scale) + s.unpaidScaled % scale = s.unpaidScaled :=
      Nat.div_add_mod s.unpaidScaled scale
    have hmod : s.unpaidScaled % scale < scale := Nat.mod_lt _ scale_pos
    have hmul : s.unpaidScaled / scale * scale = scale * (s.unpaidScaled / scale) :=
      Nat.mul_comm _ _
    have hset : (settleOne b pos).2.staked = pos.staked ∧
        (settleOne b pos).2.checkpoint = b.accPerShare ∧
        (settleOne b pos).1.accPerShare = b.accPerShare := by
      dsimp only [settleOne]
      split <;> simp
    refine ⟨rfl, rfl, by rw [hmul]; exact hdm, hmod, hset.1, hset.2.1, hset.2.2⟩
  · intro b pos _
    dsimp only [claimOne]
    have hset : (settleOne b pos).2.checkpoint = b.accPerShare ∧
        (settleOne b pos).1.accPerShare = b.accPerShare ∧
        (settleOne b pos).2.staked = pos.staked ∧
        (pos.staked > 0 ∧ pos.staked = (settleOne b pos).1.totalStaked →
          (settleOne b pos).1.carry = 0) := by
      dsimp only [settleOne]
      split
      · simp
      · rename_i h
        exact ⟨rfl, rfl, rfl, fun h' => absurd h' h⟩
    let b1 := (settleOne b pos).1
    let p1 := (settleOne b pos).2
    let b1' : Barn := { b1 with totalClaimed := b1.totalClaimed + p1.unpaidScaled / scale }
    have hmod : p1.unpaidScaled % scale < scale := Nat.mod_lt _ scale_pos
    have hset2 : settleOne b1' { p1 with unpaidScaled := p1.unpaidScaled % scale } =
        (b1', { p1 with unpaidScaled := p1.unpaidScaled % scale }) := by
      dsimp only [settleOne]
      have hcp : b1'.accPerShare = p1.checkpoint := by
        dsimp only [b1', b1, p1]; rw [hset.1, hset.2.1]
      split
      · rename_i h
        have h0 : b1'.carry = 0 := hset.2.2.2 (by simpa [b1', b1, p1, hset.2.2.1] using h)
        refine Prod.ext ?_ ?_
        · generalize b1' = g at h0 ⊢
          cases g
          simp_all
        · simp [h0, hcp]
      · refine Prod.ext rfl ?_
        simp [hcp]
    change (let res := settleOne b1' { p1 with unpaidScaled := p1.unpaidScaled % scale };
            let due := res.2.unpaidScaled / scale;
            let pos1 : Position := { res.2 with unpaidScaled := res.2.unpaidScaled % scale };
            ({ res.1 with totalClaimed := res.1.totalClaimed + due }, pos1, due)) =
      (b1', { p1 with unpaidScaled := p1.unpaidScaled % scale }, 0)
    rw [hset2]
    simp [Nat.div_eq_of_lt hmod, Nat.mod_eq_of_lt hmod]
  · intro b pos hpos hle _
    dsimp only [unstakeOne]
    have hst : (settleOne b pos).2.staked = pos.staked := by
      dsimp only [settleOne]
      split <;> simp
    have htot : (settleOne b pos).1.totalStaked = b.totalStaked := by
      dsimp only [settleOne]
      split <;> simp
    have hzero : (settleOne b pos).2.staked - pos.staked = 0 := by
      rw [hst]; exact Nat.sub_self _
    by_cases hrem : (settleOne b pos).1.totalStaked - pos.staked > 0
    · simp only [hrem, hzero, ↓reduceIte]
      let u := (settleOne b pos).2.unpaidScaled
      have hdm : scale * (u / scale) + u % scale = u := Nat.div_add_mod u scale
      have hmod : u % scale < scale := Nat.mod_lt u scale_pos
      have hsub : u - u % scale = scale * (u / scale) := by omega
      have hdiv : (u - u % scale) / scale = u / scale := by
        rw [hsub, Nat.mul_div_right _ scale_pos]
      have hmod0 : (u - u % scale) % scale = 0 := by
        rw [hsub, Nat.mul_mod_right]
      refine ⟨trivial, hdiv, ?_, ?_, ?_⟩
      · intro _
        refine ⟨hmod0, Nat.sub_add_cancel (Nat.mod_le u scale), hmod⟩
      · intro hcontr
        have hts : (distribute { (settleOne b pos).1 with totalStaked := (settleOne b pos).1.totalStaked - pos.staked }
            (u % scale)).totalStaked = (settleOne b pos).1.totalStaked - pos.staked := rfl
        rw [hts] at hcontr
        omega
      · intro accLater _
        dsimp only [claimOne, settleOne]
        simp only [Nat.mul_zero, Nat.add_zero, Nat.lt_irrefl, false_and, ↓reduceIte]
        exact hdiv
    · simp only [hrem, hzero, ↓reduceIte]
      have hcarry0 : (settleOne b pos).1.carry = 0 := by
        have hcond : pos.staked > 0 ∧ pos.staked = b.totalStaked := ⟨hpos, by omega⟩
        dsimp only [settleOne]
        split
        · rfl
        · rename_i h; exact absurd hcond h
      refine ⟨trivial, trivial, ?_, ?_, ?_⟩
      · intro hcontr; exact False.elim hcontr
      · intro _; exact ⟨trivial, hcarry0⟩
      · intro accLater _
        dsimp only [claimOne, settleOne]
        simp only [Nat.mul_zero, Nat.add_zero, Nat.lt_irrefl, false_and, ↓reduceIte]

-- Multi-wallet list helpers.

private theorem getPos_mem {ps : List Position} {idx : Nat} (h : idx < ps.length) :
    getPos ps idx ∈ ps := by
  induction ps generalizing idx with
  | nil => simp at h
  | cons p ps ih =>
    cases idx with
    | zero => simp [getPos]
    | succ k =>
      simp only [List.length_cons] at h
      exact List.mem_cons_of_mem p (ih (by omega))

private theorem getPos_staked_le_sumStaked {ps : List Position} {idx : Nat} (h : idx < ps.length) :
    (getPos ps idx).staked ≤ sumStaked ps := by
  induction ps generalizing idx with
  | nil => simp at h
  | cons p ps ih =>
    cases idx with
    | zero => simp [getPos, sumStaked]
    | succ k =>
      simp only [List.length_cons] at h
      have := ih (idx := k) (by omega)
      simp only [getPos, sumStaked]
      omega

private theorem mem_staked_le_sumStaked {ps : List Position} {p : Position} (h : p ∈ ps) :
    p.staked ≤ sumStaked ps := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · simp [sumStaked]
    · have := ih hmem
      simp only [sumStaked]
      omega

private theorem setPos_mem {ps : List Position} {idx : Nat} {q r : Position}
    (h : r ∈ setPos ps idx q) : r = q ∨ r ∈ ps := by
  induction ps generalizing idx with
  | nil => simp [setPos] at h
  | cons p ps ih =>
    cases idx with
    | zero =>
      simp only [setPos, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem p hmem)
    | succ k =>
      simp only [setPos, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hmem with rfl | hps
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem p hps)

private theorem getPos_setPos_self {ps : List Position} {idx : Nat} {q : Position}
    (h : idx < ps.length) :
    getPos (setPos ps idx q) idx = q := by
  induction ps generalizing idx with
  | nil => simp at h
  | cons p ps ih =>
    cases idx with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at h
      exact ih (by omega)

private theorem sumStaked_setPos {ps : List Position} {idx : Nat} {q : Position}
    (h : idx < ps.length) :
    sumStaked (setPos ps idx q) + (getPos ps idx).staked = sumStaked ps + q.staked := by
  induction ps generalizing idx with
  | nil => simp at h
  | cons p ps ih =>
    cases idx with
    | zero => simp [setPos, getPos, sumStaked]; omega
    | succ k =>
      simp only [List.length_cons] at h
      have ih' := ih (idx := k) (by omega)
      simp only [setPos, getPos, sumStaked]
      omega

private theorem sumOwed_setPos (acc : Nat) {ps : List Position} {idx : Nat} {q : Position}
    (h : idx < ps.length) :
    sumOwed acc (setPos ps idx q) + walletOwedScaled acc (getPos ps idx) =
      sumOwed acc ps + walletOwedScaled acc q := by
  induction ps generalizing idx with
  | nil => simp at h
  | cons p ps ih =>
    cases idx with
    | zero => simp [setPos, getPos, sumOwed]; omega
    | succ k =>
      simp only [List.length_cons] at h
      have ih' := ih (idx := k) (by omega)
      simp only [setPos, getPos, sumOwed]
      omega

private theorem sumStaked_append (ps qs : List Position) :
    sumStaked (ps ++ qs) = sumStaked ps + sumStaked qs := by
  induction ps with
  | nil => simp [sumStaked]
  | cons p ps ih => simp [sumStaked, ih, Nat.add_assoc]

private theorem sumOwed_append (acc : Nat) (ps qs : List Position) :
    sumOwed acc (ps ++ qs) = sumOwed acc ps + sumOwed acc qs := by
  induction ps with
  | nil => simp [sumOwed]
  | cons p ps ih => simp [sumOwed, ih, Nat.add_assoc]

private theorem sumOwed_add_acc (acc q : Nat) (ps : List Position)
    (hcp : ∀ p ∈ ps, p.checkpoint ≤ acc) :
    sumOwed (acc + q) ps = sumOwed acc ps + q * sumStaked ps := by
  induction ps with
  | nil => simp [sumOwed, sumStaked]
  | cons p ps ih =>
    have hp : p.checkpoint ≤ acc := hcp p (List.mem_cons_self ..)
    have hps : ∀ r ∈ ps, r.checkpoint ≤ acc := fun r hr => hcp r (List.mem_cons_of_mem p hr)
    have ih' := ih hps
    have hsub : acc + q - p.checkpoint = (acc - p.checkpoint) + q := by omega
    have hw : walletOwedScaled (acc + q) p = walletOwedScaled acc p + q * p.staked := by
      unfold walletOwedScaled
      rw [hsub, Nat.add_mul, Nat.mul_comm q p.staked]
      omega
    simp only [sumOwed, sumStaked, hw, ih', Nat.mul_add]
    omega

private theorem sumWholeOwed_mul_le_sumOwed (acc : Nat) (ps : List Position) :
    sumWholeOwed acc ps * scale ≤ sumOwed acc ps := by
  induction ps with
  | nil => simp [sumWholeOwed, sumOwed]
  | cons p ps ih =>
    simp only [sumWholeOwed, sumOwed, Nat.add_mul]
    have h1 : walletOwedScaled acc p / scale * scale ≤ walletOwedScaled acc p :=
      Nat.div_mul_le_self _ scale
    omega

private theorem settleOne_preserves_owed (b : Barn) (ps : List Position) (idx : Nat)
    (hidx : idx < ps.length) :
    let res := settleOne b (getPos ps idx)
    res.1.accPerShare = b.accPerShare ∧
    res.1.totalStaked = b.totalStaked ∧
    res.1.last = b.last ∧
    res.1.active = b.active ∧
    res.1.totalRewards = b.totalRewards ∧
    res.1.totalClaimed = b.totalClaimed ∧
    res.1.stream = b.stream ∧
    res.2.staked = (getPos ps idx).staked ∧
    res.2.checkpoint = b.accPerShare ∧
    res.1.carry ≤ b.carry ∧
    sumOwed b.accPerShare (setPos ps idx res.2) + res.1.carry =
      sumOwed b.accPerShare ps + b.carry := by
  dsimp only
  have hsum := sumOwed_setPos b.accPerShare (q := (settleOne b (getPos ps idx)).2) hidx
  dsimp only [settleOne]
  dsimp only [settleOne] at hsum
  by_cases h : (getPos ps idx).staked > 0 ∧ (getPos ps idx).staked = b.totalStaked
  · rw [ite_eq_left h]
    rw [ite_eq_left h] at hsum
    dsimp only at hsum ⊢
    have hw : walletOwedScaled b.accPerShare
        { getPos ps idx with
          unpaidScaled := (getPos ps idx).unpaidScaled +
            (b.accPerShare - (getPos ps idx).checkpoint) * (getPos ps idx).staked + b.carry
          checkpoint := b.accPerShare } =
        walletOwedScaled b.accPerShare (getPos ps idx) + b.carry := by
      simp [walletOwedScaled]
    rw [hw] at hsum
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, by omega⟩
  · rw [ite_eq_right h]
    rw [ite_eq_right h] at hsum
    dsimp only at hsum ⊢
    have hw : walletOwedScaled b.accPerShare
        { getPos ps idx with
          unpaidScaled := (getPos ps idx).unpaidScaled +
            (b.accPerShare - (getPos ps idx).checkpoint) * (getPos ps idx).staked
          checkpoint := b.accPerShare } =
        walletOwedScaled b.accPerShare (getPos ps idx) := by
      simp [walletOwedScaled]
    rw [hw] at hsum
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by omega⟩

private theorem inv_initial : SystemInvariant initialSystem := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
  · exact Nat.le_refl 0
  · exact Nat.le_refl 0
  · decide
  · exact Nat.le_refl 0
  · exact Nat.le_refl 0
  · exact Nat.le_refl 0
  · intro _; rfl
  · decide
  · rfl
  · intro p hp; cases hp
  · decide

private theorem inv_openPosition {sys : System} (h : SystemInvariant sys) :
    SystemInvariant (sysOpenPosition sys) := by
  obtain ⟨hb, hclm, hst, hcp, hcons⟩ := h
  refine ⟨hb, hclm, ?_, ?_, ?_⟩
  · simp [sysOpenPosition, sumStaked_append, sumStaked, defaultPos, hst]
  · intro p hp
    simp only [sysOpenPosition, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hcp p hp
    · exact Nat.zero_le _
  · simp [sysOpenPosition, sumOwed_append, sumOwed, walletOwedScaled, defaultPos, hcons]

private theorem inv_advance {sys : System} {now : Nat}
    (h : SystemInvariant sys) (hnow : sys.barn.last ≤ now) :
    SystemInvariant (sysAdvance sys now) := by
  obtain ⟨⟨hla, hsa, hrel, hrb, hbt, hclm_le, hfull, hcarry⟩, hclm_eq, hst, hcp, hcons⟩ := h
  by_cases hT : sys.barn.totalStaked = 0
  · have hadv : advanceTo sys.barn now = { sys.barn with last := now } := by
      dsimp only [advanceTo, promotePending]; simp [hT]
    dsimp only [SystemInvariant, sysAdvance]
    rw [hadv]
    refine ⟨⟨by dsimp only; omega, hsa, hrel, hrb, hbt, hclm_le, hfull, hcarry⟩, hclm_eq, hst, hcp, hcons⟩
  · have hTpos : 0 < sys.barn.totalStaked := by omega
    have hcarryT : sys.barn.carry < sys.barn.totalStaked := by
      rwa [max_one_of_pos hTpos] at hcarry
    let a' := sys.barn.active + (now - sys.barn.last)
    dsimp only [SystemInvariant, sysAdvance]
    by_cases hprom : 0 < sys.barn.stream.pending ∧ sys.barn.stream.start + window ≤ a'
    · have hadv := advanceTo_promote sys.barn now hTpos hrel hfull hcarryT hprom.1 hprom.2
      dsimp only at hadv
      rw [hadv]
      let next : Stream := ⟨sys.barn.stream.start + window, sys.barn.stream.pending, 0, 0⟩
      let v2 := vested next a'
      let delta := (sys.barn.stream.budget - sys.barn.stream.released) + v2
      let r := distributeIndex sys.barn.accPerShare sys.barn.carry sys.barn.totalStaked (delta * scale)
      have hspec := distributeIndex_spec sys.barn.accPerShare sys.barn.carry sys.barn.totalStaked
        (delta * scale) hTpos
      dsimp only at hspec
      have hv2le : v2 ≤ sys.barn.stream.pending := vested_le_budget next a'
      have hadd : r.1 = sys.barn.accPerShare + (r.1 - sys.barn.accPerShare) :=
        (Nat.add_sub_of_le hspec.1).symm
      have howed : sumOwed r.1 sys.positions =
          sumOwed sys.barn.accPerShare sys.positions +
          (r.1 - sys.barn.accPerShare) * sys.barn.totalStaked := by
        have h1 := sumOwed_add_acc sys.barn.accPerShare (r.1 - sys.barn.accPerShare) sys.positions hcp
        rw [← hadd, hst] at h1
        exact h1
      have hspec_eq : (r.1 - sys.barn.accPerShare) * sys.barn.totalStaked + r.2 =
          delta * scale + sys.barn.carry := hspec.2.2.2
      have hunrel : (unreleased { next with released := v2 } + 0) + delta =
          unreleased sys.barn.stream + sys.barn.stream.pending := by
        dsimp only [unreleased, delta, next]; omega
      have hunrel_mul : (unreleased { next with released := v2 } + 0) * scale + delta * scale =
          (unreleased sys.barn.stream + sys.barn.stream.pending) * scale := by
        rw [← Nat.add_mul, hunrel]
      refine ⟨⟨by dsimp only; omega, hprom.2, (vested_with_released _ _ _).symm, hv2le,
               by dsimp only [next]; omega, hclm_le, fun _ => rfl, ?_⟩, hclm_eq, hst, ?_, ?_⟩
      · dsimp only; rw [max_one_of_pos hTpos]; exact hspec.2.1
      · intro p hp; exact Nat.le_trans (hcp p hp) hspec.1
      · change sys.totalClaimed * scale + sumOwed r.1 sys.positions + r.2 +
          (unreleased { next with released := v2 } + 0) * scale =
          sys.barn.totalRewards * scale
        rw [howed]
        omega
    · have hnop : sys.barn.stream.pending = 0 ∨ a' < sys.barn.stream.start + window := by omega
      have hadv := advanceTo_no_promote sys.barn now hTpos hrel hfull hcarryT hnop
      dsimp only at hadv
      rw [hadv]
      let v := vested sys.barn.stream a'
      let delta := v - sys.barn.stream.released
      let r := distributeIndex sys.barn.accPerShare sys.barn.carry sys.barn.totalStaked (delta * scale)
      have hspec := distributeIndex_spec sys.barn.accPerShare sys.barn.carry sys.barn.totalStaked
        (delta * scale) hTpos
      dsimp only at hspec
      have hmono : sys.barn.stream.released ≤ v := by
        rw [hrel]; exact vested_mono sys.barn.stream (Nat.le_add_right _ _)
      have hvle : v ≤ sys.barn.stream.budget := vested_le_budget sys.barn.stream a'
      have hadd : r.1 = sys.barn.accPerShare + (r.1 - sys.barn.accPerShare) :=
        (Nat.add_sub_of_le hspec.1).symm
      have howed : sumOwed r.1 sys.positions =
          sumOwed sys.barn.accPerShare sys.positions +
          (r.1 - sys.barn.accPerShare) * sys.barn.totalStaked := by
        have h1 := sumOwed_add_acc sys.barn.accPerShare (r.1 - sys.barn.accPerShare) sys.positions hcp
        rw [← hadd, hst] at h1
        exact h1
      have hspec_eq : (r.1 - sys.barn.accPerShare) * sys.barn.totalStaked + r.2 =
          delta * scale + sys.barn.carry := hspec.2.2.2
      have hunrel : (unreleased { sys.barn.stream with released := v } + sys.barn.stream.pending) + delta =
          unreleased sys.barn.stream + sys.barn.stream.pending := by
        dsimp only [unreleased, delta]; omega
      have hunrel_mul : (unreleased { sys.barn.stream with released := v } + sys.barn.stream.pending) * scale + delta * scale =
          (unreleased sys.barn.stream + sys.barn.stream.pending) * scale := by
        rw [← Nat.add_mul, hunrel]
      refine ⟨⟨by dsimp only; omega, by dsimp only; omega, (vested_with_released _ _ _).symm,
               hvle, hbt, hclm_le, ?_, ?_⟩, hclm_eq, hst, ?_, ?_⟩
      · intro heq
        rcases hnop with hp0 | hlt
        · exact hp0
        · by_cases hp0 : sys.barn.stream.pending = 0
          · exact hp0
          · have hbpos := budget_pos_of_pending_pos hrel hfull (by omega)
            have hge := (vested_eq_budget_iff sys.barn.stream a' hbpos).1 heq.symm
            omega
      · dsimp only; rw [max_one_of_pos hTpos]; exact hspec.2.1
      · intro p hp; exact Nat.le_trans (hcp p hp) hspec.1
      · change sys.totalClaimed * scale + sumOwed r.1 sys.positions + r.2 +
          (unreleased { sys.barn.stream with released := v } + sys.barn.stream.pending) * scale =
          sys.barn.totalRewards * scale
        rw [howed]
        omega

private theorem inv_creditFee {sys : System} (fee : Nat) (h : SystemInvariant sys) :
    SystemInvariant (sysCreditFee sys fee) := by
  obtain ⟨⟨hla, hsa, hrel, hrb, hbt, hclm_le, hfull, hcarry⟩, hclm_eq, hst, hcp, hcons⟩ := h
  dsimp only [SystemInvariant, sysCreditFee, creditFee]
  by_cases hsh : barnFee sys.barn.totalStaked fee = 0
  · simp only [hsh, ↓reduceIte]
    exact ⟨⟨hla, hsa, hrel, hrb, hbt, hclm_le, hfull, hcarry⟩, hclm_eq, hst, hcp, hcons⟩
  · by_cases hroll : sys.barn.stream.pending + barnFee sys.barn.totalStaked fee ≥
        unreleased sys.barn.stream / 16
    · simp only [hsh, hroll, ↓reduceIte]
      have hv0 : vested
          ⟨sys.barn.active,
           unreleased sys.barn.stream + (sys.barn.stream.pending + barnFee sys.barn.totalStaked fee),
           0, 0⟩ sys.barn.active = 0 :=
        vested_zero _ (Nat.le_refl _)
      have hbud : unreleased sys.barn.stream +
          (sys.barn.stream.pending + barnFee sys.barn.totalStaked fee) + 0 ≤
          sys.barn.totalRewards + barnFee sys.barn.totalStaked fee := by
        dsimp only [unreleased]; omega
      have hunr : unreleased
          ⟨sys.barn.active,
           unreleased sys.barn.stream + (sys.barn.stream.pending + barnFee sys.barn.totalStaked fee),
           0, 0⟩ + 0 =
          unreleased sys.barn.stream + sys.barn.stream.pending + barnFee sys.barn.totalStaked fee := by
        dsimp only [unreleased]; omega
      refine ⟨⟨hla, Nat.le_refl _, hv0.symm, Nat.zero_le _, hbud, by dsimp only; omega, fun _ => rfl, hcarry⟩,
              hclm_eq, hst, hcp, ?_⟩
      change sys.totalClaimed * scale + sumOwed sys.barn.accPerShare sys.positions + sys.barn.carry +
        (unreleased
          ⟨sys.barn.active,
           unreleased sys.barn.stream + (sys.barn.stream.pending + barnFee sys.barn.totalStaked fee),
           0, 0⟩ + 0) * scale =
        (sys.barn.totalRewards + barnFee sys.barn.totalStaked fee) * scale
      rw [hunr, Nat.add_mul, Nat.add_mul, Nat.add_mul sys.barn.totalRewards]
      rw [Nat.add_mul] at hcons
      omega
    · simp only [hsh, hroll, ↓reduceIte]
      have hne_full : sys.barn.stream.budget ≠ sys.barn.stream.released := by
        intro heq
        have hleft0 : unreleased sys.barn.stream = 0 := by dsimp only [unreleased]; omega
        rw [hleft0] at hroll
        omega
      have hbud : sys.barn.stream.budget +
          (sys.barn.stream.pending + barnFee sys.barn.totalStaked fee) ≤
          sys.barn.totalRewards + barnFee sys.barn.totalStaked fee := by
        omega
      have hunr : unreleased
          { sys.barn.stream with pending := sys.barn.stream.pending + barnFee sys.barn.totalStaked fee } +
          (sys.barn.stream.pending + barnFee sys.barn.totalStaked fee) =
          unreleased sys.barn.stream + sys.barn.stream.pending + barnFee sys.barn.totalStaked fee := by
        dsimp only [unreleased]; omega
      refine ⟨⟨hla, hsa, hrel, hrb, hbud, by dsimp only; omega, fun heq => absurd heq hne_full, hcarry⟩,
              hclm_eq, hst, hcp, ?_⟩
      change sys.totalClaimed * scale + sumOwed sys.barn.accPerShare sys.positions + sys.barn.carry +
        (unreleased
          { sys.barn.stream with pending := sys.barn.stream.pending + barnFee sys.barn.totalStaked fee } +
          (sys.barn.stream.pending + barnFee sys.barn.totalStaked fee)) * scale =
        (sys.barn.totalRewards + barnFee sys.barn.totalStaked fee) * scale
      rw [hunr, Nat.add_mul, Nat.add_mul, Nat.add_mul sys.barn.totalRewards]
      rw [Nat.add_mul] at hcons
      omega

private theorem inv_stake {sys : System} {idx amount : Nat}
    (h : SystemInvariant sys) (hidx : idx < sys.positions.length) :
    SystemInvariant (sysStake sys idx amount) := by
  obtain ⟨⟨hla, hsa, hrel, hrb, hbt, hclm_le, hfull, hcarry⟩, hclm_eq, hst, hcp, hcons⟩ := h
  have hset := settleOne_preserves_owed sys.barn sys.positions idx hidx
  dsimp only at hset
  obtain ⟨hacc_eq, htot_eq, hlast_eq, hact_eq, hrew_eq, hclm1_eq, hstr_eq, hp1_st, hp1_cp, hb1_carry, hset_owed⟩ := hset
  dsimp only [SystemInvariant, sysStake, stakeOne]
  let b1 := (settleOne sys.barn (getPos sys.positions idx)).1
  let p1 := (settleOne sys.barn (getPos sys.positions idx)).2
  let p2 : Position := { p1 with staked := p1.staked + amount }
  have hst' := sumStaked_setPos (q := p2) hidx
  have howed2 := sumOwed_setPos sys.barn.accPerShare (q := p2) hidx
  have howed1 := sumOwed_setPos sys.barn.accPerShare (q := p1) hidx
  have hwp : walletOwedScaled sys.barn.accPerShare p2 = walletOwedScaled sys.barn.accPerShare p1 := by
    simp [walletOwedScaled, p2, p1, hp1_cp]
  rw [hwp] at howed2
  have hsumEq : sumOwed sys.barn.accPerShare (setPos sys.positions idx p2) =
      sumOwed sys.barn.accPerShare (setPos sys.positions idx p1) := by
    omega
  have hmax : Nat.max sys.barn.totalStaked 1 ≤ Nat.max (sys.barn.totalStaked + amount) 1 := by
    change max sys.barn.totalStaked 1 ≤ max (sys.barn.totalStaked + amount) 1
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change b1.active ≤ b1.last; rw [hlast_eq, hact_eq]; exact hla
  · change b1.stream.start ≤ b1.active; rw [hact_eq, hstr_eq]; exact hsa
  · change b1.stream.released = vested b1.stream b1.active
    rw [hact_eq, hstr_eq]; exact hrel
  · change b1.stream.released ≤ b1.stream.budget; rw [hstr_eq]; exact hrb
  · change b1.stream.budget + b1.stream.pending ≤ b1.totalRewards
    rw [hrew_eq, hstr_eq]; exact hbt
  · change b1.totalClaimed ≤ b1.totalRewards
    rw [hclm1_eq, hrew_eq]; exact hclm_le
  · change b1.stream.budget = b1.stream.released → b1.stream.pending = 0
    rw [hstr_eq]; exact hfull
  · change b1.carry < Nat.max (b1.totalStaked + amount) 1
    rw [htot_eq]
    have hb1_carry : b1.carry ≤ sys.barn.carry := hb1_carry
    omega
  · change b1.totalClaimed = sys.totalClaimed
    rw [hclm1_eq]; exact hclm_eq
  · change sumStaked (setPos sys.positions idx p2) = b1.totalStaked + amount
    have hp2 : p2.staked = (getPos sys.positions idx).staked + amount := by
      simp [p2, p1, hp1_st]
    rw [htot_eq]
    omega
  · intro q hq
    change q.checkpoint ≤ b1.accPerShare
    rw [hacc_eq]
    rcases setPos_mem hq with rfl | hmem
    · exact Nat.le_of_eq hp1_cp
    · exact hcp q hmem
  · change sys.totalClaimed * scale + sumOwed b1.accPerShare (setPos sys.positions idx p2) +
      b1.carry + (unreleased b1.stream + b1.stream.pending) * scale = b1.totalRewards * scale
    rw [hacc_eq, hrew_eq, hstr_eq, hsumEq]
    dsimp only [b1, p1] at hset_owed ⊢
    omega

private theorem inv_unstake {sys : System} {idx amount : Nat}
    (h : SystemInvariant sys) (hidx : idx < sys.positions.length)
    (hpos : 0 < amount) (hle : amount ≤ (getPos sys.positions idx).staked) :
    SystemInvariant (sysUnstake sys idx amount) ∧
    sumOwed (sysUnstake sys idx amount).barn.accPerShare (sysUnstake sys idx amount).positions +
      (sysUnstake sys idx amount).barn.carry =
      sumOwed sys.barn.accPerShare sys.positions + sys.barn.carry := by
  obtain ⟨⟨hla, hsa, hrel, hrb, hbt, hclm_le, hfull, hcarry⟩, hclm_eq, hst, hcp, hcons⟩ := h
  have hset := settleOne_preserves_owed sys.barn sys.positions idx hidx
  dsimp only at hset
  obtain ⟨hacc_eq, htot_eq, hlast_eq, hact_eq, hrew_eq, hclm1_eq, hstr_eq, hp1_st, hp1_cp, _, hset_owed⟩ := hset
  dsimp only [SystemInvariant, sysUnstake, unstakeOne]
  let b1 := (settleOne sys.barn (getPos sys.positions idx)).1
  let p1 := (settleOne sys.barn (getPos sys.positions idx)).2
  let p2 : Position := { p1 with staked := p1.staked - amount }
  let b2 : Barn := { b1 with totalStaked := b1.totalStaked - amount }
  have hp_le_tot : (getPos sys.positions idx).staked ≤ sys.barn.totalStaked := by
    rw [← hst]; exact getPos_staked_le_sumStaked hidx
  have hst_p2 : sumStaked (setPos sys.positions idx p2) = b2.totalStaked := by
    have h1 := sumStaked_setPos (q := p2) hidx
    have hp2 : p2.staked = (getPos sys.positions idx).staked - amount := by
      simp [p2, p1, hp1_st]
    have hb2 : b2.totalStaked = sys.barn.totalStaked - amount := by
      simp [b2, b1, htot_eq]
    omega
  have howed_p2 : sumOwed sys.barn.accPerShare (setPos sys.positions idx p2) =
      sumOwed sys.barn.accPerShare (setPos sys.positions idx p1) := by
    have h1 := sumOwed_setPos sys.barn.accPerShare (q := p1) hidx
    have h2 := sumOwed_setPos sys.barn.accPerShare (q := p2) hidx
    have hw : walletOwedScaled sys.barn.accPerShare p2 = walletOwedScaled sys.barn.accPerShare p1 := by
      simp [walletOwedScaled, p2, p1, hp1_cp]
    rw [hw] at h2
    omega
  by_cases hrem : b2.totalStaked > 0
  · have hrem' : (settleOne sys.barn (getPos sys.positions idx)).1.totalStaked - amount > 0 := hrem
    rw [ite_eq_left hrem']
    let frac := if p2.staked = 0 then p2.unpaidScaled % scale else 0
    let p3 : Position := { p2 with unpaidScaled := p2.unpaidScaled - frac }
    let b3 := distribute b2 frac
    have hfrac_le : frac ≤ p2.unpaidScaled := by
      by_cases hz : p2.staked = 0
      · simp only [frac, hz, ↓reduceIte]; exact Nat.mod_le _ _
      · simp [frac, hz]
    have hst_p3 : sumStaked (setPos sys.positions idx p3) = b3.totalStaked := by
      have h1 := sumStaked_setPos (q := p3) hidx
      have h2 := sumStaked_setPos (q := p2) hidx
      have hp3 : p3.staked = p2.staked := rfl
      have hb3 : b3.totalStaked = b2.totalStaked := rfl
      omega
    have hcp_p3 : ∀ q ∈ setPos sys.positions idx p3, q.checkpoint ≤ sys.barn.accPerShare := by
      intro q hq
      rcases setPos_mem hq with rfl | hmem
      · exact Nat.le_of_eq hp1_cp
      · exact hcp q hmem
    have howed_p3_base : sumOwed sys.barn.accPerShare (setPos sys.positions idx p3) + frac =
        sumOwed sys.barn.accPerShare (setPos sys.positions idx p2) := by
      have h1 := sumOwed_setPos sys.barn.accPerShare (q := p3) hidx
      have h2 := sumOwed_setPos sys.barn.accPerShare (q := p2) hidx
      have hw3 : walletOwedScaled sys.barn.accPerShare p3 + frac =
          walletOwedScaled sys.barn.accPerShare p2 := by
        change (p2.unpaidScaled - frac) + (sys.barn.accPerShare - p1.checkpoint) * p2.staked + frac =
          p2.unpaidScaled + (sys.barn.accPerShare - p1.checkpoint) * p2.staked
        omega
      omega
    have hdist := distributeIndex_spec b2.accPerShare b2.carry b2.totalStaked frac hrem
    dsimp only at hdist
    have hdist_le : sys.barn.accPerShare ≤ b3.accPerShare := by
      change sys.barn.accPerShare ≤ (distributeIndex b2.accPerShare b2.carry b2.totalStaked frac).1
      rw [← hacc_eq]; exact hdist.1
    have hadd : b3.accPerShare = sys.barn.accPerShare + (b3.accPerShare - sys.barn.accPerShare) :=
      (Nat.add_sub_of_le hdist_le).symm
    have howed_p3 : sumOwed b3.accPerShare (setPos sys.positions idx p3) =
        sumOwed sys.barn.accPerShare (setPos sys.positions idx p3) +
        (b3.accPerShare - sys.barn.accPerShare) * b2.totalStaked := by
      have h1 := sumOwed_add_acc sys.barn.accPerShare (b3.accPerShare - sys.barn.accPerShare)
          (setPos sys.positions idx p3) hcp_p3
      rw [← hadd, hst_p3] at h1
      exact h1
    have hdist_eq : (b3.accPerShare - sys.barn.accPerShare) * b2.totalStaked + b3.carry =
        frac + b1.carry := by
      change ((distributeIndex b2.accPerShare b2.carry b2.totalStaked frac).1 -
          sys.barn.accPerShare) * b2.totalStaked +
        (distributeIndex b2.accPerShare b2.carry b2.totalStaked frac).2 = frac + b2.carry
      rw [← hacc_eq]; exact hdist.2.2.2
    have hcons_owed : sumOwed b3.accPerShare (setPos sys.positions idx p3) + b3.carry =
        sumOwed sys.barn.accPerShare sys.positions + sys.barn.carry := by
      rw [howed_p3]
      dsimp only [b1, p1] at hset_owed hdist_eq howed_p2 ⊢
      omega
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hst_p3, ?_, ?_⟩, hcons_owed⟩
    · change b1.active ≤ b1.last; rw [hlast_eq, hact_eq]; exact hla
    · change b1.stream.start ≤ b1.active; rw [hact_eq, hstr_eq]; exact hsa
    · change b1.stream.released = vested b1.stream b1.active
      rw [hact_eq, hstr_eq]; exact hrel
    · change b1.stream.released ≤ b1.stream.budget; rw [hstr_eq]; exact hrb
    · change b1.stream.budget + b1.stream.pending ≤ b1.totalRewards
      rw [hrew_eq, hstr_eq]; exact hbt
    · change b1.totalClaimed ≤ b1.totalRewards
      rw [hclm1_eq, hrew_eq]; exact hclm_le
    · change b1.stream.budget = b1.stream.released → b1.stream.pending = 0
      rw [hstr_eq]; exact hfull
    · change (distributeIndex b2.accPerShare b2.carry b2.totalStaked frac).2 <
        Nat.max b2.totalStaked 1
      rw [max_one_of_pos hrem]
      exact hdist.2.1
    · change b1.totalClaimed = sys.totalClaimed
      rw [hclm1_eq]; exact hclm_eq
    · intro q hq
      exact Nat.le_trans (hcp_p3 q hq) hdist_le
    · change sys.totalClaimed * scale +
        sumOwed b3.accPerShare (setPos sys.positions idx p3) + b3.carry +
        (unreleased b1.stream + b1.stream.pending) * scale = b1.totalRewards * scale
      rw [hrew_eq, hstr_eq]
      omega
  · have hrem' : ¬((settleOne sys.barn (getPos sys.positions idx)).1.totalStaked - amount > 0) := hrem
    rw [ite_eq_right hrem']
    have hsole : (getPos sys.positions idx).staked = sys.barn.totalStaked := by
      have : b2.totalStaked = sys.barn.totalStaked - amount := by simp [b2, b1, htot_eq]
      omega
    have hcarry0 : b2.carry = 0 := by
      change b1.carry = 0
      dsimp only [b1, settleOne]
      have hppos : (getPos sys.positions idx).staked > 0 := by omega
      rw [ite_eq_left ⟨hppos, hsole⟩]
    have hcons_owed : sumOwed b2.accPerShare (setPos sys.positions idx p2) + b2.carry =
        sumOwed sys.barn.accPerShare sys.positions + sys.barn.carry := by
      have hb2_acc : b2.accPerShare = sys.barn.accPerShare := hacc_eq
      have hb2_carry : b2.carry = b1.carry := rfl
      rw [hb2_acc, hb2_carry, howed_p2]
      exact hset_owed
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hst_p2, ?_, ?_⟩, hcons_owed⟩
    · change b1.active ≤ b1.last; rw [hlast_eq, hact_eq]; exact hla
    · change b1.stream.start ≤ b1.active; rw [hact_eq, hstr_eq]; exact hsa
    · change b1.stream.released = vested b1.stream b1.active
      rw [hact_eq, hstr_eq]; exact hrel
    · change b1.stream.released ≤ b1.stream.budget; rw [hstr_eq]; exact hrb
    · change b1.stream.budget + b1.stream.pending ≤ b1.totalRewards
      rw [hrew_eq, hstr_eq]; exact hbt
    · change b1.totalClaimed ≤ b1.totalRewards
      rw [hclm1_eq, hrew_eq]; exact hclm_le
    · change b1.stream.budget = b1.stream.released → b1.stream.pending = 0
      rw [hstr_eq]; exact hfull
    · change b2.carry < Nat.max b2.totalStaked 1
      have hts0 : b2.totalStaked = 0 := by omega
      rw [hcarry0, hts0, max_one_zero]
      omega
    · change b1.totalClaimed = sys.totalClaimed
      rw [hclm1_eq]; exact hclm_eq
    · intro q hq
      change q.checkpoint ≤ b1.accPerShare
      rw [hacc_eq]
      rcases setPos_mem hq with rfl | hmem
      · exact Nat.le_of_eq hp1_cp
      · exact hcp q hmem
    · change sys.totalClaimed * scale +
        sumOwed b2.accPerShare (setPos sys.positions idx p2) + b2.carry +
        (unreleased b1.stream + b1.stream.pending) * scale = b1.totalRewards * scale
      rw [hrew_eq, hstr_eq]
      omega

private theorem inv_claim {sys : System} {idx : Nat}
    (h : SystemInvariant sys) (hidx : idx < sys.positions.length) :
    SystemInvariant (sysClaim sys idx) := by
  obtain ⟨⟨hla, hsa, hrel, hrb, hbt, _, hfull, hcarry⟩, hclm_eq, hst, hcp, hcons⟩ := h
  have hset := settleOne_preserves_owed sys.barn sys.positions idx hidx
  dsimp only at hset
  obtain ⟨hacc_eq, htot_eq, hlast_eq, hact_eq, hrew_eq, hclm1_eq, hstr_eq, hp1_st, hp1_cp, hb1_carry, hset_owed⟩ := hset
  dsimp only [SystemInvariant, sysClaim, claimOne]
  let b1 := (settleOne sys.barn (getPos sys.positions idx)).1
  let p1 := (settleOne sys.barn (getPos sys.positions idx)).2
  let due := p1.unpaidScaled / scale
  let p2 : Position := { p1 with unpaidScaled := p1.unpaidScaled % scale }
  have hst' : sumStaked (setPos sys.positions idx p2) = b1.totalStaked := by
    have h1 := sumStaked_setPos (q := p2) hidx
    have hp2 : p2.staked = (getPos sys.positions idx).staked := hp1_st
    rw [htot_eq]
    omega
  have howed : sumOwed sys.barn.accPerShare (setPos sys.positions idx p2) + due * scale =
      sumOwed sys.barn.accPerShare (setPos sys.positions idx p1) := by
    have h1 := sumOwed_setPos sys.barn.accPerShare (q := p1) hidx
    have h2 := sumOwed_setPos sys.barn.accPerShare (q := p2) hidx
    have hdm : scale * (p1.unpaidScaled / scale) + p1.unpaidScaled % scale = p1.unpaidScaled :=
      Nat.div_add_mod p1.unpaidScaled scale
    have hmul : due * scale = scale * (p1.unpaidScaled / scale) := Nat.mul_comm _ _
    have hw : walletOwedScaled sys.barn.accPerShare p2 + due * scale =
        walletOwedScaled sys.barn.accPerShare p1 := by
      change p1.unpaidScaled % scale + (sys.barn.accPerShare - p1.checkpoint) * p1.staked +
        due * scale = p1.unpaidScaled + (sys.barn.accPerShare - p1.checkpoint) * p1.staked
      omega
    omega
  have hcons' : (sys.totalClaimed + due) * scale + sumOwed b1.accPerShare (setPos sys.positions idx p2) +
      b1.carry + (unreleased b1.stream + b1.stream.pending) * scale = b1.totalRewards * scale := by
    rw [hacc_eq, hrew_eq, hstr_eq, Nat.add_mul]
    dsimp only [b1, p1] at hset_owed howed ⊢
    omega
  have hclm_le' : b1.totalClaimed + due ≤ b1.totalRewards := by
    have hmul : (sys.totalClaimed + due) * scale ≤ b1.totalRewards * scale := by
      rw [Nat.add_mul] at hcons' ⊢
      omega
    have hle := Nat.le_of_mul_le_mul_right hmul scale_pos
    rw [hclm1_eq, hclm_eq]
    exact hle
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hclm_le', ?_, ?_⟩, ?_, hst', ?_, hcons'⟩
  · change b1.active ≤ b1.last; rw [hlast_eq, hact_eq]; exact hla
  · change b1.stream.start ≤ b1.active; rw [hact_eq, hstr_eq]; exact hsa
  · change b1.stream.released = vested b1.stream b1.active
    rw [hact_eq, hstr_eq]; exact hrel
  · change b1.stream.released ≤ b1.stream.budget; rw [hstr_eq]; exact hrb
  · change b1.stream.budget + b1.stream.pending ≤ b1.totalRewards
    rw [hrew_eq, hstr_eq]; exact hbt
  · change b1.stream.budget = b1.stream.released → b1.stream.pending = 0
    rw [hstr_eq]; exact hfull
  · change b1.carry < Nat.max b1.totalStaked 1
    rw [htot_eq]
    dsimp only [b1]
    omega
  · change b1.totalClaimed + due = sys.totalClaimed + due
    rw [hclm1_eq, hclm_eq]
  · intro q hq
    change q.checkpoint ≤ b1.accPerShare
    rw [hacc_eq]
    rcases setPos_mem hq with rfl | hmem
    · exact Nat.le_of_eq hp1_cp
    · exact hcp q hmem

private theorem reachable_invariant : ∀ sys, Reachable sys → SystemInvariant sys := by
  intro sys hreach
  induction hreach with
  | initial => exact inv_initial
  | openPosition _ ih => exact inv_openPosition ih
  | advance _ _ hnow ih => exact inv_advance ih hnow
  | creditFee fee _ ih => exact inv_creditFee fee ih
  | stake _ _ _ hidx _ ih => exact inv_stake ih hidx
  | unstake _ _ _ hidx hpos hle ih => exact (inv_unstake ih hidx hpos hle).1
  | claim _ _ hidx ih => exact inv_claim ih hidx

private theorem reachable_conservation_proof : ReachableConservation := by
  refine ⟨reachable_invariant, ?_, ?_⟩
  · intro sys hreach
    have hinv := reachable_invariant sys hreach
    obtain ⟨⟨_, _, _, hrb, hbt, _, _, hcarry⟩, _, hst, _, hcons⟩ := hinv
    have hwhole := sumWholeOwed_mul_le_sumOwed sys.barn.accPerShare sys.positions
    have htot_le : sys.totalClaimed + sumWholeOwed sys.barn.accPerShare sys.positions +
        unreleased sys.barn.stream + sys.barn.stream.pending ≤ sys.barn.totalRewards := by
      have hmul : (sys.totalClaimed + sumWholeOwed sys.barn.accPerShare sys.positions +
          unreleased sys.barn.stream + sys.barn.stream.pending) * scale ≤ sys.barn.totalRewards * scale := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
        rw [Nat.add_mul] at hcons
        omega
      exact Nat.le_of_mul_le_mul_right hmul scale_pos
    have hsub_mul : (sys.barn.totalRewards - (unreleased sys.barn.stream + sys.barn.stream.pending)) * scale =
        sys.barn.totalRewards * scale - (unreleased sys.barn.stream + sys.barn.stream.pending) * scale :=
      Nat.sub_mul sys.barn.totalRewards (unreleased sys.barn.stream + sys.barn.stream.pending) scale
    refine ⟨by omega, htot_le, ?_, ?_, ?_⟩
    · rw [hsub_mul]; omega
    · intro h0
      rw [h0, max_one_zero] at hcarry
      omega
    · intro p hp
      rw [← hst]
      exact mem_staked_le_sumStaked hp
  · intro sys idx hinv hidx hpos
    have hu := inv_unstake hinv hidx hpos (Nat.le_refl _)
    have hexit := wallet_claim_and_exit_proof.2.2 sys.barn (getPos sys.positions idx) hpos
      (by rw [← hinv.2.2.1]; exact getPos_staked_le_sumStaked hidx)
      (hinv.2.2.2.1 _ (getPos_mem hidx))
    dsimp only at hexit
    refine ⟨hu.1, hu.2, ?_, ?_⟩
    · dsimp only [sysUnstake]
      rw [getPos_setPos_self hidx]
      exact hexit.1
    · dsimp only [sysUnstake]
      rw [getPos_setPos_self hidx]
      exact hexit.2.1

theorem target : Target :=
  ⟨linear_vesting_proof,
   checkpoint_telescoping_proof,
   zero_stake_pause_and_no_claim_reset_proof,
   fee_split_and_rollover_proof,
   index_quotient_remainder_proof,
   wallet_claim_and_exit_proof,
   reachable_conservation_proof⟩

end Solution

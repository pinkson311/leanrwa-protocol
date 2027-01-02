import Bounty

namespace Solution
open Bounty

theorem paid_iff (b a : Leg) (n : Nat) :
    paid? b a = some n ↔ transfer b a n := by
  unfold paid? transfer
  split
  · dsimp only
    split
    · rw [Option.some.injEq]
      constructor <;> intro h <;> omega
    · exact iff_of_false (by simp) (by intro h; omega)
  · exact iff_of_false (by simp) (by intro h; omega)

theorem claim_law : ClaimLaw := by
  intro b a x y
  unfold check? preserved
  split
  · rename_i h
    obtain ⟨w, p, s, l, u, v⟩ := h
    simp only [w, p, s, l, u, v, true_and, ← paid_iff]
    cases paid? b.x a.x <;> cases paid? b.y a.y <;> simp
  · rename_i bad
    refine iff_of_false (by simp) ?_
    rintro ⟨w, p, s, l, u, v, _⟩
    exact bad ⟨w, p, s, l, u, v⟩

theorem transfer_add {b m a : Leg} {x y : Nat}
    (h : transfer b m x) (k : transfer m a y) : transfer b a (x + y) := by
  unfold transfer at *
  omega

theorem history_law : HistoryLaw := by
  intro b a x y trace
  have h : preserved b a x y := by
    induction trace with
    | start => simp [preserved, transfer]
    | step _ accepted ih =>
      obtain ⟨_, _, s, l, w, p, tx, ty⟩ := (claim_law _ _ _ _).mp accepted
      obtain ⟨s₀, l₀, w₀, p₀, tx₀, ty₀⟩ := ih
      exact ⟨s.trans s₀, l.trans l₀, w.trans w₀, p.trans p₀,
        transfer_add tx₀ tx, transfer_add ty₀ ty⟩
  refine ⟨h, ?_⟩
  obtain ⟨_, _, _, _, ⟨hx, dx⟩, ⟨hy, dy⟩⟩ := h
  rw [dx, dy]
  exact ⟨by omega, by omega, a.x.dest.isLt, a.y.dest.isLt⟩

theorem target : Bounty.Target := ⟨claim_law, history_law⟩

end Solution

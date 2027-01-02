import Bounty

namespace Bounty.Sanity

def initial : Snapshot := ⟨2^64, 1000, 990, 10, ⟨30, 4⟩, ⟨90, 1⟩⟩
def solOnly : Snapshot := { initial with y := ⟨83, 8⟩ }
def both : Snapshot := { solOnly with x := ⟨27, 7⟩, y := ⟨81, 10⟩ }

def full : Leg := ⟨1, ⟨2^64 - 1, by decide⟩⟩

theorem satisfiable :
    check? initial solOnly = some (0, 7) ∧ check? solOnly both = some (3, 2) ∧
    check? both both = some (0, 0) ∧
    paid? ⟨2, ⟨2^64 - 2, by decide⟩⟩ full = some 1 ∧
    Claims initial both 3 9 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact .step (m := solOnly) (x := 0) (y := 7) (dx := 3) (dy := 2)
    (.step (x := 0) (y := 0) (dx := 0) (dy := 7) (.start initial) (by decide)) (by decide)

-- A check of combined position liquidity would miss this redistribution.
def shifted : Snapshot := { both with working := 989, passive := 11 }

theorem discriminates :
    shifted.working.val + shifted.passive.val = initial.working.val + initial.passive.val ∧
    check? initial shifted = none ∧
    check? initial { both with liquidity := 999 } = none ∧
    check? initial { both with sqrtPrice := 2^64 + 1 } = none ∧
    check? initial { both with working := 989 } = none ∧
    check? initial { both with passive := 9 } = none ∧
    check? initial { both with x := ⟨27, 6⟩ } = none ∧
    check? initial { both with y := ⟨81, 11⟩ } = none ∧
    check? initial { both with x := ⟨27, 6⟩, y := ⟨81, 11⟩ } = none ∧
    paid? full ⟨0, 0⟩ = none ∧
    check? initial { initial with x := ⟨31, 4⟩ } = none ∧
    check? initial { initial with y := ⟨90, 0⟩ } = none ∧
    check? { initial with working := 0 } { initial with working := 0 } = none ∧
    check? { initial with passive := 0 } { initial with passive := 0 } = none := by
  decide

end Bounty.Sanity

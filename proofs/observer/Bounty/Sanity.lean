import Bounty

namespace Bounty.Sanity

-- Eleven consecutive 60s publications at 120 confirm a new ATH on the 12th publication.
def history11 : Feed :=
  [⟨660, 120, 100, 100, 100⟩, ⟨600, 120, 100, 100, 100⟩, ⟨540, 120, 100, 100, 100⟩,
   ⟨480, 120, 100, 100, 100⟩, ⟨420, 120, 100, 100, 100⟩, ⟨360, 120, 100, 100, 100⟩,
   ⟨300, 120, 100, 100, 100⟩, ⟨240, 120, 100, 100, 100⟩, ⟨180, 120, 100, 100, 100⟩,
   ⟨120, 120, 100, 100, 100⟩, ⟨60, 100, 100, 100, 100⟩]

def shortHistory : Feed :=
  [⟨120, 120, 100, 100, 100⟩, ⟨60, 100, 100, 100, 100⟩]

theorem satisfiable :
    ∃ f : Feed, FeedOk f ∧ fits 720 ∧ fits 120 ∧ stamp f + 60 ≤ 720 ∧
      FeedOk (publish f 720 120) ∧ Published f 720 120 (publish f 720 120) ∧
      peak (publish shortHistory 180 120) = 100 := by
  refine ⟨history11, ?_, by simp [fits, Q], by simp [fits, Q], by decide, ?_, ?_, by decide⟩
  · simp [history11, FeedOk, Chain, RowOk, Follows, reference, fits, Q]
  · simp [publish, newRow, confirmedHigh, minPrices, history11, stamp, peak, lastRef,
      FeedOk, Chain, RowOk, Follows, reference, fits, Q]
  · simp [Published, publish, newRow, confirmedHigh, minPrices, history11, stamp, price, peak,
      lastRef, reference, confirmed]

-- An unconfirmed 1-row spike must NOT raise ATH.
def instantSpike (f : Feed) (t p : Nat) : Feed :=
  let r := newRow f t p
  { r with ath := max r.prior p } :: (publish f t p).tail

theorem discriminates :
    peak (instantSpike shortHistory 180 120) = 120 ∧
    ¬ Published shortHistory 180 120 (instantSpike shortHistory 180 120) := by
  refine ⟨rfl, ?_⟩
  intro pub
  have eq := pub.2.2.1
  change 120 = 100 at eq
  contradiction

end Bounty.Sanity

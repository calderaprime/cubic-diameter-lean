module

public import LeapsInBounds.Proofs.CubicCasesX_82
public import LeapsInBounds.Statements.DegreeDiameter
import LeapsInBounds.Proofs.CubicUpper82
import Mathlib.Tactic

/-!
# `N(3, 5) ≤ 80`

From `upper_82` (`N(3, 5) ≤ 82`) and the exclusion of the order 82 (`CubicCasesX_82`): a cubic graph has an even order, and a graph
with a vertex of degree at most 2 has at most 63 vertices (`upper_of_excl`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

/-- **`N(3, 5) ≤ 80`.** -/
theorem upper_80 : DegreeDiameter.UpperBound 3 5 80 :=
  upper_of_excl (n := 82) (by norm_num) (by decide) fun m h1 _ _ => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact excl_82
    · intro G hG _
      have := upper_82 m G hG
      omega

end LeapsInBounds.Proofs.CubicRegion

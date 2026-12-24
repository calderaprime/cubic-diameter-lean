module

public import LeapsInBounds.Proofs.CubicCasesX_84
public import LeapsInBounds.Statements.DegreeDiameter
import LeapsInBounds.Proofs.Bound84
import Mathlib.Tactic

/-!
# `N(3, 5) ≤ 82`

From the published theorem `upper_84` (`N(3, 5) ≤ 84`) and the exclusion of the order 84 (`CubicCasesX_84`, extended clause
families): a cubic graph has an even order, and a graph with a vertex of degree at most 2 has at most 63 vertices (`upper_of_excl`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

/-- **`N(3, 5) ≤ 82`.** -/
theorem upper_82 : DegreeDiameter.UpperBound 3 5 82 :=
  upper_of_excl (n := 84) (by norm_num) (by decide) fun m h1 _ _ => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact excl_84
    · intro G hG _
      have := upper_84 m G hG
      omega

end LeapsInBounds.Proofs.CubicRegion

module

public import LeapsInBounds.Proofs.CubicRegionOrders
public import LeapsInBounds.Proofs.Refutations.N94_G11.Main
public import LeapsInBounds.Proofs.Refutations.N92_G9.Main
public import LeapsInBounds.Proofs.Refutations.N92_G10.Main
import Mathlib.Tactic

/-!
# `N(3, 5) ≤ 90` from refutations alone

No cubic graph of diameter at most 5 has 94 vertices (the Moore bound) or 92: girth 11, girth 9 and
girth 10, one refutation each.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

theorem plan_94 : Plan 94 where
  g6 h := absurd h (by norm_num)
  g7 h := absurd h (by norm_num)
  g8 h := absurd h (by norm_num)
  g9 h := absurd h (by norm_num)
  g10 h := absurd h (by norm_num)
  g11 _ := cases_nil ref_n94g11

theorem plan_92 : Plan 92 where
  g6 h := absurd h (by norm_num)
  g7 h := absurd h (by norm_num)
  g8 h := absurd h (by norm_num)
  g9 _ := cases_nil ref_n92g9
  g10 _ := cases_nil ref_n92g10
  g11 h := absurd h (by norm_num)

/-- `N(3, 5) ≤ 90`. -/
theorem upper_90 : DegreeDiameter.UpperBound 3 5 90 :=
  upper_of_plans (n := 92) (by norm_num) (by decide) fun m h1 h2 h3 => by
    obtain ⟨a, rfl⟩ := h3
    obtain rfl | rfl : a = 46 ∨ a = 47 := by omega
    · exact plan_92
    · exact plan_94

end LeapsInBounds.Proofs.CubicRegion

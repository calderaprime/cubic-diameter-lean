module

public import LeapsInBounds.Proofs.CubicRegionNinety
public import LeapsInBounds.Proofs.CubicRegionEighty8
public import LeapsInBounds.Proofs.Refutations.N90_G8.Main
public import LeapsInBounds.Proofs.Refutations.N90_G9.Main
public import LeapsInBounds.Proofs.Refutations.N90_G10.Main
public import LeapsInBounds.Proofs.Refutations.N88_G7.Main
public import LeapsInBounds.Proofs.Refutations.N88_G10.Main
import Mathlib.Tactic

/-!
# `N(3, 5) ≤ 88` and `N(3, 5) ≤ 86` from refutations alone

Order 90: girth 8, 9, 10, one refutation each. Order 88: girth 7 and 10, one refutation each; girth 8 and
9 by the five refutations of `CubicRegionProb`, which are hypotheses here.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

theorem plan_90 : Plan 90 where
  g6 h := absurd h (by norm_num)
  g7 h := absurd h (by norm_num)
  g8 _ := cases_nil ref_n90g8
  g9 _ := cases_nil ref_n90g9
  g10 _ := cases_nil ref_n90g10
  g11 h := absurd h (by norm_num)

/-- `N(3, 5) ≤ 88`. -/
theorem upper_88 : DegreeDiameter.UpperBound 3 5 88 :=
  upper_of_plans (n := 90) (by norm_num) (by decide) fun m h1 h2 h3 => by
    obtain ⟨a, rfl⟩ := h3
    obtain rfl | rfl | rfl : a = 45 ∨ a = 46 ∨ a = 47 := by omega
    · exact plan_90
    · exact plan_92
    · exact plan_94

/-- `N(3, 5) ≤ 86`, given the five refutations for 88 vertices. -/
theorem upper_86_of (hG8 : ∀ W, ¬ InpG8 W) (hP4 : ∀ W, ¬ InpP4 W) (hA4 : ∀ W, ¬ InpA4 W)
    (hP3 : ∀ W, ¬ InpP3 W) (hN : ∀ W, ¬ InpN W) : DegreeDiameter.UpperBound 3 5 86 :=
  upper_of_plans (n := 88) (by norm_num) (by decide) fun m h1 h2 h3 => by
    obtain ⟨a, rfl⟩ := h3
    obtain rfl | rfl | rfl | rfl : a = 44 ∨ a = 45 ∨ a = 46 ∨ a = 47 := by omega
    · exact plan_88 hG8 hP4 hA4 hP3 hN (cases_nil ref_n88g7) (cases_nil ref_n88g10)
    · exact plan_90
    · exact plan_92
    · exact plan_94

end LeapsInBounds.Proofs.CubicRegion

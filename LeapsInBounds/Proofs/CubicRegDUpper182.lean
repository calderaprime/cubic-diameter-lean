module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.CubicRegDOrders
public import LeapsInBounds.Proofs.CubicCases_184_g9
public import LeapsInBounds.Proofs.CubicCases_184_g10
public import LeapsInBounds.Proofs.CubicCases_184_g11
public import LeapsInBounds.Proofs.CubicCases_184_g12
public import LeapsInBounds.Proofs.CubicCases_186_g10
public import LeapsInBounds.Proofs.CubicCases_186_g11
public import LeapsInBounds.Proofs.CubicCases_186_g12
public import LeapsInBounds.Proofs.CubicCases_188_g11
public import LeapsInBounds.Proofs.CubicCases_188_g12
public import LeapsInBounds.Proofs.CubicCases_190_g13
import Mathlib.Tactic

/-!
# `N(3, 6) ≤ 182` from refutations alone

No cubic graph of diameter at most 6 has 184, 186, 188 or 190 vertices: for every possible length of a
shortest cycle one case list of refutations (`CubicRegDPlan`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegD

theorem plan6_184 : Plan6 184 where
  g8 h := absurd h (by norm_num)
  g9 _ := cases_184_g9
  g10 _ := cases_184_g10
  g11 _ := cases_184_g11
  g12 _ := cases_184_g12
  g13 h := absurd h (by norm_num)

theorem plan6_186 : Plan6 186 where
  g8 h := absurd h (by norm_num)
  g9 h := absurd h (by norm_num)
  g10 _ := cases_186_g10
  g11 _ := cases_186_g11
  g12 _ := cases_186_g12
  g13 h := absurd h (by norm_num)

theorem plan6_188 : Plan6 188 where
  g8 h := absurd h (by norm_num)
  g9 h := absurd h (by norm_num)
  g10 h := absurd h (by norm_num)
  g11 _ := cases_188_g11
  g12 _ := cases_188_g12
  g13 h := absurd h (by norm_num)

theorem plan6_190 : Plan6 190 where
  g8 h := absurd h (by norm_num)
  g9 h := absurd h (by norm_num)
  g10 h := absurd h (by norm_num)
  g11 h := absurd h (by norm_num)
  g12 h := absurd h (by norm_num)
  g13 _ := cases_190_g13

/-- **`N(3, 6) ≤ 182`.** -/
theorem upper6_182 : DegreeDiameter.UpperBound 3 6 182 :=
  upper6_of_plans (n := 184) (by norm_num) (by decide) fun m h1 h2 h3 => by
    obtain ⟨a, rfl⟩ := h3
    obtain rfl | rfl | rfl | rfl : a = 92 ∨ a = 93 ∨ a = 94 ∨ a = 95 := by omega
    · exact plan6_184
    · exact plan6_186
    · exact plan6_188
    · exact plan6_190

end LeapsInBounds.Proofs.CubicRegD

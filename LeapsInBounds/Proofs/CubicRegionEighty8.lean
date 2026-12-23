module

public import LeapsInBounds.Proofs.CubicRegionOrders
import Mathlib.Tactic

/-!
# The five refutations for 88 vertices as case lists

`P4`, `A4`, `P3`: the properties of the case split for girth 9 as lists of entries. The five
predicates of `CubicRegionProb` give the case lists for `R8` and `R9`; with case lists for `R7` and
`R10` they form a `Plan 88`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

/-- `dist (c 0) (y 4) ≤ 4`. -/
def P4 : List Ent := [⟨0, 0, 4, 1, 4⟩]
/-- `dist (y 0) (y 4) ≤ 4`. -/
def A4 : List Ent := [⟨0, 1, 4, 1, 4⟩]
/-- `dist (y 0) (y 3) ≤ 4`. -/
def P3 : List Ent := [⟨0, 1, 3, 1, 4⟩]

theorem cases_R8_88 (h : ∀ W, ¬ InpG8 W) : Cases R8 88 [] [] :=
  ⟨[], by decide +kernel, ref_of_inputs (ex := []) (rt := []) h⟩

theorem cases_R9_88 (hP4 : ∀ W, ¬ InpP4 W) (hA4 : ∀ W, ¬ InpA4 W) (hP3 : ∀ W, ¬ InpP3 W)
    (hN : ∀ W, ¬ InpN W) : Cases R9 88 [] [P4, A4, P3] :=
  ⟨⟨_, _, by decide +kernel, by decide +kernel, ref_of_inputs (ex := []) hP4⟩,
    ⟨_, _, by decide +kernel, by decide +kernel, ref_of_inputs hA4⟩,
    ⟨_, _, by decide +kernel, by decide +kernel, ref_of_inputs hP3⟩,
    ⟨_, by decide +kernel, ref_of_inputs (rt := []) hN⟩⟩

theorem plan_88 (hG8 : ∀ W, ¬ InpG8 W) (hP4 : ∀ W, ¬ InpP4 W) (hA4 : ∀ W, ¬ InpA4 W)
    (hP3 : ∀ W, ¬ InpP3 W) (hN : ∀ W, ¬ InpN W) (h7 : ∃ l, Cases R7 88 [] l)
    (h10 : ∃ l, Cases R10 88 [] l) : Plan 88 where
  g6 h := absurd h (by norm_num)
  g7 _ := h7
  g8 _ := ⟨_, cases_R8_88 hG8⟩
  g9 _ := ⟨_, cases_R9_88 hP4 hA4 hP3 hN⟩
  g10 _ := h10
  g11 h := absurd h (by norm_num)

end LeapsInBounds.Proofs.CubicRegion

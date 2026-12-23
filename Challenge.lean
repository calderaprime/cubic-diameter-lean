module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Set.Card

/-!
# The two statements, with Mathlib's definitions only

A graph in which every vertex has at most `3` neighbours (maximum degree at most `3`) and every two vertices
are joined by a walk of length at most `k` (diameter at most `k`) has

* at most `84` vertices if `k = 5`,
* at most `182` vertices if `k = 6`.

These are the upper bounds `N(3, 5) ≤ 84` and `N(3, 6) ≤ 182` of the degree–diameter problem. Each reads off the
definitions of `LeapsInBounds/Statements/DegreeDiameter.lean` (`UpperBound 3 5 84`, `UpperBound 3 6 182`);
`Check.lean` proves this by `Iff.rfl`. Read this file, not the proof, to know what has been proved.
-/

public section

theorem n35_le_84 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 84 := by
  sorry

theorem n36_le_182 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 6) → n ≤ 182 := by
  sorry

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Set.Card

/-!
# The statement, with Mathlib's definitions only

A graph in which every vertex has at most `3` neighbours (maximum degree at most `3`) and every two vertices are joined by a
walk of length at most `5` (diameter at most `5`) has at most `80` vertices.

This is the upper bound `N(3, 5) ≤ 80` of the degree–diameter problem. It reads off the definitions of
`LeapsInBounds/Statements/DegreeDiameter.lean` (`UpperBound 3 5 80`); `Check80.lean` proves this by `Iff.rfl`.
Read this file, not the proof, to know what has been proved.
-/

public section

theorem n35_le_80 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 80 := by
  sorry

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Set.Card

/-!
# The statement, with Mathlib's definitions only

A graph in which every vertex has at most `3` neighbours and every two vertices are joined by a
walk of length at most `5` (maximum degree at most `3`, diameter at most `5`) has at most `86`
vertices. This is `N(3, 5) ≤ 86` for the degree–diameter problem. It reads off the definitions
of `LeapsInBounds/Statements/DegreeDiameter.lean` (`UpperBound 3 5 86`); `Check.lean` proves that the two
are the same by `Iff.rfl`. Read this file, not the proof, to know what has been proved.
-/

public section

theorem n35_le_86 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 86 := by
  sorry

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Set.Card

/-! A small statement for a quick Comparator run (comparator-small.json): N(3,5) <= 90, which needs only three small refutations. -/

public section

theorem n35_le_90 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 90 := by
  sorry

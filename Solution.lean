module

public import LeapsInBounds.Proofs.Bound86

/-! The statement of `Challenge.lean`, proved. -/

public section

theorem n35_le_86 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 86 :=
  LeapsInBounds.Proofs.CubicRegion.upper_86

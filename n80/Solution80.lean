module

public import LeapsInBounds.Proofs.CubicUpper80

/-! The statement of `Challenge80.lean`, proved. -/

public section

theorem n35_le_80 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 80 :=
  LeapsInBounds.Proofs.CubicRegion.upper_80

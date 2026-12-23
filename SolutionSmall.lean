module

public import LeapsInBounds.Proofs.CubicRegionNinety

public section

theorem n35_le_90 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 90 :=
  LeapsInBounds.Proofs.CubicRegion.upper_90

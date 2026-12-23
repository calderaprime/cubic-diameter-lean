module

public import LeapsInBounds.Proofs.Bound84
public import LeapsInBounds.Proofs.CubicRegDUpper182

/-! The statements of `Challenge.lean`, proved. -/

public section

theorem n35_le_84 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 84 :=
  LeapsInBounds.Proofs.CubicRegion.upper_84

theorem n36_le_182 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 6) → n ≤ 182 :=
  LeapsInBounds.Proofs.CubicRegD.upper6_182

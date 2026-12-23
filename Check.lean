module

public import Solution
public import LeapsInBounds.Statements.DegreeDiameter

/-! Run with `lake env lean Check.lean` after `build.sh`. -/

/-- The statement of `Challenge.lean` is the registry's `UpperBound 3 5 86`, by definition. -/
example : (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 86) ↔
    LeapsInBounds.DegreeDiameter.UpperBound 3 5 86 := Iff.rfl

#check @n35_le_86
#print axioms n35_le_86
#check @LeapsInBounds.Proofs.CubicRegion.upper_86
#print axioms LeapsInBounds.Proofs.CubicRegion.upper_86

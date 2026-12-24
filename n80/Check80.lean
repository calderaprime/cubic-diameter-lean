module

public import Solution80
public import LeapsInBounds.Statements.DegreeDiameter

/-! Compiled at the end of `check.py`. -/

/-- The statement of `Challenge80.lean` is the registry's `UpperBound`, by definition. -/
example : (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 80) ↔
    LeapsInBounds.DegreeDiameter.UpperBound 3 5 80 := Iff.rfl

#check @n35_le_80
#print axioms n35_le_80

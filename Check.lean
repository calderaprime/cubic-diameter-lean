module

public import Solution
public import LeapsInBounds.Statements.DegreeDiameter

/-! Compiled at the end of `build.sh`; or `lake env lean Check.lean` after a build. -/

/-- The statements of `Challenge.lean` are the registry's `UpperBound`, by definition. -/
example : (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 84) ↔
    LeapsInBounds.DegreeDiameter.UpperBound 3 5 84 := Iff.rfl

example : (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 6) → n ≤ 182) ↔
    LeapsInBounds.DegreeDiameter.UpperBound 3 6 182 := Iff.rfl

#check @n35_le_84
#print axioms n35_le_84
#check @n36_le_182
#print axioms n36_le_182

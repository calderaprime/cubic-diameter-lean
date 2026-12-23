module

public import LeapsInBounds.Proofs.CubicRegionDefs

/-!
# The region of a short cycle: clause families with assumptions (definitions only)

`CInp T n pos neg root V`: the valuation `V` satisfies the clause families `Inputs` for the region `T`
and `n` vertices, the variables of `pos` are true, those of `neg` are false, and one of `root` is true
(if `root` is not empty). One refutation excludes one such predicate; the cases and cubes are combined
in `CubicRegionAny`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

open SatKernel

/-- Entry `i` of a list of variables. -/
noncomputable def nthV (l : List Var) : Nat → Var :=
  List.rec (motive := fun _ => Nat → Var) (fun _ => .red 0)
    (fun v _ r i => Nat.rec (motive := fun _ => Var) v (fun k _ => r k) i) l

/-- The clause families together with assumptions. -/
structure CInp (T : RegT) (n : Nat) (pos neg root : List Var) (V : Var → Prop) : Prop where
  base : Inputs T n [] [] V
  pos : ∀ i, Nat.blt i pos.length = true → ¬ V (nthV pos i) → False
  neg : ∀ i, Nat.blt i neg.length = true → V (nthV neg i) → False
  rt : not root.isEmpty = true → Refutes V (root.map fun v => (true, v))

end LeapsInBounds.Proofs.CubicRegion

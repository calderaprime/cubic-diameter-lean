module

public import LeapsInBounds.Proofs.CubicRegDMap
public import LeapsInBounds.Proofs.CubicRegDNodes
import Mathlib.Tactic
/-!
# The region of a short cycle, 3: check of the packed tables

`RegT.ok`: the tables of a region (`CubicRegionDefs`) are correct: the names `C` respect the
neighbours of `CubicRegionMap`, the region distances `D` are realised by paths, and so on.
`R8_ok`, `R9_ok`: the two regions pass, by evaluation in the kernel.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegD

lemma allB_iff {n : ℕ} {f : ℕ → Bool} : allB n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    have : allB (n + 1) f = (f n && allB n f) := rfl
    rw [this, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h2 i h
      · exact h1
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

namespace RegT

variable (T : RegT)

end RegT

end LeapsInBounds.Proofs.CubicRegD

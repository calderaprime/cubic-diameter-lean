module

public import LeapsInBounds.Proofs.CubicRegionMap
public import LeapsInBounds.Proofs.CubicRegionDefs
import Mathlib.Tactic

/-!
# The region of a short cycle, 3: check of the packed tables

`RegT.ok`: the tables of a region (`CubicRegionDefs`) are correct: the names `C` respect the
neighbours of `CubicRegionMap`, the region distances `D` are realised by paths, and so on.
`R8_ok`, `R9_ok`: the two regions pass, by evaluation in the kernel.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegion

/-- `f i` for all `i < n`. -/
def allB (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => and (f i) r) n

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

/-- Neighbours are nodes, in increasing order; adjacency is symmetric. -/
def ckNb : Bool := and (Nat.ble T.K T.N) <| allB T.K fun x =>
  and (allB 3 fun i => or (and (Nat.ble T.K (T.nb x i)) (Nat.beq (T.nb (T.nb x i) 0) x))
    (T.nbB (T.nb x i) x)) <|
  and (Nat.blt (T.nb x 0) (T.nb x 1)) (and (Nat.blt (T.nb x 1) (T.nb x 2)) (Nat.blt (T.nb x 2) T.N))

/-- The names respect the neighbours. -/
def ckCode : Bool := allB T.K fun x => and (intB T.g (T.cd x)) <|
  and (allB 3 fun i => CubicRegion.nbB T.g (T.cd x) (T.cd (T.nb x i))) <|
  and (not (Nat.beq (T.cd (T.nb x 0)) (T.cd (T.nb x 1)))) <|
  and (not (Nat.beq (T.cd (T.nb x 0)) (T.cd (T.nb x 2)))) <|
  and (not (Nat.beq (T.cd (T.nb x 1)) (T.cd (T.nb x 2)))) <|
  or (Nat.beq (Nat.mod (T.cd x) 64) 0) <|
    and (Nat.beq (T.cd (T.nb x 1)) (CubicRegion.nb T.g (T.cd x) 1))
      (Nat.beq (T.cd (T.nb x 2)) (CubicRegion.nb T.g (T.cd x) 2))

/-- The sources are the `c k` and the `y k`. -/
def ckSrc : Bool := allB T.g fun j => and (Nat.beq (T.cd (T.sr j)) (Nat.mul 64 j))
  (Nat.beq (T.cd (T.sr (Nat.add T.g j))) (Nat.add (Nat.mul 64 j) 1))

/-- `u` is the first step from `w` towards `z`. -/
def hopB (w z u : ℕ) : Bool := and (T.nbB u w) <| and (Nat.beq (Nat.succ (T.rd u z)) (T.rd w z)) <|
  or (not (Nat.beq (T.rd u z) 0)) (Nat.beq u z)

/-- The table of region distances is realised by paths. -/
def ckRd : Bool := allB T.K fun z => and (Nat.beq (T.rd z z) 0) <| allB T.N fun w =>
  or (Nat.beq w z) (or (T.hopB w z (T.nb w 0)) (or (T.hopB w z (T.nb w 1)) (T.hopB w z (T.nb w 2))))

/-- The inner nodes contain everything within distance `5` of node `0`. -/
def ckOnto : Bool := and (Nat.blt 0 T.K) <| allB T.K fun x => or (Nat.blt 4 (T.rd x 0)) <|
  allB 3 fun i => and (Nat.blt (T.nb x i) T.K) (Nat.ble (T.rd (T.nb x i) 0) (Nat.succ (T.rd x 0)))

/-- Outer nodes hang at their parent. -/
def ckLeaf : Bool := allB T.N fun w => or (Nat.beq w 0) (and (T.nbB (T.nb w 0) w) (Nat.blt (T.nb w 0) w))

/-- An inner node outside the mask `M` has no earlier node at region distance `g` or more. -/
def ckCand : Bool := allB T.K fun x => or (Nat.beq (Nat.mod (Nat.shiftRight T.M x) 2) 1) <|
  allB x fun z => Nat.blt (T.rd x z) T.g

/-- All checks of the tables. -/
def ok : Bool := and T.ckNb <| and T.ckCode <| and T.ckSrc <| and T.ckRd <| and T.ckOnto T.ckLeaf

end RegT

theorem R8_ok : R8.ok = true := by decide +kernel

theorem R9_ok : R9.ok = true := by decide +kernel

theorem R8_cand : R8.ckCand = true := by decide +kernel

theorem R9_cand : R9.ckCand = true := by decide +kernel

end LeapsInBounds.Proofs.CubicRegion

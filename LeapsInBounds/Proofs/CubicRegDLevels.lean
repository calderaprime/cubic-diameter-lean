module

public import LeapsInBounds.Proofs.CubicRegDMain
import Mathlib.Tactic
/-!
# The region of a short cycle, 8: levels of a branch

`c` a vertex of a cycle, `y` its third neighbour: `Lv G c y l v` says that `v` is at level `l` of the
branch: `c` itself for `l = 0`, `y` for `l = 1`, and for `l ≥ 2` the end of a non-backtracking walk of
length `l` that starts with `c`, `y`. This does not depend on the region map; under the map of a labelled
cycle the vertices at level `l` of branch `j` are the images of the nodes `1024 j + m`, `m` of bit length
`l` (`lv_of_code`, `code_of_lv`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegD

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {κ : Type*} [LinearOrder κ]

/-- `v` is reached after `l` steps of a non-backtracking walk that starts `c`, `y`; `u` is the vertex
before. -/
def Par (G : SimpleGraph V) (c y : V) : ℕ → V → V → Prop
  | 0, _, _ => False
  | 1, u, v => u = c ∧ v = y
  | l + 2, u, v => ∃ w, Par G c y (l + 1) w u ∧ G.Adj u v ∧ v ≠ w

/-- `v` is at level `l` of the branch at `c`. -/
def Lv (G : SimpleGraph V) (c y : V) (l : ℕ) (v : V) : Prop :=
  (l = 0 ∧ v = c) ∨ ∃ u, Par G c y l u v

/-- `m` has bit length `l`. -/
def lvB (l m : ℕ) : Bool := cond (Nat.beq l 0) (Nat.beq m 0)
  (and (Nat.ble (Nat.pow 2 (Nat.pred l)) m) (Nat.blt m (Nat.pow 2 l)))

lemma lvB_zero {m : ℕ} : lvB 0 m = true ↔ m = 0 := RegT.beq_iff

lemma lvB_succ {l m : ℕ} : lvB (l + 1) m = true ↔ 2 ^ l ≤ m ∧ m < 2 ^ (l + 1) := by
  have : lvB (l + 1) m = (Nat.ble (2 ^ l) m && Nat.blt m (2 ^ (l + 1))) := rfl
  rw [this, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]

namespace IsReg

variable {L : ℕ} {key : V → κ} {Φ : ℕ → V} (hΦ : IsReg G L key Φ)
include hΦ

omit hΦ in
lemma nb_code {j m : ℕ} (h1 : 1 ≤ m) (h2 : m < 512) : nb L (1024 * j + m) 0 = 1024 * j + m / 2 ∧
    nb L (1024 * j + m) 1 = 1024 * j + 2 * m ∧ nb L (1024 * j + m) 2 = 1024 * j + (2 * m + 1) := by
  have hb : Nat.beq m 0 = false := by
    cases h : Nat.beq m 0 with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true h; omega
  simp only [nb, show (1024 * j + m) % 1024 = m by omega, show (1024 * j + m) / 1024 = j by omega, hb, cond_false]
  exact ⟨trivial, trivial, by ring⟩

lemma par_of_code {j : ℕ} (hj : j < L) {c y : V} (h0 : Φ (1024 * j) = c) (h1 : Φ (1024 * j + 1) = y) :
    ∀ l ≤ 9, ∀ m, 2 ^ l ≤ m → m < 2 ^ (l + 1) → Par G c y (l + 1) (Φ (1024 * j + m / 2)) (Φ (1024 * j + m)) := by
  intro l
  induction l with
  | zero =>
    intro _ m h2 h3
    obtain rfl : m = 1 := by simp at h2 h3; omega
    exact ⟨h0, h1⟩
  | succ l ih =>
    intro hl m h2 h3
    have h4 := ih (by omega) (m / 2) (by rw [pow_succ] at h2; omega) (by rw [pow_succ] at h3; omega)
    have h5 : m / 2 < 512 := by
      have : 2 ^ (l + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hl
      rw [pow_succ] at h3; norm_num at this; omega
    have h6 : 1 ≤ m / 2 := by
      have := Nat.one_le_two_pow (n := l)
      rw [pow_succ] at h2; omega
    have hi : intB L (1024 * j + m / 2) = true := intB_iff.mpr ⟨by omega, by omega⟩
    obtain ⟨n0, n1, n2⟩ := nb_code (L := L) (j := j) h6 h5
    refine ⟨Φ (1024 * j + m / 2 / 2), h4, ?_⟩
    rcases (show m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 by omega) with e | e
    · have a := hΦ.adj _ 1 hi (by norm_num)
      have b : Φ (nb L (1024 * j + m / 2) 1) ≠ Φ (nb L (1024 * j + m / 2) 0) := fun e' =>
        absurd (hΦ.inj _ 1 0 hi (by norm_num) (by norm_num) e') (by norm_num)
      rw [n1, ← e] at a b; rw [n0] at b
      exact ⟨a, b⟩
    · have a := hΦ.adj _ 2 hi (by norm_num)
      have b : Φ (nb L (1024 * j + m / 2) 2) ≠ Φ (nb L (1024 * j + m / 2) 0) := fun e' =>
        absurd (hΦ.inj _ 2 0 hi (by norm_num) (by norm_num) e') (by norm_num)
      rw [n2, ← e] at a b; rw [n0] at b
      exact ⟨a, b⟩

lemma code_of_par (hcub : IsCubic G) {j : ℕ} (hj : j < L) {c y : V} (h0 : Φ (1024 * j) = c)
    (h1 : Φ (1024 * j + 1) = y) : ∀ l ≤ 9, ∀ u v, Par G c y (l + 1) u v →
      ∃ m, 2 ^ l ≤ m ∧ m < 2 ^ (l + 1) ∧ Φ (1024 * j + m / 2) = u ∧ Φ (1024 * j + m) = v := by
  intro l
  induction l with
  | zero =>
    rintro _ u v ⟨rfl, rfl⟩
    exact ⟨1, by norm_num, by norm_num, h0, h1⟩
  | succ l ih =>
    rintro hl u v ⟨w, hw, hadj, hne⟩
    obtain ⟨m, h2, h3, h4, h5⟩ := ih (by omega) w u hw
    have h6 : m < 512 := by
      have : 2 ^ (l + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hl
      norm_num at this; omega
    have h7 : 1 ≤ m := (Nat.one_le_two_pow (n := l)).trans h2
    have hi : intB L (1024 * j + m) = true := intB_iff.mpr ⟨by omega, by omega⟩
    obtain ⟨n0, n1, n2⟩ := nb_code (L := L) (j := j) h7 h6
    rw [← h5] at hadj
    obtain ⟨i, hi3, hv⟩ := hΦ.exists_nb hcub hi hadj
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · rw [n0, h4] at hv; exact absurd hv.symm hne
    · rw [n1] at hv
      exact ⟨2 * m, by rw [pow_succ]; omega, by rw [pow_succ (n := l + 1)]; omega,
        by rw [show 2 * m / 2 = m by omega]; exact h5, hv⟩
    · rw [n2] at hv
      exact ⟨2 * m + 1, by rw [pow_succ]; omega, by rw [pow_succ (n := l + 1)]; omega,
        by rw [show (2 * m + 1) / 2 = m by omega]; exact h5, hv⟩

/-- The image of a node of level `l` is at level `l`. -/
theorem lv_of_code {j : ℕ} (hj : j < L) {c y : V} (h0 : Φ (1024 * j) = c) (h1 : Φ (1024 * j + 1) = y)
    {l m : ℕ} (hl : l ≤ 10) (hm : lvB l m = true) : Lv G c y l (Φ (1024 * j + m)) := by
  rcases l with _ | l
  · rw [lvB_zero] at hm; subst hm; exact Or.inl ⟨rfl, h0⟩
  · rw [lvB_succ] at hm
    exact Or.inr ⟨_, hΦ.par_of_code hj h0 h1 l (by omega) m hm.1 hm.2⟩

/-- A vertex at level `l` is the image of a node of level `l`. -/
theorem code_of_lv (hcub : IsCubic G) {j : ℕ} (hj : j < L) {c y : V} (h0 : Φ (1024 * j) = c)
    (h1 : Φ (1024 * j + 1) = y) {l : ℕ} (hl : l ≤ 10) {v : V} (hv : Lv G c y l v) :
    ∃ m, m < 2 ^ l ∧ lvB l m = true ∧ Φ (1024 * j + m) = v := by
  rcases hv with ⟨rfl, rfl⟩ | ⟨u, hu⟩
  · exact ⟨0, by norm_num, by decide, h0⟩
  · rcases l with _ | l
    · exact hu.elim
    · obtain ⟨m, h2, h3, -, h5⟩ := hΦ.code_of_par hcub hj h0 h1 l (by omega) u v hu
      exact ⟨m, h3, lvB_succ.mpr ⟨h2, h3⟩, h5⟩

end IsReg

end LeapsInBounds.Proofs.CubicRegD

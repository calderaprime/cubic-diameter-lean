module

public import LeapsInBounds.Proofs.CubicRegionPlan
import Mathlib.Tactic

/-!
# The region of a short cycle: a second cycle through two given vertices

In a graph with the distance facts `Geo G n g`: a non-backtracking walk `P 0, …, P d` with `d > w`, `d + w = g`
whose ends are at distance at most `w` closes to a cycle of length `g` (`Geo.lab_of_walk`).
`Geo.lab_of_geod`: such a cycle through `u₁, u, u₃, …, x₃, x, x₁, …, z₁` where `u … x` is a shortest path.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LeapsInBounds.Proofs.CubicRegion

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Like `cycle_of_paths`, with the labels of the first path. -/
theorem cycle_of_paths' {N L₁ L₂ : ℕ} (hN : L₁ + L₂ = N) (hN3 : 3 ≤ N) (hl2 : 1 ≤ L₂) {p q : ℕ → V}
    (hp : ∀ i < L₁, G.Adj (p i) (p (i + 1))) (hq : ∀ i < L₂, G.Adj (q i) (q (i + 1)))
    (h0 : p 0 = q 0) (h1 : p L₁ = q L₂) (ip : ∀ a ≤ L₁, ∀ b ≤ L₁, p a = p b → a = b)
    (iq : ∀ a ≤ L₂, ∀ b ≤ L₂, q a = q b → a = b)
    (cr : ∀ a ≤ L₁, ∀ b, 1 ≤ b → b < L₂ → p a ≠ q b) :
    ∃ c : ZMod N → V, IsCycleMap G N c ∧ ∀ v ≤ L₁, c (v : ℕ) = p v := by
  have : NeZero N := ⟨by omega⟩
  let c : ZMod N → V := fun i => if i.val ≤ L₁ then p i.val else q (N - i.val)
  have hc_lo : ∀ v, v ≤ L₁ → c (v : ZMod N) = p v := by
    intro v hv
    simp only [c, ZMod.val_natCast_of_lt (show v < N by omega), if_pos hv]
  have hc_hi : ∀ v, L₁ < v → v < N → c (v : ZMod N) = q (N - v) := by
    intro v hv1 hv2
    simp only [c, ZMod.val_natCast_of_lt hv2, if_neg (show ¬ v ≤ L₁ by omega)]
  have hcast : ∀ i : ZMod N, i = (i.val : ZMod N) := fun i => (ZMod.natCast_zmod_val i).symm
  refine ⟨c, ⟨?_, ?_⟩, hc_lo⟩
  · intro i
    obtain ⟨v, hv, rfl⟩ : ∃ v, v < N ∧ i = (v : ZMod N) := ⟨i.val, ZMod.val_lt i, hcast i⟩
    rcases Nat.lt_or_ge v L₁ with h2 | h2
    · rw [show ((v : ZMod N) + 1) = ((v + 1 : ℕ) : ZMod N) by push_cast; ring,
        hc_lo v h2.le, hc_lo (v + 1) h2]
      exact hp v h2
    · rcases Nat.lt_or_ge (v + 1) N with h3 | h3
      · rw [show ((v : ZMod N) + 1) = ((v + 1 : ℕ) : ZMod N) by push_cast; ring,
          hc_hi (v + 1) (by omega) h3]
        rcases Nat.eq_or_lt_of_le h2 with h4 | h4
        · subst h4
          rw [hc_lo _ le_rfl, h1, show N - (L₁ + 1) = L₂ - 1 by omega]
          have := hq (L₂ - 1) (by omega)
          rw [show L₂ - 1 + 1 = L₂ by omega] at this
          exact this.symm
        · rw [hc_hi v h4 hv]
          have := hq (N - (v + 1)) (by omega)
          rw [show N - (v + 1) + 1 = N - v by omega] at this
          exact this.symm
      · have hvn : v = N - 1 := by omega
        rw [show ((v : ZMod N) + 1) = ((0 : ℕ) : ZMod N) by
          rw [hvn, Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, Nat.cast_zero]; ring]
        rw [hc_lo 0 (by omega), h0]
        rcases Nat.eq_or_lt_of_le h2 with h4 | h4
        · rw [← h4, hc_lo _ le_rfl, h1, show L₂ = 0 + 1 by omega]
          exact (hq 0 (by omega)).symm
        · rw [hc_hi v h4 hv, show N - v = 0 + 1 by omega]
          exact (hq 0 (by omega)).symm
  · intro i i' heq
    apply ZMod.val_injective
    have hv := ZMod.val_lt i
    have hv' := ZMod.val_lt i'
    rw [hcast i, hcast i'] at heq
    rcases Nat.lt_or_ge L₁ i.val with a1 | a1 <;> rcases Nat.lt_or_ge L₁ i'.val with a2 | a2
    · rw [hc_hi _ a1 hv, hc_hi _ a2 hv'] at heq
      have := iq (N - i.val) (by omega) (N - i'.val) (by omega) heq
      omega
    · rw [hc_hi _ a1 hv, hc_lo _ a2] at heq
      exact absurd heq.symm (cr _ a2 _ (by omega) (by omega))
    · rw [hc_lo _ a1, hc_hi _ a2 hv'] at heq
      exact absurd heq (cr _ a1 _ (by omega) (by omega))
    · rw [hc_lo _ a1, hc_lo _ a2] at heq
      exact ip _ a1 _ a2 heq

/-- A non-backtracking walk given as a function contains the non-backtracking walks between its vertices. -/
lemma nbp_of_fun {P : ℕ → V} {d : ℕ} (ha : ∀ i < d, G.Adj (P i) (P (i + 1))) (hb : ∀ i, i + 2 ≤ d → P i ≠ P (i + 2))
    (i : ℕ) : ∀ m, i + m + 1 ≤ d → NBP G (P i) (P (i + m)) (P (i + m + 1)) (m + 1)
  | 0, h => NBP.one (ha i (by omega))
  | m + 1, h => (nbp_of_fun ha hb i m (by omega)).step (ha (i + m + 1) (by omega)) (hb (i + m) (by omega)).symm

namespace Geo

variable {n g : ℕ} (h : Geo G n g)
include h

lemma dist_tri (a b c : V) : G.dist a c ≤ G.dist a b + G.dist b c :=
  (h.conn.preconnected a b).dist_triangle_left c

/-- **A long non-backtracking walk closed by a short path is a cycle of length `g`.** -/
theorem lab_of_walk {P : ℕ → V} {d w : ℕ} (hw : 0 < w) (hwd : w < d) (hdw : w + d = g)
    (ha : ∀ i < d, G.Adj (P i) (P (i + 1))) (hb : ∀ i, i + 2 ≤ d → P i ≠ P (i + 2))
    (hc : G.dist (P 0) (P d) ≤ w) :
    ∃ c y : ZMod g → V, Lab G c y ∧ ∀ v ≤ d, c (v : ℕ) = P v := by
  have ge : ∀ i j, i < j → j ≤ d → min (j - i) (g - (j - i)) ≤ G.dist (P i) (P j) := by
    intro i j hij hj
    have := h.nbp_ge (nbp_of_fun ha hb i (j - i - 1) (by omega))
    rwa [show i + (j - i - 1) + 1 = j by omega, show j - i - 1 + 1 = j - i by omega] at this
  have hd0 : G.dist (P 0) (P d) = w := by
    have := ge 0 d (by omega) le_rfl
    omega
  obtain ⟨q, q0, qw, qa, qd⟩ := exists_geodesic h.conn (P 0) w (P d) hd0
  have qr : ∀ b ≤ w, G.dist (q b) (P d) ≤ w - b := by
    intro b hb'
    have : ∀ m, b + m ≤ w → G.dist (q b) (q (b + m)) ≤ m := by
      intro m
      induction m with
      | zero => intro _; rw [add_zero, dist_self]
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := h.dist_tri (q b) (q (b + m)) (q (b + m + 1))
        rw [dist_eq_one_iff_adj.mpr (qa (b + m) (by omega))] at h2
        rw [← add_assoc]; omega
    have h1 := this (w - b) (by omega)
    rwa [show b + (w - b) = w by omega, qw] at h1
  obtain ⟨c, hcyc, hcv⟩ := cycle_of_paths' (G := G) (N := g) (L₁ := d) (L₂ := w) (p := P) (q := q) (by omega)
    (by omega) hw ha qa q0.symm qw.symm (by
      intro a h1 b h2 e
      by_contra hab
      rcases Nat.lt_or_ge a b with h3 | h3
      · have := ge a b h3 h2; rw [e, dist_self] at this; omega
      · have := ge b a (by omega) h1; rw [e, dist_self] at this; omega)
    (fun a h1 b h2 e => by rw [← qd a h1, ← qd b h2, e]) (by
      intro a h1 b h2 h3 e
      have h4 := qd b h3.le
      have h5 := qr b h3.le
      rw [← e] at h4 h5
      rcases Nat.eq_zero_or_pos a with rfl | h6
      · rw [dist_self] at h4; omega
      have h7 := ge 0 a h6 h1
      rcases Nat.lt_or_ge a d with h8 | h8
      · have h9 := ge a d h8 le_rfl
        omega
      · obtain rfl : a = d := by omega
        omega)
  obtain ⟨y, lab⟩ := exists_lab h.cubic (by omega) hcyc
  exact ⟨c, y, lab, hcv⟩

/-- **A second cycle of length `g`.** `u₁, u₂, u₃` are the neighbours of `u`, `x₁, x₂, x₃` those of `x`, a shortest path
from `u` to `x` (length `j`) goes through `u₃` and `x₃`; `Q` is a walk of `v` steps from `x₁` that does not turn back, also not
to `x`. If its end is within `w = g - j - 2 - v` of `u₁`, there is a labelled cycle with `c 0 = u`, `y 0 = u₂`, `c j = x`,
`y j = x₂`. -/
theorem lab_of_geod {u u₁ u₂ u₃ x x₁ x₂ x₃ : V} {j v w : ℕ} (hj : 1 ≤ j)
    (a1 : G.Adj u u₁) (a2 : G.Adj u u₂) (a3 : G.Adj u u₃) (n12 : u₁ ≠ u₂) (n13 : u₁ ≠ u₃) (n23 : u₂ ≠ u₃)
    (b1 : G.Adj x x₁) (b2 : G.Adj x x₂) (b3 : G.Adj x x₃) (m12 : x₁ ≠ x₂) (m13 : x₁ ≠ x₃) (m23 : x₂ ≠ x₃)
    {p : ℕ → V} (p0 : p 0 = u) (pj : p j = x) (p1 : p 1 = u₃) (px : p (j - 1) = x₃)
    (pa : ∀ i < j, G.Adj (p i) (p (i + 1))) (pb : ∀ i, i + 2 ≤ j → p i ≠ p (i + 2))
    {Q : ℕ → V} (q0 : Q 0 = x₁) (qa : ∀ i < v, G.Adj (Q i) (Q (i + 1))) (qb : ∀ i, i + 2 ≤ v → Q i ≠ Q (i + 2))
    (q1 : 1 ≤ v → Q 1 ≠ x) (hw : 0 < w) (hwd : w < j + 2 + v) (hdw : w + (j + 2 + v) = g)
    (hc : G.dist u₁ (Q v) ≤ w) :
    ∃ c y : ZMod g → V, Lab G c y ∧ c 0 = u ∧ y 0 = u₂ ∧ c (j : ℕ) = x ∧ y (j : ℕ) = x₂ := by
  let P : ℕ → V := fun i => if i = 0 then u₁ else if i ≤ j + 1 then p (i - 1) else Q (i - (j + 2))
  have P0 : P 0 = u₁ := rfl
  have Pp : ∀ i ≤ j, P (i + 1) = p i := fun i hi => by
    simp only [P, if_neg (Nat.succ_ne_zero i), if_pos (show i + 1 ≤ j + 1 by omega), Nat.add_sub_cancel]
  have PQ : ∀ i, P (i + (j + 2)) = Q i := fun i => by
    simp only [P, if_neg (show ¬ i + (j + 2) = 0 by omega), if_neg (show ¬ i + (j + 2) ≤ j + 1 by omega),
      Nat.add_sub_cancel]
  obtain ⟨c, y, lab, hcP⟩ := h.lab_of_walk (P := P) (d := j + 2 + v) hw hwd hdw (by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [P0, Pp 0 (by omega), p0]; exact a1.symm
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rcases Nat.lt_or_ge k j with h1 | h1
      · rw [Pp k h1.le, Pp (k + 1) h1]; exact pa k h1
      · obtain ⟨m, rfl⟩ : ∃ m, k = j + m := ⟨k - j, by omega⟩
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [Nat.add_zero, Pp j le_rfl, show j + 1 + 1 = 0 + (j + 2) by omega, PQ, pj, q0]; exact b1
        · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [show j + (m + 1) + 1 = m + (j + 2) by omega, show m + (j + 2) + 1 = m + 1 + (j + 2) by omega, PQ, PQ]
          exact qa m (by omega)) (by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [P0, Pp 1 (by omega), p1]; exact n13
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rcases Nat.lt_or_ge (k + 1) j with h1 | h1
      · rw [Pp k (by omega), show k + 1 + 2 = k + 2 + 1 by omega, Pp (k + 2) (by omega)]; exact pb k (by omega)
      rcases Nat.lt_or_ge k j with h2 | h2
      · obtain rfl : k = j - 1 := by omega
        rw [Pp _ (by omega), px, show j - 1 + 1 + 2 = 0 + (j + 2) by omega, PQ, q0]; exact m13.symm
      obtain ⟨m, rfl⟩ : ∃ m, k = j + m := ⟨k - j, by omega⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [Nat.add_zero, Pp j le_rfl, show j + 1 + 2 = 1 + (j + 2) by omega, PQ, pj]; exact (q1 (by omega)).symm
      · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [show j + (m + 1) + 1 = m + (j + 2) by omega, show m + (j + 2) + 2 = m + 2 + (j + 2) by omega, PQ, PQ]
        exact qb m (by omega)) (by
      rw [P0, show j + 2 + v = v + (j + 2) by omega, PQ]; exact hc)
  have lab1 := lab.shift 1
  -- the labels, shifted by one
  have L : ∀ k ≤ j, c (1 + (k : ℕ)) = p k := fun k hk => by
    rw [← Pp k hk, ← hcP (k + 1) (by omega)]; push_cast; rw [add_comm]
  have L0 : c (1 + (0 : ZMod g)) = u := by have := L 0 (by omega); rwa [Nat.cast_zero, p0] at this
  have Lj : c (1 + (j : ZMod g)) = x := by rw [L j le_rfl, pj]
  refine ⟨_, _, lab1, L0, ?_, Lj, ?_⟩
  · have e1 := lab1.adj 0
    have e2 := lab1.ne1 0
    have e3 := lab1.ne2 0
    rw [L0] at e1
    have e4 : c (1 + (0 + 1 : ZMod g)) = u₃ := by
      have := L 1 (by omega); rw [p1, Nat.cast_one] at this; rwa [zero_add]
    have e5 : c (1 + (0 - 1 : ZMod g)) = u₁ := by
      have := hcP 0 (by omega); rw [P0, Nat.cast_zero] at this
      rwa [zero_sub, add_neg_cancel]
    rw [e4] at e2; rw [e5] at e3
    rcases h.of_three a1 a2 a3 n12 n13 n23 e1 with e | e | e
    · exact absurd e e3
    · exact e
    · exact absurd e e2
  · have e1 := lab1.adj (j : ℕ)
    have e2 := lab1.ne1 (j : ℕ)
    have e3 := lab1.ne2 (j : ℕ)
    rw [Lj] at e1
    have e4 : c (1 + ((j : ZMod g) + 1)) = x₁ := by
      have := hcP (0 + (j + 2)) (by omega)
      rw [PQ, q0] at this; rw [← this]; push_cast; congr 1; ring
    have e5 : c (1 + ((j : ZMod g) - 1)) = x₃ := by
      have := L (j - 1) (by omega); rw [px, Nat.cast_sub hj, Nat.cast_one] at this; exact this
    rw [e4] at e2; rw [e5] at e3
    rcases h.of_three b1 b2 b3 m12 m13 m23 e1 with e | e | e
    · exact absurd e e2
    · exact e
    · exact absurd e e3

end Geo

end LeapsInBounds.Proofs.CubicRegion

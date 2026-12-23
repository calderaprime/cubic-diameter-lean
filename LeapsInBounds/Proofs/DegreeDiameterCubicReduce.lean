module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.DegreeDiameterMoore
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Reducing `N(3, k) ≤ M(3, k) - 6` to two nonexistence statements

Write `M = M(3, k) = 3 · 2^k - 2`. Given `N(3, k) ≤ M - 2`, it is enough to rule out
`3`-regular graphs of diameter at most `k` on `M - 2` and on `M - 4` vertices:

* A graph of maximum degree `3` with a vertex `v` of degree at most `2` has at most
  `2^(k+1) - 1 ≤ M - 6` vertices within distance `k` of `v`, since the layer at distance `j ≥ 1`
  from `v` has at most `2^j` vertices.
* A `3`-regular graph has an even number of vertices, and `M` is even, so its order is not
  `M - 3` or `M - 5`.
-/

public section

namespace LeapsInBounds.Proofs.DegreeDiameterCubicReduce

open SimpleGraph Finset LeapsInBounds.Proofs.DegreeDiameterMoore

section Ball

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Around a vertex of degree at most `2`, in a graph of maximum degree `3`, the ball of
radius `n` has at most `2^(n+1) - 1` vertices. -/
lemma card_ball_le_of_degree_le_two (hdeg : ∀ w, G.degree w ≤ 3) (v : V) (hv : G.degree v ≤ 2)
    (n : ℕ) : #(ball G v n) ≤ 2 ^ (n + 1) - 1 := by
  have hlayer : ∀ j, #(ball G v (j + 1) \ ball G v j) ≤ 2 ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      have := card_le_card (layer_one_subset (G := G) v)
      rw [card_neighborFinset_eq_degree] at this
      simpa using this.trans hv
    | succ j ih =>
      have h := card_layer_succ hdeg v j
      have h2 : (3 : ℕ) - 1 = 2 := rfl
      rw [h2] at h
      calc _ ≤ 2 * #(ball G v (j + 1) \ ball G v j) := h
        _ ≤ 2 * 2 ^ (j + 1) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (j + 1 + 1) := by ring
  induction n with
  | zero => simpa using card_ball_zero (G := G) v
  | succ n ih =>
    have h1 := card_sdiff_add_card_inter (ball G v (n + 1)) (ball G v n)
    rw [inter_eq_right.mpr (ball_mono (Nat.le_succ n))] at h1
    have := hlayer n
    have hp : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    omega

end Ball

/-- `N(3, k) ≤ M - 6`, from `N(3, k) ≤ M - 2` and the nonexistence of `3`-regular graphs of
diameter at most `k` on `M - 2` and `M - 4` vertices, where `M = 3 · 2^k - 2`. -/
theorem upper_of_no_defect_two_four (k : ℕ) (hk : 3 ≤ k)
    (hM2 : DegreeDiameter.UpperBound 3 k (3 * 2 ^ k - 4))
    (h2 : ∀ m (G : SimpleGraph (Fin m)), DegreeDiameter.HasDegreeDiameter G 3 k →
      (∀ v, (G.neighborSet v).ncard = 3) → m ≠ 3 * 2 ^ k - 4)
    (h4 : ∀ m (G : SimpleGraph (Fin m)), DegreeDiameter.HasDegreeDiameter G 3 k →
      (∀ v, (G.neighborSet v).ncard = 3) → m ≠ 3 * 2 ^ k - 6) :
    DegreeDiameter.UpperBound 3 k (3 * 2 ^ k - 8) := by
  intro m G hG
  classical
  have hm2 := hM2 m G hG
  obtain ⟨hdeg0, hdiam0⟩ := hG
  have hnc (w : Fin m) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hdeg (w : Fin m) : G.degree w ≤ 3 := (hnc w).symm.le.trans (hdeg0 w)
  have hP : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hPeven : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  by_cases hreg : ∀ v, G.degree v = 3
  · have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hreg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have h2' := h2 m G ⟨hdeg0, hdiam0⟩ fun v => (hnc v).trans (hreg v)
    have h4' := h4 m G ⟨hdeg0, hdiam0⟩ fun v => (hnc v).trans (hreg v)
    omega
  · push Not at hreg
    obtain ⟨v, hv⟩ := hreg
    have hv2 : G.degree v ≤ 2 := by have := hdeg v; omega
    have huniv : ball G v k = univ := by
      ext w
      simp only [mem_univ, iff_true, mem_ball]
      exact hdiam0 w v
    have := card_ball_le_of_degree_le_two hdeg v hv2 k
    rw [huniv, card_univ, Fintype.card_fin] at this
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

end LeapsInBounds.Proofs.DegreeDiameterCubicReduce

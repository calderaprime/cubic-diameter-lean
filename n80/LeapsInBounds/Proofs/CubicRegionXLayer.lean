module

public import LeapsInBounds.Proofs.CubicRegionXCyc
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic

/-!
# The region of a short cycle: two facts about distance layers

* `Geo.comm`: for `2 f < g`, `a` has as many neighbours within `f` of `b` as `b` has within `f` of `a`: up to half the
  girth, the matrix "distance `i`" is a polynomial in the adjacency matrix.
* `Geo.excess`: with `nIn G s f x` the number of neighbours of `x` within `f` of `s`, the sum over `f = 1, …, 4` of
  `(2 ^ (5 - f) - 1) · ∑ (nIn G s f x - 1)`, over the `x` at distance at least `f` from `s`, is `94 - n`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LeapsInBounds.Proofs.CubicRegion

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The matrices "distance `i`" -/

/-- The matrix "distance `i`". -/
noncomputable def dM (G : SimpleGraph V) (i : ℕ) : Matrix V V ℤ := fun a b => if G.dist a b = i then 1 else 0

/-- Neighbours of `a` at distance `i` from `b`. -/
lemma adj_mul_dM (i : ℕ) (a b : V) :
    (G.adjMatrix ℤ * dM G i) a b = #((G.neighborFinset a).filter fun w => G.dist w b = i) := by
  rw [adjMatrix_mul_apply, card_filter]
  push_cast
  exact sum_congr rfl fun w _ => rfl

lemma dM_mul_adj (i : ℕ) (a b : V) :
    (dM G i * G.adjMatrix ℤ) a b = #((G.neighborFinset b).filter fun w => G.dist a w = i) := by
  rw [mul_adjMatrix_apply, card_filter]
  push_cast
  exact sum_congr rfl fun w _ => rfl

namespace Geo

variable {n g : ℕ} (h : Geo G n g)
include h

/-- The neighbours of `a` in the layers around `b`. -/
lemma nbr_layer (a b : V) (i : ℕ) (hi : 2 * (i + 1) < g) :
    (#((G.neighborFinset a).filter fun w => G.dist w b = i) : ℤ) = (if G.dist a b = i + 1 then 1 else 0) +
      (if 1 ≤ i ∧ G.dist a b = i - 1 then (if i = 1 then 3 else 2) else 0) := by
  have e : ((G.neighborFinset a).filter fun w => G.dist w b = i) = (G.neighborFinset a).filter fun w => G.dist b w = i :=
    filter_congr fun w _ => by rw [SimpleGraph.dist_comm]
  rw [e, SimpleGraph.dist_comm (u := a)]
  have h3 := up_add_side_add_down (G := G) b a
  rw [h.cubic a] at h3
  rcases Nat.lt_trichotomy (G.dist b a) i with hlt | heq | hgt
  · rcases Nat.lt_or_ge (G.dist b a + 1) i with h1 | h1
    · rw [if_neg (by omega), if_neg (by omega)]
      rw [filter_eq_empty_iff.mpr]
      · rfl
      · intro w hw hd
        rw [mem_neighborFinset] at hw
        have := h.tri b hw; omega
    · have hdi : G.dist b a = i - 1 := by omega
      have hd : (G.neighborFinset a).filter (fun w => G.dist b w = i) =
          (G.neighborFinset a).filter fun w => G.dist b w = G.dist b a + 1 := by rw [show G.dist b a + 1 = i by omega]
      rw [if_neg (by omega), if_pos ⟨by omega, hdi⟩, hd]
      change ((down G b a : ℕ) : ℤ) = _
      have hs : side G b a = 0 := by
        unfold side
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w hw e
        rw [mem_neighborFinset] at hw
        have := h.nf b a w hw e.symm; omega
      by_cases hi1 : i = 1
      · have hab : a = b := h.eq_of_dist (by omega)
        subst hab
        rw [if_pos hi1]
        have := up_self (G := G) a
        omega
      · rw [if_neg hi1]
        have hne : a ≠ b := by rintro rfl; rw [dist_self] at hdi; omega
        have hu : up G b a = 1 := by
          refine le_antisymm ?_ (one_le_up h.conn hne)
          unfold up
          refine card_le_one.mpr fun u hu v hv => ?_
          rw [mem_filter, mem_neighborFinset] at hu hv
          by_contra huv
          have := h.n3 b a u v hu.1 hv.1 huv hu.2 hv.2; omega
        omega
  · rw [if_neg (by omega), if_neg (by omega), filter_eq_empty_iff.mpr]
    · rfl
    · intro w hw e
      rw [mem_neighborFinset] at hw
      have := h.nf b a w hw (by omega); omega
  · rw [if_neg (show ¬ (1 ≤ i ∧ G.dist b a = i - 1) by omega), add_zero]
    rcases Nat.lt_or_ge (i + 1) (G.dist b a) with h1 | h1
    · rw [if_neg (by omega), filter_eq_empty_iff.mpr]
      · rfl
      · intro w hw e
        rw [mem_neighborFinset] at hw
        have := h.tri b hw; omega
    · have hdi : G.dist b a = i + 1 := by omega
      have hd : (G.neighborFinset a).filter (fun w => G.dist b w = i) =
          (G.neighborFinset a).filter fun w => G.dist b w + 1 = G.dist b a :=
        filter_congr fun w _ => by omega
      rw [if_pos hdi, hd]
      change ((up G b a : ℕ) : ℤ) = _
      have hne : a ≠ b := by rintro rfl; rw [dist_self] at hdi; omega
      have hu : up G b a = 1 := by
        refine le_antisymm ?_ (one_le_up h.conn hne)
        unfold up
        refine card_le_one.mpr fun u hu v hv => ?_
        rw [mem_filter, mem_neighborFinset] at hu hv
        by_contra huv
        have := h.n3 b a u v hu.1 hv.1 huv hu.2 hv.2; omega
      rw [hu]; rfl

/-- `A · A_i = A_(i+1) + 2 A_(i-1)`, with `3` for `i = 1`. -/
lemma adj_mul_dM_eq (i : ℕ) (hi : 2 * (i + 2) < g) :
    dM G (i + 2) = G.adjMatrix ℤ * dM G (i + 1) - (if i = 0 then 3 else 2 : ℤ) • dM G i := by
  ext a b
  rw [Matrix.sub_apply, adj_mul_dM, h.nbr_layer a b (i + 1) hi, Matrix.smul_apply]
  simp only [dM, Nat.add_sub_cancel, show 1 ≤ i + 1 by omega, true_and, show (i + 1 = 1) = (i = 0) by simp, smul_eq_mul]
  split_ifs <;> simp

/-- Up to half the girth the distance matrices commute with the adjacency matrix. -/
lemma commute_dM : ∀ i, 2 * i < g → Commute (G.adjMatrix ℤ) (dM G i) := by
  have h0 : dM G 0 = 1 := by
    ext a b
    simp only [dM, Matrix.one_apply]
    refine if_congr ⟨fun hd => (h.eq_of_dist hd).symm, fun hd => by rw [hd, dist_self]⟩ rfl rfl
  have h1 : dM G 1 = G.adjMatrix ℤ := by
    ext a b
    simp only [dM, adjMatrix_apply]
    exact if_congr dist_eq_one_iff_adj rfl rfl
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i with
    | 0 => rw [h0]; exact Commute.one_right _
    | 1 => rw [h1]
    | i + 2 =>
      rw [h.adj_mul_dM_eq i hi]
      exact ((Commute.refl _).mul_right (ih (i + 1) (by omega) (by omega))).sub_right
        ((ih i (by omega) (by omega)).smul_right _)

/-- **As many neighbours of `a` near `b` as neighbours of `b` near `a`.** -/
theorem comm (a b : V) (f : ℕ) (hf : 2 * f < g) :
    #((G.neighborFinset a).filter fun w => G.dist w b ≤ f) = #((G.neighborFinset b).filter fun w => G.dist a w ≤ f) := by
  have key : ∀ i, i ≤ f → #((G.neighborFinset a).filter fun w => G.dist w b = i) =
      #((G.neighborFinset b).filter fun w => G.dist a w = i) := by
    intro i hi
    have := congrFun (congrFun (h.commute_dM i (by omega)).eq a) b
    rw [adj_mul_dM, dM_mul_adj] at this
    exact_mod_cast this
  have sm : ∀ (s : Finset V) (d : V → ℕ), #(s.filter fun w => d w ≤ f) = ∑ i ∈ range (f + 1), #(s.filter fun w => d w = i) := by
    intro s d
    rw [card_eq_sum_card_fiberwise (f := d) (t := range (f + 1)) (fun w hw => by
      have := (mem_filter.mp hw).2
      exact mem_coe.mpr (mem_range.mpr (by omega)))]
    refine sum_congr rfl fun i hi => ?_
    rw [filter_filter]
    refine congrArg Finset.card (filter_congr fun w _ => ?_)
    have := mem_range.mp hi
    omega
  rw [sm, sm]
  exact sum_congr rfl fun i hi => key i (by have := mem_range.mp hi; omega)

end Geo

/-! ### The excess -/

/-- The number of neighbours of `x` within `f` of `s`. -/
noncomputable def nIn (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (f : ℕ) (x : V) : ℕ :=
  #((G.neighborFinset x).filter fun w => G.dist s w ≤ f)

namespace Geo

variable {n g : ℕ} (h : Geo G n g)
include h

lemma nIn_at (s x : V) {f : ℕ} (hd : G.dist s x = f) : nIn G s f x = up G s x + side G s x := by
  unfold nIn up side
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun w _ h1 h2 => by omega), ← filter_or]
  refine congrArg Finset.card (filter_congr fun w hw => ?_)
  rw [mem_neighborFinset] at hw
  have := h.tri s hw
  omega

lemma nIn_next (s x : V) {f : ℕ} (hd : G.dist s x = f + 1) : nIn G s f x = up G s x := by
  unfold nIn up
  refine congrArg Finset.card (filter_congr fun w hw => ?_)
  rw [mem_neighborFinset] at hw
  have := h.tri s hw
  omega

lemma nIn_far (s x : V) {f : ℕ} (hd : f + 1 < G.dist s x) : nIn G s f x = 0 := by
  unfold nIn
  rw [card_eq_zero, filter_eq_empty_iff]
  intro w hw e
  rw [mem_neighborFinset] at hw
  have := h.tri s hw
  omega

/-- The excess of a layer, split. -/
lemma excess_split (s : V) {f : ℕ} (hf : 1 ≤ f) :
    ((∑ x ∈ univ.filter fun x => f ≤ G.dist s x, (nIn G s f x - 1) : ℕ) : ℤ) =
      (∑ x ∈ layer G s f, (nIn G s f x - 1) : ℕ) + CubicLayers.F (G := G) s (f + 1) ∧
    ((∑ x ∈ layer G s f, (nIn G s f x - 1) : ℕ) : ℤ) = CubicLayers.F (G := G) s f + CubicLayers.S (G := G) s f := by
  have hpos : ∀ x, 1 ≤ G.dist s x → 1 ≤ up G s x := fun x hx =>
    one_le_up h.conn (by rintro rfl; rw [dist_self] at hx; omega)
  constructor
  · have hu : (univ.filter fun x => f ≤ G.dist s x) = (layer G s f ∪ layer G s (f + 1)) ∪
        univ.filter fun x => f + 1 < G.dist s x := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_union, mem_layer]; omega
    have d1 : Disjoint (layer G s f) (layer G s (f + 1)) := disjoint_left.mpr fun x h1 h2 => by
      rw [mem_layer] at h1 h2; omega
    have d2 : Disjoint (layer G s f ∪ layer G s (f + 1)) (univ.filter fun x => f + 1 < G.dist s x) :=
      disjoint_left.mpr fun x h1 h2 => by
        rw [mem_union, mem_layer, mem_layer] at h1; have := (mem_filter.mp h2).2; omega
    rw [hu, sum_union d2, sum_union d1, sum_eq_zero (s := univ.filter fun x => f + 1 < G.dist s x) (fun x hx => by
      rw [h.nIn_far s x (mem_filter.mp hx).2]; rfl), add_zero, Nat.cast_add]
    congr 1
    unfold CubicLayers.F
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_layer] at hx
    rw [h.nIn_next s x hx, Nat.cast_sub (hpos x (by omega))]; rfl
  · unfold CubicLayers.F CubicLayers.S
    rw [Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_layer] at hx
    have := hpos x (by omega)
    rw [h.nIn_at s x hx, Nat.cast_sub (by omega)]
    push_cast; ring

/-- The excess of the layers from `f` on: `∑ (number of neighbours within f - 1)`. -/
noncomputable def _root_.LeapsInBounds.Proofs.CubicRegion.exc (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (f : ℕ) : ℕ :=
  ∑ x ∈ univ.filter fun x => f ≤ G.dist s x, (nIn G s f x - 1)

lemma exc_eq (s : V) {f : ℕ} (hf : 1 ≤ f) : (exc G s f : ℤ) = CubicLayers.g (G := G) s f := by
  obtain ⟨h1, h2⟩ := h.excess_split s hf
  unfold exc CubicLayers.g
  rw [h1, h2]

/-- **The weighted sum of the excesses is `94 - n`.** -/
theorem excess (s : V) : n + (15 * exc G s 1 + (7 * exc G s 2 + (3 * exc G s 3 + exc G s 4))) = 94 := by
  have := defect_identity h.conn h.cubic s 5 (h.diam s)
  rw [h.card] at this
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd, Nat.reduceSub, pow_zero, sub_self,
    mul_zero, add_zero] at this
  rw [← h.exc_eq s le_rfl, ← h.exc_eq s (by norm_num : 1 ≤ 2), ← h.exc_eq s (by norm_num : 1 ≤ 3),
    ← h.exc_eq s (by norm_num : 1 ≤ 4)] at this
  norm_num at this
  omega

end Geo

end LeapsInBounds.Proofs.CubicRegion

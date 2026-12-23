module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Distance layers in a cubic graph and the Moore defect

Fix a vertex `x` of a connected graph and sort the other vertices by their distance from `x`.
A neighbour of a vertex `w` lies one layer up, in the same layer, or one layer down
(`up`, `side`, `down`). For a cubic graph of diameter at most `D` around `x`, with
`a i` vertices in layer `i`, `F i` extra up-neighbours in layer `i` (beyond one each) and
`S i` same-layer neighbours in layer `i`,

  `n + ∑_{j=1}^{D-1} (F j + S j + F (j+1)) (2^(D-j) - 1) = 3 · 2^D - 2 = M(3, D)`,

the general form of Jørgensen's counting lemma (Discrete Math. 114 (1993), Lemma 1.3).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicLayers

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices at distance `i` from `x`. -/
noncomputable def layer (x : V) (i : ℕ) : Finset V := univ.filter fun w => G.dist x w = i

/-- Neighbours of `w` one layer closer to `x`. -/
noncomputable def up (x w : V) : ℕ := #((G.neighborFinset w).filter fun u => G.dist x u + 1 = G.dist x w)

/-- Neighbours of `w` in the same layer. -/
noncomputable def side (x w : V) : ℕ := #((G.neighborFinset w).filter fun u => G.dist x u = G.dist x w)

/-- Neighbours of `w` one layer further from `x`. -/
noncomputable def down (x w : V) : ℕ := #((G.neighborFinset w).filter fun u => G.dist x u = G.dist x w + 1)

variable {G}

lemma mem_layer {x w : V} {i : ℕ} : w ∈ layer G x i ↔ G.dist x w = i := by
  simp [layer]

lemma up_add_side_add_down (x w : V) :
    up G x w + side G x w + down G x w = G.degree w := by
  rw [← card_neighborFinset_eq_degree]
  unfold up side down
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
    card_eq_sum_ones]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_neighborFinset] at hu
  have h := hu.diff_dist_adj (u := x)
  split_ifs <;> omega

lemma one_le_up (hc : G.Connected) {x w : V} (hw : w ≠ x) : 1 ≤ up G x w := by
  have hd : G.dist x w ≠ 0 := by
    rw [Ne, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
    push Not
    exact ⟨fun h => hw h.symm, hc.preconnected x w⟩
  obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (G := G) (u := w) (v := x)
    (by rwa [dist_comm])
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ h q =>
    rw [Walk.length_cons, dist_comm] at hp
    apply card_pos.mpr
    refine ⟨u, mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr h, ?_⟩⟩
    have h1 : G.dist x u ≤ q.length := by rw [dist_comm]; exact dist_le q
    have h2 : G.dist x w ≤ G.dist x u + 1 := by
      have := (hc.preconnected x u).dist_triangle_left (v := u) w
      have := h.symm.reachable
      calc G.dist x w ≤ G.dist x u + G.dist u w := (hc.preconnected x u).dist_triangle_left w
        _ = G.dist x u + 1 := by rw [dist_eq_one_iff_adj.mpr h.symm]
    omega

lemma up_le_one_of_dist_one (hc : G.Connected) {x w : V} (hw : G.dist x w = 1) :
    up G x w ≤ 1 := by
  unfold up
  apply card_le_one.mpr
  intro a ha b hb
  rw [mem_filter, hw] at ha hb
  have ha' : G.dist x a = 0 := by omega
  have hb' : G.dist x b = 0 := by omega
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at ha' hb'
  rcases ha' with rfl | ha'
  · rcases hb' with rfl | hb'
    · rfl
    · exact absurd (hc.preconnected _ _) hb'
  · exact absurd (hc.preconnected _ _) ha'

lemma up_self (x : V) : up G x x = 0 := by
  unfold up
  simp

lemma side_self (hc : G.Connected) (x : V) : side G x x = 0 := by
  unfold side
  rw [card_eq_zero, filter_eq_empty_iff]
  intro u hu h
  rw [mem_neighborFinset] at hu
  rw [dist_self, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at h
  rcases h with rfl | h
  · exact hu.ne rfl
  · exact h (hc.preconnected _ _)

/-- Edges between layer `i` and layer `i + 1`, counted from both sides. -/
lemma sum_down_eq_sum_up (x : V) (i : ℕ) :
    ∑ w ∈ layer G x i, down G x w = ∑ w ∈ layer G x (i + 1), up G x w := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := layer G x i)
    (t := layer G x (i + 1)) (r := G.Adj)
  convert h using 1
  · refine sum_congr rfl fun w hw => ?_
    rw [mem_layer] at hw
    unfold down bipartiteAbove
    congr 1
    ext u
    simp only [mem_filter, mem_neighborFinset, mem_layer, hw]
    tauto
  · refine sum_congr rfl fun w hw => ?_
    rw [mem_layer] at hw
    unfold up bipartiteBelow
    congr 1
    ext u
    simp only [mem_filter, mem_neighborFinset, mem_layer, hw]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, by omega⟩

/-- The layers `0, …, D` partition the vertices when every vertex is within `D` of `x`. -/
lemma card_eq_sum_layers (x : V) (D : ℕ) (hdiam : ∀ w, G.dist x w ≤ D) :
    Fintype.card V = ∑ i ∈ range (D + 1), #(layer G x i) := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun w => G.dist x w) (t := range (D + 1))]
  · rfl
  · intro w _
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (hdiam w)

/-! ### The counting identity -/

/-- Layer sizes, as integers. -/
noncomputable def A (x : V) (i : ℕ) : ℤ := #(layer G x i)

/-- Extra up-neighbours in layer `i`: `∑ (up - 1)`, as an integer. -/
noncomputable def F (x : V) (i : ℕ) : ℤ := ∑ w ∈ layer G x i, ((up G x w : ℤ) - 1)

/-- Same-layer neighbours in layer `i` (twice the number of edges inside layer `i`). -/
noncomputable def S (x : V) (i : ℕ) : ℤ := ∑ w ∈ layer G x i, (side G x w : ℤ)

/-- The loss from layer `j` to layer `j + 1`. -/
noncomputable def g (x : V) (j : ℕ) : ℤ := F (G := G) x j + S (G := G) x j + F (G := G) x (j + 1)

variable (G) in
/-- A cubic graph: every vertex has degree `3`. -/
def IsCubic : Prop := ∀ w, G.degree w = 3

lemma F_nonneg (hc : G.Connected) (x : V) {i : ℕ} (hi : 1 ≤ i) : 0 ≤ F (G := G) x i := by
  unfold F
  refine sum_nonneg fun w hw => ?_
  rw [mem_layer] at hw
  have : w ≠ x := by rintro rfl; rw [dist_self] at hw; omega
  have := one_le_up hc this
  omega

lemma S_nonneg (x : V) (i : ℕ) : 0 ≤ S (G := G) x i :=
  sum_nonneg fun _ _ => by positivity

lemma F_one (hc : G.Connected) (x : V) : F (G := G) x 1 = 0 := by
  unfold F
  refine sum_eq_zero fun w hw => ?_
  rw [mem_layer] at hw
  have : w ≠ x := by rintro rfl; rw [dist_self] at hw; omega
  have h1 := one_le_up hc this
  have h2 := up_le_one_of_dist_one hc hw
  omega

lemma layer_zero (hc : G.Connected) (x : V) : layer G x 0 = {x} := by
  ext w
  simp only [mem_layer, mem_singleton]
  constructor
  · intro h
    rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at h
    rcases h with rfl | h
    · rfl
    · exact absurd (hc.preconnected _ _) h
  · rintro rfl; exact dist_self

/-- `a (i + 1) = 2 a i - g i` for every layer `i` of a cubic graph. -/
lemma A_succ (hcub : IsCubic G) (x : V) (i : ℕ) :
    A (G := G) x (i + 1) = 2 * A (G := G) x i - g (G := G) x i := by
  have h := sum_down_eq_sum_up (G := G) x i
  have hsplit : ∀ w, (down G x w : ℤ) = 3 - up G x w - side G x w := by
    intro w
    have := up_add_side_add_down (G := G) x w
    rw [hcub w] at this
    omega
  have h' : ∑ w ∈ layer G x i, (down G x w : ℤ) = ∑ w ∈ layer G x (i + 1), (up G x w : ℤ) := by
    exact_mod_cast h
  rw [sum_congr rfl (fun w _ => hsplit w)] at h'
  unfold A g F S
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h' ⊢
  linarith

/-- The closed form of the layer sizes, for any sequences with `a 1 = 3` and the recurrence. -/
lemma seq_closed (a gg : ℕ → ℤ) (h1 : a 1 = 3) (hrec : ∀ i, 1 ≤ i → a (i + 1) = 2 * a i - gg i) :
    ∀ i, a (i + 1) + ∑ j ∈ range i, gg (j + 1) * 2 ^ (i - (j + 1)) = 3 * 2 ^ i := by
  intro i
  induction i with
  | zero => simp [h1]
  | succ i ih =>
    rw [hrec (i + 1) (by omega), sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have : ∑ j ∈ range i, gg (j + 1) * 2 ^ (i + 1 - (j + 1)) =
        2 * ∑ j ∈ range i, gg (j + 1) * 2 ^ (i - (j + 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show i + 1 - (j + 1) = i - (j + 1) + 1 by omega, pow_succ]
      ring
    rw [this, pow_succ]
    linarith

/-- The counting identity for sequences. -/
lemma seq_sum (a gg : ℕ → ℤ) (h0 : a 0 = 1) (h1 : a 1 = 3)
    (hrec : ∀ i, 1 ≤ i → a (i + 1) = 2 * a i - gg i) (D : ℕ) :
    ∑ i ∈ range (D + 1), a i + ∑ j ∈ range D, gg (j + 1) * (2 ^ (D - (j + 1)) - 1) =
      3 * 2 ^ D - 2 := by
  induction D with
  | zero => simp [h0]
  | succ D ih =>
    have hc := seq_closed a gg h1 hrec D
    rw [sum_range_succ (fun i => a i) (D + 1),
      sum_range_succ (fun j => gg (j + 1) * (2 ^ (D + 1 - (j + 1)) - 1)) D, Nat.sub_self, pow_zero,
      sub_self, mul_zero, add_zero]
    have : ∑ j ∈ range D, gg (j + 1) * (2 ^ (D + 1 - (j + 1)) - 1) =
        ∑ j ∈ range D, gg (j + 1) * (2 ^ (D - (j + 1)) - 1) +
          ∑ j ∈ range D, gg (j + 1) * 2 ^ (D - (j + 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show D + 1 - (j + 1) = D - (j + 1) + 1 by omega, pow_succ]
      ring
    rw [this, pow_succ]
    linarith

/-- **The counting identity.** In a connected cubic graph in which every vertex is within
distance `D` of `x`,
`n + ∑_{j=1}^{D-1} g j (2^(D-j) - 1) = M(3, D)`, where `g j = F j + S j + F (j+1)`. -/
theorem defect_identity (hc : G.Connected) (hcub : IsCubic G) (x : V) (D : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ D) :
    (Fintype.card V : ℤ) + ∑ j ∈ range D, g (G := G) x (j + 1) * (2 ^ (D - (j + 1)) - 1) =
      3 * 2 ^ D - 2 := by
  have h0 : A (G := G) x 0 = 1 := by simp [A, layer_zero hc]
  have h1 : A (G := G) x 1 = 3 := by
    have := A_succ hcub x 0
    rw [h0] at this
    have hg : g (G := G) x 0 = -1 := by
      rw [g, F_one hc x]
      simp [F, S, layer_zero hc, up_self, side_self hc]
    rw [hg] at this
    linarith
  have hsum := seq_sum (A (G := G) x) (g (G := G) x) h0 h1 (fun i _ => A_succ hcub x i) D
  rw [card_eq_sum_layers x D hdiam]
  push_cast
  exact hsum

/-! ### Consequences for small defect -/

lemma g_nonneg (hc : G.Connected) (x : V) {j : ℕ} (hj : 1 ≤ j) : 0 ≤ g (G := G) x j := by
  have := F_nonneg hc x hj
  have := F_nonneg hc x (show 1 ≤ j + 1 by omega)
  have := S_nonneg (G := G) x j
  unfold g; linarith

/-- Each term of the identity is at most the defect `M - n`. -/
lemma term_le_defect (hc : G.Connected) (hcub : IsCubic G) (x : V) (D : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ D) {j : ℕ} (hj : j < D) :
    g (G := G) x (j + 1) * (2 ^ (D - (j + 1)) - 1) ≤ 3 * 2 ^ D - 2 - Fintype.card V := by
  have hid := defect_identity hc hcub x D hdiam
  have hnn : ∀ i ∈ range D, 0 ≤ g (G := G) x (i + 1) * (2 ^ (D - (i + 1)) - 1) := by
    intro i _
    apply mul_nonneg (g_nonneg hc x (by omega))
    have : (1 : ℤ) ≤ 2 ^ (D - (i + 1)) := one_le_pow₀ (by norm_num)
    linarith
  have := single_le_sum hnn (mem_range.mpr hj)
  linarith

/-- With defect at most `δ < 2^(D-j) - 1`, the loss `g j` vanishes. -/
lemma g_eq_zero_of_defect (hc : G.Connected) (hcub : IsCubic G) (x : V) (D : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ D) {j : ℕ} (hj1 : 1 ≤ j) (hjD : j < D)
    (hdef : 3 * 2 ^ D - 2 - (Fintype.card V : ℤ) < 2 ^ (D - j) - 1) : g (G := G) x j = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := term_le_defect hc hcub x D hdiam (j := i) (by omega)
  have hg := g_nonneg hc x hj1
  by_contra hne
  have hpos : 1 ≤ g (G := G) x (i + 1) := by omega
  have : (2 : ℤ) ^ (D - (i + 1)) - 1 ≤ g (G := G) x (i + 1) * (2 ^ (D - (i + 1)) - 1) := by
    have : (0 : ℤ) ≤ 2 ^ (D - (i + 1)) - 1 := by
      have : (1 : ℤ) ≤ 2 ^ (D - (i + 1)) := one_le_pow₀ (by norm_num)
      linarith
    nlinarith
  linarith

/-- `F i = 0` gives every vertex of layer `i ≥ 1` exactly one up-neighbour. -/
lemma up_eq_one_of_F_eq_zero (hc : G.Connected) {x : V} {i : ℕ} (hi : 1 ≤ i)
    (hF : F (G := G) x i = 0) {w : V} (hw : G.dist x w = i) : up G x w = 1 := by
  have hnn : ∀ u ∈ layer G x i, (0 : ℤ) ≤ (up G x u : ℤ) - 1 := by
    intro u hu
    rw [mem_layer] at hu
    have : u ≠ x := by rintro rfl; rw [dist_self] at hu; omega
    have := one_le_up hc this
    omega
  have := (sum_eq_zero_iff_of_nonneg hnn).mp hF w (mem_layer.mpr hw)
  omega

/-- `S i = 0` gives no same-layer neighbours in layer `i`. -/
lemma side_eq_zero_of_S_eq_zero {x : V} {i : ℕ} (hS : S (G := G) x i = 0) {w : V}
    (hw : G.dist x w = i) : side G x w = 0 := by
  have hnn : ∀ u ∈ layer G x i, (0 : ℤ) ≤ (side G x u : ℤ) := fun _ _ => by positivity
  have := (sum_eq_zero_iff_of_nonneg hnn).mp hS w (mem_layer.mpr hw)
  omega

/-- **Tree structure for defect at most `4`.** Within distance `D - 2` of `x` every vertex other
than `x` has a unique neighbour closer to `x`, and within distance `D - 3` no vertex has a
neighbour at the same distance. -/
theorem tree_of_defect_le_four (hc : G.Connected) (hcub : IsCubic G) (x : V) (D : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ D) (hn : 3 * 2 ^ D - 6 ≤ (Fintype.card V : ℤ)) :
    (∀ w, 1 ≤ G.dist x w → G.dist x w + 2 ≤ D → up G x w = 1) ∧
    (∀ w, G.dist x w + 3 ≤ D → side G x w = 0) := by
  have hz : ∀ j, 1 ≤ j → j + 3 ≤ D → g (G := G) x j = 0 := by
    intro j hj1 hj
    apply g_eq_zero_of_defect hc hcub x D hdiam hj1 (by omega)
    have : (8 : ℤ) ≤ 2 ^ (D - j) := by
      calc (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (D - j) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hparts : ∀ j, 1 ≤ j → j + 3 ≤ D →
      F (G := G) x j = 0 ∧ S (G := G) x j = 0 ∧ F (G := G) x (j + 1) = 0 := by
    intro j hj1 hj
    have h0 := hz j hj1 hj
    have := F_nonneg hc x hj1
    have := F_nonneg hc x (show 1 ≤ j + 1 by omega)
    have := S_nonneg (G := G) x j
    unfold g at h0
    refine ⟨by linarith, by linarith, by linarith⟩
  constructor
  · intro w h1 h2
    apply up_eq_one_of_F_eq_zero hc h1 _ rfl
    rcases Nat.lt_or_ge 1 (G.dist x w) with hlt | hle
    · obtain ⟨j, hj⟩ : ∃ j, G.dist x w = j + 1 := ⟨G.dist x w - 1, by omega⟩
      rw [hj]
      exact (hparts j (by omega) (by omega)).2.2
    · rw [show G.dist x w = 1 by omega]
      exact F_one hc x
  · intro w hw
    apply side_eq_zero_of_S_eq_zero (i := G.dist x w) _ rfl
    rcases Nat.eq_zero_or_pos (G.dist x w) with h0 | hpos
    · rw [h0]
      have hx : w = x := by
        rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at h0
        rcases h0 with h | h
        · exact h.symm
        · exact absurd (hc.preconnected _ _) h
      subst hx
      simp [S, layer_zero hc, side_self hc]
    · exact (hparts _ hpos (by omega)).2.1

/-- `S i` is even: it counts the edges inside layer `i` twice. -/
lemma S_even (x : V) (i : ℕ) : Even (S (G := G) x i) := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromRel fun a b => G.Adj a b ∧ G.dist x a = i ∧ G.dist x b = i
  have hadj : ∀ a b, H.Adj a b ↔ G.Adj a b ∧ G.dist x a = i ∧ G.dist x b = i := by
    intro a b
    simp only [H, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · intro h
      exact ⟨h.1.ne, Or.inl h⟩
  have hdeg : ∀ a, H.degree a = if G.dist x a = i then side G x a else 0 := by
    intro a
    rw [← card_neighborFinset_eq_degree]
    split_ifs with ha
    · unfold side
      congr 1
      ext b
      simp only [mem_neighborFinset, mem_filter, hadj, ha]
      tauto
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro b hb
      rw [mem_neighborFinset, hadj] at hb
      exact ha hb.2.1
  have hsum := H.sum_degrees_eq_twice_card_edges
  have : ∑ a ∈ layer G x i, side G x a = ∑ a, H.degree a := by
    rw [← sum_filter_add_sum_filter_not univ (fun a => G.dist x a = i)]
    have h2 : ∑ a ∈ univ.filter (fun a => ¬ G.dist x a = i), H.degree a = 0 := by
      refine sum_eq_zero fun a ha => ?_
      rw [mem_filter] at ha
      rw [hdeg, if_neg ha.2]
    rw [h2, add_zero]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_filter] at ha
    rw [hdeg, if_pos ha.2]
  unfold S
  rw [← Nat.cast_sum, this, hsum]
  exact ⟨(#H.edgeFinset : ℤ), by push_cast; ring⟩

/-! ### The top two layers -/

/-- For defect at most `4` and `D ≥ 3`: `M - n = 3 g (D-2) + g (D-1)`, and `F j = 0` for
`1 ≤ j ≤ D - 2`. -/
theorem top_identity (hc : G.Connected) (hcub : IsCubic G) (x : V) (m : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ m + 3) (hn : 3 * 2 ^ (m + 3) - 6 ≤ (Fintype.card V : ℤ)) :
    3 * 2 ^ (m + 3) - 2 - (Fintype.card V : ℤ) =
        3 * g (G := G) x (m + 1) + g (G := G) x (m + 2) ∧
      ∀ j, 1 ≤ j → j ≤ m + 1 → F (G := G) x j = 0 := by
  have hz : ∀ j, 1 ≤ j → j ≤ m → g (G := G) x j = 0 := by
    intro j hj1 hj
    apply g_eq_zero_of_defect hc hcub x (m + 3) hdiam hj1 (by omega)
    have : (8 : ℤ) ≤ 2 ^ (m + 3 - j) := by
      calc (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (m + 3 - j) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨?_, ?_⟩
  · have hid := defect_identity hc hcub x (m + 3) hdiam
    rw [show m + 3 = m + 2 + 1 by rfl, sum_range_succ, sum_range_succ, sum_range_succ] at hid
    have h0 : ∑ j ∈ range m, g (G := G) x (j + 1) * (2 ^ (m + 2 + 1 - (j + 1)) - 1) = 0 :=
      sum_eq_zero fun j hj => by rw [mem_range] at hj; rw [hz (j + 1) (by omega) hj, zero_mul]
    rw [h0] at hid
    simp only [show m + 2 + 1 - (m + 1) = 2 by omega, show m + 2 + 1 - (m + 1 + 1) = 1 by omega,
      show m + 2 + 1 - (m + 2 + 1) = 0 by omega] at hid
    norm_num at hid
    rw [show m + 1 + 1 = m + 2 by rfl] at hid
    linarith
  · intro j hj1 hj
    rcases Nat.lt_or_ge 1 j with hlt | hle
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h0 := hz i (by omega) (by omega)
      have := F_nonneg hc x (show 1 ≤ i by omega)
      have := F_nonneg hc x (show 1 ≤ i + 1 by omega)
      have := S_nonneg (G := G) x i
      unfold g at h0
      linarith
    · rw [show j = 1 by omega]
      exact F_one hc x

/-- **Defect 4, per vertex** (`D = m + 3 ≥ 3`). Either `F (D-1) = 0` and `S (D-1) + F D = 4`,
or `F (D-1) = 1` and `S (D-1) = F D = 0`; in both cases `S (D-2) = 0`. -/
theorem defect_four_cases (hc : G.Connected) (hcub : IsCubic G) (x : V) (m : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ m + 3) (hn : (Fintype.card V : ℤ) = 3 * 2 ^ (m + 3) - 6) :
    S (G := G) x (m + 1) = 0 ∧
      ((F (G := G) x (m + 2) = 0 ∧ S (G := G) x (m + 2) + F (G := G) x (m + 3) = 4) ∨
       (F (G := G) x (m + 2) = 1 ∧ S (G := G) x (m + 2) = 0 ∧ F (G := G) x (m + 3) = 0)) := by
  obtain ⟨hid, hF⟩ := top_identity hc hcub x m hdiam hn.ge
  have hFm1 := hF (m + 1) (by omega) le_rfl
  have hS1 := S_nonneg (G := G) x (m + 1)
  have hS2 := S_nonneg (G := G) x (m + 2)
  have hF2 := F_nonneg hc x (show 1 ≤ m + 2 by omega)
  have hF3 := F_nonneg hc x (show 1 ≤ m + 3 by omega)
  obtain ⟨e, he⟩ := S_even (G := G) x (m + 1)
  unfold g at hid
  rw [hn, hFm1] at hid
  have h4 : 3 * (S (G := G) x (m + 1) + F (G := G) x (m + 2)) +
      (F (G := G) x (m + 2) + S (G := G) x (m + 2) + F (G := G) x (m + 2 + 1)) = 4 := by
    linarith
  rw [show m + 2 + 1 = m + 3 by rfl] at h4
  have hSz : S (G := G) x (m + 1) = 0 := by omega
  refine ⟨hSz, ?_⟩
  rw [hSz] at h4
  rcases (show F (G := G) x (m + 2) = 0 ∨ F (G := G) x (m + 2) = 1 by omega) with h | h
  · left; refine ⟨h, by rw [h] at h4; linarith⟩
  · right; refine ⟨h, by omega, by omega⟩

/-- **Defect 2, per vertex** (`D = m + 3 ≥ 3`): `F (D-1) = S (D-2) = 0` and `S (D-1) + F D = 2`. -/
theorem defect_two_cases (hc : G.Connected) (hcub : IsCubic G) (x : V) (m : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ m + 3) (hn : (Fintype.card V : ℤ) = 3 * 2 ^ (m + 3) - 4) :
    S (G := G) x (m + 1) = 0 ∧ F (G := G) x (m + 2) = 0 ∧
      S (G := G) x (m + 2) + F (G := G) x (m + 3) = 2 := by
  obtain ⟨hid, hF⟩ := top_identity hc hcub x m hdiam (by rw [hn]; linarith)
  have hFm1 := hF (m + 1) (by omega) le_rfl
  have hS1 := S_nonneg (G := G) x (m + 1)
  have hS2 := S_nonneg (G := G) x (m + 2)
  have hF2 := F_nonneg hc x (show 1 ≤ m + 2 by omega)
  have hF3 := F_nonneg hc x (show 1 ≤ m + 3 by omega)
  unfold g at hid
  rw [hn, hFm1, show m + 2 + 1 = m + 3 by rfl] at hid
  simp only [show m + 1 + 1 = m + 2 by rfl] at hid
  have h2 : 3 * (S (G := G) x (m + 1) + F (G := G) x (m + 2)) +
      (F (G := G) x (m + 2) + S (G := G) x (m + 2) + F (G := G) x (m + 3)) = 2 := by linarith
  have hSa : S (G := G) x (m + 1) = 0 := by omega
  have hFa : F (G := G) x (m + 2) = 0 := by omega
  refine ⟨hSa, hFa, by rw [hSa, hFa] at h2; linarith⟩

end LeapsInBounds.Proofs.CubicLayers

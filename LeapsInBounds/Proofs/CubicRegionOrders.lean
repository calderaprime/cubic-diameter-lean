module

public import LeapsInBounds.Proofs.CubicRegionPlan
public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.DegreeDiameterCubicReduce
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# The region of a short cycle, 11: excluding an order, and the upper bound

* `card_of_girth11`: a cubic graph of diameter at most `5` without cycles of length `3, …, 10` has `94`
  vertices; `card_le_K`: with a cycle of length `g` and none shorter it has at most `K_g` vertices, the
  number of inner nodes of the region (`64, 72, 80, 84, 88, 90, 92, 93, 94` for `g = 3, …, 11`);
  `not_girth12`: girth `12` is impossible.
* `Plan n`: for every `g` with `K_g ≥ n` a case list (`CubicRegionPlan`); `Plan.excl`: then no connected
  cubic graph on `n > 80` vertices has diameter at most `5`.
* `upper_of_excl`: `N(3, 5) ≤ n - 2` from the exclusion of all even orders from `n` to `94`.
Nothing here uses the earlier work on defects 2, 4, 6.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegion

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles
  LeapsInBounds.Proofs.DegreeDiameterCubicReduce

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Girth at least `11` and diameter at most `5`: the Moore bound is attained. -/
theorem card_of_girth11 {n : ℕ} (h : Geo G n 11) (hne : Nonempty V) : n = 94 := by
  obtain ⟨x⟩ := hne
  have hup : ∀ w, 1 ≤ G.dist x w → up G x w = 1 := by
    intro w hw
    have hwx : w ≠ x := by rintro rfl; rw [dist_self] at hw; omega
    refine le_antisymm ?_ (one_le_up h.conn hwx)
    unfold up
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter, mem_neighborFinset] at ha hb
    by_contra hab
    have := h.n3 x w a b ha.1 hb.1 hab ha.2 hb.2
    have := h.diam x w
    omega
  have hF : ∀ i, 1 ≤ i → CubicLayers.F (G := G) x i = 0 := by
    intro i hi
    refine sum_eq_zero fun w hw => ?_
    rw [mem_layer] at hw
    rw [hup w (by omega)]; norm_num
  have hS : ∀ i ≤ 4, CubicLayers.S (G := G) x i = 0 := by
    intro i hi
    refine sum_eq_zero fun w hw => ?_
    rw [mem_layer] at hw
    have : side G x w = 0 := by
      unfold side
      rw [card_eq_zero, filter_eq_empty_iff]
      intro u hu e
      rw [mem_neighborFinset] at hu
      have := h.nf x w u hu e.symm
      omega
    rw [this]; rfl
  have hg : ∀ j < 4, CubicLayers.g (G := G) x (j + 1) = 0 := by
    intro j hj
    unfold CubicLayers.g
    rw [hF _ (by omega), hF _ (by omega), hS _ (by omega)]; rfl
  have := defect_identity h.conn h.cubic x 5 (h.diam x)
  rw [sum_range_succ, sum_eq_zero (fun j hj => by rw [hg j (mem_range.mp hj), zero_mul]), h.card] at this
  norm_num at this
  exact_mod_cast this

/-- Girth at least `12` and diameter at most `5` are impossible for more than `46` vertices: a vertex at
distance `5` from `x` would have only one neighbour. -/
theorem not_girth12 {n : ℕ} (h : Geo G n 12) (hn : 46 < n) : False := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
  obtain ⟨x⟩ := hne
  obtain ⟨w, hw⟩ : ∃ w, G.dist x w = 5 := by
    by_contra hno
    push Not at hno
    have h1 := h.ball_le x 4
    rw [filter_true_of_mem (fun v _ => by have := h.diam x v; have := hno v; omega), card_univ, h.card] at h1
    omega
  have hup : up G x w ≤ 1 := by
    unfold up
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter, mem_neighborFinset] at ha hb
    by_contra hab
    have := h.n3 x w a b ha.1 hb.1 hab ha.2 hb.2
    omega
  have hside : side G x w = 0 := by
    unfold side
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu e
    rw [mem_neighborFinset] at hu
    have := h.nf x w u hu e.symm
    omega
  have hdown : down G x w = 0 := by
    unfold down
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u _ e
    have := h.diam x u
    omega
  have := up_add_side_add_down (G := G) x w
  rw [h.cubic w] at this
  omega

/-- With a cycle of length `g` and girth `g`: at most as many vertices as inner nodes. -/
theorem card_le_K {T : RegT} (hT : T.ok = true) (hg : 3 ≤ T.g) {n : ℕ} (geo : Geo G n T.g)
    {c : ZMod T.g → V} (hc : IsCycleMap G T.g c) : n ≤ T.K := by
  obtain ⟨y, lab⟩ := exists_lab geo.cubic hg hc
  obtain ⟨Φ, m, -⟩ := exists_rmap hT geo.cubic hg lab.cyc
    (fun k => ⟨lab.adj k, lab.ne1 k, lab.ne2 k⟩) (fun _ : V => (0 : ℕ))
  have hs : (univ : Finset V) ⊆ (range T.K).image Φ := fun v _ => by
    obtain ⟨x, hx, rfl⟩ := m.onto hT geo v
    exact mem_image.mpr ⟨x, mem_range.mpr hx, rfl⟩
  have := (card_le_card hs).trans card_image_le
  rwa [card_univ, geo.card, card_range] at this

/-- One refutation without assumptions is a case list. -/
theorem cases_nil {T : RegT} {n : ℕ} (h : Ref T n [] [] []) : ∃ l, Cases T n [] l := ⟨[], [], rfl, h⟩

/-- **Case lists for `n` vertices**: one for every girth that `n` vertices allow. -/
structure Plan (n : ℕ) : Prop where
  g6 : n ≤ 84 → ∃ l, Cases R6 n [] l
  g7 : n ≤ 88 → ∃ l, Cases R7 n [] l
  g8 : n ≤ 90 → ∃ l, Cases R8 n [] l
  g9 : n ≤ 92 → ∃ l, Cases R9 n [] l
  g10 : n ≤ 93 → ∃ l, Cases R10 n [] l
  g11 : 94 ≤ n → ∃ l, Cases R11 n [] l

/-- **No connected cubic graph on `n` vertices has diameter at most `5`**, given the case lists. -/
theorem Plan.excl {n : ℕ} (P : Plan n) (h80 : 80 < n) (hc : G.Connected) (hcub : IsCubic G)
    (hd : ∀ x w, G.dist x w ≤ 5) (hn : Fintype.card V = n) : False := by
  classical
  have geo : ∀ g, (∀ m, 3 ≤ m → m < g → ∀ c : ZMod m → V, ¬ IsCycleMap G m c) → Geo G n g :=
    fun g hg => hn ▸ geo_of_girth hc hcub hd hg
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- the girth is at least `m` for `m = 3, …, 11`
  have step : ∀ g, 3 ≤ g → g ≤ 11 → ∀ m, 3 ≤ m → m < g → ∀ c : ZMod m → V, ¬ IsCycleMap G m c := by
    intro g h3
    induction g, h3 using Nat.le_induction with
    | base => intro _ m h1 h2; omega
    | succ g h3 ih =>
      intro h11 m hm1 hm2
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | rfl
      · exact ih' m hm1 hlt
      have hG := geo m ih'
      intro c hcyc
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
      · have := card_le_K (T := R3) R3_ok (by decide) hG hcyc
        have : R3.K = 64 := rfl
        omega
      · have := card_le_K (T := R4) R4_ok (by decide) hG hcyc
        have : R4.K = 72 := rfl
        omega
      · have := card_le_K (T := R5) R5_ok (by decide) hG hcyc
        have : R5.K = 80 := rfl
        omega
      · obtain ⟨l, hl⟩ := P.g6 (card_le_K (T := R6) R6_ok (by decide) hG hcyc)
        exact no_girth (T := R6) R6_ok R6_cand (by decide) hG l [] hl (by simp) c hcyc
      · obtain ⟨l, hl⟩ := P.g7 (card_le_K (T := R7) R7_ok (by decide) hG hcyc)
        exact no_girth (T := R7) R7_ok R7_cand (by decide) hG l [] hl (by simp) c hcyc
      · obtain ⟨l, hl⟩ := P.g8 (card_le_K (T := R8) R8_ok (by decide) hG hcyc)
        exact no_girth (T := R8) R8_ok R8_cand (by decide) hG l [] hl (by simp) c hcyc
      · obtain ⟨l, hl⟩ := P.g9 (card_le_K (T := R9) R9_ok (by decide) hG hcyc)
        exact no_girth (T := R9) R9_ok R9_cand (by decide) hG l [] hl (by simp) c hcyc
      · obtain ⟨l, hl⟩ := P.g10 (card_le_K (T := R10) R10_ok (by decide) hG hcyc)
        exact no_girth (T := R10) R10_ok R10_cand (by decide) hG l [] hl (by simp) c hcyc
  have h11 := step 11 (by norm_num) le_rfl
  have hG := geo 11 h11
  have h94 := card_of_girth11 hG hne
  refine not_girth12 (geo 12 fun m h3 hm c hcyc => ?_) (by omega)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
  · exact h11 m h3 hlt c hcyc
  · obtain ⟨l, hl⟩ := P.g11 h94.ge
    exact no_girth (T := R11) R11_ok R11_cand (by decide) hG l [] hl (by simp) c hcyc

end graph

/-! ### The upper bound -/

/-- No cubic graph on `m` vertices has diameter at most `5`. -/
def Excl (m : ℕ) : Prop := ∀ G : SimpleGraph (Fin m), DegreeDiameter.HasDegreeDiameter G 3 5 →
  ¬ ∀ v, (G.neighborSet v).ncard = 3

theorem Plan.excluded {n : ℕ} (P : Plan n) (h80 : 80 < n) : Excl n := by
  classical
  intro G hG hreg
  obtain ⟨-, hdiam⟩ := hG
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnc (w : Fin n) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact P.excl (G := G) h80 ⟨fun u v => (hdiam u v).choose.reachable⟩
    (fun w => by rw [← hnc w]; exact hreg w)
    (fun x w => by obtain ⟨p, hp⟩ := hdiam x w; exact (dist_le p).trans hp) (Fintype.card_fin n)

/-- **`N(3, 5) ≤ n - 2`** if all even orders from `n` to `94` are excluded (`64 ≤ n`, `n` even): the Moore
bound, the parity of a cubic graph, and at most `63` vertices if some degree is at most `2`. -/
theorem upper_of_excl {n : ℕ} (h64 : 66 ≤ n) (hn : Even n) (H : ∀ m, n ≤ m → m ≤ 94 → Even m → Excl m) :
    DegreeDiameter.UpperBound 3 5 (n - 2) := by
  intro m G hG
  classical
  have hM := DegreeDiameterMoore.upper 3 5 m G hG
  have hM' : m ≤ 94 := hM.trans (by decide)
  obtain ⟨hdeg0, hdiam0⟩ := id hG
  have hnc (w : Fin m) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hdeg (w : Fin m) : G.degree w ≤ 3 := (hnc w).symm.le.trans (hdeg0 w)
  by_cases hreg : ∀ v, G.degree v = 3
  · have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hreg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hev : Even m := by rw [Nat.even_iff]; omega
    by_contra hlt
    have hnm : n ≤ m := by
      obtain ⟨a, rfl⟩ := hn
      obtain ⟨b, rfl⟩ := hev
      omega
    exact H m hnm hM' hev G hG fun v => (hnc v).trans (hreg v)
  · push Not at hreg
    obtain ⟨v, hv⟩ := hreg
    have hv2 : G.degree v ≤ 2 := by have := hdeg v; omega
    have huniv : DegreeDiameterMoore.ball G v 5 = univ := by
      ext w
      simp only [mem_univ, iff_true, DegreeDiameterMoore.mem_ball]
      exact hdiam0 w v
    have := card_ball_le_of_degree_le_two hdeg v hv2 5
    rw [huniv, card_univ, Fintype.card_fin] at this
    norm_num at this
    omega

/-- **`N(3, 5) ≤ n - 2`** from case lists for the even orders from `n` to `94`. -/
theorem upper_of_plans {n : ℕ} (h82 : 82 ≤ n) (hn : Even n)
    (P : ∀ m, n ≤ m → m ≤ 94 → Even m → Plan m) : DegreeDiameter.UpperBound 3 5 (n - 2) :=
  upper_of_excl (by omega) hn fun m h1 h2 h3 => (P m h1 h2 h3).excluded (by omega)

end LeapsInBounds.Proofs.CubicRegion

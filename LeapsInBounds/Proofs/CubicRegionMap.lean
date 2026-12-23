module

public import LeapsInBounds.Proofs.CubicRegion
import Mathlib.Tactic

/-!
# The region of a short cycle, 2: nodes, their images, region distances

A node is a number `64 k + m`: `k < L` is a position on the cycle, `m = 0` the cycle vertex `c k`,
`m = 1` its third neighbour `y k`, and `m ≥ 1` has the children `2 m`, `2 m + 1` (and the parent
`m / 2`). `IsReg G L key Φ`: the map `Φ` from nodes to vertices sends the three neighbours of a
node to the three neighbours of its image, and the two children are in the order given by `key`.
`exists_reg`: every cycle has such a map.

`pathB L p`: `p` is a non-backtracking path of nodes; its image is a non-backtracking walk.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegion

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles

/-! ### Nodes -/

/-- The three neighbours of the node `x`: `0` is the previous cycle vertex or the parent, `1` and
`2` are the next cycle vertex and the pendant one, or the two children. -/
def nb (L x : ℕ) : ℕ → ℕ
  | 0 => cond (Nat.beq (x % 64) 0) (64 * ((x / 64 + (L - 1)) % L)) (64 * (x / 64) + x % 64 / 2)
  | 1 => cond (Nat.beq (x % 64) 0) (64 * ((x / 64 + 1) % L)) (64 * (x / 64) + 2 * (x % 64))
  | _ => cond (Nat.beq (x % 64) 0) (x + 1) (64 * (x / 64) + 2 * (x % 64) + 1)

/-- Interior nodes: those whose three neighbours are nodes. -/
def intB (L x : ℕ) : Bool := Nat.blt x (64 * L) && Nat.blt (x % 64) 32

lemma intB_iff {L x : ℕ} : intB L x = true ↔ x < 64 * L ∧ x % 64 < 32 := by
  simp [intB, Nat.blt_eq]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {κ : Type*} [LinearOrder κ]

/-- `Φ` maps the neighbours of each interior node to the neighbours of its image. -/
structure IsReg {κ : Type*} [LinearOrder κ] (G : SimpleGraph V) (L : ℕ) (key : V → κ) (Φ : ℕ → V) :
    Prop where
  adj : ∀ x i, intB L x = true → i < 3 → G.Adj (Φ x) (Φ (nb L x i))
  inj : ∀ x i j, intB L x = true → i < 3 → j < 3 → Φ (nb L x i) = Φ (nb L x j) → i = j
  ord : ∀ x, intB L x = true → x % 64 ≠ 0 → key (Φ (nb L x 1)) ≤ key (Φ (nb L x 2))

/-! ### Construction -/

/-- The tree hanging at a cycle vertex `r` with third neighbour `y`. -/
def tr (r y : V) (kid : V → V → Bool → V) : ℕ → V
  | 0 => r
  | 1 => y
  | m + 2 => kid (tr r y kid ((m + 2) / 2)) (tr r y kid ((m + 2) / 4)) ((m + 2) % 2 == 1)
decreasing_by all_goals omega

lemma tr_zero (r y : V) (kid : V → V → Bool → V) : tr r y kid 0 = r := by rw [tr]
lemma tr_one (r y : V) (kid : V → V → Bool → V) : tr r y kid 1 = y := by rw [tr]

lemma tr_even (r y : V) (kid : V → V → Bool → V) {m : ℕ} (hm : 1 ≤ m) :
    tr r y kid (2 * m) = kid (tr r y kid m) (tr r y kid (m / 2)) false := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, tr, show (2 * n + 2) / 2 = n + 1 by omega,
    show (2 * n + 2) / 4 = (n + 1) / 2 by omega, show ((2 * n + 2) % 2 == 1) = false by
      rw [show (2 * n + 2) % 2 = 0 by omega]; rfl]

lemma tr_odd (r y : V) (kid : V → V → Bool → V) {m : ℕ} (hm : 1 ≤ m) :
    tr r y kid (2 * m + 1) = kid (tr r y kid m) (tr r y kid (m / 2)) true := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, tr, show (2 * n + 1 + 2) / 2 = n + 1 by omega,
    show (2 * n + 1 + 2) / 4 = (n + 1) / 2 by omega, show ((2 * n + 1 + 2) % 2 == 1) = true by
      rw [show (2 * n + 1 + 2) % 2 = 1 by omega]; rfl]

/-- The children: for adjacent `v`, `u`, the two neighbours of `v` other than `u`, in the order of
`key`. -/
lemma exists_kid (hcub : IsCubic G) (key : V → κ) : ∃ kid : V → V → Bool → V, ∀ v u, G.Adj v u →
    G.Adj v (kid v u false) ∧ G.Adj v (kid v u true) ∧ kid v u false ≠ kid v u true ∧
    u ≠ kid v u false ∧ u ≠ kid v u true ∧ key (kid v u false) ≤ key (kid v u true) := by
  have H : ∀ v u, G.Adj v u → ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ u ≠ a ∧ u ≠ b ∧
      key a ≤ key b := by
    intro v u hvu
    have hc : #((G.neighborFinset v).erase u) = 2 := by
      rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hvu), card_neighborFinset_eq_degree,
        hcub v]
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp hc
    have ha : a ∈ (G.neighborFinset v).erase u := by rw [he]; simp
    have hb : b ∈ (G.neighborFinset v).erase u := by rw [he]; simp
    rw [mem_erase, mem_neighborFinset] at ha hb
    rcases le_total (key a) (key b) with hk | hk
    · exact ⟨a, b, ha.2, hb.2, hab, ha.1.symm, hb.1.symm, hk⟩
    · exact ⟨b, a, hb.2, ha.2, hab.symm, hb.1.symm, ha.1.symm, hk⟩
  have : ∀ v u, ∃ f : Bool → V, G.Adj v u → G.Adj v (f false) ∧ G.Adj v (f true) ∧
      f false ≠ f true ∧ u ≠ f false ∧ u ≠ f true ∧ key (f false) ≤ key (f true) := by
    intro v u
    by_cases hvu : G.Adj v u
    · obtain ⟨a, b, hh⟩ := H v u hvu
      exact ⟨fun i => cond i b a, fun _ => hh⟩
    · exact ⟨fun _ => v, fun h => absurd h hvu⟩
  choose kid hkid using this
  exact ⟨kid, hkid⟩

/-- In the tree, a node `m ≥ 1` is adjacent to its parent `m / 2`. -/
lemma tr_adj {r y : V} (hry : G.Adj r y) {kid : V → V → Bool → V}
    (hkid : ∀ v u, G.Adj v u → G.Adj v (kid v u false) ∧ G.Adj v (kid v u true)) :
    ∀ m, 1 ≤ m → G.Adj (tr r y kid m) (tr r y kid (m / 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · obtain rfl : m = 1 := by omega
      rw [show 1 / 2 = 0 by rfl, tr_one, tr_zero]; exact hry.symm
    · have hn := ih (m / 2) (by omega) (by omega)
      obtain ⟨n, hn1, e | e⟩ : ∃ n, 1 ≤ n ∧ (m = 2 * n ∨ m = 2 * n + 1) := ⟨m / 2, by omega, by omega⟩
      · rw [show m / 2 = n by omega] at hn ⊢
        rw [e, tr_even _ _ _ hn1]
        exact (hkid _ _ hn).1.symm
      · rw [show m / 2 = n by omega] at hn ⊢
        rw [e, tr_odd _ _ _ hn1]
        exact (hkid _ _ hn).2.symm

/-- The third neighbours of the vertices of a cycle. -/
lemma exists_third (hcub : IsCubic G) {L : ℕ} (hL : 3 ≤ L) {c : ZMod L → V} (hc : IsCycleMap G L c) :
    ∃ y : ZMod L → V, ∀ k, G.Adj (c k) (y k) ∧ y k ≠ c (k + 1) ∧ y k ≠ c (k - 1) := by
  have H : ∀ k, ∃ v, G.Adj (c k) v ∧ v ≠ c (k + 1) ∧ v ≠ c (k - 1) := by
    intro k
    have h1 : ¬ (G.neighborFinset (c k)) ⊆ {c (k + 1), c (k - 1)} := by
      intro hs
      have := (card_le_card hs).trans card_le_two
      rw [card_neighborFinset_eq_degree, hcub] at this
      omega
    obtain ⟨v, hv, hv2⟩ := not_subset.mp h1
    simp only [mem_insert, mem_singleton, not_or] at hv2
    exact ⟨v, (mem_neighborFinset _ _ _).mp hv, hv2.1, hv2.2⟩
  choose y hy using H
  exact ⟨y, hy⟩

/-- **The region map of a cycle.** -/
theorem exists_reg (hcub : IsCubic G) {L : ℕ} (hL : 3 ≤ L) {c : ZMod L → V}
    (hc : IsCycleMap G L c) {y : ZMod L → V}
    (hy : ∀ k, G.Adj (c k) (y k) ∧ y k ≠ c (k + 1) ∧ y k ≠ c (k - 1)) (key : V → κ) :
    ∃ Φ : ℕ → V, IsReg G L key Φ ∧ ∀ k : ℕ, Φ (64 * k) = c k ∧ Φ (64 * k + 1) = y k := by
  obtain ⟨kid, hkid⟩ := exists_kid hcub key
  have hkid2 : ∀ v u, G.Adj v u → G.Adj v (kid v u false) ∧ G.Adj v (kid v u true) :=
    fun v u h => ⟨(hkid v u h).1, (hkid v u h).2.1⟩
  let Φ : ℕ → V := fun x => tr (c (x / 64 : ℕ)) (y (x / 64 : ℕ)) kid (x % 64)
  have hΦ : ∀ k m, m < 64 → Φ (64 * k + m) = tr (c k) (y k) kid m := by
    intro k m hm
    simp only [Φ]
    rw [show (64 * k + m) / 64 = k by omega, show (64 * k + m) % 64 = m by omega]
  have hΦ0 : ∀ k, Φ (64 * k) = c k := fun k => by
    have := hΦ k 0 (by omega); rwa [Nat.add_zero, tr_zero] at this
  have hΦ1 : ∀ k, Φ (64 * k + 1) = y k := fun k => by
    have := hΦ k 1 (by omega); rwa [tr_one] at this
  have hmod : ∀ k : ℕ, ((k % L : ℕ) : ZMod L) = k := fun k => ZMod.natCast_mod k L
  have hsub : ((L - 1 : ℕ) : ZMod L) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  -- neighbours of a cycle node
  have c0 : ∀ k, Φ (nb L (64 * k) 0) = c (k - 1) := fun k => by
    simp only [nb, show 64 * k % 64 = 0 by omega, show 64 * k / 64 = k by omega, Nat.beq_refl, cond_true]
    rw [hΦ0, hmod]; push_cast; rw [hsub, sub_eq_add_neg]
  have c1 : ∀ k, Φ (nb L (64 * k) 1) = c (k + 1) := fun k => by
    simp only [nb, show 64 * k % 64 = 0 by omega, show 64 * k / 64 = k by omega, Nat.beq_refl, cond_true]
    rw [hΦ0, hmod]; push_cast; rfl
  have c2 : ∀ k, Φ (nb L (64 * k) 2) = y k := fun k => by
    simp only [nb, show 64 * k % 64 = 0 by omega, Nat.beq_refl, cond_true]
    exact hΦ1 k
  -- neighbours of a tree node
  have hb : ∀ m, m ≠ 0 → Nat.beq m 0 = false := fun m hm => by
    cases h : Nat.beq m 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true h) hm
  have t0 : ∀ k m, 1 ≤ m → m < 32 → Φ (nb L (64 * k + m) 0) = tr (c k) (y k) kid (m / 2) := by
    intro k m h1 h2
    simp only [nb, show (64 * k + m) % 64 = m by omega, show (64 * k + m) / 64 = k by omega,
      hb m (by omega), cond_false]
    exact hΦ _ _ (by omega)
  have t1 : ∀ k m, 1 ≤ m → m < 32 → Φ (nb L (64 * k + m) 1) =
      kid (tr (c k) (y k) kid m) (tr (c k) (y k) kid (m / 2)) false := by
    intro k m h1 h2
    simp only [nb, show (64 * k + m) % 64 = m by omega, show (64 * k + m) / 64 = k by omega,
      hb m (by omega), cond_false]
    rw [hΦ _ _ (by omega), tr_even _ _ _ h1]
  have t2 : ∀ k m, 1 ≤ m → m < 32 → Φ (nb L (64 * k + m) 2) =
      kid (tr (c k) (y k) kid m) (tr (c k) (y k) kid (m / 2)) true := by
    intro k m h1 h2
    simp only [nb, show (64 * k + m) % 64 = m by omega, show (64 * k + m) / 64 = k by omega,
      hb m (by omega), cond_false]
    rw [add_assoc, hΦ _ _ (by omega), tr_odd _ _ _ h1]
  have tadj : ∀ k m, 1 ≤ m → G.Adj (tr (c k) (y k) kid m) (tr (c k) (y k) kid (m / 2)) :=
    fun k m h1 => tr_adj (hy k).1 hkid2 m h1
  have h2 := two_ne_zero_zmod hL
  have cne : ∀ k : ZMod L, c (k - 1) ≠ c (k + 1) := fun k e => by
    have := hc.inj e
    exact h2 (by linear_combination -this)
  have cadj : ∀ k : ZMod L, G.Adj (c k) (c (k - 1)) := fun k => by
    have := hc.adj (k - 1); rw [sub_add_cancel] at this; exact this.symm
  refine ⟨Φ, ⟨?_, ?_, ?_⟩, fun k => ⟨hΦ0 k, hΦ1 k⟩⟩
  · intro x i hx hi
    obtain ⟨-, hx2⟩ := intB_iff.mp hx
    obtain ⟨k, m, hm, rfl⟩ : ∃ k m, m < 32 ∧ x = 64 * k + m := ⟨x / 64, x % 64, hx2, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | h1
    · rw [Nat.add_zero, hΦ0]
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · rw [c0]; exact cadj k
      · rw [c1]; exact hc.adj k
      · rw [c2]; exact (hy k).1
    · rw [hΦ _ _ (by omega)]
      have := hkid _ _ (tadj k m h1)
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · rw [t0 _ _ h1 hm]; exact tadj k m h1
      · rw [t1 _ _ h1 hm]; exact this.1
      · rw [t2 _ _ h1 hm]; exact this.2.1
  · intro x i j hx hi hj
    obtain ⟨-, hx2⟩ := intB_iff.mp hx
    obtain ⟨k, m, hm, rfl⟩ : ∃ k m, m < 32 ∧ x = 64 * k + m := ⟨x / 64, x % 64, hx2, by omega⟩
    have key : Φ (nb L (64 * k + m) 0) ≠ Φ (nb L (64 * k + m) 1) ∧
        Φ (nb L (64 * k + m) 0) ≠ Φ (nb L (64 * k + m) 2) ∧
        Φ (nb L (64 * k + m) 1) ≠ Φ (nb L (64 * k + m) 2) := by
      rcases Nat.eq_zero_or_pos m with rfl | h1
      · rw [Nat.add_zero, c0, c1, c2]
        exact ⟨cne k, (hy k).2.2.symm, (hy k).2.1.symm⟩
      · rw [t0 _ _ h1 hm, t1 _ _ h1 hm, t2 _ _ h1 hm]
        have := hkid _ _ (tadj k m h1)
        exact ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.1⟩
    obtain ⟨k1, k2, k3⟩ := key
    intro e
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals first | rfl | exact absurd e k1 | exact absurd e k2 | exact absurd e k3 |
      exact absurd e.symm k1 | exact absurd e.symm k2 | exact absurd e.symm k3
  · intro x hx hx0
    obtain ⟨-, hx2⟩ := intB_iff.mp hx
    obtain ⟨k, m, hm, rfl⟩ : ∃ k m, m < 32 ∧ x = 64 * k + m := ⟨x / 64, x % 64, hx2, by omega⟩
    have h1 : 1 ≤ m := by omega
    rw [t1 _ _ h1 hm, t2 _ _ h1 hm]
    exact (hkid _ _ (tadj k m h1)).2.2.2.2.2

/-! ### Paths of nodes -/

/-- The index of the neighbour `a` of `v` (`3` if `a` is none). -/
def ix (L v a : ℕ) : ℕ :=
  cond (Nat.beq (nb L v 0) a) 0 (cond (Nat.beq (nb L v 1) a) 1 (cond (Nat.beq (nb L v 2) a) 2 3))

/-- `a` is a neighbour of the interior node `v`. -/
def nbB (L v a : ℕ) : Bool := intB L v && Nat.blt (ix L v a) 3

/-- Region adjacency. -/
def adjB (L a b : ℕ) : Bool := nbB L a b || nbB L b a

/-- Continue a non-backtracking path that arrived at `v` from `a`. -/
def goB (L : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | a, v, b :: r => nbB L v a && nbB L v b && not (Nat.beq a b) && goB L v b r

/-- Non-backtracking paths of nodes, of length at least `1`. -/
def pathB (L : ℕ) : List ℕ → Bool
  | s :: v :: r => adjB L s v && goB L s v r
  | _ => false

lemma nbB_iff {L v a : ℕ} : nbB L v a = true ↔ intB L v = true ∧ ∃ i < 3, nb L v i = a := by
  unfold nbB ix
  rw [Bool.and_eq_true]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    cases h0 : Nat.beq (nb L v 0) a with
    | true => exact ⟨0, by omega, Nat.eq_of_beq_eq_true h0⟩
    | false =>
      cases h1 : Nat.beq (nb L v 1) a with
      | true => exact ⟨1, by omega, Nat.eq_of_beq_eq_true h1⟩
      | false =>
        cases h2 : Nat.beq (nb L v 2) a with
        | true => exact ⟨2, by omega, Nat.eq_of_beq_eq_true h2⟩
        | false => rw [h0, h1, h2] at h; exact absurd h (by decide)
  · rintro ⟨i, hi, rfl⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · rw [Nat.beq_refl]; rfl
    · rw [Nat.beq_refl]; cases Nat.beq (nb L v 0) (nb L v 1) <;> rfl
    · rw [Nat.beq_refl]
      cases Nat.beq (nb L v 0) (nb L v 2) <;> cases Nat.beq (nb L v 1) (nb L v 2) <;> rfl

namespace IsReg

variable {L : ℕ} {key : V → κ} {Φ : ℕ → V} (hΦ : IsReg G L key Φ)
include hΦ

lemma adj_of {a b : ℕ} (h : adjB L a b = true) : G.Adj (Φ a) (Φ b) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨hi, i, h3, rfl⟩ := nbB_iff.mp h; exact hΦ.adj a i hi h3
  · obtain ⟨hi, i, h3, rfl⟩ := nbB_iff.mp h; exact (hΦ.adj b i hi h3).symm

/-- Different neighbours of a node have different images. -/
lemma ne_of {v a b : ℕ} (ha : nbB L v a = true) (hb : nbB L v b = true) (hab : a ≠ b) :
    Φ a ≠ Φ b := by
  obtain ⟨hi, i, h3, rfl⟩ := nbB_iff.mp ha
  obtain ⟨-, j, hj, rfl⟩ := nbB_iff.mp hb
  exact fun e => hab (by rw [hΦ.inj v i j hi h3 hj e])

/-- Every neighbour of the image of an interior node is the image of a neighbour. -/
lemma exists_nb (hcub : IsCubic G) {v : ℕ} (hv : intB L v = true) {w : V} (hw : G.Adj (Φ v) w) :
    ∃ i < 3, Φ (nb L v i) = w := by
  have hs : (range 3).image (fun i => Φ (nb L v i)) = G.neighborFinset (Φ v) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      rw [mem_neighborFinset]
      exact hΦ.adj v i hv (mem_range.mp hi)
    · rw [card_neighborFinset_eq_degree, hcub, card_image_of_injOn, card_range]
      intro i hi j hj e
      exact hΦ.inj v i j hv (mem_range.mp hi) (mem_range.mp hj) e
  have := (mem_neighborFinset G (Φ v) w).mpr hw
  rw [← hs] at this
  obtain ⟨i, hi, rfl⟩ := mem_image.mp this
  exact ⟨i, mem_range.mp hi, rfl⟩

lemma go_nbp {s : V} : ∀ (r : List ℕ) (a v d : ℕ), goB L a v r = true → NBP G s (Φ a) (Φ v) d →
    ∃ u, NBP G s u (Φ ((v :: r).getLast (by simp))) (d + r.length)
  | [], a, v, d, _, h => ⟨_, h⟩
  | b :: r, a, v, d, hg, h => by
    simp only [goB, Bool.and_eq_true, Bool.not_eq_true'] at hg
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hg
    have hab : a ≠ b := fun e => by rw [e, Nat.beq_refl] at h3; exact absurd h3 (by decide)
    have hadj : G.Adj (Φ v) (Φ b) := by
      obtain ⟨hi, i, hi3, rfl⟩ := nbB_iff.mp h2; exact hΦ.adj v i hi hi3
    obtain ⟨u, hu⟩ := go_nbp r v b (d + 1) h4 (h.step hadj (hΦ.ne_of h1 h2 hab).symm)
    refine ⟨u, ?_⟩
    rw [List.length_cons, show d + (r.length + 1) = d + 1 + r.length by ring]
    simpa using hu

/-- The image of a checked path is a non-backtracking walk. -/
theorem path_nbp {p : List ℕ} (hp : pathB L p = true) {a b : ℕ} (ha : p.head? = some a)
    (hb : p.getLast? = some b) : ∃ u, NBP G (Φ a) u (Φ b) (p.length - 1) := by
  match p, hp with
  | s :: v :: r, hp =>
    simp only [pathB, Bool.and_eq_true] at hp
    obtain ⟨u, hu⟩ := hΦ.go_nbp r s v 1 hp.2 (NBP.one (hΦ.adj_of hp.1))
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.getLast?_eq_some_getLast (by simp), Option.some.injEq, List.getLast_cons (by simp)] at hb
    rw [hb] at hu
    refine ⟨u, ?_⟩
    rw [show (s :: v :: r).length - 1 = 1 + r.length by simp; ring]
    exact hu

end IsReg

end LeapsInBounds.Proofs.CubicRegion

module

public import LeapsInBounds.Proofs.CubicRegDTab
import Mathlib.Tactic
/-!
# The region of a short cycle, 4: the map of the numbered region

`RMap T G key Φ`: `Φ` maps the nodes `0, …, N - 1` of the region `T` to vertices, the neighbours of
an inner node to the neighbours of its image. In a graph with the distance facts `Geo G n g`
(`g` the length of the cycle) this gives
* `dist_ge`, `dist_le`: bounds for `dist (Φ w) (Φ z)` from the region distance (`DOM`),
* `sep`: nodes at region distance less than `g` have different images,
* `onto`: every vertex is the image of an inner node; `rep v` is the least one.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegD

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {κ : Type*} [LinearOrder κ]

/-- The map of the numbered region. -/
structure RMap (T : RegT) (G : SimpleGraph V) (key : V → κ) (Φ : ℕ → V) : Prop where
  adj : ∀ x i, x < T.K → i < 3 → G.Adj (Φ x) (Φ (T.nb x i))
  inj : ∀ x i j, x < T.K → i < 3 → j < 3 → Φ (T.nb x i) = Φ (T.nb x j) → i = j
  ord : ∀ x, x < T.K → T.cd x % 1024 ≠ 0 → key (Φ (T.nb x 1)) ≤ key (Φ (T.nb x 2))

/-! ### Reading the checks -/

namespace RegT

variable {T : RegT}

lemma ok_iff : T.ok = true ↔ T.ckNb = true ∧ T.ckCode = true ∧ T.ckSrc = true ∧ T.ckRd = true ∧
    T.ckOnto = true ∧ T.ckLeaf = true := by
  unfold ok
  simp only [Bool.and_eq_true]

lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  constructor
  · exact Nat.eq_of_beq_eq_true
  · rintro rfl; exact Nat.beq_refl a

lemma nbeq_iff {a b : ℕ} : (!Nat.beq a b) = true ↔ a ≠ b := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, beq_iff]

lemma nbB_iff {a b : ℕ} : T.nbB a b = true ↔ a < T.K ∧ ∃ i < 3, T.nb a i = b := by
  simp only [nbB, Bool.and_eq_true, Bool.or_eq_true, beq_iff, Nat.blt_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (h | h | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
  · rintro ⟨i, hi, h⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

lemma nb_lt (h : T.ckNb = true) {x : ℕ} (hx : x < T.K) :
    T.nb x 0 < T.nb x 1 ∧ T.nb x 1 < T.nb x 2 ∧ T.nb x 2 < T.N := by
  simp only [ckNb, Bool.and_eq_true, allB_iff] at h
  have := (h.2 x hx).2
  simpa only [Bool.and_eq_true, Nat.blt_eq] using this

lemma K_le_N (h : T.ckNb = true) : T.K ≤ T.N := by
  simp only [ckNb, Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1

/-- Adjacency of inner nodes is symmetric. -/
lemma nbB_symm (h : T.ckNb = true) {x u : ℕ} (hx : T.nbB x u = true) (hu : u < T.K) :
    T.nbB u x = true := by
  obtain ⟨hxK, i, hi, rfl⟩ := nbB_iff.mp hx
  simp only [ckNb, Bool.and_eq_true, allB_iff, Bool.or_eq_true, Nat.ble_eq] at h
  rcases (h.2 x hxK).1 i hi with h1 | h1
  · omega
  · exact h1

/-- The parent of an outer node is its only neighbour. -/
lemma nb_leaf (h : T.ckNb = true) {x u : ℕ} (hx : T.nbB x u = true) (hu : T.K ≤ u) :
    T.nb u 0 = x := by
  obtain ⟨hxK, i, hi, rfl⟩ := nbB_iff.mp hx
  simp only [ckNb, Bool.and_eq_true, allB_iff, Bool.or_eq_true, Nat.ble_eq, beq_iff] at h
  rcases (h.2 x hxK).1 i hi with h1 | h1
  · exact h1.2
  · have := (nbB_iff.mp h1).1; omega

lemma nb_lt_N (h : T.ckNb = true) {x i : ℕ} (hx : x < T.K) (hi : i < 3) : T.nb x i < T.N := by
  have := nb_lt h hx
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals omega

lemma nb_inj (h : T.ckNb = true) {x i j : ℕ} (hx : x < T.K) (hi : i < 3) (hj : j < 3)
    (e : T.nb x i = T.nb x j) : i = j := by
  have := nb_lt h hx
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals first | rfl | omega

lemma src_spec (h : T.ckSrc = true) : ∀ j < T.g, T.cd (T.sr j) = 1024 * j ∧
    T.cd (T.sr (T.g + j)) = 1024 * j + 1 := by
  simp only [ckSrc, Bool.and_eq_true, allB_iff, beq_iff, Nat.mul_eq, Nat.add_eq] at h
  exact h

end RegT

/-! ### Construction -/

/-- **The map exists** for every cycle of length `T.g`. -/
theorem exists_rmap {T : RegT} (hT : T.ok = true) (hcub : IsCubic G) (hL : 3 ≤ T.g)
    {c y : ZMod T.g → V} (hc : IsCycleMap G T.g c)
    (hy : ∀ k, G.Adj (c k) (y k) ∧ y k ≠ c (k + 1) ∧ y k ≠ c (k - 1)) (key : V → κ) :
    ∃ Φ : ℕ → V, RMap T G key Φ ∧ ∀ j < T.g, Φ (T.sr j) = c j ∧ Φ (T.sr (T.g + j)) = y j := by
  obtain ⟨Φ, hΦ, hs⟩ := exists_reg hcub hL hc hy key
  obtain ⟨h1, h2, h3, -⟩ := RegT.ok_iff.mp hT
  have hs3 := RegT.src_spec h3
  have hcode : ∀ x < T.K, intB T.g (T.cd x) = true ∧
      (∀ i < 3, nbB T.g (T.cd x) (T.cd (T.nb x i)) = true) ∧
      T.cd (T.nb x 0) ≠ T.cd (T.nb x 1) ∧ T.cd (T.nb x 0) ≠ T.cd (T.nb x 2) ∧
      T.cd (T.nb x 1) ≠ T.cd (T.nb x 2) ∧ (T.cd x % 1024 = 0 ∨
        (T.cd (T.nb x 1) = nb T.g (T.cd x) 1 ∧ T.cd (T.nb x 2) = nb T.g (T.cd x) 2)) := by
    intro x hx
    have := allB_iff.mp h2 x hx
    simp only [Bool.and_eq_true, allB_iff, RegT.nbeq_iff, Bool.or_eq_true, RegT.beq_iff] at this
    exact this
  refine ⟨fun x => Φ (T.cd x), ⟨?_, ?_, ?_⟩, fun j hj => ?_⟩
  · intro x i hx hi
    exact hΦ.adj_of (by
      have := (hcode x hx).2.1 i hi
      unfold adjB; rw [this]; rfl)
  · intro x i j hx hi hj e
    obtain ⟨-, h4, h5, h6, h7, -⟩ := hcode x hx
    by_contra hne
    refine hΦ.ne_of (h4 i hi) (h4 j hj) ?_ e
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals first | exact absurd rfl hne | assumption | exact Ne.symm (by assumption)
  · intro x hx h0
    obtain ⟨h4, -, -, -, -, h5 | ⟨h5, h6⟩⟩ := hcode x hx
    · exact absurd h5 h0
    · show key (Φ (T.cd (T.nb x 1))) ≤ key (Φ (T.cd (T.nb x 2)))
      rw [h5, h6]; exact hΦ.ord _ h4 h0
  · show Φ (T.cd (T.sr j)) = _ ∧ Φ (T.cd (T.sr (T.g + j))) = _
    rw [(hs3 j hj).1, (hs3 j hj).2]
    exact hs j

/-! ### Distances and representatives -/

lemma lo0_eq (g d : ℕ) : lo0 g d = min d (g - d) := by
  unfold lo0
  cases h : Nat.ble d (Nat.sub g d) with
  | true => rw [cond_true]; exact (min_eq_left (Nat.le_of_ble_eq_true h)).symm
  | false =>
    have : ¬ d ≤ g - d := fun h' => by
      rw [show Nat.ble d (Nat.sub g d) = true from Nat.ble_eq_true_of_le h'] at h
      exact absurd h (by decide)
    rw [cond_false, min_eq_right (by omega)]; rfl

/-- The least inner node with image `v`. -/
noncomputable def rep (K : ℕ) (Φ : ℕ → V) (v : V) : ℕ := sInf {x | x < K ∧ Φ x = v}

namespace RMap

variable {T : RegT} {key : V → κ} {Φ : ℕ → V} (m : RMap T G key Φ)
include m

lemma adj_of {a b : ℕ} (h : T.adB a b = true) : G.Adj (Φ a) (Φ b) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨hi, i, h3, rfl⟩ := RegT.nbB_iff.mp h; exact m.adj a i hi h3
  · obtain ⟨hi, i, h3, rfl⟩ := RegT.nbB_iff.mp h; exact (m.adj b i hi h3).symm

/-- Different neighbours of a node have different images. -/
lemma ne_of {v a b : ℕ} (ha : T.nbB v a = true) (hb : T.nbB v b = true) (hab : a ≠ b) :
    Φ a ≠ Φ b := by
  obtain ⟨hi, i, h3, rfl⟩ := RegT.nbB_iff.mp ha
  obtain ⟨-, j, hj, rfl⟩ := RegT.nbB_iff.mp hb
  exact fun e => hab (by rw [m.inj v i j hi h3 hj e])

/-- Every neighbour of the image of an inner node is the image of a neighbour. -/
lemma exists_nb (hcub : IsCubic G) {v : ℕ} (hv : v < T.K) {w : V} (hw : G.Adj (Φ v) w) :
    ∃ i < 3, Φ (T.nb v i) = w := by
  have hs : (range 3).image (fun i => Φ (T.nb v i)) = G.neighborFinset (Φ v) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      rw [mem_neighborFinset]
      exact m.adj v i hv (mem_range.mp hi)
    · rw [card_neighborFinset_eq_degree, hcub, card_image_of_injOn, card_range]
      intro i hi j hj e
      exact m.inj v i j hv (mem_range.mp hi) (mem_range.mp hj) e
  have := (mem_neighborFinset G (Φ v) w).mpr hw
  rw [← hs] at this
  obtain ⟨i, hi, rfl⟩ := mem_image.mp this
  exact ⟨i, mem_range.mp hi, rfl⟩

variable (hT : T.ok = true)
include hT

/-- Region distances are realised by non-backtracking walks. -/
theorem nbp : ∀ (d w z : ℕ), z < T.K → w < T.N → w ≠ z → T.rd w z = d →
    ∃ u, T.hopB w z u = true ∧ NBP G (Φ z) (Φ u) (Φ w) d := by
  obtain ⟨-, -, -, h4, -, -⟩ := RegT.ok_iff.mp hT
  have H : ∀ z < T.K, T.rd z z = 0 ∧ ∀ w < T.N, w ≠ z → ∃ u, T.hopB w z u = true := by
    intro z hz
    have := allB_iff.mp h4 z hz
    simp only [Bool.and_eq_true, RegT.beq_iff, allB_iff, Bool.or_eq_true] at this
    refine ⟨this.1, fun w hw hne => ?_⟩
    rcases this.2 w hw with h | h | h | h
    · exact absurd h hne
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  intro d
  induction d with
  | zero =>
    intro w z hz hw hne hd
    obtain ⟨u, hu⟩ := (H z hz).2 w hw hne
    simp only [RegT.hopB, Bool.and_eq_true, RegT.beq_iff] at hu
    omega
  | succ d ih =>
    intro w z hz hw hne hd
    obtain ⟨u, hu⟩ := (H z hz).2 w hw hne
    refine ⟨u, hu, ?_⟩
    simp only [RegT.hopB, Bool.and_eq_true, RegT.beq_iff, Bool.or_eq_true, RegT.nbeq_iff,
      Nat.succ_eq_add_one] at hu
    obtain ⟨h1, h2, h3⟩ := hu
    have huw : G.Adj (Φ u) (Φ w) := m.adj_of (by unfold RegT.adB; rw [h1]; rfl)
    by_cases huz : u = z
    · subst huz
      rw [(H u hz).1] at h2
      obtain rfl : d = 0 := by omega
      exact NBP.one huw
    · have hud : T.rd u z = d := by omega
      have huK : u < T.K := (RegT.nbB_iff.mp h1).1
      have h0 := (RegT.ok_iff.mp hT).1
      obtain ⟨u', hu', hp⟩ := ih u z hz (huK.trans_le (RegT.K_le_N h0)) huz hud
      simp only [RegT.hopB, Bool.and_eq_true, RegT.beq_iff, Nat.succ_eq_add_one] at hu'
      have h5 : T.nbB u u' = true := RegT.nbB_symm h0 hu'.1 huK
      have hne' : w ≠ u' := by rintro rfl; omega
      exact hp.step huw (m.ne_of h1 h5 hne')

variable {n : ℕ} (hg : Geo G n T.g T.d)
include hg

theorem dist_le {w z : ℕ} (hz : z < T.K) (hw : w < T.N) : G.dist (Φ w) (Φ z) ≤ T.rd w z := by
  by_cases hne : w = z
  · subst hne; rw [dist_self]; exact Nat.zero_le _
  · obtain ⟨u, -, hp⟩ := m.nbp hT _ w z hz hw hne rfl
    rw [dist_comm]; exact hg.nbp_le hp

theorem dist_ge {w z : ℕ} (hz : z < T.K) (hw : w < T.N) :
    lo0 T.g (T.rd w z) ≤ G.dist (Φ w) (Φ z) := by
  rw [lo0_eq]
  by_cases hne : w = z
  · subst hne
    have h0 : T.rd w w = 0 := by
      have := allB_iff.mp (RegT.ok_iff.mp hT).2.2.2.1 w hz
      simp only [Bool.and_eq_true, RegT.beq_iff] at this
      exact this.1
    rw [h0]; simp
  · obtain ⟨u, -, hp⟩ := m.nbp hT _ w z hz hw hne rfl
    rw [dist_comm]
    exact hg.nbp_ge hp

/-- **Separation.** Different nodes at region distance less than `g` have different images. -/
theorem sep {w z : ℕ} (hz : z < T.K) (hw : w < T.N) (hne : w ≠ z) (hd : T.rd w z < T.g) :
    Φ w ≠ Φ z := by
  intro e
  have h1 := m.dist_ge hT hg hz hw
  rw [e, dist_self, lo0_eq] at h1
  have h2 : T.rd w z ≠ 0 := by
    intro h0
    obtain ⟨u, hu, -⟩ := m.nbp hT _ w z hz hw hne rfl
    simp only [RegT.hopB, Bool.and_eq_true, RegT.beq_iff, Nat.succ_eq_add_one] at hu
    omega
  omega

/-- **Onto.** Every vertex is the image of an inner node. -/
theorem onto (v : V) : ∃ x < T.K, Φ x = v := by
  obtain ⟨-, -, h3, h4, h5, -⟩ := RegT.ok_iff.mp hT
  simp only [RegT.ckOnto, Bool.and_eq_true, allB_iff, RegT.beq_iff, Bool.or_eq_true, Nat.blt_eq,
    Nat.ble_eq, Nat.succ_eq_add_one] at h5
  obtain ⟨h0K, h5⟩ := h5
  have key : ∀ j ≤ T.d, ∀ v, G.dist (Φ 0) v = j → ∃ x < T.K, Φ x = v ∧ T.rd x 0 ≤ j := by
    intro j
    induction j with
    | zero =>
      intro _ v hv
      refine ⟨0, h0K, (hg.eq_of_dist hv).symm, ?_⟩
      have := allB_iff.mp h4 0 h0K
      simp only [Bool.and_eq_true, RegT.beq_iff] at this
      exact this.1.le
    | succ j ih =>
      intro hj v hv
      obtain ⟨b, hb, hd⟩ := hg.pred (s := Φ 0) (a := v) (by omega)
      obtain ⟨x, hx, rfl, hxd⟩ := ih (by omega) b (by omega)
      obtain ⟨i, hi, rfl⟩ := m.exists_nb hg.cubic hx hb.symm
      rcases h5 x hx with h | h
      · omega
      · have := h i hi
        exact ⟨_, this.1, rfl, by omega⟩
  obtain ⟨x, hx, hxv, -⟩ := key _ (hg.diam (Φ 0) v) v rfl
  exact ⟨x, hx, hxv⟩

lemma rep_spec (v : V) : rep T.K Φ v < T.K ∧ Φ (rep T.K Φ v) = v :=
  Nat.sInf_mem (s := {x | x < T.K ∧ Φ x = v}) (by
    obtain ⟨x, hx⟩ := m.onto hT hg v; exact ⟨x, hx⟩)

omit m hT hg in
lemma rep_le {x : ℕ} (hx : x < T.K) : rep T.K Φ (Φ x) ≤ x :=
  Nat.sInf_le (show x ∈ {y | y < T.K ∧ Φ y = Φ x} from ⟨hx, rfl⟩)

/-- Two representatives with one image are equal. -/
lemma rep_inj {x x' : ℕ} (h : rep T.K Φ (Φ x) = x) (h' : rep T.K Φ (Φ x') = x') (e : Φ x = Φ x') :
    x = x' := by rw [← h, ← h', e]

end RMap

end LeapsInBounds.Proofs.CubicRegD

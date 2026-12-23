module

public import LeapsInBounds.Proofs.CubicRegDPhi
import Mathlib.Tactic
/-!
# The region of a short cycle, 6: every graph satisfies the clause families

`val T G Φ`: the meaning of the variables. `Setup.inputs`: for the map `Φ` of the region of a cycle of
length `g` in a graph with `Geo G n g`, the valuation `val` satisfies all families of `Inputs`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegD

open SimpleGraph Finset SatKernel LeapsInBounds.Proofs.CubicLayers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {κ : Type*} [LinearOrder κ]

/-! ### Counting -/

lemma cntB_eq (f : ℕ → Bool) : ∀ n, cntB n f = #((range n).filter fun i => f i = true)
  | 0 => rfl
  | n + 1 => by
    have : cntB (n + 1) f = cond (f n) (cntB n f + 1) (cntB n f) := rfl
    have ih := cntB_eq f n
    rw [this, ih, range_add_one, filter_insert]
    cases h : f n with
    | true => rw [cond_true, if_pos rfl, card_insert_of_notMem (by simp)]
    | false => rw [cond_false, if_neg (by simp)]

/-- At most `3 · 2^t - 2` vertices lie within distance `t`. -/
lemma Geo.ball_le {n g₀ D₀ : ℕ} (h : Geo G n g₀ D₀) (s : V) (t : ℕ) :
    #(univ.filter fun v => G.dist s v ≤ t) + 2 ≤ 3 * 2 ^ t := by
  have h0 : A (G := G) s 0 = 1 := by simp [A, layer_zero h.conn]
  have h1 : A (G := G) s 1 = 3 := by
    have := A_succ h.cubic s 0
    rw [h0] at this
    have hg : g (G := G) s 0 = -1 := by
      rw [g, F_one h.conn s]
      simp [CubicLayers.F, CubicLayers.S, layer_zero h.conn, up_self, side_self h.conn]
    rw [hg] at this
    linarith
  have hA : ∀ i, A (G := G) s (i + 1) ≤ 3 * 2 ^ i := by
    intro i
    induction i with
    | zero => rw [h1]; norm_num
    | succ i ih =>
      have := A_succ h.cubic s (i + 1)
      have := g_nonneg h.conn s (show 1 ≤ i + 1 by omega)
      rw [pow_succ]; linarith
  have hB : ∀ t, (#(univ.filter fun v => G.dist s v ≤ t) : ℤ) + 2 ≤ 3 * 2 ^ t := by
    intro t
    induction t with
    | zero =>
      have : (univ.filter fun v => G.dist s v ≤ 0) = layer G s 0 := by
        ext v; simp [mem_layer]
      rw [this]; unfold A at h0; rw [h0]; norm_num
    | succ t ih =>
      have hu : (univ.filter fun v => G.dist s v ≤ t + 1) =
          (univ.filter fun v => G.dist s v ≤ t) ∪ layer G s (t + 1) := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_union, mem_layer]; omega
      have := card_union_le (univ.filter fun v => G.dist s v ≤ t) (layer G s (t + 1))
      rw [← hu] at this
      have h2 := hA t
      unfold A at h2
      rw [pow_succ]
      have : (#(univ.filter fun v => G.dist s v ≤ t + 1) : ℤ) ≤
        #(univ.filter fun v => G.dist s v ≤ t) + #(layer G s (t + 1)) := by exact_mod_cast this
      linarith
  exact_mod_cast hB t

/-! ### The valuation -/

/-- What `cnt s t` counts. -/
def ctP (T : RegT) (G : SimpleGraph V) (Φ : ℕ → V) (s t x : ℕ) : Prop :=
  (t = 0 ∧ rep T.K Φ (Φ x) ≠ x) ∨
    (t ≠ 0 ∧ fixB T s t x = false ∧ rep T.K Φ (Φ x) = x ∧ G.dist (Φ x) (Φ s) ≤ t)

open Classical in
/-- The meaning of the variables. -/
def val (T : RegT) (G : SimpleGraph V) (Φ : ℕ → V) : Var → Prop
  | .le a b f => G.dist (Φ a) (Φ b) ≤ f
  | .red x => rep T.K Φ (Φ x) ≠ x
  | .pt w z => rep T.K Φ (Φ w) = z ∧ z ≠ w ∧ (T.K ≤ w → rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0)
  | .cnt s t lo hi j => j ≤ #((Ico lo hi).filter (ctP T G Φ s t))
  | .eq x i => ∀ j < i, G.dist (Φ (T.sr j)) (Φ (T.nb x 1)) = G.dist (Φ (T.sr j)) (Φ (T.nb x 2))

/-- Truth of a literal. -/
def lit (W : Var → Prop) (q : Bool × Var) : Prop := if q.1 then W q.2 else ¬ W q.2

@[simp] lemma lit_true {W : Var → Prop} {v : Var} : lit W (true, v) ↔ W v := by simp [lit]
@[simp] lemma lit_false {W : Var → Prop} {v : Var} : lit W (false, v) ↔ ¬ W v := by simp [lit]

theorem refutes_of {W : Var → Prop} {l : List (Bool × Var)} (h : ∃ q ∈ l, lit W q) : Refutes W l := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    obtain ⟨b, v⟩ := q
    have hr : Refutes W ((b, v) :: l) = (Bool.rec (W v → Refutes W l) (¬ W v → Refutes W l) b : Prop) := rfl
    rw [hr]
    simp only [List.mem_cons, exists_eq_or_imp] at h
    cases b with
    | true =>
      intro hv
      rcases h with h | h
      · exact absurd (lit_true.mp h) hv
      · exact ih h
    | false =>
      intro hv
      rcases h with h | h
      · exact absurd hv (lit_false.mp h)
      · exact ih h

/-- Everything known about the map of the region. -/
structure Setup (T : RegT) (n : ℕ) (ex root : List (ℕ × ℕ)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (Φ : ℕ → V) : Prop where
  adj : ∀ x i, x < T.K → i < 3 → G.Adj (Φ x) (Φ (T.nb x i))
  inj : ∀ x i j, x < T.K → i < 3 → j < 3 → Φ (T.nb x i) = Φ (T.nb x j) → i = j
  ok : T.ok = true
  cand : T.ckCand = true
  geo : Geo G n T.g T.d
  lex : ∀ x < T.K, T.cd x % 1024 ≠ 0 → ∀ i < T.g,
    (∀ j < i, G.dist (Φ (T.sr j)) (Φ (T.nb x 1)) = G.dist (Φ (T.sr j)) (Φ (T.nb x 2))) →
    G.dist (Φ (T.sr i)) (Φ (T.nb x 1)) ≤ G.dist (Φ (T.sr i)) (Φ (T.nb x 2))
  ex : ∀ p ∈ ex, 4 < G.dist (Φ p.1) (Φ p.2)
  root : root ≠ [] → ∃ p ∈ root, G.dist (Φ p.1) (Φ p.2) ≤ 4

namespace Setup

variable {T : RegT} {n : ℕ} {ex root : List (ℕ × ℕ)} {Φ : ℕ → V} (S : Setup T n ex root G Φ)
include S

lemma map : RMap T G (fun _ : V => (0 : ℕ)) Φ := ⟨S.adj, S.inj, fun _ _ _ => le_rfl⟩

lemma ckNb : T.ckNb = true := (RegT.ok_iff.mp S.ok).1

lemma repK (v : V) : rep T.K Φ v < T.K ∧ Φ (rep T.K Φ v) = v := S.map.rep_spec S.ok S.geo v

/-- A node that is not its representative has a possible target. -/
lemma tg {w : ℕ} (hw : w < T.N) (h : rep T.K Φ (Φ w) ≠ w) : tgB T w (rep T.K Φ (Φ w)) = true := by
  obtain ⟨h1, h2⟩ := S.repK (Φ w)
  have h3 : rep T.K Φ (Φ w) < w := by
    rcases Nat.lt_or_ge w T.K with hK | hK
    · exact lt_of_le_of_ne (RMap.rep_le hK) h
    · omega
  simp only [tgB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
  refine ⟨h3, h1, ?_⟩
  by_contra hlt
  exact S.map.sep S.ok S.geo h1 hw h3.ne' (by omega) h2.symm

/-- An inner node outside the mask is not redundant. -/
lemma nored {x : ℕ} (hx : x < T.K) (h : cdB T x = false) : rep T.K Φ (Φ x) = x := by
  by_contra hne
  have h1 := S.cand
  simp only [RegT.ckCand, allB_iff, Bool.or_eq_true, Nat.blt_eq] at h1
  rcases h1 x hx with h2 | h2
  · unfold cdB at h; rw [h] at h2; exact absurd h2 (by decide)
  · have h3 := S.tg (hx.trans_le (RegT.K_le_N S.ckNb)) hne
    simp only [tgB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h3
    have := h2 _ h3.1
    omega

/-- Shorthand for the valuation. -/
local notation "W" => val T G Φ

omit S in
@[simp] lemma leV_iff {a b f : ℕ} : W (leV a b f) ↔ G.dist (Φ a) (Φ b) ≤ f := by
  unfold leV
  cases Nat.ble a b with
  | true => exact Iff.rfl
  | false => show G.dist (Φ b) (Φ a) ≤ f ↔ _; rw [SimpleGraph.dist_comm]

omit S in
lemma cnt_iff {s t lo hi j : ℕ} [DecidablePred (ctP T G Φ s t)] :
    W (.cnt s t lo hi j) ↔ j ≤ #((Ico lo hi).filter (ctP T G Φ s t)) := by
  simp only [val]
  congr!

/-! ### The families -/

lemma f_doml (a b f : ℕ) (h : and (Nat.blt a T.K) (and (Nat.blt b T.N) (Nat.blt f (lo0 T.g (T.rd b a)))) = true)
    (h1 : W (leV a b f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  have := S.map.dist_ge S.ok S.geo h.1 h.2.1
  rw [leV_iff, SimpleGraph.dist_comm] at h1
  omega

lemma f_domh (a b f : ℕ) (h : and (Nat.blt a T.K) (and (Nat.blt b T.N)
    (or (Nat.ble T.d f) (Nat.ble (T.rd b a) f))) = true) (h1 : ¬ W (leV a b f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true, Nat.ble_eq] at h
  have h2 := S.map.dist_le S.ok S.geo h.1 h.2.1
  have h3 := S.geo.diam (Φ b) (Φ a)
  rw [leV_iff, SimpleGraph.dist_comm] at h1
  omega

omit S in
lemma pairB_iff {l : List (ℕ × ℕ)} {a b : ℕ} : pairB l a b = true ↔ (a, b) ∈ l := by
  induction l with
  | nil => exact ⟨fun h => absurd (show false = true from h) (by decide), fun h => absurd h (by simp)⟩
  | cons p l ih =>
    have : pairB (p :: l) a b = ((Nat.beq p.1 a && Nat.beq p.2 b) || pairB l a b) := rfl
    rw [this, Bool.or_eq_true, ih, Bool.and_eq_true, RegT.beq_iff, RegT.beq_iff, List.mem_cons]
    refine or_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
    · obtain ⟨p1, p2⟩ := p; simp only at h; rw [h.1, h.2]
    · rw [← h]; exact ⟨rfl, rfl⟩

lemma f_excl (a b : ℕ) (h : pairB ex a b = true) (h1 : W (leV a b 4)) : False := by
  have := S.ex _ (pairB_iff.mp h)
  rw [leV_iff] at h1
  exact absurd h1 (not_le.mpr this)

lemma f_root (h : not root.isEmpty = true) : Refutes W (root.map fun p => (true, leV p.1 p.2 4)) := by
  obtain ⟨p, hp, h1⟩ := S.root (by rintro rfl; exact absurd h (by decide))
  exact refutes_of ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, lit_true.mpr (leV_iff.mpr h1)⟩

lemma f_mon (a b f : ℕ) (h1 : W (leV a b f)) (h2 : ¬ W (leV a b (Nat.succ f))) : False := by
  rw [leV_iff] at h1 h2; omega

lemma f_adj (a b e f : ℕ) (h : T.adB a b = true) (h1 : W (leV a e f)) (h2 : ¬ W (leV b e (Nat.succ f))) :
    False := by
  rw [leV_iff, SimpleGraph.dist_comm] at h1 h2
  have := S.geo.tri (Φ e) (S.map.adj_of h)
  omega

lemma f_nbr (a b₁ b₂ b₃ e f : ℕ) (h : and (Nat.blt a T.K) (and (Nat.beq (T.nb a 0) b₁)
    (and (Nat.beq (T.nb a 1) b₂) (Nat.beq (T.nb a 2) b₃))) = true) (h1 : W (leV a e (Nat.succ f)))
    (h2 : ¬ W (leV a e 0)) (h3 : ¬ W (leV b₁ e f)) (h4 : ¬ W (leV b₂ e f)) (h5 : ¬ W (leV b₃ e f)) :
    False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, RegT.beq_iff] at h
  obtain ⟨ha, rfl, rfl, rfl⟩ := h
  rw [leV_iff, SimpleGraph.dist_comm] at h1 h2 h3 h4 h5
  obtain ⟨b, hb, hd⟩ := S.geo.pred (s := Φ e) (a := Φ a) (by omega)
  obtain ⟨i, hi, rfl⟩ := S.map.exists_nb S.geo.cubic ha hb
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals omega

omit S in
lemma adB_of {a b : ℕ} (h : T.nbB a b = true) : T.adB a b = true := by
  unfold RegT.adB; rw [h]; rfl

lemma f_uniq (a b₁ b₂ e f : ℕ) (h : and (T.nbB a b₁) (and (T.nbB a b₂) (and (not (Nat.beq b₁ b₂))
    (Nat.blt (Nat.mul 2 (Nat.succ f)) T.g))) = true) (c1 : W (leV b₁ e f)) (c2 : W (leV b₂ e f))
    (c3 : ¬ W (leV a e f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, RegT.nbeq_iff, Nat.mul_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [leV_iff, SimpleGraph.dist_comm] at c1 c2 c3
  have a1 := S.map.adj_of (adB_of h1)
  have a2 := S.map.adj_of (adB_of h2)
  have t1 := S.geo.tri (Φ e) a1
  have t2 := S.geo.tri (Φ e) a2
  have := S.geo.n3 (Φ e) _ _ _ a1 a2 (S.map.ne_of h1 h2 h3) (by omega) (by omega)
  omega

lemma f_flat (a b e f : ℕ) (h : and (T.adB a b) (Nat.blt (Nat.succ (Nat.mul 2 (Nat.succ f))) T.g) = true)
    (c1 : W (leV a e (Nat.succ f))) (c2 : W (leV b e (Nat.succ f))) (c3 : ¬ W (leV a e f))
    (c4 : ¬ W (leV b e f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq] at h
  rw [leV_iff, SimpleGraph.dist_comm] at c1 c2 c3 c4
  have := S.geo.nf (Φ e) _ _ (S.map.adj_of h.1) (by omega)
  omega

lemma f_nored (x : ℕ) (h : and (Nat.blt x T.K) (not (cdB T x)) = true) (h1 : W (.red x)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  exact h1 (S.nored h.1 h.2)

omit S in
lemma f_lfb (x s t lo hi : ℕ) (h : and (Nat.blt 0 t) (and (not (fixB T s t x))
    (and (Nat.ble lo x) (Nat.blt x hi))) = true) (h1 : ¬ W (.red x)) (h2 : W (leV x s t))
    (h3 : ¬ W (.cnt s t lo hi 1)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', Nat.ble_eq] at h
  obtain ⟨ht, hf, hl, hh⟩ := h
  rw [leV_iff] at h2
  apply h3
  rw [cnt_iff]
  refine card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, hh⟩, Or.inr ⟨by omega, hf, not_not.mp h1, h2⟩⟩⟩

omit S in
lemma f_lfr (x lo hi : ℕ) (h : and (Nat.ble lo x) (Nat.blt x hi) = true) (h1 : W (.red x))
    (h3 : ¬ W (.cnt 0 0 lo hi 1)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  apply h3
  rw [cnt_iff]
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_Ico.mpr h, Or.inl ⟨rfl, h1⟩⟩⟩

omit S in
lemma f_wid (s t lo hi lo' hi' j : ℕ) (h : and (Nat.ble lo' lo) (Nat.ble hi hi') = true)
    (h1 : W (.cnt s t lo hi j)) (h2 : ¬ W (.cnt s t lo' hi' j)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rw [cnt_iff] at h1 h2
  exact h2 (h1.trans (card_le_card (filter_subset_filter _ (Ico_subset_Ico h.1 h.2))))

omit S in
lemma f_sum (s t lo mid hi i j k : ℕ) (h : and (Nat.ble lo mid) (and (Nat.ble mid hi)
    (Nat.ble k (Nat.add i j))) = true) (h1 : W (.cnt s t lo mid i)) (h2 : W (.cnt s t mid hi j))
    (h3 : ¬ W (.cnt s t lo hi k)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [cnt_iff] at h1 h2 h3
  have hu : (Ico lo hi).filter (ctP T G Φ s t) =
      (Ico lo mid).filter (ctP T G Φ s t) ∪ (Ico mid hi).filter (ctP T G Φ s t) := by
    rw [← filter_union, Ico_union_Ico_eq_Ico h.1 h.2.1]
  have := card_union_of_disjoint (disjoint_filter_filter (p := ctP T G Φ s t) (q := ctP T G Φ s t)
    (Ico_disjoint_Ico_consecutive lo mid hi))
  rw [hu, this] at h3
  omega

/-- Different nodes that are their own representatives have different images. -/
lemma injOn : Set.InjOn Φ {x | rep T.K Φ (Φ x) = x} := fun x hx x' hx' e => by
  rw [← show rep T.K Φ (Φ x) = x from hx, ← show rep T.K Φ (Φ x') = x' from hx', e]

lemma f_totb (s t m : ℕ) (h : and (Nat.blt 0 t) (and (Nat.blt s T.K) (Nat.ble (Nat.mul 3 (Nat.pow 2 t))
    (Nat.succ (Nat.add m (cntB T.K (fixB T s t)))))) = true) (h1 : W (.cnt s t 0 T.K m)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, Nat.pow_eq, Nat.add_eq,
    Nat.succ_eq_add_one] at h
  obtain ⟨ht, hs, h⟩ := h
  have h1' : m ≤ #((Ico 0 T.K).filter (ctP T G Φ s t)) := cnt_iff.mp h1
  rw [cntB_eq] at h
  set A := (Ico 0 T.K).filter (ctP T G Φ s t)
  set B := (range T.K).filter fun x => fixB T s t x = true
  have hA : ∀ x ∈ A, fixB T s t x = false ∧ rep T.K Φ (Φ x) = x ∧ G.dist (Φ x) (Φ s) ≤ t := by
    intro x hx
    rcases (mem_filter.mp hx).2 with h2 | h2
    · omega
    · exact h2.2
  have hB : ∀ x ∈ B, fixB T s t x = true ∧ rep T.K Φ (Φ x) = x ∧ G.dist (Φ x) (Φ s) ≤ t := by
    intro x hx
    obtain ⟨h2, h3⟩ := mem_filter.mp hx
    have h4 := h3
    simp only [fixB, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h4
    exact ⟨h3, S.nored (mem_range.mp h2) h4.1, (S.map.dist_le S.ok S.geo hs
      ((mem_range.mp h2).trans_le (RegT.K_le_N S.ckNb))).trans h4.2⟩
  have hd : Disjoint A B := disjoint_left.mpr fun x hx hx' => by
    have h2 := (hB x hx').1
    rw [(hA x hx).1] at h2; exact absurd h2 (by decide)
  have hc := card_union_of_disjoint hd
  have hi : #((A ∪ B).image Φ) = #(A ∪ B) := card_image_of_injOn (S.injOn.mono fun x hx => by
    rcases mem_union.mp hx with h2 | h2
    · exact (hA x h2).2.1
    · exact (hB x h2).2.1)
  have hsub : (A ∪ B).image Φ ⊆ univ.filter fun v => G.dist (Φ s) v ≤ t := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    rw [mem_filter, SimpleGraph.dist_comm]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with h2 | h2
    · exact (hA x h2).2.2
    · exact (hB x h2).2.2
  have := card_le_card hsub
  have := S.geo.ball_le (Φ s) t
  omega

lemma f_totr (m : ℕ) (h : Nat.blt T.K (Nat.add m n) = true) (h1 : W (.cnt 0 0 0 T.K m)) : False := by
  classical
  simp only [Nat.blt_eq, Nat.add_eq] at h
  have h1' : m ≤ #((Ico 0 T.K).filter (ctP T G Φ 0 0)) := cnt_iff.mp h1
  have h2 : (Ico 0 T.K).filter (ctP T G Φ 0 0) = (range T.K).filter fun x => ¬ rep T.K Φ (Φ x) = x := by
    rw [range_eq_Ico]
    refine filter_congr fun x _ => ⟨fun h => ?_, fun h => Or.inl ⟨rfl, h⟩⟩
    rcases h with h | h
    · exact h.2
    · exact absurd rfl h.1
  rw [h2] at h1'
  have h3 := card_filter_add_card_filter_not (s := range T.K) (fun x => rep T.K Φ (Φ x) = x)
  rw [card_range] at h3
  have h4 : Fintype.card V ≤ #((range T.K).filter fun x => rep T.K Φ (Φ x) = x) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun v => rep T.K Φ v) (fun v _ => ?_) (fun v _ v' _ e => ?_)
    · obtain ⟨h5, h6⟩ := S.repK v
      simp only [coe_filter, Set.mem_setOf_eq, mem_range]
      exact ⟨h5, by rw [h6]⟩
    · rw [← (S.repK v).2, ← (S.repK v').2]; exact congrArg Φ e
  rw [S.geo.card] at h4
  omega

omit S in
lemma ptl_mem {w z : ℕ} (h : tgB T w z = true) : ∀ (n : ℕ) (a : List (Bool × Var)), z < n ∨
    (true, Var.pt w z) ∈ a → (true, Var.pt w z) ∈ ptl T w n a := by
  intro n
  induction n with
  | zero =>
    intro a ha
    rcases ha with ha | ha
    · omega
    · exact ha
  | succ n ih =>
    intro a ha
    have : ptl T w (n + 1) a = ptl T w n (cond (tgB T w n) ((true, .pt w n) :: a) a) := rfl
    rw [this]
    apply ih
    rcases ha with ha | ha
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h1 | rfl
      · exact Or.inl h1
      · rw [h]; exact Or.inr List.mem_cons_self
    · right
      cases tgB T w n with
      | true => exact List.mem_cons_of_mem _ ha
      | false => exact ha

/-- The pointer of a node that is not its representative. -/
lemma pt_mem {w : ℕ} (hw : w < T.N) (h : rep T.K Φ (Φ w) ≠ w)
    (h2 : T.K ≤ w → rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0) :
    ∃ q ∈ ptl T w T.K [], lit W q :=
  ⟨_, ptl_mem (S.tg hw h) T.K [] (Or.inl (S.repK _).1), lit_true.mpr ⟨rfl, h, h2⟩⟩

lemma f_ptc (w : ℕ) (h : Nat.blt w T.K = true) : Refutes W ((false, .red w) :: ptl T w T.K []) := by
  have hw := Nat.blt_eq.mp h
  apply refutes_of
  by_cases h1 : rep T.K Φ (Φ w) = w
  · exact ⟨_, List.mem_cons_self, lit_false.mpr (not_not.mpr h1)⟩
  · obtain ⟨q, hq, h2⟩ := S.pt_mem (hw.trans_le (RegT.K_le_N S.ckNb)) h1 (fun h => by omega)
    exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩

lemma f_ptlf (w : ℕ) (h : and (Nat.ble T.K w) (Nat.blt w T.N) = true) :
    Refutes W ((true, .red (T.nb w 0)) :: ptl T w T.K []) := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  apply refutes_of
  by_cases h1 : rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0
  · obtain ⟨q, hq, h2⟩ := S.pt_mem h.2 (by have := (S.repK (Φ w)).1; omega) (fun _ => h1)
    exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩
  · exact ⟨_, List.mem_cons_self, lit_true.mpr h1⟩

omit S in
lemma f_rdc (w z : ℕ) (h1 : W (.pt w z)) (h2 : ¬ W (.red w)) : False :=
  h1.2.1 (h1.1.symm.trans (not_not.mp h2))

omit S in
lemma f_rdl (w z p : ℕ) (h : and (Nat.ble T.K w) (Nat.beq (T.nb w 0) p) = true) (h1 : W (.pt w z))
    (h2 : W (.red p)) : False := by
  simp only [Bool.and_eq_true, Nat.ble_eq, RegT.beq_iff] at h
  obtain ⟨h3, rfl⟩ := h
  exact h2 (h1.2.2 h3)

/-- The target of a pointer has the same image and is its own representative. -/
lemma pt_spec {w z : ℕ} (h : W (.pt w z)) : z < T.K ∧ Φ z = Φ w ∧ rep T.K Φ (Φ z) = z ∧ z ≠ w := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨h3, h4⟩ := S.repK (Φ w)
  rw [h1] at h3 h4
  exact ⟨h3, h4, by rw [h4, h1], h2⟩

lemma f_rep (w z : ℕ) (h1 : W (.pt w z)) (h2 : W (.red z)) : False := h2 (S.pt_spec h1).2.2.1

lemma f_cpu (w z s f : ℕ) (h1 : W (.pt w z)) (h2 : W (leV w s f)) (h3 : ¬ W (leV z s f)) : False := by
  rw [leV_iff] at h2 h3
  rw [(S.pt_spec h1).2.1] at h3
  exact h3 h2

lemma f_cpd (w z s f : ℕ) (h1 : W (.pt w z)) (h2 : W (leV z s f)) (h3 : ¬ W (leV w s f)) : False := by
  rw [leV_iff] at h2 h3
  rw [(S.pt_spec h1).2.1] at h2
  exact h3 h2

omit S in
lemma f_one (w z₁ z₂ : ℕ) (h : not (Nat.beq z₁ z₂) = true) (h1 : W (.pt w z₁)) (h2 : W (.pt w z₂)) :
    False := RegT.nbeq_iff.mp h (h1.1.symm.trans h2.1)

lemma f_sib (x w₁ w₂ z : ℕ) (h : and (not (Nat.beq w₁ w₂)) (and (T.nbB x w₁) (T.nbB x w₂)) = true)
    (h1 : W (.pt w₁ z)) (h2 : W (.pt w₂ z)) : False := by
  simp only [Bool.and_eq_true, RegT.nbeq_iff] at h
  exact S.map.ne_of h.2.1 h.2.2 h.1 ((S.pt_spec h1).2.1.symm.trans (S.pt_spec h2).2.1)

omit S in
lemma f_eq0 (x : ℕ) (h : ¬ W (.eq x 0)) : False := h fun j hj => absurd hj (Nat.not_lt_zero j)

lemma lex_aux {x w₁ w₂ c i : ℕ} (h : and (kidB T x w₁ w₂) (cycB T i c) = true) (h1 : W (.eq x i)) :
    T.nb x 1 = w₁ ∧ T.nb x 2 = w₂ ∧ T.sr i = c ∧ G.dist (Φ w₁) (Φ c) ≤ G.dist (Φ w₂) (Φ c) := by
  simp only [kidB, cycB, Bool.and_eq_true, Nat.blt_eq, RegT.nbeq_iff, RegT.beq_iff] at h
  obtain ⟨⟨hx, h0, rfl, rfl⟩, hi, rfl⟩ := h
  have := S.lex x hx h0 i hi h1
  rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := Φ (T.nb x 2))]
  exact ⟨rfl, rfl, rfl, this⟩

lemma f_lexa (x w₁ w₂ c i f : ℕ) (h : and (kidB T x w₁ w₂) (cycB T i c) = true) (h1 : W (.eq x i))
    (h2 : W (leV w₂ c f)) (h3 : ¬ W (leV w₁ c f)) : False := by
  obtain ⟨-, -, -, h4⟩ := S.lex_aux h h1
  rw [leV_iff] at h2 h3
  exact h3 (h4.trans h2)

lemma f_lexb (x w₁ w₂ c i f : ℕ) (h : and (kidB T x w₁ w₂) (cycB T i c) = true) (h1 : W (.eq x i))
    (h2 : W (leV w₂ c (Nat.succ f))) (h3 : ¬ W (leV w₁ c f)) (h5 : ¬ W (.eq x (Nat.succ i))) : False := by
  obtain ⟨rfl, rfl, rfl, h4⟩ := S.lex_aux h h1
  rw [leV_iff] at h2 h3
  apply h5
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h6 | rfl
  · exact h1 j h6
  · rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (v := Φ (T.nb x 2))]
    omega

omit S in
lemma pt1_mem {w z : ℕ} {a : List (Bool × Var)} (h : tgB T w z = true) : (true, Var.pt w z) ∈ pt1 T w z a := by
  unfold pt1; rw [h]; exact List.mem_cons_self

omit S in
lemma pt1_mem' {w z : ℕ} {a : List (Bool × Var)} {q : Bool × Var} (h : q ∈ a) : q ∈ pt1 T w z a := by
  unfold pt1
  cases tgB T w z with
  | true => exact List.mem_cons_of_mem _ h
  | false => exact h

lemma f_sees (w z : ℕ) (h : and (Nat.blt 0 w) (Nat.blt w T.N) = true) : Refutes W ((false, .pt w z) ::
    (true, .red (T.nb w 0)) :: pt1 T (T.nb z 0) (T.nb w 0) (pt1 T (T.nb z 1) (T.nb w 0)
      (pt1 T (T.nb z 2) (T.nb w 0) []))) := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  apply refutes_of
  by_cases h1 : W (.pt w z)
  swap
  · exact ⟨_, List.mem_cons_self, lit_false.mpr h1⟩
  by_cases h2 : rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0
  swap
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, lit_true.mpr h2⟩
  obtain ⟨hz, he, hzr, hzw⟩ := S.pt_spec h1
  -- the parent of `w`
  have hp : T.nbB (T.nb w 0) w = true := by
    have h3 := (RegT.ok_iff.mp S.ok).2.2.2.2.2
    simp only [RegT.ckLeaf, allB_iff, Bool.or_eq_true, Bool.and_eq_true, RegT.beq_iff] at h3
    rcases h3 w h.2 with h4 | h4
    · omega
    · exact h4.1
  have hpK := (RegT.nbB_iff.mp hp).1
  have hadj : G.Adj (Φ z) (Φ (T.nb w 0)) := by rw [he]; exact (S.map.adj_of (adB_of hp)).symm
  obtain ⟨i, hi, hu⟩ := S.map.exists_nb S.geo.cubic hz hadj
  have hzu : T.nbB z (T.nb z i) = true := RegT.nbB_iff.mpr ⟨hz, i, hi, rfl⟩
  have huN : T.nb z i < T.N := RegT.nb_lt_N S.ckNb hz hi
  have hne : T.nb z i ≠ T.nb w 0 := by
    intro e
    rw [e] at hzu
    exact S.map.ne_of (RegT.nbB_symm S.ckNb hzu hpK) hp hzw he
  have hr : rep T.K Φ (Φ (T.nb z i)) = T.nb w 0 := by rw [hu, h2]
  have hpt : W (.pt (T.nb z i) (T.nb w 0)) := ⟨hr, hne.symm, fun hK => by
    rw [RegT.nb_leaf S.ckNb hzu hK, hzr]⟩
  have htg : tgB T (T.nb z i) (T.nb w 0) = true := by
    have := S.tg huN (by rw [hr]; exact hne.symm)
    rwa [hr] at this
  refine ⟨(true, .pt (T.nb z i) (T.nb w 0)), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_),
    lit_true.mpr hpt⟩
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact pt1_mem htg
  · exact pt1_mem' (pt1_mem htg)
  · exact pt1_mem' (pt1_mem' (pt1_mem htg))

/-- **Every graph satisfies the clause families.** -/
theorem inputs : Inputs T n ex root W where
  doml := S.f_doml
  domh := S.f_domh
  excl := S.f_excl
  root := S.f_root
  mon := S.f_mon
  adj := S.f_adj
  nbr := S.f_nbr
  uniq := S.f_uniq
  flat := S.f_flat
  nored := S.f_nored
  lfb := f_lfb
  lfr := f_lfr
  wid := f_wid
  sum := f_sum
  totb := S.f_totb
  totr := S.f_totr
  ptc := S.f_ptc
  ptlf := S.f_ptlf
  rdc := fun w z _ => f_rdc w z
  rdl := f_rdl
  rep := S.f_rep
  cpu := S.f_cpu
  cpd := S.f_cpd
  sees := S.f_sees
  one := f_one
  sib := S.f_sib
  eq0 := f_eq0
  lexa := S.f_lexa
  lexb := S.f_lexb

end Setup

end LeapsInBounds.Proofs.CubicRegD

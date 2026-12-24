module

public import LeapsInBounds.Proofs.CubicRegionXLayer
public import LeapsInBounds.Proofs.CubicRegionXDefs
import Mathlib.Tactic

/-!
# The region of a short cycle: every graph satisfies the extended clause families

`valX T G ks Φ`: the meaning of the variables. `SetupX.inputs`: for the map `Φ` of the region of a cycle of
length `g` in a graph with `Geo G n g`, whose children are ordered by the keys `ks`, and in which no labelled
cycle of length `g` has a property of `gx`, the valuation `valX` satisfies all families of `InputsX`.
The families that are also in `Inputs` have the proofs of `CubicRegionVal`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LeapsInBounds.Proofs.CubicRegion

open SimpleGraph Finset SatKernel LeapsInBounds.Proofs.CubicLayers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {κ : Type*} [LinearOrder κ]

/-! ### The valuation -/

/-- What `xc s f l` counts. -/
def xP (T : RegT) (G : SimpleGraph V) (Φ : ℕ → V) (s f l i : ℕ) : Prop :=
  i / 2 < T.K ∧ rep T.K Φ (Φ (i / 2)) = i / 2 ∧ f ≤ G.dist (Φ (i / 2)) (Φ s) ∧
    (l = 0 ∨ G.dist (Φ (i / 2)) (Φ s) = l) ∧
    i % 2 + 2 ≤ #((range 3).filter fun k => G.dist (Φ (T.nb (i / 2) k)) (Φ s) ≤ f)

open Classical in
/-- The meaning of the variables. -/
def valX (T : RegT) (G : SimpleGraph V) (ks : List ℕ) (Φ : ℕ → V) : VarX → Prop
  | .le a b f => G.dist (Φ a) (Φ b) ≤ f
  | .red x => rep T.K Φ (Φ x) ≠ x
  | .pt w z => rep T.K Φ (Φ w) = z ∧ z ≠ w ∧ (T.K ≤ w → rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0)
  | .cnt s t lo hi j => j ≤ #((Ico lo hi).filter (ctP T G Φ s t))
  | .ek x i => ∀ j < i, ∀ c : ℕ, ks[j]? = some c → G.dist (Φ c) (Φ (T.nb x 1)) = G.dist (Φ c) (Φ (T.nb x 2))
  | .xc s f l lo hi j => j ≤ #((Ico lo hi).filter (xP T G Φ s f l))

/-- Truth of a literal. -/
def litX (W : VarX → Prop) (q : Bool × VarX) : Prop := if q.1 then W q.2 else ¬ W q.2

@[simp] lemma litX_true {W : VarX → Prop} {v : VarX} : litX W (true, v) ↔ W v := by simp [litX]
@[simp] lemma litX_false {W : VarX → Prop} {v : VarX} : litX W (false, v) ↔ ¬ W v := by simp [litX]

theorem refutes_ofX {W : VarX → Prop} {l : List (Bool × VarX)} (h : ∃ q ∈ l, litX W q) : Refutes W l := by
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
      · exact absurd (litX_true.mp h) hv
      · exact ih h
    | false =>
      intro hv
      rcases h with h | h
      · exact absurd hv (litX_false.mp h)
      · exact ih h

/-- Everything known about the map of the region. -/
structure SetupX (T : RegT) (n : ℕ) (ks gx : List ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (Φ : ℕ → V) : Prop where
  adj : ∀ x i, x < T.K → i < 3 → G.Adj (Φ x) (Φ (T.nb x i))
  inj : ∀ x i j, x < T.K → i < 3 → j < 3 → Φ (T.nb x i) = Φ (T.nb x j) → i = j
  ok : T.ok = true
  cand : T.ckCand = true
  geo : Geo G n T.g
  lex : ∀ x < T.K, T.cd x % 64 ≠ 0 → ∀ (i c : ℕ), ks[i]? = some c →
    (∀ j < i, ∀ c' : ℕ, ks[j]? = some c' → G.dist (Φ c') (Φ (T.nb x 1)) = G.dist (Φ c') (Φ (T.nb x 2))) →
    G.dist (Φ c) (Φ (T.nb x 1)) ≤ G.dist (Φ c) (Φ (T.nb x 2))
  gx : ∀ j l k f, j < T.g → l ≤ 1 → k < 16 → memB gx (pk j l k f) = true → ∀ c y : ZMod T.g → V, Lab G c y →
    ∀ v, Lv G (c (j : ℕ)) (y (j : ℕ)) (k + 1) v → ¬ G.dist (if l = 0 then c 0 else y 0) v ≤ f

namespace SetupX

variable {T : RegT} {n : ℕ} {ks gx : List ℕ} {Φ : ℕ → V} (S : SetupX T n ks gx G Φ)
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
local notation "W" => valX T G ks Φ

omit S in
@[simp] lemma leX_iff {a b f : ℕ} : W (leX a b f) ↔ G.dist (Φ a) (Φ b) ≤ f := by
  unfold leX
  cases Nat.ble a b with
  | true => exact Iff.rfl
  | false => show G.dist (Φ b) (Φ a) ≤ f ↔ _; rw [SimpleGraph.dist_comm]

omit S in
lemma cnt_iff {s t lo hi j : ℕ} [DecidablePred (ctP T G Φ s t)] :
    W (.cnt s t lo hi j) ↔ j ≤ #((Ico lo hi).filter (ctP T G Φ s t)) := by
  simp only [valX]
  congr!

/-! ### The families -/

lemma f_doml (a b f : ℕ) (h : and (Nat.blt a T.K) (and (Nat.blt b T.N) (Nat.blt f (lo0 T.g (T.rd b a)))) = true)
    (h1 : W (leX a b f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  have := S.map.dist_ge S.ok S.geo h.1 h.2.1
  rw [leX_iff, SimpleGraph.dist_comm] at h1
  omega

lemma f_domh (a b f : ℕ) (h : and (Nat.blt a T.K) (and (Nat.blt b T.N)
    (or (Nat.ble 5 f) (Nat.ble (T.rd b a) f))) = true) (h1 : ¬ W (leX a b f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true, Nat.ble_eq] at h
  have h2 := S.map.dist_le S.ok S.geo h.1 h.2.1
  have h3 := S.geo.diam (Φ b) (Φ a)
  rw [leX_iff, SimpleGraph.dist_comm] at h1
  omega

lemma f_mon (a b f : ℕ) (h1 : W (leX a b f)) (h2 : ¬ W (leX a b (Nat.succ f))) : False := by
  rw [leX_iff] at h1 h2; omega

lemma f_adj (a b e f : ℕ) (h : T.adB a b = true) (h1 : W (leX a e f)) (h2 : ¬ W (leX b e (Nat.succ f))) :
    False := by
  rw [leX_iff, SimpleGraph.dist_comm] at h1 h2
  have := S.geo.tri (Φ e) (S.map.adj_of h)
  omega

lemma f_nbr (a b₁ b₂ b₃ e f : ℕ) (h : and (Nat.blt a T.K) (and (Nat.beq (T.nb a 0) b₁)
    (and (Nat.beq (T.nb a 1) b₂) (Nat.beq (T.nb a 2) b₃))) = true) (h1 : W (leX a e (Nat.succ f)))
    (h2 : ¬ W (leX a e 0)) (h3 : ¬ W (leX b₁ e f)) (h4 : ¬ W (leX b₂ e f)) (h5 : ¬ W (leX b₃ e f)) :
    False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, RegT.beq_iff] at h
  obtain ⟨ha, rfl, rfl, rfl⟩ := h
  rw [leX_iff, SimpleGraph.dist_comm] at h1 h2 h3 h4 h5
  obtain ⟨b, hb, hd⟩ := S.geo.pred (s := Φ e) (a := Φ a) (by omega)
  obtain ⟨i, hi, rfl⟩ := S.map.exists_nb S.geo.cubic ha hb
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals omega

omit S in
lemma adB_of {a b : ℕ} (h : T.nbB a b = true) : T.adB a b = true := by
  unfold RegT.adB; rw [h]; rfl

lemma f_uniq (a b₁ b₂ e f : ℕ) (h : and (T.nbB a b₁) (and (T.nbB a b₂) (and (not (Nat.beq b₁ b₂))
    (Nat.blt (Nat.mul 2 (Nat.succ f)) T.g))) = true) (c1 : W (leX b₁ e f)) (c2 : W (leX b₂ e f))
    (c3 : ¬ W (leX a e f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, RegT.nbeq_iff, Nat.mul_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [leX_iff, SimpleGraph.dist_comm] at c1 c2 c3
  have a1 := S.map.adj_of (adB_of h1)
  have a2 := S.map.adj_of (adB_of h2)
  have t1 := S.geo.tri (Φ e) a1
  have t2 := S.geo.tri (Φ e) a2
  have := S.geo.n3 (Φ e) _ _ _ a1 a2 (S.map.ne_of h1 h2 h3) (by omega) (by omega)
  omega

lemma f_flat (a b e f : ℕ) (h : and (T.adB a b) (Nat.blt (Nat.succ (Nat.mul 2 (Nat.succ f))) T.g) = true)
    (c1 : W (leX a e (Nat.succ f))) (c2 : W (leX b e (Nat.succ f))) (c3 : ¬ W (leX a e f))
    (c4 : ¬ W (leX b e f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq] at h
  rw [leX_iff, SimpleGraph.dist_comm] at c1 c2 c3 c4
  have := S.geo.nf (Φ e) _ _ (S.map.adj_of h.1) (by omega)
  omega

lemma f_nored (x : ℕ) (h : and (Nat.blt x T.K) (not (cdB T x)) = true) (h1 : W (.red x)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  exact h1 (S.nored h.1 h.2)

omit S in
lemma f_lfb (x s t lo hi : ℕ) (h : and (Nat.blt 0 t) (and (not (fixB T s t x))
    (and (Nat.ble lo x) (Nat.blt x hi))) = true) (h1 : ¬ W (.red x)) (h2 : W (leX x s t))
    (h3 : ¬ W (.cnt s t lo hi 1)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', Nat.ble_eq] at h
  obtain ⟨ht, hf, hl, hh⟩ := h
  rw [leX_iff] at h2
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
lemma ptl_mem {w z : ℕ} (h : tgB T w z = true) : ∀ (n : ℕ) (a : List (Bool × VarX)), z < n ∨
    (true, VarX.pt w z) ∈ a → (true, VarX.pt w z) ∈ ptlX T w n a := by
  intro n
  induction n with
  | zero =>
    intro a ha
    rcases ha with ha | ha
    · omega
    · exact ha
  | succ n ih =>
    intro a ha
    have : ptlX T w (n + 1) a = ptlX T w n (cond (tgB T w n) ((true, .pt w n) :: a) a) := rfl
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
    ∃ q ∈ ptlX T w T.K [], litX W q :=
  ⟨_, ptl_mem (S.tg hw h) T.K [] (Or.inl (S.repK _).1), litX_true.mpr ⟨rfl, h, h2⟩⟩

lemma f_ptc (w : ℕ) (h : Nat.blt w T.K = true) : Refutes W ((false, .red w) :: ptlX T w T.K []) := by
  have hw := Nat.blt_eq.mp h
  apply refutes_ofX
  by_cases h1 : rep T.K Φ (Φ w) = w
  · exact ⟨_, List.mem_cons_self, litX_false.mpr (not_not.mpr h1)⟩
  · obtain ⟨q, hq, h2⟩ := S.pt_mem (hw.trans_le (RegT.K_le_N S.ckNb)) h1 (fun h => by omega)
    exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩

lemma f_ptlf (w : ℕ) (h : and (Nat.ble T.K w) (Nat.blt w T.N) = true) :
    Refutes W ((true, .red (T.nb w 0)) :: ptlX T w T.K []) := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  apply refutes_ofX
  by_cases h1 : rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0
  · obtain ⟨q, hq, h2⟩ := S.pt_mem h.2 (by have := (S.repK (Φ w)).1; omega) (fun _ => h1)
    exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩
  · exact ⟨_, List.mem_cons_self, litX_true.mpr h1⟩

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

lemma f_cpu (w z s f : ℕ) (h1 : W (.pt w z)) (h2 : W (leX w s f)) (h3 : ¬ W (leX z s f)) : False := by
  rw [leX_iff] at h2 h3
  rw [(S.pt_spec h1).2.1] at h3
  exact h3 h2

lemma f_cpd (w z s f : ℕ) (h1 : W (.pt w z)) (h2 : W (leX z s f)) (h3 : ¬ W (leX w s f)) : False := by
  rw [leX_iff] at h2 h3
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
lemma pt1_mem {w z : ℕ} {a : List (Bool × VarX)} (h : tgB T w z = true) : (true, VarX.pt w z) ∈ pt1X T w z a := by
  unfold pt1X; rw [h]; exact List.mem_cons_self

omit S in
lemma pt1_mem' {w z : ℕ} {a : List (Bool × VarX)} {q : Bool × VarX} (h : q ∈ a) : q ∈ pt1X T w z a := by
  unfold pt1X
  cases tgB T w z with
  | true => exact List.mem_cons_of_mem _ h
  | false => exact h

lemma f_sees (w z : ℕ) (h : and (Nat.blt 0 w) (Nat.blt w T.N) = true) : Refutes W ((false, .pt w z) ::
    (true, .red (T.nb w 0)) :: pt1X T (T.nb z 0) (T.nb w 0) (pt1X T (T.nb z 1) (T.nb w 0)
      (pt1X T (T.nb z 2) (T.nb w 0) []))) := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  apply refutes_ofX
  by_cases h1 : W (.pt w z)
  swap
  · exact ⟨_, List.mem_cons_self, litX_false.mpr h1⟩
  by_cases h2 : rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0
  swap
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, litX_true.mpr h2⟩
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
    litX_true.mpr hpt⟩
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact pt1_mem htg
  · exact pt1_mem' (pt1_mem htg)
  · exact pt1_mem' (pt1_mem' (pt1_mem htg))

/-! ### Sibling order -/

omit S in
lemma f_ek0 (x : ℕ) (h : ¬ W (.ek x 0)) : False := h fun j hj => absurd hj (Nat.not_lt_zero j)

omit S in
lemma keyB_iff {l : List ℕ} {i c : ℕ} : keyB l i c = true ↔ l[i]? = some c := by
  induction l generalizing i with
  | nil => exact ⟨fun h => absurd (show false = true from h) (by decide), fun h => by simp at h⟩
  | cons k l ih =>
    cases i with
    | zero =>
      have : keyB (k :: l) 0 c = Nat.beq k c := rfl
      rw [this, RegT.beq_iff]; simp
    | succ i =>
      have : keyB (k :: l) (i + 1) c = keyB l i c := rfl
      rw [this, ih]; simp

lemma lex_aux {x w₁ w₂ c i : ℕ} (h : and (kidB T x w₁ w₂) (keyB ks i c) = true) (h1 : W (.ek x i)) :
    T.nb x 1 = w₁ ∧ T.nb x 2 = w₂ ∧ ks[i]? = some c ∧ G.dist (Φ w₁) (Φ c) ≤ G.dist (Φ w₂) (Φ c) := by
  rw [Bool.and_eq_true, keyB_iff] at h
  simp only [kidB, Bool.and_eq_true, Nat.blt_eq, RegT.nbeq_iff, RegT.beq_iff] at h
  obtain ⟨⟨hx, h0, rfl, rfl⟩, hi⟩ := h
  have := S.lex x hx h0 i c hi h1
  rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := Φ (T.nb x 2))]
  exact ⟨rfl, rfl, hi, this⟩

lemma f_eka (x w₁ w₂ c i f : ℕ) (h : and (kidB T x w₁ w₂) (keyB ks i c) = true) (h1 : W (.ek x i))
    (h2 : W (leX w₂ c f)) (h3 : ¬ W (leX w₁ c f)) : False := by
  obtain ⟨-, -, -, h4⟩ := S.lex_aux h h1
  rw [leX_iff] at h2 h3
  exact h3 (h4.trans h2)

lemma f_ekb (x w₁ w₂ c i f : ℕ) (h : and (kidB T x w₁ w₂) (keyB ks i c) = true) (h1 : W (.ek x i))
    (h2 : W (leX w₂ c (Nat.succ f))) (h3 : ¬ W (leX w₁ c f)) (h5 : ¬ W (.ek x (Nat.succ i))) : False := by
  obtain ⟨rfl, rfl, hi, h4⟩ := S.lex_aux h h1
  rw [leX_iff] at h2 h3
  apply h5
  intro j hj c' hc'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h6 | rfl
  · exact h1 j h6 c' hc'
  · rw [hi, Option.some.injEq] at hc'
    subst hc'
    rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (v := Φ (T.nb x 2))]
    omega

/-! ### Properties that no labelled cycle has -/

omit S in
lemma nb3B_iff {u u₁ u₂ u₃ i j k : ℕ} : nb3B T u u₁ u₂ u₃ i j k = true ↔ T.nb u i = u₁ ∧ T.nb u j = u₂ ∧ T.nb u k = u₃ := by
  simp only [nb3B, Bool.and_eq_true, RegT.beq_iff]

/-- The three neighbours of an inner node. -/
lemma pm_spec {u u₁ u₂ u₃ p : ℕ} (h : pmB T u u₁ u₂ u₃ p = true) : u < T.K ∧ T.nbB u u₁ = true ∧ T.nbB u u₂ = true ∧
    T.nbB u u₃ = true ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
  have key : u < T.K ∧ ∃ i j k, i < 3 ∧ j < 3 ∧ k < 3 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ nb3B T u u₁ u₂ u₃ i j k = true := by
    rw [pmB, Bool.and_eq_true, Nat.blt_eq] at h
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    cases h0 : Nat.beq p 0 with
    | true => rw [h0, cond_true] at h2; exact ⟨0, 1, 2, by omega, by omega, by omega, by omega, by omega, by omega, h2⟩
    | false =>
    rw [h0, cond_false] at h2
    cases h0 : Nat.beq p 1 with
    | true => rw [h0, cond_true] at h2; exact ⟨0, 2, 1, by omega, by omega, by omega, by omega, by omega, by omega, h2⟩
    | false =>
    rw [h0, cond_false] at h2
    cases h0 : Nat.beq p 2 with
    | true => rw [h0, cond_true] at h2; exact ⟨1, 0, 2, by omega, by omega, by omega, by omega, by omega, by omega, h2⟩
    | false =>
    rw [h0, cond_false] at h2
    cases h0 : Nat.beq p 3 with
    | true => rw [h0, cond_true] at h2; exact ⟨1, 2, 0, by omega, by omega, by omega, by omega, by omega, by omega, h2⟩
    | false =>
    rw [h0, cond_false] at h2
    cases h0 : Nat.beq p 4 with
    | true => rw [h0, cond_true] at h2; exact ⟨2, 0, 1, by omega, by omega, by omega, by omega, by omega, by omega, h2⟩
    | false =>
    rw [h0, cond_false] at h2
    cases h0 : Nat.beq p 5 with
    | true => rw [h0, cond_true] at h2; exact ⟨2, 1, 0, by omega, by omega, by omega, by omega, by omega, by omega, h2⟩
    | false => rw [h0, cond_false] at h2; exact absurd h2 (by decide)
  obtain ⟨hu, i, j, k, hi, hj, hk, hij, hik, hjk, h1⟩ := key
  obtain ⟨rfl, rfl, rfl⟩ := nb3B_iff.mp h1
  exact ⟨hu, RegT.nbB_iff.mpr ⟨hu, i, hi, rfl⟩, RegT.nbB_iff.mpr ⟨hu, j, hj, rfl⟩, RegT.nbB_iff.mpr ⟨hu, k, hk, rfl⟩,
    fun e => hij (RegT.nb_inj S.ckNb hu hi hj e), fun e => hik (RegT.nb_inj S.ckNb hu hi hk e),
    fun e => hjk (RegT.nb_inj S.ckNb hu hj hk e)⟩

/-- Steps that do not turn back, as a function. -/
lemma stp_spec : ∀ (m p a c z : ℕ), T.adB p a = true → stpB T m p a c z = true → ∃ Q : ℕ → V, Q 0 = Φ a ∧ Q m = Φ z ∧
    (∀ i < m, G.Adj (Q i) (Q (i + 1))) ∧ (∀ i, i + 2 ≤ m → Q i ≠ Q (i + 2)) ∧ (1 ≤ m → Q 1 ≠ Φ p)
  | 0, p, a, c, z, _, h => ⟨fun _ => Φ a, rfl, by
      have h : Nat.beq a z = true := h
      rw [RegT.beq_iff.mp h], fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => by omega, fun h => by omega⟩
  | m + 1, p, a, c, z, hp, h => by
    have h : (Nat.blt a T.K && (Nat.blt (c % 4) 3 && (!(Nat.beq (T.nb a (c % 4)) p) &&
      stpB T m a (T.nb a (c % 4)) (c / 4) z))) = true := h
    simp only [Bool.and_eq_true, Nat.blt_eq, RegT.nbeq_iff] at h
    obtain ⟨ha, hc, hne, h⟩ := h
    have hb : T.nbB a (T.nb a (c % 4)) = true := RegT.nbB_iff.mpr ⟨ha, _, hc, rfl⟩
    have hpa : T.nbB a p = true := by
      rcases Bool.or_eq_true_iff.mp hp with h1 | h1
      · exact RegT.nbB_symm S.ckNb h1 ha
      · exact h1
    obtain ⟨Q, q0, qm, qa, qb, q1⟩ := stp_spec m a (T.nb a (c % 4)) (c / 4) z (adB_of hb) h
    refine ⟨fun i => if i = 0 then Φ a else Q (i - 1), rfl, ?_, ?_, ?_, ?_⟩
    · simp only [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]; exact qm
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp only [if_true, Nat.zero_add, if_neg (one_ne_zero), Nat.sub_self, q0]
        exact S.map.adj_of (adB_of hb)
      · simp only [if_neg (show ¬ i = 0 by omega), if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
        have := qa (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at this
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp only [if_true, Nat.zero_add, if_neg (two_ne_zero)]
        exact (q1 (by omega)).symm
      · simp only [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i + 2 = 0 by omega)]
        have := qb (i - 1) (by omega)
        rwa [show i - 1 + 2 = i + 2 - 1 by omega] at this
    · intro _
      simp only [if_neg (one_ne_zero), Nat.sub_self, q0]
      exact S.map.ne_of hb hpa hne

omit S in
/-- The levels of a branch from such steps. -/
lemma lv_of_fun {c y : V} {Q : ℕ → V} {m : ℕ} (q0 : Q 0 = y) (qa : ∀ i < m, G.Adj (Q i) (Q (i + 1)))
    (qb : ∀ i, i + 2 ≤ m → Q i ≠ Q (i + 2)) (q1 : 1 ≤ m → Q 1 ≠ c) : Lv G c y (m + 1) (Q m) := by
  have key : ∀ i, i ≤ m → Par G c y (i + 1) (if i = 0 then c else Q (i - 1)) (Q i) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨rfl, q0⟩
    | succ i ih =>
      intro hi
      refine ⟨_, by simpa using ih (by omega), by simpa using qa i (by omega), ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simpa using q1 (by omega)
      · rw [if_neg (by omega)]
        have := qb (i - 1) (by omega)
        rw [show i - 1 + 2 = i + 1 by omega] at this
        exact this.symm
  exact Or.inr ⟨_, key m le_rfl⟩

omit S in
/-- Vertices of a path are not further apart than along the path. -/
lemma dist_along (h : Geo G n T.g) {p : ℕ → V} {J : ℕ} (pa : ∀ i < J, G.Adj (p i) (p (i + 1))) (i : ℕ) :
    ∀ m, i + m ≤ J → G.dist (p i) (p (i + m)) ≤ m := by
  intro m
  induction m with
  | zero => intro _; rw [add_zero, dist_self]
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := h.dist_tri (p i) (p (i + m)) (p (i + m + 1))
    rw [dist_eq_one_iff_adj.mpr (pa (i + m) (by omega))] at h2
    rw [← add_assoc]; omega

omit S in
/-- A shortest path does not turn back. -/
lemma geod_ne (h : Geo G n T.g) {p : ℕ → V} {J : ℕ} (pa : ∀ i < J, G.Adj (p i) (p (i + 1)))
    (hd : J ≤ G.dist (p 0) (p J)) (i : ℕ) (hi : i + 2 ≤ J) : p i ≠ p (i + 2) := by
  intro e
  have h1 := dist_along h pa 0 i (by omega)
  have h2 := dist_along h pa (i + 2) (J - (i + 2)) (by omega)
  have h3 := h.dist_tri (p 0) (p i) (p J)
  rw [Nat.zero_add] at h1
  rw [show i + 2 + (J - (i + 2)) = J by omega, ← e] at h2
  omega

lemma f_gx {u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂ : ℕ}
    (h : gxB T gx u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂ = true) (hj : 1 ≤ j)
    {p : ℕ → V} (p0 : p 0 = Φ u) (pj : p j = Φ x) (p1 : p 1 = Φ u₃) (px : p (j - 1) = Φ x₃)
    (pa : ∀ i < j, G.Adj (p i) (p (i + 1))) (hd : j ≤ G.dist (Φ u) (Φ x))
    (h1 : W (leX u₁ z₁ w)) (h2 : W (leX a z₂ f)) : False := by
  simp only [gxB, Bool.and_eq_true, Nat.blt_eq, RegT.beq_iff, Nat.add_eq] at h
  obtain ⟨hq, hw, hwd, hdw, hu, hx, he, hz1, hz2, hk⟩ := h
  obtain ⟨huK, a1, a2, a3, n12, n13, n23⟩ := S.pm_spec hu
  obtain ⟨hxK, b1, b2, b3, m12, m13, m23⟩ := S.pm_spec hx
  rw [leX_iff] at h1 h2
  obtain ⟨Q, q0, qv, qa, qb, q1⟩ := S.stp_spec v x x₁ c₁ z₁ (adB_of b1) hz1
  obtain ⟨R, r0, rk, ra, rb, r1⟩ := S.stp_spec k x x₂ c₂ z₂ (adB_of b2) hz2
  have A {s t : ℕ} (e : T.nbB s t = true) : G.Adj (Φ s) (Φ t) := S.map.adj_of (adB_of e)
  obtain ⟨c, y, lab, e1, e2, e3, e4⟩ := S.geo.lab_of_geod hj (A a1) (A a2) (A a3) (S.map.ne_of a1 a2 n12)
    (S.map.ne_of a1 a3 n13) (S.map.ne_of a2 a3 n23) (A b1) (A b2) (A b3) (S.map.ne_of b1 b2 m12)
    (S.map.ne_of b1 b3 m13) (S.map.ne_of b2 b3 m23) p0 pj p1 px pa
    (geod_ne S.geo pa (by rw [p0, pj]; exact hd)) q0 qa qb q1 hw hwd hdw (by rw [qv]; exact h1)
  have hl : (l = 0 ∧ a = u) ∨ (l = 1 ∧ a = u₂) := by
    simpa only [endB, Bool.and_eq_true, Bool.or_eq_true, RegT.beq_iff] using he
  have hlv : Lv G (c (j : ℕ)) (y (j : ℕ)) (k + 1) (Φ z₂) := by
    rw [e3, e4, ← rk]; exact lv_of_fun r0 ra rb r1
  refine S.gx j l k f (by omega) (by omega) hk hq c y lab _ hlv ?_
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos rfl, e1]; exact h2
  · rw [if_neg one_ne_zero, e2]; exact h2

/-- The family for `j ≥ 2`. -/
lemma f_gxj (u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂ : ℕ)
    (h : gxB T gx u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ (Nat.succ (Nat.succ j)) l k f v w p₁ p₂ c₁ c₂ = true)
    (h1 : W (leX u₃ x₃ j)) (h2 : ¬ W (leX u x (Nat.succ j))) (h3 : W (leX u₁ z₁ w)) (h4 : W (leX a z₂ f)) :
    False := by
  have h' := h
  simp only [gxB, Bool.and_eq_true] at h'
  obtain ⟨-, a1, a2, a3, -⟩ := S.pm_spec h'.2.2.2.2.1
  obtain ⟨-, b1, b2, b3, -⟩ := S.pm_spec h'.2.2.2.2.2.1
  rw [leX_iff] at h1 h2
  have A3 : G.Adj (Φ u) (Φ u₃) := S.map.adj_of (adB_of a3)
  have B3 : G.Adj (Φ x) (Φ x₃) := S.map.adj_of (adB_of b3)
  have t1 := S.geo.dist_tri (Φ u) (Φ u₃) (Φ x)
  have t2 := S.geo.dist_tri (Φ u₃) (Φ x₃) (Φ x)
  rw [dist_eq_one_iff_adj.mpr A3] at t1
  rw [dist_eq_one_iff_adj.mpr B3.symm] at t2
  obtain ⟨q, q0, qj, qa, -⟩ := exists_geodesic S.geo.conn (Φ u₃) j (Φ x₃) (by omega)
  refine S.f_gx (p := fun i => if i = 0 then Φ u else if i ≤ j + 1 then q (i - 1) else Φ x) h (by omega) rfl
    ?_ ?_ ?_ ?_ ?_ h3 h4
  · simp only [if_neg (Nat.succ_ne_zero _), if_neg (show ¬ (j + 1).succ ≤ j + 1 by omega)]
  · simp only [if_neg (one_ne_zero), if_pos (show 1 ≤ j + 1 by omega), Nat.sub_self, q0]
  · simp only [show (j + 1).succ - 1 = j + 1 by omega, if_neg (Nat.succ_ne_zero _), le_refl, if_true,
      Nat.add_sub_cancel, qj]
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp only [if_true, Nat.zero_add, if_neg (one_ne_zero), if_pos (show 1 ≤ j + 1 by omega), Nat.sub_self, q0]
      exact A3
    simp only [if_neg (show ¬ i = 0 by omega), if_neg (Nat.succ_ne_zero i), if_pos (show i ≤ j + 1 by omega),
      Nat.add_sub_cancel]
    rcases Nat.lt_or_ge i (j + 1) with h5 | h5
    · rw [if_pos (by omega)]
      have := qa (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega] at this
    · obtain rfl : i = j + 1 := by omega
      rw [if_neg (by omega), Nat.add_sub_cancel, qj]; exact B3.symm
  · omega

/-- The family for `j = 1`. -/
lemma f_gxa (u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ l k f v w p₁ p₂ c₁ c₂ : ℕ)
    (h : gxB T gx u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ 1 l k f v w p₁ p₂ c₁ c₂ = true)
    (h1 : W (leX u₃ x 0)) (h2 : W (leX u x₃ 0)) (h3 : W (leX u₁ z₁ w)) (h4 : W (leX a z₂ f)) :
    False := by
  have h' := h
  simp only [gxB, Bool.and_eq_true] at h'
  obtain ⟨-, a1, a2, a3, -⟩ := S.pm_spec h'.2.2.2.2.1
  rw [leX_iff] at h1 h2
  have e1 : Φ u₃ = Φ x := (S.geo.eq_of_dist (by omega : G.dist (Φ u₃) (Φ x) = 0)).symm
  have e2 : Φ u = Φ x₃ := (S.geo.eq_of_dist (by omega : G.dist (Φ u) (Φ x₃) = 0)).symm
  have A3 : G.Adj (Φ u) (Φ u₃) := S.map.adj_of (adB_of a3)
  refine S.f_gx (p := fun i => if i = 0 then Φ u else Φ x) h le_rfl rfl rfl e1.symm e2 ?_ ?_ h3 h4
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [e1] at A3; exact A3
  · rw [e1] at A3; exact (dist_eq_one_iff_adj.mpr A3).ge

end SetupX

/-- In girth `9`, a vertex `x` at distance `4` from `u` with all neighbours within `4` of `u` lies on a cycle of length
`9` through `u`, whose vertex `y 4` is a given neighbour `b₂` of `x` in the layer of `x`. -/
theorem Geo.lab_nine {n : ℕ} (h : Geo G n 9) {u x b₁ b₂ b₃ : V} (hx : G.dist u x = 4) (m1 : G.Adj x b₁)
    (m2 : G.Adj x b₂) (m3 : G.Adj x b₃) (m12 : b₁ ≠ b₂) (m13 : b₁ ≠ b₃) (m23 : b₂ ≠ b₃)
    (d1 : G.dist u b₁ = 4) (d3 : G.dist u b₃ = 3) :
    ∃ c y : ZMod 9 → V, Lab G c y ∧ c 0 = u ∧ c (4 : ℕ) = x ∧ y (4 : ℕ) = b₂ := by
  obtain ⟨p, p0, p3, pa, pd⟩ := exists_geodesic h.conn u 3 b₃ d3
  obtain ⟨q, q0, q4, qa, qd⟩ := exists_geodesic h.conn u 4 b₁ d1
  have A3 : G.Adj u (p 1) := by have := pa 0 (by omega); rwa [p0] at this
  have A1 : G.Adj u (q 1) := by have := qa 0 (by omega); rwa [q0] at this
  have r3 : G.dist (p 1) x ≤ 3 := by
    have h1 := SetupX.dist_along (T := ⟨9, 0, 0, 0, 0, 0, 0, 0, 0⟩) h pa 1 2 (by omega)
    have h2 := h.dist_tri (p 1) b₃ x
    rw [dist_eq_one_iff_adj.mpr m3.symm] at h2
    rw [show 1 + 2 = 3 by rfl, p3] at h1
    omega
  have r1 : G.dist (q 1) b₁ ≤ 3 := by
    have h1 := SetupX.dist_along (T := ⟨9, 0, 0, 0, 0, 0, 0, 0, 0⟩) h qa 1 3 (by omega)
    rwa [show 1 + 3 = 4 by rfl, q4] at h1
  have hne : q 1 ≠ p 1 := by
    intro e
    have h1 := h.dist_tri u (p 1) x
    have h2 := h.dist_tri u (p 1) b₁
    rw [dist_eq_one_iff_adj.mpr A3] at h1 h2
    rw [e] at r1
    have := h.nf (p 1) x b₁ m1 (by omega)
    omega
  -- the third neighbour of `u`
  obtain ⟨a, ha, ha1, ha3⟩ : ∃ a, G.Adj u a ∧ a ≠ q 1 ∧ a ≠ p 1 := by
    have h1 : ¬ (G.neighborFinset u) ⊆ {q 1, p 1} := by
      intro hs
      have := (card_le_card hs).trans card_le_two
      rw [card_neighborFinset_eq_degree, h.cubic] at this
      omega
    obtain ⟨v, hv, hv2⟩ := not_subset.mp h1
    simp only [mem_insert, mem_singleton, not_or] at hv2
    exact ⟨v, (mem_neighborFinset _ _ _).mp hv, hv2.1, hv2.2⟩
  let P : ℕ → V := fun i => if i ≤ 3 then p i else x
  have hP : ∀ i ≤ 3, P i = p i := fun i hi => if_pos hi
  have P4 : P 4 = x := if_neg (by omega)
  obtain ⟨c, y, lab, e1, -, e3, e4⟩ := h.lab_of_geod (u := u) (u₁ := q 1) (u₂ := a) (u₃ := p 1) (x := x) (x₁ := b₁)
    (x₂ := b₂) (x₃ := b₃) (j := 4) (v := 0) (w := 3) (p := P) (Q := fun _ => b₁) (by omega) A1 ha A3 ha1.symm hne ha3
    m1 m2 m3 m12 m13 m23 (by rw [hP 0 (by omega), p0]) P4 (hP 1 (by omega)) (by rw [hP _ (by omega)]; exact p3)
    (by
      intro i hi
      rcases Nat.lt_or_ge i 3 with h1 | h1
      · rw [hP i (by omega), hP (i + 1) (by omega)]; exact pa i h1
      · obtain rfl : i = 3 := by omega
        rw [hP 3 le_rfl, P4, p3]; exact m3.symm)
    (by
      intro i hi e
      rcases Nat.lt_or_ge i 2 with h1 | h1
      · rw [hP i (by omega), hP (i + 2) (by omega)] at e
        have h2 := pd i (by omega)
        rw [e, pd (i + 2) (by omega)] at h2
        omega
      · obtain rfl : i = 2 := by omega
        rw [hP 2 (by omega), P4] at e
        have := pd 2 (by omega)
        rw [e] at this; omega)
    rfl (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i hi => by omega) (fun h => by omega) (by omega) (by omega)
    (by omega) r1
  exact ⟨c, y, lab, e1, e3, e4⟩

namespace SetupX

variable {T : RegT} {n : ℕ} {ks gx : List ℕ} {Φ : ℕ → V} (S : SetupX T n ks gx G Φ)
include S

local notation "W" => valX T G ks Φ

/-- The short form for girth `9`. -/
lemma f_gxf (u x x₁ x₂ x₃ : ℕ) (h : and (memB gx (pk 4 0 0 4)) (and (Nat.beq T.g 9) (and (Nat.blt x T.K)
    (nb3B T x x₁ x₂ x₃ 0 1 2))) = true) (h0 : W (leX x u 4)) (h3 : ¬ W (leX x u 3)) (h1 : W (leX x₁ u 4))
    (h2 : W (leX x₂ u 4)) (h4 : W (leX x₃ u 4)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, RegT.beq_iff, nb3B_iff] at h
  obtain ⟨hq, hg, hx, rfl, rfl, rfl⟩ := h
  rw [leX_iff, SimpleGraph.dist_comm] at h0 h1 h2 h3 h4
  have geo := S.geo
  have hgx := S.gx 4 0 0 4 (by omega) (by omega) (by omega) hq
  rw [hg] at geo hgx
  have hd : G.dist (Φ u) (Φ x) = 4 := by omega
  have nb : ∀ i < 3, G.Adj (Φ x) (Φ (T.nb x i)) ∧ G.dist (Φ u) (Φ (T.nb x i)) ≤ 4 := by
    intro i hi
    refine ⟨S.adj x i hx hi, ?_⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals assumption
  obtain ⟨b, hb, hbd⟩ := geo.pred (s := Φ u) (a := Φ x) (by omega)
  obtain ⟨i, hi, rfl⟩ := S.map.exists_nb geo.cubic hx hb
  -- the other two neighbours are in the layer of `x`
  have key : ∀ j k, j < 3 → k < 3 → j ≠ i → k ≠ i → j ≠ k → False := by
    intro j k hj hk hji hki hjk
    have hne : ∀ s t, s < 3 → t < 3 → s ≠ t → Φ (T.nb x s) ≠ Φ (T.nb x t) := fun s t hs ht hst e =>
      hst (S.inj x s t hx hs ht e)
    have d1 : G.dist (Φ u) (Φ (T.nb x j)) = 4 := by
      have h5 := (nb j hj).2
      rcases geo.tri (Φ u) (nb j hj).1 with e | e | e
      · omega
      · have := geo.n3 (Φ u) _ _ _ (nb j hj).1 (nb i hi).1 (hne j i hj hi hji) e.symm hbd; omega
      · omega
    obtain ⟨c, y, lab, e1, e3, e4⟩ := geo.lab_nine hd (nb j hj).1 (nb k hk).1 (nb i hi).1 (hne j k hj hk hjk)
      (hne j i hj hi hji) (hne k i hk hi hki) d1 (by omega)
    exact hgx c y lab (Φ (T.nb x k)) (Or.inr ⟨Φ x, e3.symm, e4.symm⟩) (by rw [if_pos rfl, e1]; exact (nb k hk).2)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact key 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### Commutation and excess -/

/-- Counting neighbours through the region. -/
lemma card_nb {x : ℕ} (hx : x < T.K) (p : V → Prop) [DecidablePred p] :
    #((range 3).filter fun k => p (Φ (T.nb x k))) = #((G.neighborFinset (Φ x)).filter p) := by
  have hi : Set.InjOn (fun k => Φ (T.nb x k)) (range 3 : Finset ℕ) := fun i hi j hj e =>
    S.inj x i j hx (mem_range.mp hi) (mem_range.mp hj) e
  have hs : (range 3).image (fun k => Φ (T.nb x k)) = G.neighborFinset (Φ x) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      rw [mem_neighborFinset]
      exact S.adj x i hx (mem_range.mp hi)
    · rw [card_neighborFinset_eq_degree, S.geo.cubic, card_image_of_injOn hi, card_range]
  rw [← hs, filter_image, card_image_of_injOn (hi.mono fun k hk => (mem_filter.mp hk).1)]

/-- Two true neighbours of `a` against two false ones of `b`, and three against one. -/
lemma comm_aux {a b f : ℕ} (ha : a < T.K) (hb : b < T.K) (hf : 2 * f < T.g) :
    #((range 3).filter fun k => G.dist (Φ (T.nb a k)) (Φ b) ≤ f) = #((range 3).filter fun k => G.dist (Φ a) (Φ (T.nb b k)) ≤ f) := by
  rw [S.card_nb ha fun w => G.dist w (Φ b) ≤ f, S.card_nb hb fun w => G.dist (Φ a) w ≤ f]
  exact S.geo.comm (Φ a) (Φ b) f hf

lemma f_cmb (a b a₁ a₂ b₁ b₂ f : ℕ) (h : and (T.nbB a a₁) (and (T.nbB a a₂) (and (not (Nat.beq a₁ a₂)) (and (T.nbB b b₁)
    (and (T.nbB b b₂) (and (not (Nat.beq b₁ b₂)) (Nat.blt (Nat.mul 2 f) T.g)))))) = true) (h1 : W (leX a₁ b f))
    (h2 : W (leX a₂ b f)) (h3 : ¬ W (leX a b₁ f)) (h4 : ¬ W (leX a b₂ f)) : False := by
  simp only [Bool.and_eq_true, RegT.nbeq_iff, Nat.blt_eq, Nat.mul_eq] at h
  obtain ⟨e1, e2, e3, e4, e5, e6, hf⟩ := h
  obtain ⟨ha, i₁, hi₁, rfl⟩ := RegT.nbB_iff.mp e1
  obtain ⟨-, i₂, hi₂, rfl⟩ := RegT.nbB_iff.mp e2
  obtain ⟨hb, j₁, hj₁, rfl⟩ := RegT.nbB_iff.mp e4
  obtain ⟨-, j₂, hj₂, rfl⟩ := RegT.nbB_iff.mp e5
  rw [leX_iff] at h1 h2 h3 h4
  have key := S.comm_aux ha hb hf
  have hi : i₁ ≠ i₂ := by rintro rfl; exact e3 rfl
  have hj : j₁ ≠ j₂ := by rintro rfl; exact e6 rfl
  have g1 : #({i₁, i₂} : Finset ℕ) ≤ #((range 3).filter fun k => G.dist (Φ (T.nb a k)) (Φ b) ≤ f) :=
    card_le_card fun k hk => by
      rcases mem_insert.mp hk with rfl | hk
      · exact mem_filter.mpr ⟨mem_range.mpr hi₁, h1⟩
      · obtain rfl := mem_singleton.mp hk; exact mem_filter.mpr ⟨mem_range.mpr hi₂, h2⟩
  have g2 : #((range 3).filter fun k => G.dist (Φ a) (Φ (T.nb b k)) ≤ f) ≤ #((range 3) \ {j₁, j₂}) :=
    card_le_card fun k hk => by
      obtain ⟨k1, k2⟩ := mem_filter.mp hk
      refine mem_sdiff.mpr ⟨k1, fun hk' => ?_⟩
      rcases mem_insert.mp hk' with rfl | hk'
      · exact h3 k2
      · obtain rfl := mem_singleton.mp hk'; exact h4 k2
  rw [card_pair hi] at g1
  rw [card_sdiff_of_subset (by
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact mem_range.mpr hj₁
    · obtain rfl := mem_singleton.mp hk; exact mem_range.mpr hj₂), card_pair hj, card_range] at g2
  omega

lemma f_cmc (a b a₁ a₂ a₃ b₁ f : ℕ) (h : and (Nat.blt a T.K) (and (nb3B T a a₁ a₂ a₃ 0 1 2) (and (T.nbB b b₁)
    (Nat.blt (Nat.mul 2 f) T.g))) = true) (h1 : W (leX a₁ b f)) (h2 : W (leX a₂ b f)) (h3 : W (leX a₃ b f))
    (h4 : ¬ W (leX a b₁ f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq, nb3B_iff] at h
  obtain ⟨ha, ⟨rfl, rfl, rfl⟩, e4, hf⟩ := h
  obtain ⟨hb, j₁, hj₁, rfl⟩ := RegT.nbB_iff.mp e4
  rw [leX_iff] at h1 h2 h3 h4
  have key := S.comm_aux ha hb hf
  rw [filter_true_of_mem (fun k hk => by
    have := mem_range.mp hk
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals assumption), card_range] at key
  have g2 : #((range 3).filter fun k => G.dist (Φ a) (Φ (T.nb b k)) ≤ f) ≤ #((range 3).erase j₁) :=
    card_le_card fun k hk => by
      obtain ⟨k1, k2⟩ := mem_filter.mp hk
      exact mem_erase.mpr ⟨by rintro rfl; exact h4 k2, k1⟩
  rw [card_erase_of_mem (mem_range.mpr hj₁), card_range] at g2
  omega

omit S in
lemma xc_iff {s f l lo hi j : ℕ} [DecidablePred (xP T G Φ s f l)] :
    W (.xc s f l lo hi j) ↔ j ≤ #((Ico lo hi).filter (xP T G Φ s f l)) := by
  simp only [valX]
  congr!

omit S in
lemma f_xwid (s f l lo hi lo' hi' j : ℕ) (h : and (Nat.ble lo' lo) (Nat.ble hi hi') = true)
    (h1 : W (.xc s f l lo hi j)) (h2 : ¬ W (.xc s f l lo' hi' j)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rw [xc_iff] at h1 h2
  exact h2 (h1.trans (card_le_card (filter_subset_filter _ (Ico_subset_Ico h.1 h.2))))

omit S in
lemma f_xsum (s f l lo mid hi i j k : ℕ) (h : and (Nat.ble lo mid) (and (Nat.ble mid hi)
    (Nat.ble k (Nat.add i j))) = true) (h1 : W (.xc s f l lo mid i)) (h2 : W (.xc s f l mid hi j))
    (h3 : ¬ W (.xc s f l lo hi k)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [xc_iff] at h1 h2 h3
  have hu : (Ico lo hi).filter (xP T G Φ s f l) =
      (Ico lo mid).filter (xP T G Φ s f l) ∪ (Ico mid hi).filter (xP T G Φ s f l) := by
    rw [← filter_union, Ico_union_Ico_eq_Ico h.1 h.2.1]
  have := card_union_of_disjoint (disjoint_filter_filter (p := xP T G Φ s f l) (q := xP T G Φ s f l)
    (Ico_disjoint_Ico_consecutive lo mid hi))
  rw [hu, this] at h3
  omega

/-- The distance condition of an item. -/
lemma xe_spec {x w s f l e : ℕ} (hx : T.nbB x w = true) (h : xeB f l e = true) (h1 : ¬ G.dist (Φ x) (Φ s) ≤ e)
    (h2 : G.dist (Φ w) (Φ s) ≤ f) : f ≤ G.dist (Φ x) (Φ s) ∧ (l = 0 ∨ G.dist (Φ x) (Φ s) = l) := by
  simp only [xeB, Bool.or_eq_true, Bool.and_eq_true, RegT.beq_iff] at h
  have h3 := S.geo.tri (Φ s) (S.map.adj_of (adB_of hx))
  rw [SimpleGraph.dist_comm (u := Φ s), SimpleGraph.dist_comm (u := Φ s)] at h3
  omega

lemma f_xla (x w₁ w₂ s f l e lo hi : ℕ) (h : and (xeB f l e) (xiB T x w₁ w₂ lo hi) = true) (h1 : ¬ W (.red x))
    (h2 : ¬ W (leX x s e)) (h3 : W (leX w₁ s f)) (h4 : W (leX w₂ s f)) (h5 : ¬ W (.xc s f l lo hi 1)) : False := by
  classical
  rw [Bool.and_eq_true] at h
  obtain ⟨he, h⟩ := h
  simp only [xiB, Bool.and_eq_true, RegT.nbeq_iff, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq] at h
  obtain ⟨e1, e2, e3, hl, hh⟩ := h
  rw [leX_iff] at h2 h3 h4
  obtain ⟨d1, d2⟩ := S.xe_spec e1 he h2 h3
  obtain ⟨hx, i₁, hi₁, rfl⟩ := RegT.nbB_iff.mp e1
  obtain ⟨-, i₂, hi₂, rfl⟩ := RegT.nbB_iff.mp e2
  apply h5
  rw [xc_iff]
  refine card_pos.mpr ⟨2 * x, mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, hh⟩, ?_⟩⟩
  unfold xP
  rw [show 2 * x / 2 = x by omega, show 2 * x % 2 = 0 by omega]
  refine ⟨hx, not_not.mp h1, d1, d2, ?_⟩
  rw [Nat.zero_add, ← card_pair (show i₁ ≠ i₂ by rintro rfl; exact e3 rfl)]
  refine card_le_card fun k hk => ?_
  rcases mem_insert.mp hk with rfl | hk
  · exact mem_filter.mpr ⟨mem_range.mpr hi₁, h3⟩
  · obtain rfl := mem_singleton.mp hk; exact mem_filter.mpr ⟨mem_range.mpr hi₂, h4⟩

lemma f_xlb (x w₁ w₂ w₃ s f l e lo hi : ℕ) (h : and (xeB f l e) (xjB T x w₁ w₂ w₃ lo hi) = true) (h1 : ¬ W (.red x))
    (h2 : ¬ W (leX x s e)) (h3 : W (leX w₁ s f)) (h4 : W (leX w₂ s f)) (h6 : W (leX w₃ s f))
    (h5 : ¬ W (.xc s f l lo hi 1)) : False := by
  classical
  rw [Bool.and_eq_true] at h
  obtain ⟨he, h⟩ := h
  simp only [xjB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, nb3B_iff, Nat.succ_eq_add_one] at h
  obtain ⟨hx, ⟨rfl, rfl, rfl⟩, hl, hh⟩ := h
  rw [leX_iff] at h2 h3 h4 h6
  obtain ⟨d1, d2⟩ := S.xe_spec (RegT.nbB_iff.mpr ⟨hx, 0, by omega, rfl⟩) he h2 h3
  apply h5
  rw [xc_iff]
  refine card_pos.mpr ⟨2 * x + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, hh⟩, ?_⟩⟩
  unfold xP
  rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
  refine ⟨hx, not_not.mp h1, d1, d2, ?_⟩
  rw [filter_true_of_mem (fun k hk => by
    have := mem_range.mp hk
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals assumption), card_range]

/-- **The true items of `(s, f, l)` are at most the excess of the layers they belong to.** -/
lemma items_le (s f l lo hi : ℕ) [DecidablePred (xP T G Φ s f l)] :
    #((Ico lo hi).filter (xP T G Φ s f l)) ≤
      ∑ v ∈ univ.filter fun v => f ≤ G.dist (Φ s) v ∧ (l = 0 ∨ G.dist (Φ s) v = l), (nIn G (Φ s) f v - 1) := by
  rw [card_eq_sum_card_fiberwise (f := fun i => Φ (i / 2))
    (t := univ.filter fun v => f ≤ G.dist (Φ s) v ∧ (l = 0 ∨ G.dist (Φ s) v = l)) (fun i hi => by
      have h1 := (mem_filter.mp hi).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [SimpleGraph.dist_comm]; exact ⟨h1.2.2.1, h1.2.2.2.1⟩)]
  refine sum_le_sum fun v _ => ?_
  rw [← card_range (nIn G (Φ s) f v - 1)]
  refine card_le_card_of_injOn (fun i => i % 2) (fun i hi => ?_) (fun i hi j hj e => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.mp hi
    obtain ⟨hx, -, -, -, h3⟩ := (mem_filter.mp h1).2
    have h4 := S.card_nb hx fun w => G.dist w (Φ s) ≤ f
    have h5 : nIn G (Φ s) f v = #((G.neighborFinset (Φ (i / 2))).filter fun w => G.dist w (Φ s) ≤ f) := by
      unfold nIn; rw [← h2]
      exact congrArg Finset.card (filter_congr fun w _ => by rw [SimpleGraph.dist_comm])
    rw [← h5] at h4
    rw [h4] at h3
    exact mem_coe.mpr (mem_range.mpr (show i % 2 < _ by omega))
  · obtain ⟨h1, h2⟩ := mem_filter.mp hi
    obtain ⟨h3, h4⟩ := mem_filter.mp hj
    have h5 := (mem_filter.mp h1).2.2.1
    have h6 := (mem_filter.mp h3).2.2.1
    have h7 : i / 2 = j / 2 := by rw [← h5, ← h6]; exact congrArg _ (h2.trans h4.symm)
    have h8 : i % 2 = j % 2 := e
    omega

omit S in
lemma xlt_mem {s f m : ℕ} {a : List (Bool × VarX)} (h : m ≠ 0) :
    (false, VarX.xc s f 0 0 (Nat.mul 2 T.K) m) ∈ xlt T s f m a := by
  unfold xlt
  cases hm : Nat.beq m 0 with
  | true => exact absurd (RegT.beq_iff.mp hm) h
  | false => exact List.mem_cons_self

omit S in
lemma xlt_mem' {s f m : ℕ} {a : List (Bool × VarX)} {q : Bool × VarX} (h : q ∈ a) : q ∈ xlt T s f m a := by
  unfold xlt
  cases Nat.beq m 0 with
  | true => exact h
  | false => exact List.mem_cons_of_mem _ h

lemma f_totx (s p₁ p₂ p₃ p₄ : ℕ) (h : Nat.blt 94 (Nat.add n (Nat.add (Nat.mul 15 p₁) (Nat.add (Nat.mul 7 p₂)
    (Nat.add (Nat.mul 3 p₃) p₄)))) = true) :
    Refutes W (xlt T s 1 p₁ (xlt T s 2 p₂ (xlt T s 3 p₃ (xlt T s 4 p₄ [])))) := by
  classical
  simp only [Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at h
  have hx := S.geo.excess (Φ s)
  have hc : ∀ f, #((Ico 0 (Nat.mul 2 T.K)).filter (xP T G Φ s f 0)) ≤ exc G (Φ s) f := by
    intro f
    refine (S.items_le s f 0 0 _).trans (le_of_eq ?_)
    unfold exc
    refine sum_congr (filter_congr fun v _ => ?_) fun _ _ => rfl
    simp
  have key : ∀ f p, exc G (Φ s) f < p → p ≠ 0 ∧ litX W (false, .xc s f 0 0 (Nat.mul 2 T.K) p) := by
    intro f p hp
    refine ⟨by omega, litX_false.mpr fun hW => ?_⟩
    have := xc_iff.mp hW
    have := hc f
    omega
  apply refutes_ofX
  have : exc G (Φ s) 1 < p₁ ∨ exc G (Φ s) 2 < p₂ ∨ exc G (Φ s) 3 < p₃ ∨ exc G (Φ s) 4 < p₄ := by omega
  rcases this with h1 | h1 | h1 | h1
  · obtain ⟨h2, h3⟩ := key _ _ h1; exact ⟨_, xlt_mem h2, h3⟩
  · obtain ⟨h2, h3⟩ := key _ _ h1; exact ⟨_, xlt_mem' (xlt_mem h2), h3⟩
  · obtain ⟨h2, h3⟩ := key _ _ h1; exact ⟨_, xlt_mem' (xlt_mem' (xlt_mem h2)), h3⟩
  · obtain ⟨h2, h3⟩ := key _ _ h1; exact ⟨_, xlt_mem' (xlt_mem' (xlt_mem' (xlt_mem h2))), h3⟩

/-- **Every graph satisfies the clause families.** -/
theorem inputs : InputsX T n ks gx W where
  doml := S.f_doml
  domh := S.f_domh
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
  ek0 := f_ek0
  eka := S.f_eka
  ekb := S.f_ekb
  gxj := S.f_gxj
  gxa := S.f_gxa
  gxf := S.f_gxf
  cmb := S.f_cmb
  cmc := S.f_cmc
  xla := S.f_xla
  xlb := S.f_xlb
  xwid := f_xwid
  xsum := f_xsum
  totx := S.f_totx

end SetupX

end LeapsInBounds.Proofs.CubicRegion

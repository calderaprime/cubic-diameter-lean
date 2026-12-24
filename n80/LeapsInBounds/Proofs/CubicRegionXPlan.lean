module

public import LeapsInBounds.Proofs.CubicRegionXVal
public import LeapsInBounds.Proofs.CubicRegionOrders
import Mathlib.Order.PiLex
import Mathlib.Tactic

/-!
# The region of a short cycle: case lists from refutations of the extended families

* `RefX T n ks gx pos neg root`: the extended families with these assumptions are refuted; `RefX.split`,
  `RefX.mono` as for `Ref`.
* `Forb g n done q`: in a graph with `Geo G n g` in which no labelled cycle of length `g` has a property of `done`,
  none has the property `q` (`q = none`: there is no such cycle). This is a statement about graphs only, so that
  refutations of different kinds can be combined: `forb_of_ref` (old families), `forb_of_refX` (extended families).
* `CasesX g n done todo`, `PlanX n`: as `Cases`, `Plan`, built from `Forb`; `PlanX.excluded`: the order `n` is excluded.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LeapsInBounds.Proofs.CubicRegion

open SimpleGraph Finset SatKernel LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles

deriving instance DecidableEq for VarX

/-! ### Refutations with assumptions -/

lemma nthX_mem : ∀ {l : List VarX} {i : ℕ}, i < l.length → nthX l i ∈ l
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | v :: l, 0, _ => List.mem_cons_self
  | v :: l, i + 1, h => List.mem_cons_of_mem _ (nthX_mem (l := l) (i := i) (by simpa using h))

lemma exists_nthX : ∀ {l : List VarX} {v : VarX}, v ∈ l → ∃ i < l.length, nthX l i = v
  | w :: l, v, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, e⟩ := exists_nthX h
      exact ⟨i + 1, by simpa using hi, e⟩

theorem cinpX_iff {T : RegT} {n : ℕ} {ks gx : List ℕ} {pos neg root : List VarX} {V : VarX → Prop} :
    CInpX T n ks gx pos neg root V ↔ InputsX T n ks gx V ∧ (∀ v ∈ pos, V v) ∧ (∀ v ∈ neg, ¬ V v) ∧
      (root ≠ [] → ∃ v ∈ root, V v) := by
  constructor
  · intro h
    refine ⟨h.base, fun v hv => ?_, fun v hv hV => ?_, fun hr => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := exists_nthX hv
      by_contra hn; exact h.pos i (Nat.blt_eq.mpr hi) hn
    · obtain ⟨i, hi, rfl⟩ := exists_nthX hv
      exact h.neg i (Nat.blt_eq.mpr hi) hV
    · by_contra hn
      push Not at hn
      have h1 := h.rt (by cases root with
        | nil => exact absurd rfl hr
        | cons _ _ => rfl)
      clear hr h
      induction root with
      | nil => exact h1
      | cons v l ih =>
        exact ih (fun v hv => hn v (List.mem_cons_of_mem _ hv)) (h1 (hn v List.mem_cons_self))
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun i hi hn => hn (h2 _ (nthX_mem (Nat.blt_eq.mp hi))),
      fun i hi hV => h3 _ (nthX_mem (Nat.blt_eq.mp hi)) hV, fun hr => ?_⟩
    obtain ⟨v, hv, hV⟩ := h4 (by rintro rfl; exact absurd hr (by decide))
    exact refutes_ofX ⟨_, List.mem_map.mpr ⟨v, hv, rfl⟩, litX_true.mpr hV⟩

lemma memB_iff {l : List ℕ} {q : ℕ} : memB l q = true ↔ q ∈ l := by
  induction l with
  | nil => exact ⟨fun h => absurd (show false = true from h) (by decide), fun h => absurd h (by simp)⟩
  | cons p l ih =>
    have : memB (p :: l) q = (Nat.beq p q || memB l q) := rfl
    rw [this, Bool.or_eq_true, ih, RegT.beq_iff, List.mem_cons]
    exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl

/-- No valuation satisfies the extended clause families and the assumptions. -/
def RefX (T : RegT) (n : ℕ) (ks gx : List ℕ) (pos neg root : List VarX) : Prop :=
  ∀ V, ¬ CInpX T n ks gx pos neg root V

/-- **Case distinction** on a variable. -/
theorem RefX.split {T : RegT} {n : ℕ} {ks gx : List ℕ} {pos neg root : List VarX} (v : VarX)
    (h1 : RefX T n ks gx (v :: pos) neg root) (h2 : RefX T n ks gx pos (v :: neg) root) :
    RefX T n ks gx pos neg root := by
  intro V h
  obtain ⟨a, b, c, d⟩ := cinpX_iff.mp h
  by_cases hv : V v
  · exact h1 V (cinpX_iff.mpr ⟨a, fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact b w hw, c, d⟩)
  · exact h2 V (cinpX_iff.mpr ⟨a, b, fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact c w hw, d⟩)

/-- Fewer excluded properties. -/
theorem InputsX.mono {T : RegT} {n : ℕ} {ks gx gx' : List ℕ} {V : VarX → Prop} (h : InputsX T n ks gx V)
    (hg : ∀ q ∈ gx', q ∈ gx) : InputsX T n ks gx' V := by
  have hm : ∀ q, memB gx' q = true → memB gx q = true := fun q hq => memB_iff.mpr (hg q (memB_iff.mp hq))
  have hx : ∀ u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂,
      gxB T gx' u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂ = true →
      gxB T gx u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂ = true := by
    intro u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂ h1
    unfold gxB at h1 ⊢
    rw [Bool.and_eq_true] at h1 ⊢
    exact ⟨hm _ h1.1, h1.2⟩
  exact { h with
    gxj := fun u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂ h1 =>
      h.gxj u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂ (hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1)
    gxa := fun u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ l k f v w p₁ p₂ c₁ c₂ h1 =>
      h.gxa u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ l k f v w p₁ p₂ c₁ c₂ (hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1)
    gxf := fun u x x₁ x₂ x₃ h1 => h.gxf u x x₁ x₂ x₃ (by
      rw [Bool.and_eq_true] at h1 ⊢
      exact ⟨hm _ h1.1, h1.2⟩) }

/-- **Fewer assumptions** are enough. -/
theorem RefX.mono {T : RegT} {n : ℕ} {ks gx gx' : List ℕ} {pos neg root pos' neg' root' : List VarX}
    (h : RefX T n ks gx' pos' neg' root') (hg : ∀ q ∈ gx', q ∈ gx)
    (hp : ∀ v ∈ pos', v ∈ pos) (hn : ∀ v ∈ neg', v ∈ neg)
    (hr : root' = [] ∨ (root ≠ [] ∧ ∀ v ∈ root, v ∈ root')) : RefX T n ks gx pos neg root := by
  intro V hV
  obtain ⟨a, b, c, d⟩ := cinpX_iff.mp hV
  refine h V (cinpX_iff.mpr ⟨a.mono hg, fun v hv => b v (hp v hv), fun v hv => c v (hn v hv), fun h0 => ?_⟩)
  rcases hr with hr | ⟨hr, h1⟩
  · exact absurd hr h0
  · obtain ⟨v, hv, h2⟩ := d hr
    exact ⟨v, h1 v hv, h2⟩

/-! ### Checks of the lists of a case -/

/-- `root` contains all pairs of the property `q` (`chRoot`). -/
def mtX (T : RegT) (a b f : ℕ) : VarX → Bool
  | .le x y f' => mtB T a b f (.le x y f')
  | _ => false

/-- `root` contains all pairs of the property `q`. -/
def chRootX (T : RegT) (q : List Ent) (root : List VarX) : Bool := q.all fun e => and (e.okB T.g) <|
  allB (Nat.pow 2 e.l₁) fun m₁ => allB (Nat.pow 2 e.l₂) fun m₂ =>
    or (not (and (lvB e.l₁ m₁) (lvB e.l₂ m₂))) (root.any (mtX T (64 * e.j₁ + m₁) (64 * e.j₂ + m₂) e.f))

/-- `v` belongs to the entry `e` relabelled by `r` (`relB`). -/
def relX (T : RegT) (e : Ent) (r : ℕ) : VarX → Bool
  | .le x y f' => relB T e r (.le x y f')
  | _ => false

/-- Every variable of `neg` belongs to a relabelled pair of a property in `done`. -/
def chNegX (T : RegT) (done : List (List Ent)) (neg : List VarX) : Bool :=
  neg.all fun v => done.any fun q => q.any fun e => and (e.okB T.g) (not (allB (2 * T.g) fun r => not (relX T e r v)))

/-- Every number of `gx` is an entry of a property in `done`. -/
def chGx (done : List (List Ent)) (gx : List ℕ) : Bool :=
  gx.all fun q => done.any fun p => p.any fun e => and (Nat.beq e.j₁ 0) <| and (Nat.blt e.j₂ 16) <| and (Nat.ble e.l₁ 1) <|
    and (Nat.blt 0 e.l₂) <| and (Nat.ble e.l₂ 16) (Nat.beq q (pk e.j₂ e.l₁ (Nat.pred e.l₂) e.f))

/-- Every key is one of the sources `c k`, `y k`. -/
def chKs (T : RegT) (ks : List ℕ) : Bool := ks.all fun k => not (allB (2 * T.g) fun j => not (Nat.beq (T.sr j) k))

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The excluded pairs of the given cycle. -/
lemma not_of_chNegX {T : RegT} (hg : 3 ≤ T.g) {c y : ZMod T.g → V} (lab : Lab G c y) {κ : Type*} [LinearOrder κ]
    {key : V → κ} {Φ : ℕ → V} (hΦ : IsReg G T.g key Φ) (hs : ∀ k : ℕ, Φ (64 * k) = c k ∧ Φ (64 * k + 1) = y k)
    {done : List (List Ent)} (hd : ∀ q ∈ done, ∀ c y : ZMod T.g → V, Lab G c y → ¬ HasL G c y q) {neg : List VarX}
    (hn : chNegX T done neg = true) (ks : List ℕ) (v : VarX) (hv : v ∈ neg) :
    ¬ valX T G ks (fun x => Φ (T.cd x)) v := by
  intro hV
  have h1 := List.all_eq_true.mp hn v hv
  obtain ⟨q, hq, h2⟩ := List.any_eq_true.mp h1
  obtain ⟨e, he, h3⟩ := List.any_eq_true.mp h2
  rw [Bool.and_eq_true] at h3
  obtain ⟨hok, h4⟩ := h3
  obtain ⟨j1, j2, l1, l2⟩ := okB_iff.mp hok
  have h5 : ∃ r, relX T e r v = true := by
    by_contra hno
    push Not at hno
    have : allB (2 * T.g) (fun r => !relX T e r v) = true := allB_iff.mpr fun r _ => by
      rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (hno r)
    rw [this] at h4; exact absurd h4 (by decide)
  obtain ⟨r, h6⟩ := h5
  obtain ⟨c', y', lab', hcy⟩ := exists_relabel lab r
  have at_lv : ∀ (j l x : ℕ), j < T.g → l ≤ 6 → atB (sig T.g r j) l (T.cd x) = true →
      Lv G (c' j) (y' j) l (Φ (T.cd x)) := by
    intro j l x hj hl h
    simp only [atB, Bool.and_eq_true, RegT.beq_iff] at h
    have := hΦ.lv_of_code (sig_lt (g := T.g) (r := r) (j := j) (by omega)) (hs _).1 (hs _).2 hl h.2
    rw [(hcy j hj).1, (hcy j hj).2]
    rwa [← h.1, show 64 * (T.cd x / 64) + T.cd x % 64 = T.cd x by omega, h.1] at this
  cases v with
  | le x z f' =>
    simp only [relX, relB, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h6
    have hV' : G.dist (Φ (T.cd x)) (Φ (T.cd z)) ≤ f' := hV
    obtain ⟨hf, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩ := h6
    · exact hd q hq c' y' lab' ⟨e, he, _, _, at_lv _ _ _ j1 l1 a1, at_lv _ _ _ j2 l2 a2, hV'.trans hf⟩
    · exact hd q hq c' y' lab' ⟨e, he, _, _, at_lv _ _ _ j1 l1 a1, at_lv _ _ _ j2 l2 a2, by
        rw [SimpleGraph.dist_comm]; exact hV'.trans hf⟩
  | red x => exact absurd h6 (by simp [relX])
  | pt w z => exact absurd h6 (by simp [relX])
  | cnt s t lo hi j => exact absurd h6 (by simp [relX])
  | ek x i => exact absurd h6 (by simp [relX])
  | xc s f l lo hi j => exact absurd h6 (by simp [relX])

/-- The property of the case. -/
lemma exists_of_chRootX {T : RegT} (hcub : IsCubic G) {c y : ZMod T.g → V} {κ : Type*} [LinearOrder κ]
    {key : V → κ} {Φ : ℕ → V} (hΦ : IsReg G T.g key Φ) (hs : ∀ k : ℕ, Φ (64 * k) = c k ∧ Φ (64 * k + 1) = y k)
    {q : List Ent} {root : List VarX} (hq : chRootX T q root = true) (hl : HasL G c y q) (ks : List ℕ) :
    ∃ v ∈ root, valX T G ks (fun x => Φ (T.cd x)) v := by
  obtain ⟨e, he, u, v, hu, hv, hd⟩ := hl
  have h1 := List.all_eq_true.mp hq e he
  simp only [Bool.and_eq_true, allB_iff, Bool.or_eq_true, Bool.not_eq_true', Nat.pow_eq] at h1
  obtain ⟨hok, h1⟩ := h1
  obtain ⟨j1, j2, l1, l2⟩ := okB_iff.mp hok
  obtain ⟨m1, k1, k2, rfl⟩ := hΦ.code_of_lv hcub j1 (hs _).1 (hs _).2 l1 hu
  obtain ⟨m2, k3, k4, rfl⟩ := hΦ.code_of_lv hcub j2 (hs _).1 (hs _).2 l2 hv
  have h2 : root.any (mtX T (64 * e.j₁ + m1) (64 * e.j₂ + m2) e.f) = true := by
    rcases h1 m1 k1 m2 k3 with h | h
    · rw [k2, k4] at h; exact absurd h (by decide)
    · exact h
  obtain ⟨w, hw, h3⟩ := List.any_eq_true.mp h2
  refine ⟨w, hw, ?_⟩
  cases w with
  | le x z f' =>
    simp only [mtX, mtB, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, RegT.beq_iff] at h3
    show G.dist (Φ (T.cd x)) (Φ (T.cd z)) ≤ f'
    obtain ⟨hf, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩ := h3
    · rw [a1, a2]; exact hd.trans hf
    · rw [a1, a2, SimpleGraph.dist_comm]; exact hd.trans hf
  | red x => exact absurd h3 (by simp [mtX])
  | pt w z => exact absurd h3 (by simp [mtX])
  | cnt s t lo hi j => exact absurd h3 (by simp [mtX])
  | ek x i => exact absurd h3 (by simp [mtX])
  | xc s f l lo hi j => exact absurd h3 (by simp [mtX])

/-- The properties of `gx`. -/
lemma not_of_chGx {g : ℕ} (hg : g ≤ 16) {done : List (List Ent)}
    (hd : ∀ q ∈ done, ∀ c y : ZMod g → V, Lab G c y → ¬ HasL G c y q) {gx : List ℕ} (hx : chGx done gx = true)
    (j l k f : ℕ) (hj : j < g) (hl : l ≤ 1) (hk : k < 16) (hm : memB gx (pk j l k f) = true) (c y : ZMod g → V)
    (lab : Lab G c y) (v : V) (hv : Lv G (c (j : ℕ)) (y (j : ℕ)) (k + 1) v) :
    ¬ G.dist (if l = 0 then c 0 else y 0) v ≤ f := by
  intro hV
  obtain ⟨p, hp, h2⟩ := List.any_eq_true.mp (List.all_eq_true.mp hx _ (memB_iff.mp hm))
  obtain ⟨⟨j₁, l₁, j₂, l₂, f'⟩, he, h3⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, RegT.beq_iff, Nat.blt_eq, Nat.ble_eq, pk, Nat.add_eq, Nat.mul_eq, Nat.pred_eq_sub_one] at h3
  obtain ⟨rfl, b1, b2, b3, b4, b5⟩ := h3
  obtain ⟨rfl, rfl, rfl, rfl⟩ : j = j₂ ∧ l = l₁ ∧ k + 1 = l₂ ∧ f = f' := by omega
  refine hd p hp c y lab ⟨_, he, if l = 0 then c 0 else y 0, v, ?_, hv, hV⟩
  simp only [Nat.cast_zero]
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · exact Or.inl ⟨rfl, by rw [if_pos rfl]⟩
  · exact Or.inr ⟨c 0, rfl, by rw [if_neg one_ne_zero]⟩

/-- **The map of the region for the keys `ks`.** -/
theorem exists_setupX {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) (hg : 3 ≤ T.g) {n : ℕ}
    (geo : Geo G n T.g) {c y : ZMod T.g → V} (lab : Lab G c y) {ks gx : List ℕ} (hk : chKs T ks = true)
    (hx : ∀ j l k f, j < T.g → l ≤ 1 → k < 16 → memB gx (pk j l k f) = true → ∀ c y : ZMod T.g → V, Lab G c y →
      ∀ v, Lv G (c (j : ℕ)) (y (j : ℕ)) (k + 1) v → ¬ G.dist (if l = 0 then c 0 else y 0) v ≤ f) :
    ∃ (κ : Type) (_ : LinearOrder κ) (key : V → κ) (Φ : ℕ → V), IsReg G T.g key Φ ∧
      (∀ k : ℕ, Φ (64 * k) = c k ∧ Φ (64 * k + 1) = y k) ∧ SetupX T n ks gx G fun x => Φ (T.cd x) := by
  have hy : ∀ k, G.Adj (c k) (y k) ∧ y k ≠ c (k + 1) ∧ y k ≠ c (k - 1) := fun k => ⟨lab.adj k, lab.ne1 k, lab.ne2 k⟩
  obtain ⟨Φ₀, -, hs₀⟩ := exists_reg geo.cubic hg lab.cyc hy (fun _ : V => (0 : ℕ))
  let key : V → Lex (Fin ks.length → ℕ) := fun v => toLex fun i => G.dist (Φ₀ (T.cd ks[i])) v
  obtain ⟨Φ, hΦ, hs⟩ := exists_reg geo.cubic hg lab.cyc hy key
  have m := rmap_of_reg hT hΦ
  have hsr := RegT.src_spec (RegT.ok_iff.mp hT).2.2.1
  have hsame : ∀ k ∈ ks, Φ (T.cd k) = Φ₀ (T.cd k) := by
    intro k hk'
    have h1 := List.all_eq_true.mp hk k hk'
    have h2 : ∃ j < 2 * T.g, T.sr j = k := by
      by_contra hno
      push Not at hno
      have : allB (2 * T.g) (fun j => !(Nat.beq (T.sr j) k)) = true := allB_iff.mpr fun j hj =>
        RegT.nbeq_iff.mpr (hno j hj)
      rw [this] at h1; exact absurd h1 (by decide)
    obtain ⟨j, hj, rfl⟩ := h2
    rcases Nat.lt_or_ge j T.g with h3 | h3
    · rw [(hsr j h3).1, (hs j).1, (hs₀ j).1]
    · have := (hsr (j - T.g) (by omega)).2
      rw [show T.g + (j - T.g) = j by omega] at this
      rw [this, (hs _).2, (hs₀ _).2]
  refine ⟨_, inferInstance, key, Φ, hΦ, hs, ?_⟩
  exact
    { adj := m.adj
      inj := m.inj
      ok := hT
      cand := hC
      geo := geo
      gx := hx
      lex := by
        intro x hx h0 i a hi he
        obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.mp hi
        by_contra hlt
        push Not at hlt
        refine absurd (m.ord x hx h0) (not_le.mpr ?_)
        refine ⟨⟨i, hil⟩, fun j hj => ?_, ?_⟩
        · have := he j hj _ (List.getElem?_eq_getElem j.2)
          rw [hsame _ (List.getElem_mem _)] at this
          exact this.symm
        · rw [hsame _ (List.getElem_mem _)] at hlt
          exact hlt }

/-- **One case.** -/
theorem exists_cinpX {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) (hg : 3 ≤ T.g) (hg' : T.g ≤ 16) {n : ℕ}
    (geo : Geo G n T.g) {c y : ZMod T.g → V} (lab : Lab G c y) {done : List (List Ent)} {ks gx : List ℕ}
    {neg root : List VarX} (hd : ∀ q ∈ done, ∀ c y : ZMod T.g → V, Lab G c y → ¬ HasL G c y q)
    (hk : chKs T ks = true) (hx : chGx done gx = true) (hn : chNegX T done neg = true)
    (hr : root = [] ∨ ∃ q, chRootX T q root = true ∧ HasL G c y q) : ∃ W, CInpX T n ks gx [] neg root W := by
  obtain ⟨κ, _, key, Φ, hΦ, hs, S⟩ := exists_setupX (gx := gx) hT hC hg geo lab hk (not_of_chGx hg' hd hx)
  refine ⟨_, cinpX_iff.mpr ⟨S.inputs, by simp, fun v hv => not_of_chNegX hg lab hΦ hs hd hn ks v hv, fun h0 => ?_⟩⟩
  rcases hr with hr | ⟨q, hq, hl⟩
  · exact absurd hr h0
  · exact exists_of_chRootX geo.cubic hΦ hs hq hl ks

end graph

/-! ### Cases as statements about graphs -/

/-- A labelled cycle has the property `q`; `none` is the property that every one has. -/
def HasO {V : Type} [Fintype V] (G : SimpleGraph V) {g : ℕ} (c y : ZMod g → V) : Option (List Ent) → Prop
  | none => True
  | some q => HasL G c y q

/-- **One case.** In a connected cubic graph on `n` vertices with diameter at most `5` and the distance facts of girth
`g`, in which no labelled cycle of length `g` has a property of `done`, none has the property `q`. -/
def Forb (g n : ℕ) (done : List (List Ent)) (q : Option (List Ent)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Geo G n g →
    (∀ q' ∈ done, ∀ c y : ZMod g → V, Lab G c y → ¬ HasL G c y q') → ∀ c y : ZMod g → V, Lab G c y → ¬ HasO G c y q

/-- The case follows from a refutation of the old families. -/
theorem forb_of_ref {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) (hg : 3 ≤ T.g) {n : ℕ} {done : List (List Ent)}
    {q : List Ent} {neg root : List Var} (h : Ref T n [] neg root) (hn : chNeg T done neg = true)
    (hr : chRoot T q root = true) : Forb T.g n done (some q) := by
  intro V _ _ G _ geo hd c y lab hq
  obtain ⟨W, hW⟩ := exists_cinp hT hC hg geo lab hd hn (Or.inr ⟨q, hr, hq⟩)
  exact h W hW

/-- The last case, from a refutation of the old families. -/
theorem forb_none_of_ref {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) (hg : 3 ≤ T.g) {n : ℕ}
    {done : List (List Ent)} {neg : List Var} (h : Ref T n [] neg []) (hn : chNeg T done neg = true) :
    Forb T.g n done none := by
  intro V _ _ G _ geo hd c y lab _
  obtain ⟨W, hW⟩ := exists_cinp hT hC hg geo lab hd hn (Or.inl rfl)
  exact h W hW

/-- All checks of the lists of a case. -/
def chCase (T : RegT) (done : List (List Ent)) (q : Option (List Ent)) (ks gx : List ℕ) (neg root : List VarX) : Bool :=
  and (Nat.ble 3 T.g) <| and (Nat.ble T.g 16) <| and (chKs T ks) <| and (chGx done gx) <| and (chNegX T done neg) <|
    match q with
    | none => root.isEmpty
    | some q => chRootX T q root

/-- **The case follows from a refutation of the extended families.** -/
theorem forb_of_refX {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) {n : ℕ} {done : List (List Ent)}
    {q : Option (List Ent)} {ks gx : List ℕ} {neg root : List VarX} (h : RefX T n ks gx [] neg root)
    (hc : chCase T done q ks gx neg root = true) : Forb T.g n done q := by
  simp only [chCase, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨g1, g2, h1, h2, h3, h4⟩ := hc
  intro V _ _ G _ geo hd c y lab hq
  obtain ⟨W, hW⟩ := exists_cinpX (n := n) (root := root) hT hC g1 g2 geo lab hd h1 h2 h3 (by
    cases q with
    | none => exact Or.inl (List.isEmpty_iff.mp h4)
    | some q => exact Or.inr ⟨q, h4, hq⟩)
  exact h W hW

/-- **A case list**: the first property of `todo` without those of `done`, and so on; at the end no property is left. -/
def CasesX (g n : ℕ) : List (List Ent) → List (List Ent) → Prop
  | done, [] => Forb g n done none
  | done, q :: todo => Forb g n done (some q) ∧ CasesX g n (q :: done) todo

/-- An old case list is a case list. -/
theorem Cases.toX {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) (hg : 3 ≤ T.g) {n : ℕ} :
    ∀ (todo done : List (List Ent)), Cases T n done todo → CasesX T.g n done todo
  | [], _, ⟨_, h1, h2⟩ => forb_none_of_ref hT hC hg h2 h1
  | _ :: todo, _, ⟨⟨_, _, h1, h2, h3⟩, h4⟩ => ⟨forb_of_ref hT hC hg h3 h1 h2, Cases.toX hT hC hg todo _ h4⟩

/-- **No cycle of length `g` in girth `g`**, given a case list. -/
theorem no_girthX {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {g n : ℕ}
    (hg : 3 ≤ g) (geo : Geo G n g) : ∀ (todo done : List (List Ent)), CasesX g n done todo →
      (∀ q ∈ done, ∀ c y : ZMod g → V, Lab G c y → ¬ HasL G c y q) → ∀ c : ZMod g → V, ¬ IsCycleMap G g c
  | [], done, h, hd, c, hc => by
    obtain ⟨y, lab⟩ := exists_lab geo.cubic hg hc
    exact h V G geo hd c y lab trivial
  | q :: todo, done, ⟨h1, h2⟩, hd, c, hc => no_girthX hg geo todo (q :: done) h2 (fun q' hq' => by
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact h1 V G geo hd
      · exact hd q' hq') c hc

/-- **Case lists for `n` vertices**: one for every girth that `n` vertices allow. -/
structure PlanX (n : ℕ) : Prop where
  g6 : n ≤ 84 → ∃ l, CasesX 6 n [] l
  g7 : n ≤ 88 → ∃ l, CasesX 7 n [] l
  g8 : n ≤ 90 → ∃ l, CasesX 8 n [] l
  g9 : n ≤ 92 → ∃ l, CasesX 9 n [] l
  g10 : n ≤ 93 → ∃ l, CasesX 10 n [] l
  g11 : 94 ≤ n → ∃ l, CasesX 11 n [] l

theorem Plan.toX {n : ℕ} (P : Plan n) : PlanX n where
  g6 h := (P.g6 h).imp fun _ hl => Cases.toX (T := R6) R6_ok R6_cand (by decide) _ _ hl
  g7 h := (P.g7 h).imp fun _ hl => Cases.toX (T := R7) R7_ok R7_cand (by decide) _ _ hl
  g8 h := (P.g8 h).imp fun _ hl => Cases.toX (T := R8) R8_ok R8_cand (by decide) _ _ hl
  g9 h := (P.g9 h).imp fun _ hl => Cases.toX (T := R9) R9_ok R9_cand (by decide) _ _ hl
  g10 h := (P.g10 h).imp fun _ hl => Cases.toX (T := R10) R10_ok R10_cand (by decide) _ _ hl
  g11 h := (P.g11 h).imp fun _ hl => Cases.toX (T := R11) R11_ok R11_cand (by decide) _ _ hl

/-- **No connected cubic graph on `n` vertices has diameter at most `5`**, given the case lists. -/
theorem PlanX.excl {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (P : PlanX n)
    (h80 : 80 < n) (hc : G.Connected) (hcub : IsCubic G) (hd : ∀ x w, G.dist x w ≤ 5) (hn : Fintype.card V = n) :
    False := by
  have geo : ∀ g, (∀ m, 3 ≤ m → m < g → ∀ c : ZMod m → V, ¬ IsCycleMap G m c) → Geo G n g :=
    fun g hg => hn ▸ geo_of_girth hc hcub hd hg
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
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
        exact no_girthX (by decide) hG l [] hl (by simp) c hcyc
      · obtain ⟨l, hl⟩ := P.g7 (card_le_K (T := R7) R7_ok (by decide) hG hcyc)
        exact no_girthX (by decide) hG l [] hl (by simp) c hcyc
      · obtain ⟨l, hl⟩ := P.g8 (card_le_K (T := R8) R8_ok (by decide) hG hcyc)
        exact no_girthX (by decide) hG l [] hl (by simp) c hcyc
      · obtain ⟨l, hl⟩ := P.g9 (card_le_K (T := R9) R9_ok (by decide) hG hcyc)
        exact no_girthX (by decide) hG l [] hl (by simp) c hcyc
      · obtain ⟨l, hl⟩ := P.g10 (card_le_K (T := R10) R10_ok (by decide) hG hcyc)
        exact no_girthX (by decide) hG l [] hl (by simp) c hcyc
  have h11 := step 11 (by norm_num) le_rfl
  have hG := geo 11 h11
  have h94 := card_of_girth11 hG hne
  refine not_girth12 (geo 12 fun m h3 hm c hcyc => ?_) (by omega)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
  · exact h11 m h3 hlt c hcyc
  · obtain ⟨l, hl⟩ := P.g11 h94.ge
    exact no_girthX (by decide) hG l [] hl (by simp) c hcyc

/-- **The order `n` is excluded**, in the form that `upper_of_excl` needs. -/
theorem PlanX.excluded {n : ℕ} (P : PlanX n) (h80 : 80 < n) : Excl n := by
  classical
  intro G hG hreg
  obtain ⟨-, hdiam⟩ := hG
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnc (w : Fin n) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact P.excl (G := G) h80 ⟨fun u v => (hdiam u v).choose.reachable⟩
    (fun w => by rw [← hnc w]; exact hreg w)
    (fun x w => by obtain ⟨p, hp⟩ := hdiam x w; exact (dist_le p).trans hp) (Fintype.card_fin n)

end LeapsInBounds.Proofs.CubicRegion

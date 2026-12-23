module

public import LeapsInBounds.Proofs.CubicRegDAny
import Mathlib.Order.PiLex
import Mathlib.Tactic
/-!
# The region of a short cycle, 10: the case split over properties of a labelled cycle

See `CubicRegionAny` for the overview. `chRoot T q root`: the list `root` contains all pairs of nodes that
an entry of the property `q` speaks about; `chNeg T done neg`: every variable of `neg` belongs to a pair
of a relabelling `i ↦ r ± i` of a property in `done`. Both are evaluated by the kernel.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegD

open SimpleGraph Finset SatKernel LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {κ : Type*} [LinearOrder κ]

/-- Some vertex at level `l₁` of branch `j₁` and some vertex at level `l₂` of branch `j₂` are at distance
at most `f`. -/
structure Ent where
  /-- first branch -/
  j₁ : ℕ
  /-- level in the first branch -/
  l₁ : ℕ
  /-- second branch -/
  j₂ : ℕ
  /-- level in the second branch -/
  l₂ : ℕ
  /-- distance -/
  f : ℕ

/-- The labelled cycle `c`, `y` has the property `q`: one of its entries. -/
def HasL (G : SimpleGraph V) {g : ℕ} (c y : ZMod g → V) (q : List Ent) : Prop :=
  ∃ e ∈ q, ∃ u v, Lv G (c e.j₁) (y e.j₁) e.l₁ u ∧ Lv G (c e.j₂) (y e.j₂) e.l₂ v ∧ G.dist u v ≤ e.f

/-- The entry speaks about nodes of the region. -/
def Ent.okB (g : ℕ) (e : Ent) : Bool := and (Nat.blt e.j₁ g) (and (Nat.blt e.j₂ g) (and (Nat.ble e.l₁ 10) (Nat.ble e.l₂ 10)))

/-- `v` is `le x y f'` with `f ≤ f'` and `x`, `y` the nodes named `a`, `b`. -/
def mtB (T : RegT) (a b f : ℕ) : Var → Bool
  | .le x y f' => and (Nat.ble f f') (or (and (Nat.beq (T.cd x) a) (Nat.beq (T.cd y) b))
      (and (Nat.beq (T.cd x) b) (Nat.beq (T.cd y) a)))
  | _ => false

/-- `root` contains all pairs of the property `q`. -/
def chRoot (T : RegT) (q : List Ent) (root : List Var) : Bool := q.all fun e => and (e.okB T.g) <|
  allB (Nat.pow 2 e.l₁) fun m₁ => allB (Nat.pow 2 e.l₂) fun m₂ =>
    or (not (and (lvB e.l₁ m₁) (lvB e.l₂ m₂))) (root.any (mtB T (1024 * e.j₁ + m₁) (1024 * e.j₂ + m₂) e.f))

/-- The relabelling number `r`: `j ↦ r + j` for `r < g`, `j ↦ r - j` for `g ≤ r < 2 g`. -/
def sig (g r j : ℕ) : ℕ := cond (Nat.blt r g) ((r + j) % g) ((r + (g - j)) % g)

/-- The name `x` is at level `l` of branch `j`. -/
def atB (j l x : ℕ) : Bool := and (Nat.beq (x / 1024) j) (lvB l (x % 1024))

/-- `v` is `le x y f'` with `f' ≤ e.f` and `x`, `y` a pair of the entry `e` relabelled by `r`. -/
def relB (T : RegT) (e : Ent) (r : ℕ) : Var → Bool
  | .le x y f' => and (Nat.ble f' e.f) (or
      (and (atB (sig T.g r e.j₁) e.l₁ (T.cd x)) (atB (sig T.g r e.j₂) e.l₂ (T.cd y)))
      (and (atB (sig T.g r e.j₁) e.l₁ (T.cd y)) (atB (sig T.g r e.j₂) e.l₂ (T.cd x))))
  | _ => false

/-- Every variable of `neg` belongs to a relabelled pair of a property in `done`. -/
def chNeg (T : RegT) (done : List (List Ent)) (neg : List Var) : Bool :=
  neg.all fun v => done.any fun q => q.any fun e => and (e.okB T.g) (not (allB (2 * T.g) fun r => not (relB T e r v)))

/-- **A case list**: refutations for the first property of `todo` without those of `done`, and so on. -/
def Cases (T : RegT) (n : ℕ) : List (List Ent) → List (List Ent) → Prop
  | done, [] => ∃ neg, chNeg T done neg = true ∧ Ref T n [] neg []
  | done, q :: todo => (∃ neg root, chNeg T done neg = true ∧ chRoot T q root = true ∧ Ref T n [] neg root) ∧
      Cases T n (q :: done) todo

lemma okB_iff {g : ℕ} {e : Ent} : e.okB g = true ↔ e.j₁ < g ∧ e.j₂ < g ∧ e.l₁ ≤ 10 ∧ e.l₂ ≤ 10 := by
  simp only [Ent.okB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]

lemma sig_lt {g r j : ℕ} (hg : 0 < g) : sig g r j < g := by
  unfold sig; cases Nat.blt r g <;> exact Nat.mod_lt _ hg

/-- A relabelled cycle: `σ` is the shift or reflection number `r`. -/
lemma exists_relabel {g : ℕ} {c y : ZMod g → V} (lab : Lab G c y) (r : ℕ) : ∃ c' y' : ZMod g → V, Lab G c' y' ∧
    ∀ j < g, c' j = c (sig g r j) ∧ y' j = y (sig g r j) := by
  cases hr : Nat.blt r g with
  | true =>
    refine ⟨_, _, lab.shift (r : ZMod g), fun j _ => ?_⟩
    have : ((sig g r j : ℕ) : ZMod g) = r + j := by
      unfold sig; rw [hr, cond_true, ZMod.natCast_mod, Nat.cast_add]
    rw [this]; exact ⟨rfl, rfl⟩
  | false =>
    refine ⟨_, _, lab.reflect (r : ZMod g), fun j hj => ?_⟩
    have : ((sig g r j : ℕ) : ZMod g) = r - j := by
      unfold sig
      rw [hr, cond_false, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hj.le, ZMod.natCast_self]; ring
    rw [this]; exact ⟨rfl, rfl⟩

/-- The map of the names gives the map of the numbered nodes. -/
theorem rmap_of_reg {T : RegT} (hT : T.ok = true) {key : V → κ} {Φ : ℕ → V} (hΦ : IsReg G T.g key Φ) :
    RMap T G key fun x => Φ (T.cd x) := by
  obtain ⟨h1, h2, h3, -⟩ := RegT.ok_iff.mp hT
  have hcode : ∀ x < T.K, intB T.g (T.cd x) = true ∧
      (∀ i < 3, nbB T.g (T.cd x) (T.cd (T.nb x i)) = true) ∧
      T.cd (T.nb x 0) ≠ T.cd (T.nb x 1) ∧ T.cd (T.nb x 0) ≠ T.cd (T.nb x 2) ∧
      T.cd (T.nb x 1) ≠ T.cd (T.nb x 2) ∧ (T.cd x % 1024 = 0 ∨
        (T.cd (T.nb x 1) = nb T.g (T.cd x) 1 ∧ T.cd (T.nb x 2) = nb T.g (T.cd x) 2)) := by
    intro x hx
    have := allB_iff.mp h2 x hx
    simp only [Bool.and_eq_true, allB_iff, RegT.nbeq_iff, Bool.or_eq_true, RegT.beq_iff] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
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

/-- **One case.** A labelled cycle whose relabellings have none of the properties `done`, and which has the
property `q` if `root` is not empty, satisfies the clause families with the assumptions `neg`, `root`. -/
theorem exists_cinp {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) (hg : 3 ≤ T.g) {n : ℕ}
    (geo : Geo G n T.g T.d) {c y : ZMod T.g → V} (lab : Lab G c y) {done : List (List Ent)} {neg root : List Var}
    (hd : ∀ q ∈ done, ∀ c y : ZMod T.g → V, Lab G c y → ¬ HasL G c y q) (hn : chNeg T done neg = true)
    (hr : root = [] ∨ ∃ q, chRoot T q root = true ∧ HasL G c y q) : ∃ W, CInp T n [] neg root W := by
  let key : V → Lex (Fin T.g → ℕ) := fun v => toLex fun i => G.dist (c (i : ℕ)) v
  obtain ⟨Φ, hΦ, hs⟩ := exists_reg geo.cubic hg lab.cyc
    (fun k => ⟨lab.adj k, lab.ne1 k, lab.ne2 k⟩) key
  have m := rmap_of_reg hT hΦ
  have hsr := RegT.src_spec (RegT.ok_iff.mp hT).2.2.1
  have hs' : ∀ j < T.g, Φ (T.cd (T.sr j)) = c j := fun j hj => by rw [(hsr j hj).1]; exact (hs j).1
  have S : Setup T n [] [] G fun x => Φ (T.cd x) :=
    { adj := m.adj
      inj := m.inj
      ok := hT
      cand := hC
      geo := geo
      ex := by simp
      root := by simp
      lex := by
        intro x hx h0 i hi he
        by_contra hlt
        push Not at hlt
        refine absurd (m.ord x hx h0) (not_le.mpr ?_)
        refine ⟨⟨i, hi⟩, fun j hj => ?_, ?_⟩
        · have := he j hj
          rw [hs' j j.2] at this
          exact this.symm
        · rw [hs' i hi] at hlt
          exact hlt }
  refine ⟨_, cinp_iff.mpr ⟨S.inputs, by simp, fun v hv hV => ?_, fun h0 => ?_⟩⟩
  · -- an excluded pair
    have h1 := List.all_eq_true.mp hn v hv
    obtain ⟨q, hq, h2⟩ := List.any_eq_true.mp h1
    obtain ⟨e, he, h3⟩ := List.any_eq_true.mp h2
    rw [Bool.and_eq_true] at h3
    obtain ⟨hok, h4⟩ := h3
    obtain ⟨j1, j2, l1, l2⟩ := okB_iff.mp hok
    have h5 : ∃ r, relB T e r v = true := by
      by_contra hno
      push Not at hno
      have : allB (2 * T.g) (fun r => !relB T e r v) = true := allB_iff.mpr fun r _ => by
        rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (hno r)
      rw [this] at h4; exact absurd h4 (by decide)
    obtain ⟨r, h6⟩ := h5
    obtain ⟨c', y', lab', hcy⟩ := exists_relabel lab r
    have at_lv : ∀ (j l x : ℕ), j < T.g → l ≤ 10 → atB (sig T.g r j) l (T.cd x) = true →
        Lv G (c' j) (y' j) l (Φ (T.cd x)) := by
      intro j l x hj hl h
      simp only [atB, Bool.and_eq_true, RegT.beq_iff] at h
      have := hΦ.lv_of_code (sig_lt (g := T.g) (r := r) (j := j) (by omega)) (hs _).1 (hs _).2 hl h.2
      rw [(hcy j hj).1, (hcy j hj).2]
      rwa [← h.1, show 1024 * (T.cd x / 1024) + T.cd x % 1024 = T.cd x by omega, h.1] at this
    cases v with
    | le x z f' =>
      simp only [relB, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h6
      have hV' : G.dist (Φ (T.cd x)) (Φ (T.cd z)) ≤ f' := hV
      obtain ⟨hf, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩ := h6
      · exact hd q hq c' y' lab' ⟨e, he, _, _, at_lv _ _ _ j1 l1 a1, at_lv _ _ _ j2 l2 a2, hV'.trans hf⟩
      · exact hd q hq c' y' lab' ⟨e, he, _, _, at_lv _ _ _ j1 l1 a1, at_lv _ _ _ j2 l2 a2, by
          rw [SimpleGraph.dist_comm]; exact hV'.trans hf⟩
    | red x => exact absurd h6 (by simp [relB])
    | pt w z => exact absurd h6 (by simp [relB])
    | cnt s t lo hi j => exact absurd h6 (by simp [relB])
    | eq x i => exact absurd h6 (by simp [relB])
  · -- the property of the case
    rcases hr with hr | ⟨q, hq, e, he, u, v, hu, hv, hd⟩
    · exact absurd hr h0
    have h1 := List.all_eq_true.mp hq e he
    simp only [Bool.and_eq_true, allB_iff, Bool.or_eq_true, Bool.not_eq_true', Nat.pow_eq] at h1
    obtain ⟨hok, h1⟩ := h1
    obtain ⟨j1, j2, l1, l2⟩ := okB_iff.mp hok
    obtain ⟨m1, k1, k2, rfl⟩ := hΦ.code_of_lv geo.cubic j1 (hs _).1 (hs _).2 l1 hu
    obtain ⟨m2, k3, k4, rfl⟩ := hΦ.code_of_lv geo.cubic j2 (hs _).1 (hs _).2 l2 hv
    have h2 : root.any (mtB T (1024 * e.j₁ + m1) (1024 * e.j₂ + m2) e.f) = true := by
      rcases h1 m1 k1 m2 k3 with h | h
      · rw [k2, k4] at h; exact absurd h (by decide)
      · exact h
    obtain ⟨w, hw, h3⟩ := List.any_eq_true.mp h2
    refine ⟨w, hw, ?_⟩
    cases w with
    | le x z f' =>
      simp only [mtB, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, RegT.beq_iff] at h3
      show G.dist (Φ (T.cd x)) (Φ (T.cd z)) ≤ f'
      obtain ⟨hf, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩ := h3
      · rw [a1, a2]; exact hd.trans hf
      · rw [a1, a2, SimpleGraph.dist_comm]; exact hd.trans hf
    | red x => exact absurd h3 (by simp [mtB])
    | pt w z => exact absurd h3 (by simp [mtB])
    | cnt s t lo hi j => exact absurd h3 (by simp [mtB])
    | eq x i => exact absurd h3 (by simp [mtB])

/-- **No cycle of length `g` in girth `g`**, given a case list. -/
theorem no_girth {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) (hg : 3 ≤ T.g) {n : ℕ}
    (geo : Geo G n T.g T.d) : ∀ (todo done : List (List Ent)), Cases T n done todo →
      (∀ q ∈ done, ∀ c y : ZMod T.g → V, Lab G c y → ¬ HasL G c y q) →
      ∀ c : ZMod T.g → V, ¬ IsCycleMap G T.g c
  | [], done, ⟨neg, h1, h2⟩, hd, c, hc => by
    obtain ⟨y, lab⟩ := exists_lab geo.cubic hg hc
    obtain ⟨W, hW⟩ := exists_cinp hT hC hg geo lab hd h1 (Or.inl rfl)
    exact h2 W hW
  | q :: todo, done, ⟨⟨neg, root, h1, h2, h3⟩, h4⟩, hd, c, hc => by
    by_cases hq : ∀ c y : ZMod T.g → V, Lab G c y → ¬ HasL G c y q
    · exact no_girth hT hC hg geo todo (q :: done) h4 (fun q' hq' => by
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact hq
        · exact hd q' hq') c hc
    · push Not at hq
      obtain ⟨c', y', lab, hl⟩ := hq
      obtain ⟨W, hW⟩ := exists_cinp hT hC hg geo lab hd h1 (Or.inr ⟨q, h2, hl⟩)
      exact h3 W hW

end LeapsInBounds.Proofs.CubicRegD

module

public import LeapsInBounds.Proofs.CubicRegionXPlan
public import LeapsInBounds.Proofs.CubicRegionYDefs
import Mathlib.Tactic

/-!
# The region of a short cycle: every graph satisfies the families with blocks, and the cases

`valY`: `valX` with the meaning of `pb`. `SetupX.inputsY`: the families of `InputsY` hold in every graph.
`RefY`, `RefY.split`, `RefY.mono`, `forb_of_refY`: as `RefX` and so on, so that these refutations can be mixed with the others.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LeapsInBounds.Proofs.CubicRegion

open SimpleGraph Finset SatKernel LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Clauses -/

/-- Truth of a literal. -/
def litY (W : VarY → Prop) (q : Bool × VarY) : Prop := if q.1 then W q.2 else ¬ W q.2

@[simp] lemma litY_true {W : VarY → Prop} {v : VarY} : litY W (true, v) ↔ W v := by simp [litY]
@[simp] lemma litY_false {W : VarY → Prop} {v : VarY} : litY W (false, v) ↔ ¬ W v := by simp [litY]

theorem refutes_ofY {W : VarY → Prop} {l : List (Bool × VarY)} (h : ∃ q ∈ l, litY W q) : Refutes W l := by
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
      · exact absurd (litY_true.mp h) hv
      · exact ih h
    | false =>
      intro hv
      rcases h with h | h
      · exact absurd hv (litY_false.mp h)
      · exact ih h

/-- A clause of the old variables, for the larger type. -/
theorem refutes_mapE {W : VarY → Prop} : ∀ {l : List (Bool × VarX)}, Refutes (fun v => W (emb v)) l → Refutes W (mapE l)
  | [], h => h
  | (true, _) :: _, h => fun hv => refutes_mapE (h hv)
  | (false, _) :: _, h => fun hv => refutes_mapE (h hv)

/-! ### The valuation -/

/-- The meaning of the variables. -/
def valY (T : RegT) (G : SimpleGraph V) (ks : List ℕ) (Φ : ℕ → V) : VarY → Prop
  | .le a b f => valX T G ks Φ (.le a b f)
  | .red x => valX T G ks Φ (.red x)
  | .pt w z => valX T G ks Φ (.pt w z)
  | .cnt s t lo hi j => valX T G ks Φ (.cnt s t lo hi j)
  | .ek x i => valX T G ks Φ (.ek x i)
  | .xc s f l lo hi j => valX T G ks Φ (.xc s f l lo hi j)
  | .pb w v => ∃ z ∈ blkL T v, valX T G ks Φ (.pt w z)

lemma valY_emb {T : RegT} {ks : List ℕ} {Φ : ℕ → V} : (fun v => valY T G ks Φ (emb v)) = valX T G ks Φ := by
  funext v; cases v <;> rfl

lemma valY_emb' {T : RegT} {ks : List ℕ} {Φ : ℕ → V} (v : VarX) : valY T G ks Φ (emb v) = valX T G ks Φ v :=
  congrFun valY_emb v

namespace SetupX

variable {T : RegT} {n : ℕ} {ks gx : List ℕ} {Φ : ℕ → V} (S : SetupX T n ks gx G Φ)
include S

local notation "W" => valX T G ks Φ
local notation "Y" => valY T G ks Φ

/-- A pointer goes to a possible target. -/
lemma pt_tg {w z : ℕ} (hw : w < T.N) (h : W (.pt w z)) : tgB T w z = true := by
  obtain ⟨h1, h2, -⟩ := h
  have := S.tg hw (by rw [h1]; exact h2)
  rwa [h1] at this

omit S in
lemma ptsY_mem {w z : ℕ} (h : tgB T w z = true) : ∀ {l : List ℕ}, z ∈ l → (true, VarY.pt w z) ∈ ptsY T w l
  | a :: l, hz => by
    have hr : ptsY T w (a :: l) = cond (tgB T w a) ((true, .pt w a) :: ptsY T w l) (ptsY T w l) := rfl
    rw [hr]
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [h]; exact List.mem_cons_self
    · have := ptsY_mem h hz
      cases tgB T w a with
      | true => exact List.mem_cons_of_mem _ this
      | false => exact this

omit S in
lemma ptrY_mem {w z : ℕ} (h : tgB T w z = true) (hc : covB T w z = false) : ∀ (n : ℕ) (a : List (Bool × VarY)), z < n ∨
    (true, VarY.pt w z) ∈ a → (true, VarY.pt w z) ∈ ptrY T w n a := by
  intro n
  induction n with
  | zero =>
    intro a ha
    rcases ha with ha | ha
    · omega
    · exact ha
  | succ n ih =>
    intro a ha
    have : ptrY T w (n + 1) a = ptrY T w n (cond (tgB T w n) (cond (covB T w n) a ((true, .pt w n) :: a)) a) := rfl
    rw [this]
    apply ih
    rcases ha with ha | ha
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h1 | rfl
      · exact Or.inl h1
      · rw [h, hc]; exact Or.inr List.mem_cons_self
    · right
      cases tgB T w n with
      | true =>
        cases covB T w n with
        | true => exact ha
        | false => exact List.mem_cons_of_mem _ ha
      | false => exact ha

omit S in
lemma pbsY_mem' {w : ℕ} {q : Bool × VarY} : ∀ (n : ℕ) (a : List (Bool × VarY)), q ∈ a → q ∈ pbsY T w n a := by
  intro n
  induction n with
  | zero => intro a ha; exact ha
  | succ n ih =>
    intro a ha
    have : pbsY T w (n + 1) a = pbsY T w n (cond (useB T w n) ((true, .pb w n) :: a) a) := rfl
    rw [this]
    apply ih
    cases useB T w n with
    | true => exact List.mem_cons_of_mem _ ha
    | false => exact ha

omit S in
lemma pbsY_mem {w v : ℕ} (h : useB T w v = true) : ∀ (n : ℕ) (a : List (Bool × VarY)), v < n →
    (true, VarY.pb w v) ∈ pbsY T w n a := by
  intro n
  induction n with
  | zero => intro a ha; omega
  | succ n ih =>
    intro a ha
    have : pbsY T w (n + 1) a = pbsY T w n (cond (useB T w n) ((true, .pb w n) :: a) a) := rfl
    rw [this]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h1 | rfl
    · exact ih _ h1
    · rw [h]; exact pbsY_mem' _ _ List.mem_cons_self

/-- The pointer of a node that is not its representative goes to a used block or to a node outside them. -/
lemma ptb_mem {w : ℕ} (hw : w < T.N) (h : rep T.K Φ (Φ w) ≠ w)
    (h2 : T.K ≤ w → rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0) :
    ∃ q ∈ pbsY T w T.K (ptrY T w T.K []), litY Y q := by
  have ht := S.tg hw h
  have hW : W (.pt w (rep T.K Φ (Φ w))) := ⟨rfl, h, h2⟩
  cases hc : covB T w (rep T.K Φ (Φ w)) with
  | false => exact ⟨_, pbsY_mem' _ _ (ptrY_mem ht hc _ _ (Or.inl (S.repK _).1)), litY_true.mpr hW⟩
  | true =>
    obtain ⟨v, hv⟩ : ∃ v, inuB T w v (rep T.K Φ (Φ w)) = true := by
      simp only [covB, Bool.or_eq_true] at hc
      rcases hc with h | h | h <;> exact ⟨_, h⟩
    simp only [inuB, Bool.and_eq_true, Nat.blt_eq] at hv
    exact ⟨_, pbsY_mem hv.2.1 _ _ hv.1, litY_true.mpr ⟨_, memB_iff.mp hv.2.2, hW⟩⟩

omit S in
lemma farB_iff {w s h : ℕ} : ∀ {l : List ℕ}, farB T w s h l = true ↔ ∀ z ∈ l, tgB T w z = true → T.rd z s ≤ h
  | [] => by simp [farB]
  | a :: l => by
    have hr : farB T w s h (a :: l) = ((!(tgB T w a) || Nat.ble (T.rd a s) h) && farB T w s h l) := rfl
    rw [hr, Bool.and_eq_true, farB_iff, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, List.forall_mem_cons]
    refine and_congr ⟨fun h1 h2 => ?_, fun h1 => ?_⟩ Iff.rfl
    · rcases h1 with h1 | h1
      · rw [h2] at h1; exact absurd h1 (by decide)
      · exact h1
    · cases h2 : tgB T w a with
      | true => exact Or.inr (h1 h2)
      | false => exact Or.inl rfl

lemma y_same {x z : ℕ} (h : Y (emb (leX x z 0))) : Φ x = Φ z := by
  rw [valY_emb', leX_iff] at h
  exact (S.geo.eq_of_dist (by rw [SimpleGraph.dist_comm]; omega))

/-- **Every graph satisfies the families with blocks.** -/
theorem inputsY {pos neg root : List VarX} (hc : CInpX T n ks gx pos neg root W) : InputsY T n ks gx pos neg root Y where
  base := by rw [valY_emb]; exact hc
  rtE h := refutes_mapE (by rw [valY_emb]; exact hc.rt h)
  seesE w z h := refutes_mapE (by rw [valY_emb]; exact hc.base.sees w z h)
  totxE s p₁ p₂ p₃ p₄ h := refutes_mapE (by rw [valY_emb]; exact hc.base.totx s p₁ p₂ p₃ p₄ h)
  ptcb w h := by
    have hw := Nat.blt_eq.mp h
    apply refutes_ofY
    by_cases h1 : rep T.K Φ (Φ w) = w
    · exact ⟨_, List.mem_cons_self, litY_false.mpr (not_not.mpr h1)⟩
    · obtain ⟨q, hq, h2⟩ := S.ptb_mem (hw.trans_le (RegT.K_le_N S.ckNb)) h1 (fun h => by omega)
      exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩
  ptlb w h := by
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    apply refutes_ofY
    by_cases h1 : rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0
    · obtain ⟨q, hq, h2⟩ := S.ptb_mem h.2 (by have := (S.repK (Φ w)).1; omega) (fun _ => h1)
      exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩
    · exact ⟨_, List.mem_cons_self, litY_true.mpr h1⟩
  pbd w v h := by
    apply refutes_ofY
    by_cases h1 : Y (.pb w v)
    · obtain ⟨z, hz, h2⟩ := h1
      exact ⟨_, List.mem_cons_of_mem _ (ptsY_mem (S.pt_tg (Nat.blt_eq.mp h) h2) hz), litY_true.mpr h2⟩
    · exact ⟨_, List.mem_cons_self, litY_false.mpr h1⟩
  pbu w v z h h1 h2 := h2 ⟨z, memB_iff.mp h, h1⟩
  pbh w v s h hs h1 h2 := by
    simp only [Bool.and_eq_true, Nat.blt_eq, farB_iff] at hs
    obtain ⟨hw, hsK, hf⟩ := hs
    obtain ⟨z, hz, h3⟩ := h1
    have h4 := hf z hz (S.pt_tg hw h3)
    obtain ⟨hzK, he, -, -⟩ := S.pt_spec h3
    have h5 := S.map.dist_le S.ok S.geo hsK (hzK.trans_le (RegT.K_le_N S.ckNb))
    rw [valY_emb', leX_iff, ← he] at h2
    exact h2 (h5.trans h4)
  pbr w v _ h1 h2 := by
    obtain ⟨z, -, h3⟩ := h1
    exact f_rdc (T := T) (G := G) (ks := ks) (Φ := Φ) w z h3 h2
  pbl w v p h h1 h2 := by
    obtain ⟨z, -, h3⟩ := h1
    exact f_rdl (T := T) (G := G) (ks := ks) (Φ := Φ) w z p h h3 h2
  sam x z h h1 h2 := by
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    have h3 : rep T.K Φ (Φ x) = x := not_not.mp h2
    rw [S.y_same h1] at h3
    have := RMap.rep_le (T := T) (Φ := Φ) (h.1.trans h.2)
    omega
  smp x z h h1 h2 h3 := by
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    have h4 : rep T.K Φ (Φ z) = z := not_not.mp h2
    refine h3 (show W (.pt x z) from ⟨by rw [S.y_same h1, h4], by omega, fun hK => by omega⟩)
  smq x z p h h1 h2 h3 h5 := by
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, RegT.beq_iff] at h
    obtain ⟨hz, hx, rfl⟩ := h
    have h4 : rep T.K Φ (Φ z) = z := not_not.mp h2
    exact h5 (show W (.pt x z) from ⟨by rw [S.y_same h1, h4], by omega, fun _ => not_not.mp h3⟩)

end SetupX

/-! ### Refutations -/

/-- No valuation satisfies the families with blocks and the assumptions. -/
def RefY (T : RegT) (n : ℕ) (ks gx : List ℕ) (pos neg root : List VarX) : Prop :=
  ∀ V, ¬ InputsY T n ks gx pos neg root V

/-- The assumptions as statements. -/
lemma InputsY.asm {T : RegT} {n : ℕ} {ks gx : List ℕ} {pos neg root pos' neg' root' : List VarX} {gx' : List ℕ}
    {V : VarY → Prop} (h : InputsY T n ks gx pos neg root V) (hg : ∀ q ∈ gx', q ∈ gx) (hp : ∀ v ∈ pos', V (emb v))
    (hn : ∀ v ∈ neg', ¬ V (emb v)) (hr : root' = [] ∨ ∃ v ∈ root', V (emb v)) :
    InputsY T n ks gx' pos' neg' root' V :=
  have hc : CInpX T n ks gx' pos' neg' root' (fun v => V (emb v)) :=
    cinpX_iff.mpr ⟨h.base.base.mono hg, hp, hn, fun h0 => hr.resolve_left h0⟩
  { h with
    base := hc
    rtE := fun h0 => refutes_mapE (hc.rt h0) }

/-- **Case distinction** on a variable. -/
theorem RefY.split {T : RegT} {n : ℕ} {ks gx : List ℕ} {pos neg root : List VarX} (v : VarX)
    (h1 : RefY T n ks gx (v :: pos) neg root) (h2 : RefY T n ks gx pos (v :: neg) root) :
    RefY T n ks gx pos neg root := by
  intro V h
  obtain ⟨-, b, c, d⟩ := cinpX_iff.mp h.base
  have hr : root = [] ∨ ∃ v ∈ root, V (emb v) := by
    by_cases h0 : root = []
    · exact Or.inl h0
    · exact Or.inr (d h0)
  by_cases hv : V (emb v)
  · exact h1 V (h.asm (fun _ hq => hq) (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact b w hw) c hr)
  · exact h2 V (h.asm (fun _ hq => hq) b (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact c w hw) hr)

/-- **Fewer assumptions** are enough. -/
theorem RefY.mono {T : RegT} {n : ℕ} {ks gx gx' : List ℕ} {pos neg root pos' neg' root' : List VarX}
    (h : RefY T n ks gx' pos' neg' root') (hg : ∀ q ∈ gx', q ∈ gx)
    (hp : ∀ v ∈ pos', v ∈ pos) (hn : ∀ v ∈ neg', v ∈ neg)
    (hr : root' = [] ∨ (root ≠ [] ∧ ∀ v ∈ root, v ∈ root')) : RefY T n ks gx pos neg root := by
  intro V hV
  obtain ⟨-, b, c, d⟩ := cinpX_iff.mp hV.base
  refine h V (hV.asm hg (fun v hv => b v (hp v hv)) (fun v hv => c v (hn v hv)) ?_)
  rcases hr with hr | ⟨hr, h1⟩
  · exact Or.inl hr
  · obtain ⟨v, hv, h2⟩ := d hr
    exact Or.inr ⟨v, h1 v hv, h2⟩

/-- `RefY.mono` with one Boolean check. -/
theorem RefY.monoB {T : RegT} {n : ℕ} {ks gx gx' : List ℕ} {pos neg root pos' neg' root' : List VarX}
    (h : RefY T n ks gx' pos' neg' root')
    (hb : (gx'.all (fun q => decide (q ∈ gx)) && (pos'.all (fun v => decide (v ∈ pos)) &&
      (neg'.all (fun v => decide (v ∈ neg)) &&
        (root'.isEmpty || (!root.isEmpty && root.all (fun v => decide (v ∈ root'))))))) = true) :
    RefY T n ks gx pos neg root := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hb
  exact h.mono hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

/-- A refutation of the families without blocks is one of the families with blocks. -/
theorem RefX.toY {T : RegT} {n : ℕ} {ks gx : List ℕ} {pos neg root : List VarX} (h : RefX T n ks gx pos neg root) :
    RefY T n ks gx pos neg root := fun _ hV => h _ hV.base

/-- **One case.** -/
theorem exists_inputsY {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) (hg : 3 ≤ T.g) (hg' : T.g ≤ 16) {n : ℕ}
    (geo : Geo G n T.g) {c y : ZMod T.g → V} (lab : Lab G c y) {done : List (List Ent)} {ks gx : List ℕ}
    {neg root : List VarX} (hd : ∀ q ∈ done, ∀ c y : ZMod T.g → V, Lab G c y → ¬ HasL G c y q)
    (hk : chKs T ks = true) (hx : chGx done gx = true) (hn : chNegX T done neg = true)
    (hr : root = [] ∨ ∃ q, chRootX T q root = true ∧ HasL G c y q) : ∃ W, InputsY T n ks gx [] neg root W := by
  obtain ⟨κ, _, key, Φ, hΦ, hs, S⟩ := exists_setupX (gx := gx) hT hC hg geo lab hk (not_of_chGx hg' hd hx)
  refine ⟨_, S.inputsY (cinpX_iff.mpr ⟨S.inputs, by simp, fun v hv => not_of_chNegX hg lab hΦ hs hd hn ks v hv, fun h0 => ?_⟩)⟩
  rcases hr with hr | ⟨q, hq, hl⟩
  · exact absurd hr h0
  · exact exists_of_chRootX geo.cubic hΦ hs hq hl ks

/-- **The case follows from a refutation of the families with blocks.** -/
theorem forb_of_refY {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) {n : ℕ} {done : List (List Ent)}
    {q : Option (List Ent)} {ks gx : List ℕ} {neg root : List VarX} (h : RefY T n ks gx [] neg root)
    (hc : chCase T done q ks gx neg root = true) : Forb T.g n done q := by
  simp only [chCase, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨g1, g2, h1, h2, h3, h4⟩ := hc
  intro V _ _ G _ geo hd c y lab hq
  obtain ⟨W, hW⟩ := exists_inputsY (n := n) (root := root) hT hC g1 g2 geo lab hd h1 h2 h3 (by
    cases q with
    | none => exact Or.inl (List.isEmpty_iff.mp h4)
    | some q => exact Or.inr ⟨q, h4, hq⟩)
  exact h W hW

end LeapsInBounds.Proofs.CubicRegion

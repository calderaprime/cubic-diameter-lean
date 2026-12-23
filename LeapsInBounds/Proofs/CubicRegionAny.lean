module

public import LeapsInBounds.Proofs.CubicRegionLevels
public import LeapsInBounds.Proofs.CubicRegionMore
import Mathlib.Order.PiLex
import Mathlib.Tactic

/-!
# The region of a short cycle, 9: case lists and cubes, for any girth and any number of vertices

`Ref T n pos neg root`: the clause families with these assumptions (`CInp`) are refuted.
* `Ref.split`: a case distinction on any variable; `Ref.mono`: assumptions that were not needed.
* A property of a labelled cycle is a list of entries `⟨j₁, l₁, j₂, l₂, f⟩`: some vertex at level `l₁`
  of branch `j₁` and some vertex at level `l₂` of branch `j₂` are at distance at most `f`.
* `Cases T n done todo`: refutations for "the first property of `todo` holds, those of `done` hold for no
  labelling of any cycle", and so on; the last one: no property holds.
* `no_girth`: with such a case list there is no cycle of length `g` in a graph of girth `g`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegion

open SimpleGraph Finset SatKernel LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles

deriving instance DecidableEq for Var

/-! ### Refutations with assumptions -/

lemma nthV_mem : ∀ {l : List Var} {i : ℕ}, i < l.length → nthV l i ∈ l
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | v :: l, 0, _ => List.mem_cons_self
  | v :: l, i + 1, h => List.mem_cons_of_mem _ (nthV_mem (l := l) (i := i) (by simpa using h))

lemma exists_nthV : ∀ {l : List Var} {v : Var}, v ∈ l → ∃ i < l.length, nthV l i = v
  | w :: l, v, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, e⟩ := exists_nthV h
      exact ⟨i + 1, by simpa using hi, e⟩

theorem cinp_iff {T : RegT} {n : ℕ} {pos neg root : List Var} {V : Var → Prop} :
    CInp T n pos neg root V ↔ Inputs T n [] [] V ∧ (∀ v ∈ pos, V v) ∧ (∀ v ∈ neg, ¬ V v) ∧
      (root ≠ [] → ∃ v ∈ root, V v) := by
  constructor
  · intro h
    refine ⟨h.base, fun v hv => ?_, fun v hv hV => ?_, fun hr => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := exists_nthV hv
      by_contra hn; exact h.pos i (Nat.blt_eq.mpr hi) hn
    · obtain ⟨i, hi, rfl⟩ := exists_nthV hv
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
    refine ⟨h1, fun i hi hn => hn (h2 _ (nthV_mem (Nat.blt_eq.mp hi))),
      fun i hi hV => h3 _ (nthV_mem (Nat.blt_eq.mp hi)) hV, fun hr => ?_⟩
    obtain ⟨v, hv, hV⟩ := h4 (by rintro rfl; exact absurd hr (by decide))
    exact refutes_of ⟨_, List.mem_map.mpr ⟨v, hv, rfl⟩, lit_true.mpr hV⟩

/-- No valuation satisfies the clause families and the assumptions. -/
def Ref (T : RegT) (n : ℕ) (pos neg root : List Var) : Prop := ∀ V, ¬ CInp T n pos neg root V

/-- **Case distinction** on a variable. -/
theorem Ref.split {T : RegT} {n : ℕ} {pos neg root : List Var} (v : Var)
    (h1 : Ref T n (v :: pos) neg root) (h2 : Ref T n pos (v :: neg) root) : Ref T n pos neg root := by
  intro V h
  obtain ⟨a, b, c, d⟩ := cinp_iff.mp h
  by_cases hv : V v
  · exact h1 V (cinp_iff.mpr ⟨a, fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact b w hw, c, d⟩)
  · exact h2 V (cinp_iff.mpr ⟨a, b, fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact c w hw, d⟩)

/-- **Fewer assumptions** are enough. -/
theorem Ref.mono {T : RegT} {n : ℕ} {pos neg root pos' neg' root' : List Var} (h : Ref T n pos' neg' root')
    (hp : ∀ v ∈ pos', v ∈ pos) (hn : ∀ v ∈ neg', v ∈ neg)
    (hr : root' = [] ∨ (root ≠ [] ∧ ∀ v ∈ root, v ∈ root')) : Ref T n pos neg root := by
  intro V hV
  obtain ⟨a, b, c, d⟩ := cinp_iff.mp hV
  refine h V (cinp_iff.mpr ⟨a, fun v hv => b v (hp v hv), fun v hv => c v (hn v hv), fun h0 => ?_⟩)
  rcases hr with hr | ⟨hr, h1⟩
  · exact absurd hr h0
  · obtain ⟨v, hv, h2⟩ := d hr
    exact ⟨v, h1 v hv, h2⟩

/-- A refutation of the old form (`ex`, `root` lists of pairs at distance bound `4`). -/
theorem ref_of_inputs {T : RegT} {n : ℕ} {ex rt : List (ℕ × ℕ)} (h : ∀ V, ¬ Inputs T n ex rt V) :
    Ref T n [] (ex.map fun p => leV p.1 p.2 4) (rt.map fun p => leV p.1 p.2 4) := by
  intro V hV
  obtain ⟨a, -, c, d⟩ := cinp_iff.mp hV
  have pair : ∀ (l : List (ℕ × ℕ)) (x y : ℕ), pairB l x y = true → (x, y) ∈ l := by
    intro l x y hl
    induction l with
    | nil => exact absurd (show false = true from hl) (by decide)
    | cons p l ih =>
      have : pairB (p :: l) x y = ((Nat.beq p.1 x && Nat.beq p.2 y) || pairB l x y) := rfl
      rw [this, Bool.or_eq_true, Bool.and_eq_true, RegT.beq_iff, RegT.beq_iff] at hl
      rcases hl with hl | hl
      · rw [← hl.1, ← hl.2]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hl)
  exact h V { a with
    excl := fun x y hxy h1 => c _ (List.mem_map.mpr ⟨(x, y), pair _ _ _ hxy, rfl⟩) h1
    root := fun hr => by
      obtain ⟨v, hv, h1⟩ := d (by
        cases rt with
        | nil => exact absurd hr (by decide)
        | cons _ _ => simp)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact refutes_of ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, lit_true.mpr h1⟩ }

end LeapsInBounds.Proofs.CubicRegion

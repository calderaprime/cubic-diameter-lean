module

public import LeapsInBounds.Proofs.CubicRegionVal
public import LeapsInBounds.Proofs.CubicRegionProb
import Mathlib.Order.PiLex
import Mathlib.Tactic

/-!
# The region of a short cycle, 7: from a cycle to the clause families, and the case split

`Lab G c y`: `c` a cycle of length `g`, `y k` the third neighbour of `c k`; shifting or reflecting the
labels gives the same (`Lab.shift`, `Lab.reflect`).
* `exists_inputs`: in a connected cubic graph on `n` vertices of diameter at most 5 without cycles
  shorter than `g`, a cycle of length `g` gives a valuation with all clause families.
* `no_cycle8`, `no_cycle9`: for `n = 88`, a refutation of `InpG8` excludes cycles of length 8 in girth 8,
  and refutations of `InpP4`, `InpA4`, `InpP3`, `InpN` exclude cycles of length 9 in girth 9.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegion

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cycle `c` of length `g` with the third neighbours `y k` of its vertices. -/
structure Lab (G : SimpleGraph V) {g : ℕ} (c y : ZMod g → V) : Prop where
  cyc : IsCycleMap G g c
  adj : ∀ k, G.Adj (c k) (y k)
  ne1 : ∀ k, y k ≠ c (k + 1)
  ne2 : ∀ k, y k ≠ c (k - 1)

namespace Lab

variable {g : ℕ} {c y : ZMod g → V} (h : Lab G c y)
include h

theorem shift (r : ZMod g) : Lab G (fun j => c (r + j)) (fun j => y (r + j)) where
  cyc := h.cyc.shift r
  adj k := h.adj _
  ne1 k := by have := h.ne1 (r + k); rwa [add_assoc] at this
  ne2 k := by have := h.ne2 (r + k); rwa [add_sub_assoc] at this

theorem reflect (r : ZMod g) : Lab G (fun j => c (r - j)) (fun j => y (r - j)) where
  cyc := by
    have := (h.cyc.shift r).reflect
    simpa only [← sub_eq_add_neg] using this
  adj k := h.adj _
  ne1 k := by have := h.ne2 (r - k); rwa [sub_sub] at this
  ne2 k := by
    have := h.ne1 (r - k)
    rwa [show r - k + 1 = r - (k - 1) by ring] at this

end Lab

theorem exists_lab (hcub : IsCubic G) {g : ℕ} (hg : 3 ≤ g) {c : ZMod g → V} (hc : IsCycleMap G g c) :
    ∃ y, Lab G c y := by
  obtain ⟨y, hy⟩ := exists_third hcub hg hc
  exact ⟨y, hc, fun k => (hy k).1, fun k => (hy k).2.1, fun k => (hy k).2.2⟩

/-- **A cycle of length `g` in girth `g` gives a valuation with all clause families.** `hex`, `hroot`
translate the pairs of the case. -/
theorem exists_inputs {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) (hg : 3 ≤ T.g) {n : ℕ}
    (geo : Geo G n T.g) {c y : ZMod T.g → V} (lab : Lab G c y) (ex root : List (ℕ × ℕ))
    (hex : ∀ Φ : ℕ → V, (∀ j < T.g, Φ (T.sr j) = c j ∧ Φ (T.sr (T.g + j)) = y j) →
      ∀ p ∈ ex, 4 < G.dist (Φ p.1) (Φ p.2))
    (hroot : ∀ Φ : ℕ → V, (∀ j < T.g, Φ (T.sr j) = c j ∧ Φ (T.sr (T.g + j)) = y j) →
      root ≠ [] → ∃ p ∈ root, G.dist (Φ p.1) (Φ p.2) ≤ 4) :
    ∃ W, Inputs T n ex root W := by
  let key : V → Lex (Fin T.g → ℕ) := fun v => toLex fun i => G.dist (c (i : ℕ)) v
  obtain ⟨Φ, m, hs⟩ := exists_rmap hT geo.cubic hg lab.cyc
    (fun k => ⟨lab.adj k, lab.ne1 k, lab.ne2 k⟩) key
  have S : Setup T n ex root G Φ :=
    { adj := m.adj
      inj := m.inj
      ok := hT
      cand := hC
      geo := geo
      ex := hex Φ hs
      root := hroot Φ hs
      lex := by
        intro x hx h0 i hi he
        by_contra hlt
        push Not at hlt
        refine absurd (m.ord x hx h0) (not_le.mpr ?_)
        refine ⟨⟨i, hi⟩, fun j hj => ?_, ?_⟩
        · have := he j hj
          rw [(hs j j.2).1] at this
          exact this.symm
        · rw [(hs i hi).1] at hlt
          exact hlt }
  exact ⟨_, S.inputs⟩

/-! ### 88 vertices, girth 8 -/

theorem no_cycle8 (h88 : ∀ W, ¬ InpG8 W) (geo : Geo G 88 8) (c : ZMod 8 → V) : ¬ IsCycleMap G 8 c := by
  intro hc
  obtain ⟨y, lab⟩ := exists_lab geo.cubic (by norm_num) hc
  obtain ⟨W, hW⟩ := exists_inputs (T := R8) R8_ok R8_cand (by decide) geo lab [] [] (by simp) (by simp)
  exact h88 W hW

/-! ### 88 vertices, girth 9 -/

/-- The pairs of `exP4` are the pairs `(c i, y j)` with `j = i ± 4`. -/
lemma exP4_spec : ∀ p ∈ exP4, ∃ i : Fin 9, ∃ j : Fin 9, (p = (R9.sr i, R9.sr (9 + j)) ∨
    p = (R9.sr (9 + j), R9.sr i)) ∧ ((j : ℕ) = (i + 4) % 9 ∨ (i : ℕ) = (j + 4) % 9) := by
  decide +kernel

/-- The pairs of `exA4` are the pairs `(y i, y j)` with `j = i ± 4`. -/
lemma exA4_spec : ∀ p ∈ exA4, ∃ i : Fin 9, ∃ j : Fin 9, p = (R9.sr (9 + i), R9.sr (9 + j)) ∧
    ((j : ℕ) = (i + 4) % 9 ∨ (i : ℕ) = (j + 4) % 9) := by
  decide +kernel

/-- The pairs of `exP3` are the pairs `(y i, y j)` with `j = i ± 3`. -/
lemma exP3_spec : ∀ p ∈ exP3, ∃ i : Fin 9, ∃ j : Fin 9, p = (R9.sr (9 + i), R9.sr (9 + j)) ∧
    ((j : ℕ) = (i + 3) % 9 ∨ (i : ℕ) = (j + 3) % 9) := by
  decide +kernel

section nine

variable {c y : ZMod 9 → V} (lab : Lab G c y) {Φ : ℕ → V}
  (hs : ∀ j < 9, Φ (R9.sr j) = c j ∧ Φ (R9.sr (9 + j)) = y j)
include lab hs

lemma far_P4 (H : ∀ c y : ZMod 9 → V, Lab G c y → ¬ G.dist (c 0) (y 4) ≤ 4) :
    ∀ p ∈ exP4, 4 < G.dist (Φ p.1) (Φ p.2) := by
  intro p hp
  obtain ⟨i, j, hpij, hij⟩ := exP4_spec p hp
  have key : 4 < G.dist (c (i : ℕ)) (y (j : ℕ)) := by
    rcases hij with e | e
    · have := H _ _ (lab.shift (i : ℕ))
      simp only [add_zero, not_le] at this
      rwa [e, ZMod.natCast_mod, Nat.cast_add]
    · have := H _ _ (lab.reflect (i : ℕ))
      simp only [sub_zero, not_le] at this
      rwa [show ((j : ℕ) : ZMod 9) = ((i : ℕ) : ZMod 9) - 4 by
        rw [e, ZMod.natCast_mod, Nat.cast_add]; push_cast; ring]
  rcases hpij with rfl | rfl
  · simp only; rw [(hs i i.2).1, (hs j j.2).2]; exact key
  · simp only; rw [(hs i i.2).1, (hs j j.2).2, SimpleGraph.dist_comm]; exact key

lemma far_A4 (H : ∀ c y : ZMod 9 → V, Lab G c y → ¬ G.dist (y 0) (y 4) ≤ 4) :
    ∀ p ∈ exA4, 4 < G.dist (Φ p.1) (Φ p.2) := by
  intro p hp
  obtain ⟨i, j, rfl, hij⟩ := exA4_spec p hp
  simp only
  rw [(hs i i.2).2, (hs j j.2).2]
  rcases hij with e | e
  · have := H _ _ (lab.shift (i : ℕ))
    simp only [add_zero, not_le] at this
    rwa [e, ZMod.natCast_mod, Nat.cast_add]
  · have := H _ _ (lab.shift (j : ℕ))
    simp only [add_zero, not_le] at this
    rwa [SimpleGraph.dist_comm, e, ZMod.natCast_mod, Nat.cast_add]

lemma far_P3 (H : ∀ c y : ZMod 9 → V, Lab G c y → ¬ G.dist (y 0) (y 3) ≤ 4) :
    ∀ p ∈ exP3, 4 < G.dist (Φ p.1) (Φ p.2) := by
  intro p hp
  obtain ⟨i, j, rfl, hij⟩ := exP3_spec p hp
  simp only
  rw [(hs i i.2).2, (hs j j.2).2]
  rcases hij with e | e
  · have := H _ _ (lab.shift (i : ℕ))
    simp only [add_zero, not_le] at this
    rwa [e, ZMod.natCast_mod, Nat.cast_add]
  · have := H _ _ (lab.shift (j : ℕ))
    simp only [add_zero, not_le] at this
    rwa [SimpleGraph.dist_comm, e, ZMod.natCast_mod, Nat.cast_add]

end nine

lemma mem_append' {l₁ l₂ : List (ℕ × ℕ)} {P : ℕ × ℕ → Prop} (h₁ : ∀ p ∈ l₁, P p) (h₂ : ∀ p ∈ l₂, P p) :
    ∀ p ∈ l₁ ++ l₂, P p := fun p hp => (List.mem_append.mp hp).elim (h₁ p) (h₂ p)

theorem no_cycle9 (hP4 : ∀ W, ¬ InpP4 W) (hA4 : ∀ W, ¬ InpA4 W) (hP3 : ∀ W, ¬ InpP3 W)
    (hN : ∀ W, ¬ InpN W) (geo : Geo G 88 9) (c : ZMod 9 → V) : ¬ IsCycleMap G 9 c := by
  intro hc
  have s0 : R9.sr 0 = 0 := by decide +kernel
  have s9 : R9.sr (9 + 0) = 3 := by decide +kernel
  have s12 : R9.sr (9 + 3) = 23 := by decide +kernel
  have s13 : R9.sr (9 + 4) = 46 := by decide +kernel
  obtain ⟨y, lab⟩ := exists_lab geo.cubic (by norm_num) hc
  -- some labelled cycle has `P4`
  by_cases h4 : ∀ c y : ZMod 9 → V, Lab G c y → ¬ G.dist (c 0) (y 4) ≤ 4
  swap
  · push Not at h4
    obtain ⟨c, y, lab, hd⟩ := h4
    obtain ⟨W, hW⟩ := exists_inputs (T := R9) R9_ok R9_cand (by decide) geo lab [] [(0, 46)]
      (by simp) (fun Φ hs _ => ⟨_, List.mem_cons_self, by
        have h1 := (hs 0 (by decide)).1
        have h2 := (hs 4 (by decide)).2
        rw [s0] at h1
        rw [show R9.sr (R9.g + 4) = 46 from s13] at h2
        simp only
        rw [h1, h2]; exact_mod_cast hd⟩)
    exact hP4 W hW
  by_cases ha : ∀ c y : ZMod 9 → V, Lab G c y → ¬ G.dist (y 0) (y 4) ≤ 4
  swap
  · push Not at ha
    obtain ⟨c, y, lab, hd⟩ := ha
    obtain ⟨W, hW⟩ := exists_inputs (T := R9) R9_ok R9_cand (by decide) geo lab exP4 [(3, 46)]
      (fun Φ hs => far_P4 lab hs h4) (fun Φ hs _ => ⟨_, List.mem_cons_self, by
        have h1 := (hs 0 (by decide)).2
        have h2 := (hs 4 (by decide)).2
        rw [show R9.sr (R9.g + 0) = 3 from s9] at h1
        rw [show R9.sr (R9.g + 4) = 46 from s13] at h2
        simp only
        rw [h1, h2]; exact_mod_cast hd⟩)
    exact hA4 W hW
  by_cases h3 : ∀ c y : ZMod 9 → V, Lab G c y → ¬ G.dist (y 0) (y 3) ≤ 4
  swap
  · push Not at h3
    obtain ⟨c, y, lab, hd⟩ := h3
    obtain ⟨W, hW⟩ := exists_inputs (T := R9) R9_ok R9_cand (by decide) geo lab (exP4 ++ exA4)
      [(3, 23)] (fun Φ hs => mem_append' (far_P4 lab hs h4) (far_A4 lab hs ha))
      (fun Φ hs _ => ⟨_, List.mem_cons_self, by
        have h1 := (hs 0 (by decide)).2
        have h2 := (hs 3 (by decide)).2
        rw [show R9.sr (R9.g + 0) = 3 from s9] at h1
        rw [show R9.sr (R9.g + 3) = 23 from s12] at h2
        simp only
        rw [h1, h2]; exact_mod_cast hd⟩)
    exact hP3 W hW
  obtain ⟨W, hW⟩ := exists_inputs (T := R9) R9_ok R9_cand (by decide) geo lab (exP4 ++ exA4 ++ exP3) []
    (fun Φ hs => mem_append' (mem_append' (far_P4 lab hs h4) (far_A4 lab hs ha)) (far_P3 lab hs h3))
    (by simp)
  exact hN W hW

/-! ### The graph statement -/

/-- **No connected cubic graph on 88 vertices of diameter at most 5 and girth 8 or 9**, given the five
refutations: if there is no cycle shorter than 8, there is none of length 8 and none of length 9. -/
theorem no_short_cycle (hG8 : ∀ W, ¬ InpG8 W) (hP4 : ∀ W, ¬ InpP4 W) (hA4 : ∀ W, ¬ InpA4 W)
    (hP3 : ∀ W, ¬ InpP3 W) (hN : ∀ W, ¬ InpN W) (hc : G.Connected) (hcub : IsCubic G)
    (hd : ∀ x w, G.dist x w ≤ 5) (h88 : Fintype.card V = 88)
    (hg : ∀ m, 3 ≤ m → m < 8 → ∀ c : ZMod m → V, ¬ IsCycleMap G m c) :
    ∀ m, 3 ≤ m → m < 10 → ∀ c : ZMod m → V, ¬ IsCycleMap G m c := by
  have h8 : ∀ c : ZMod 8 → V, ¬ IsCycleMap G 8 c := no_cycle8 hG8 (h88 ▸ geo_of_girth hc hcub hd hg)
  have hg9 : ∀ m, 3 ≤ m → m < 9 → ∀ c : ZMod m → V, ¬ IsCycleMap G m c := by
    intro m h3 hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
    · exact hg m h3 h
    · exact h8
  have h9 := no_cycle9 hP4 hA4 hP3 hN (h88 ▸ geo_of_girth hc hcub hd hg9)
  intro m h3 hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
  · exact hg9 m h3 h
  · exact h9

end LeapsInBounds.Proofs.CubicRegion

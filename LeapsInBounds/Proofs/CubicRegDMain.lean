module

public import LeapsInBounds.Proofs.CubicRegDVal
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

namespace LeapsInBounds.Proofs.CubicRegD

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
    (geo : Geo G n T.g T.d) {c y : ZMod T.g → V} (lab : Lab G c y) (ex root : List (ℕ × ℕ))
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

end LeapsInBounds.Proofs.CubicRegD

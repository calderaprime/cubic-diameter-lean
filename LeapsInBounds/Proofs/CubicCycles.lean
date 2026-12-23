module

public import LeapsInBounds.Proofs.CubicWalks
import Mathlib.Tactic

/-!
# Cycles and the repeats they cause

A cycle of length `n` is a map `c : ZMod n → V` with consecutive values adjacent and
injective. Walking from `c 0` round the cycle in both directions gives non-backtracking walks
(`arc`); two of them meeting at the same vertex, each of length at most `D`, make that vertex a
repeat of `c 0` (`mult ≥ 2`). A cycle of length `n ≤ 2D` through `v` gives `v` one repeat, and a
cycle of length `n ≤ 2D - 1` gives two.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicCycles

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `c` is a cycle of length `n` in `G`. -/
structure IsCycleMap (G : SimpleGraph V) (n : ℕ) (c : ZMod n → V) : Prop where
  adj : ∀ i, G.Adj (c i) (c (i + 1))
  inj : Function.Injective c

/-- The walk `c i, c (i+1), …, c (i+k)` (stored reversed). -/
def arc {n : ℕ} (c : ZMod n → V) (i : ZMod n) : ℕ → List V
  | 0 => [c i]
  | k + 1 => c (i + (k + 1 : ℕ)) :: arc c i k

lemma headD_arc {n : ℕ} (c : ZMod n → V) (i : ZMod n) (v : V) :
    ∀ k, (arc c i k).headD v = c (i + k)
  | 0 => by simp [arc]
  | k + 1 => by simp [arc]

lemma head?_arc {n : ℕ} (c : ZMod n → V) (i : ZMod n) :
    ∀ k, (arc c i k).head? = some (c (i + k))
  | 0 => by simp [arc]
  | k + 1 => by simp [arc]

/-- The second vertex of the walk, counted from its start `c i`, is `c (i + 1)`. -/
lemma reverse_arc_getElem? {n : ℕ} (c : ZMod n → V) (i : ZMod n) :
    ∀ k, 1 ≤ k → (arc c i k).reverse[1]? = some (c (i + 1))
  | 0, h => by omega
  | 1, _ => by simp [arc]
  | k + 2, _ => by
    rw [arc, List.reverse_cons, List.getElem?_append_left]
    · exact reverse_arc_getElem? c i (k + 1) (by omega)
    · rw [List.length_reverse]
      have : ∀ m, (arc c i m).length = m + 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => simp [arc, ih]
      rw [this]; omega

lemma two_ne_zero_zmod {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- Arcs of a cycle of length at least `3` are non-backtracking. -/
lemma arc_mem_nbw {n : ℕ} (hn : 3 ≤ n) {c : ZMod n → V} (hc : IsCycleMap G n c) (i : ZMod n) :
    ∀ k, arc c i k ∈ nbw G (c i) k
  | 0 => mem_nbw_zero.mpr rfl
  | k + 1 => by
    refine mem_nbw_succ.mpr ⟨_, _, rfl, arc_mem_nbw hn hc i k, ?_, ?_⟩
    · rw [headD_arc]
      have := hc.adj (i + k)
      push_cast at this ⊢
      rwa [add_assoc] at this
    · rcases k with _ | k
      · simp [arc]
      · simp only [arc, List.tail_cons, head?_arc, ne_eq, Option.some.injEq]
        intro h
        have := hc.inj h
        have h2 : (2 : ZMod n) = 0 := by
          push_cast at this
          linear_combination this
        exact two_ne_zero_zmod hn h2

/-- A cycle traversed the other way. -/
lemma IsCycleMap.reflect {n : ℕ} {c : ZMod n → V} (hc : IsCycleMap G n c) :
    IsCycleMap G n fun j => c (-j) where
  adj i := by
    have := hc.adj (-(i + 1))
    rw [show -(i + 1) + 1 = -i by ring] at this
    exact this.symm
  inj a b h := by simpa using hc.inj h

/-- A cycle started at another vertex. -/
lemma IsCycleMap.shift {n : ℕ} {c : ZMod n → V} (hc : IsCycleMap G n c) (a : ZMod n) :
    IsCycleMap G n fun j => c (a + j) where
  adj i := by rw [← add_assoc]; exact hc.adj (a + i)
  inj x y h := by simpa using hc.inj h

/-- **A cycle gives a repeat.** On a cycle of length `n = k₁ + k₂` through `v = c 0`, with
`1 ≤ k₁, k₂ ≤ D`, the vertex `c k₁` is reached by two different walks of length at most `D`. -/
theorem two_le_mult_of_cycle {n : ℕ} (hn : 3 ≤ n) {c : ZMod n → V} (hc : IsCycleMap G n c)
    {D k₁ k₂ : ℕ} (hk : k₁ + k₂ = n) (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) (hD₁ : k₁ ≤ D) (hD₂ : k₂ ≤ D) :
    2 ≤ mult (G := G) (c 0) D (c k₁) := by
  have hr := hc.reflect
  have hm₁ := arc_mem_nbw hn hc 0 k₁
  have hm₂ := arc_mem_nbw hn hr 0 k₂
  simp only [neg_zero] at hm₂
  apply two_le_mult (mem_nbwLE hm₁ hD₁) (mem_nbwLE hm₂ hD₂)
  · -- the walks differ in their first step: `c 1` against `c (-1)`
    intro heq
    have e₁ := reverse_arc_getElem? c 0 k₁ h₁
    have e₂ := reverse_arc_getElem? (fun j => c (-j)) 0 k₂ h₂
    rw [heq, e₂] at e₁
    simp only [zero_add, Option.some.injEq] at e₁
    have := hc.inj e₁
    exact two_ne_zero_zmod hn (by linear_combination -this)
  · rw [headD_arc]; simp
  · rw [headD_arc]
    have : ((k₁ : ℕ) : ZMod n) + (k₂ : ℕ) = 0 := by
      rw [← Nat.cast_add, hk, ZMod.natCast_self]
    exact congrArg c (by linear_combination -this)

/-- Positions along an arc. -/
lemma pos_arc {n : ℕ} (hn : 3 ≤ n) {c : ZMod n → V} (hc : IsCycleMap G n c) (i : ZMod n)
    {k m : ℕ} (hm : m ≤ k) : pos (c i) (arc c i k) m = c (i + m) := by
  obtain ⟨hp, hph⟩ := prefix_mem_nbw (arc_mem_nbw hn hc i k) hm
  rw [← hph]
  have : (arc c i k).drop (k - m) = arc c i m := by
    have key : ∀ d, (arc c i (m + d)).drop d = arc c i m := by
      intro d
      induction d with
      | zero => simp
      | succ d ih => rw [show m + (d + 1) = (m + d) + 1 by omega, arc, List.drop_succ_cons, ih]
    have := key (k - m)
    rwa [show m + (k - m) = k by omega] at this
  rw [this, headD_arc]

end LeapsInBounds.Proofs.CubicCycles

module

public import LeapsInBounds.Proofs.CubicCycles
import Mathlib.Tactic
/-!
# The region of a short cycle, 1: distances and non-backtracking walks

`Geo G n g`: a connected cubic graph on `n` vertices of diameter at most `D₀`, with the two distance
facts that girth at least `g` gives; `geo_of_girth` proves them from "no cycle of length less than
`g`". `NBP G s u v d`: a non-backtracking walk of length `d` from `s` to `v` whose last step comes
from `u`. Such a walk gives `dist s v ≥ min d (g - d)` (`Geo.nbp_ge`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegD

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The facts used everywhere: `nf`, an edge inside layer `f` needs `2 f + 1 ≥ g`; `n3`, a second
predecessor in layer `f` needs `2 f ≥ g`. -/
structure Geo (G : SimpleGraph V) [DecidableRel G.Adj] (n g D₀ : ℕ) : Prop where
  conn : G.Connected
  cubic : IsCubic G
  diam : ∀ x w, G.dist x w ≤ D₀
  card : Fintype.card V = n
  nf : ∀ s a b, G.Adj a b → G.dist s a = G.dist s b → g ≤ 2 * G.dist s a + 1
  n3 : ∀ s a b b', G.Adj a b → G.Adj a b' → b ≠ b' → G.dist s b + 1 = G.dist s a →
    G.dist s b' + 1 = G.dist s a → g ≤ 2 * G.dist s a

/-! ### Elementary distance facts -/

namespace Geo

variable {n g D₀ : ℕ} (h : Geo G n g D₀)
include h

lemma eq_of_dist {s a : V} (hd : G.dist s a = 0) : a = s := by
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at hd
  rcases hd with hd | hd
  · exact hd.symm
  · exact absurd (h.conn.preconnected _ _) hd

lemma tri (s : V) {a b : V} (hab : G.Adj a b) : G.dist s a = G.dist s b ∨
    G.dist s a = G.dist s b + 1 ∨ G.dist s a + 1 = G.dist s b := by
  have := hab.diff_dist_adj (u := s)
  omega

lemma pred {s a : V} (hd : 1 ≤ G.dist s a) : ∃ b, G.Adj a b ∧ G.dist s b + 1 = G.dist s a := by
  have hne : a ≠ s := by rintro rfl; rw [dist_self] at hd; omega
  have hup := one_le_up h.conn hne
  unfold up at hup
  obtain ⟨u, hu⟩ := card_pos.mp hup
  rw [mem_filter, mem_neighborFinset] at hu
  exact ⟨u, hu⟩

/-- A vertex has no neighbours besides three known distinct ones. -/
lemma of_three {v a b c w : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hw : G.Adj v w) : w = a ∨ w = b ∨ w = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simpa
  have hcard : #(G.neighborFinset v) ≤ #({a, b, c} : Finset V) := by
    rw [card_neighborFinset_eq_degree, h.cubic v, card_insert_of_notMem (by simp [hab, hac]),
      card_pair hbc]
  have := eq_of_subset_of_card_le hsub hcard
  have hw' : w ∈ G.neighborFinset v := by simpa
  rw [← this] at hw'
  simpa using hw'

end Geo

/-! ### Non-backtracking walks as a relation -/

/-- A non-backtracking walk of length `d ≥ 1` from `s` to the last vertex, with its last but one. -/
inductive NBP (G : SimpleGraph V) (s : V) : V → V → ℕ → Prop
  | one {v : V} : G.Adj s v → NBP G s s v 1
  | step {u v w : V} {d : ℕ} : NBP G s u v d → G.Adj v w → w ≠ u → NBP G s v w (d + 1)

namespace Geo

variable {n g D₀ : ℕ} (h : Geo G n g D₀)
include h

lemma nbp_adj {s u v : V} {d : ℕ} (hp : NBP G s u v d) : G.Adj v u := by
  cases hp with
  | one hv => exact hv.symm
  | step _ hw _ => exact hw.symm

/-- A non-backtracking walk of length at most `g / 2` is a shortest walk. -/
theorem nbp_dist {s u v : V} {d : ℕ} (hp : NBP G s u v d) :
    2 * d ≤ g → G.dist s v = d ∧ G.dist s u + 1 = d := by
  induction hp with
  | one hv => intro _; exact ⟨dist_eq_one_iff_adj.mpr hv, by rw [dist_self]⟩
  | @step u v w d hp hw hne ih =>
    intro hd
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨?_, by omega⟩
    rcases h.tri s hw with e | e | e
    · have := h.nf s v w hw e; omega
    · have := h.n3 s v w u hw (h.nbp_adj hp) hne e.symm (by omega); omega
    · omega

/-- **The lower bound given by the girth.** -/
theorem nbp_ge {s u v : V} {d : ℕ} (hp : NBP G s u v d) : min d (g - d) ≤ G.dist s v := by
  have key : g ≤ 2 * d → g ≤ G.dist s v + d := by
    induction hp with
    | one hv => intro h1; rw [dist_eq_one_iff_adj.mpr hv]; omega
    | @step u v w d hp hw hne ih =>
      intro hd
      rcases Nat.lt_or_ge (2 * d) g with h1 | h1
      · obtain ⟨h2, h3⟩ := h.nbp_dist hp h1.le
        rcases Nat.lt_or_ge g (2 * (d + 1)) with h4 | h4
        · rcases h.tri s hw with e | e | e
          · omega
          · have := h.n3 s v w u hw (h.nbp_adj hp) hne e.symm (by omega); omega
          · omega
        · have := (h.nbp_dist (hp.step hw hne) h4).1; omega
      · have := ih h1
        rcases h.tri s hw with e | e | e <;> omega
  rcases Nat.lt_or_ge (2 * d) g with h1 | h1
  · rw [(h.nbp_dist hp h1.le).1]; exact min_le_left _ _
  · have := key h1; omega

theorem nbp_le {s u v : V} {d : ℕ} (hp : NBP G s u v d) : G.dist s v ≤ d := by
  induction hp with
  | one hv => exact (dist_eq_one_iff_adj.mpr hv).le
  | @step u v w d hp hw hne ih => rcases h.tri s hw with e | e | e <;> omega

end Geo

/-! ### The distance facts from the girth -/

/-- A shortest walk as a function. -/
lemma exists_geodesic (hc : G.Connected) (s : V) : ∀ (f : ℕ) (a : V), G.dist s a = f →
    ∃ p : ℕ → V, p 0 = s ∧ p f = a ∧ (∀ i < f, G.Adj (p i) (p (i + 1))) ∧ ∀ i ≤ f, G.dist s (p i) = i := by
  intro f
  induction f with
  | zero =>
    intro a ha
    have : a = s := by
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at ha
      rcases ha with ha | ha
      · exact ha.symm
      · exact absurd (hc.preconnected _ _) ha
    exact ⟨fun _ => s, rfl, this.symm, fun i hi => by omega, fun i hi => by
      rw [dist_self]; omega⟩
  | succ f ih =>
    intro a ha
    have hne : a ≠ s := by rintro rfl; rw [dist_self] at ha; omega
    have hup := one_le_up hc hne
    unfold up at hup
    obtain ⟨b, hb⟩ := card_pos.mp hup
    rw [mem_filter, mem_neighborFinset] at hb
    obtain ⟨p, h0, h1, h2, h3⟩ := ih b (by omega)
    refine ⟨fun i => if i ≤ f then p i else a, by simp [h0], by simp, fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge i f with h | h
      · simp only [if_pos h.le, if_pos (show i + 1 ≤ f by omega)]; exact h2 i h
      · obtain rfl : i = f := by omega
        simp only [le_refl, if_true, if_neg (show ¬ i + 1 ≤ i by omega), h1]; exact hb.1.symm
    · rcases Nat.lt_or_ge f i with h | h
      · obtain rfl : i = f + 1 := by omega
        simp only [if_neg (show ¬ f + 1 ≤ f by omega)]; exact ha
      · simp only [if_pos h]; exact h3 i h

/-- Two paths with common ends that do not meet in between form a cycle. -/
theorem cycle_of_paths {N L₁ L₂ : ℕ} (hN : L₁ + L₂ = N) (hN3 : 3 ≤ N) (hl2 : 1 ≤ L₂) {p q : ℕ → V}
    (hp : ∀ i < L₁, G.Adj (p i) (p (i + 1))) (hq : ∀ i < L₂, G.Adj (q i) (q (i + 1)))
    (h0 : p 0 = q 0) (h1 : p L₁ = q L₂) (ip : ∀ a ≤ L₁, ∀ b ≤ L₁, p a = p b → a = b)
    (iq : ∀ a ≤ L₂, ∀ b ≤ L₂, q a = q b → a = b)
    (cr : ∀ a ≤ L₁, ∀ b, 1 ≤ b → b < L₂ → p a ≠ q b) : ∃ c : ZMod N → V, IsCycleMap G N c := by
  have : NeZero N := ⟨by omega⟩
  let c : ZMod N → V := fun i => if i.val ≤ L₁ then p i.val else q (N - i.val)
  have hc_lo : ∀ v, v ≤ L₁ → c (v : ZMod N) = p v := by
    intro v hv
    simp only [c, ZMod.val_natCast_of_lt (show v < N by omega), if_pos hv]
  have hc_hi : ∀ v, L₁ < v → v < N → c (v : ZMod N) = q (N - v) := by
    intro v hv1 hv2
    simp only [c, ZMod.val_natCast_of_lt hv2, if_neg (show ¬ v ≤ L₁ by omega)]
  have hcast : ∀ i : ZMod N, i = (i.val : ZMod N) := fun i => (ZMod.natCast_zmod_val i).symm
  refine ⟨c, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv, rfl⟩ : ∃ v, v < N ∧ i = (v : ZMod N) := ⟨i.val, ZMod.val_lt i, hcast i⟩
    rcases Nat.lt_or_ge v L₁ with h2 | h2
    · rw [show ((v : ZMod N) + 1) = ((v + 1 : ℕ) : ZMod N) by push_cast; ring,
        hc_lo v h2.le, hc_lo (v + 1) h2]
      exact hp v h2
    · rcases Nat.lt_or_ge (v + 1) N with h3 | h3
      · rw [show ((v : ZMod N) + 1) = ((v + 1 : ℕ) : ZMod N) by push_cast; ring,
          hc_hi (v + 1) (by omega) h3]
        rcases Nat.eq_or_lt_of_le h2 with h4 | h4
        · subst h4
          rw [hc_lo _ le_rfl, h1, show N - (L₁ + 1) = L₂ - 1 by omega]
          have := hq (L₂ - 1) (by omega)
          rw [show L₂ - 1 + 1 = L₂ by omega] at this
          exact this.symm
        · rw [hc_hi v h4 hv]
          have := hq (N - (v + 1)) (by omega)
          rw [show N - (v + 1) + 1 = N - v by omega] at this
          exact this.symm
      · have hvn : v = N - 1 := by omega
        rw [show ((v : ZMod N) + 1) = ((0 : ℕ) : ZMod N) by
          rw [hvn, Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, Nat.cast_zero]; ring]
        rw [hc_lo 0 (by omega), h0]
        rcases Nat.eq_or_lt_of_le h2 with h4 | h4
        · rw [← h4, hc_lo _ le_rfl, h1, show L₂ = 0 + 1 by omega]
          exact (hq 0 (by omega)).symm
        · rw [hc_hi v h4 hv, show N - v = 0 + 1 by omega]
          exact (hq 0 (by omega)).symm
  · intro i i' heq
    apply ZMod.val_injective
    have hv := ZMod.val_lt i
    have hv' := ZMod.val_lt i'
    rw [hcast i, hcast i'] at heq
    rcases Nat.lt_or_ge L₁ i.val with a1 | a1 <;> rcases Nat.lt_or_ge L₁ i'.val with a2 | a2
    · rw [hc_hi _ a1 hv, hc_hi _ a2 hv'] at heq
      have := iq (N - i.val) (by omega) (N - i'.val) (by omega) heq
      omega
    · rw [hc_hi _ a1 hv, hc_lo _ a2] at heq
      exact absurd heq.symm (cr _ a2 _ (by omega) (by omega))
    · rw [hc_lo _ a1, hc_hi _ a2 hv'] at heq
      exact absurd heq (cr _ a1 _ (by omega) (by omega))
    · rw [hc_lo _ a1, hc_lo _ a2] at heq
      exact ip _ a1 _ a2 heq

/-- A connected graph without cycles of length less than `g`: the two distance facts. -/
theorem facts_of_girth (hc : G.Connected) {g : ℕ}
    (hg : ∀ m, 3 ≤ m → m < g → ∀ c : ZMod m → V, ¬ IsCycleMap G m c) :
    ∀ f, (∀ s a b, G.Adj a b → G.dist s a = f → G.dist s b = f → g ≤ 2 * f + 1) ∧
      (∀ s a b b', G.Adj a b → G.Adj a b' → b ≠ b' → G.dist s b + 1 = f →
        G.dist s b' + 1 = f → G.dist s a = f → g ≤ 2 * f) := by
  have tri : ∀ s a b : V, G.dist s b ≤ G.dist s a + G.dist a b := fun s a b =>
    (hc.preconnected s a).dist_triangle_left b
  -- the distance between two vertices of a shortest walk
  have along : ∀ (p : ℕ → V) (f : ℕ), (∀ i < f, G.Adj (p i) (p (i + 1))) → ∀ i ≤ f,
      G.dist (p i) (p f) ≤ f - i := by
    intro p f hp i hi
    have : ∀ d, i + d ≤ f → G.dist (p i) (p (i + d)) ≤ d := by
      intro d
      induction d with
      | zero => intro _; rw [add_zero, dist_self]
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := tri (p i) (p (i + d)) (p (i + d + 1))
        rw [dist_eq_one_iff_adj.mpr (hp (i + d) (by omega))] at h2
        rw [← add_assoc]; omega
    have := this (f - i) (by omega)
    rwa [show i + (f - i) = f by omega] at this
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    constructor
    · intro s a b hab ha hb
      by_contra hlt
      obtain ⟨p, p0, pf, pa, pd⟩ := exists_geodesic hc s f a ha
      obtain ⟨q, q0, qf, qa, qd⟩ := exists_geodesic hc s f b hb
      have hf : 1 ≤ f := by
        rcases Nat.eq_zero_or_pos f with rfl | h
        · exact absurd (by rw [← pf, p0, ← q0, qf]) hab.ne
        · exact h
      let p' : ℕ → V := fun i => if i ≤ f then p i else b
      have p'l : ∀ i ≤ f, p' i = p i := fun i hi => if_pos hi
      have p'r : p' (f + 1) = b := if_neg (by omega)
      have p'd : ∀ i ≤ f + 1, i ≤ f ∧ p' i = p i ∧ G.dist s (p' i) = i ∨ i = f + 1 ∧ p' i = b := by
        intro i hi
        rcases Nat.lt_or_ge f i with h | h
        · obtain rfl : i = f + 1 := by omega
          exact Or.inr ⟨rfl, p'r⟩
        · exact Or.inl ⟨h, p'l i h, by rw [p'l i h]; exact pd i h⟩
      obtain ⟨c, hcyc⟩ := cycle_of_paths (G := G) (N := 2 * f + 1) (L₁ := f + 1) (L₂ := f) (p := p')
        (q := q) (by ring) (by omega) hf (fun i hi => by
          rcases Nat.lt_or_ge i f with h | h
          · rw [p'l i h.le, p'l (i + 1) h]; exact pa i h
          · obtain rfl : i = f := by omega
            rw [p'l i le_rfl, p'r, pf]; exact hab) qa (by rw [p'l 0 (by omega), p0, q0])
        (by rw [p'r, qf]) (fun i hi j hj e => by
          rcases p'd i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> rcases p'd j hj with ⟨h4, h5, h6⟩ | ⟨h4, h5⟩
          · rw [← h3, ← h6, e]
          · rw [e, h5, hb] at h3
            subst h3
            rw [h2, h5, pf] at e; exact absurd e hab.ne
          · rw [← e, h2, hb] at h6
            subst h6
            rw [h2, h5, pf] at e; exact absurd e.symm hab.ne
          · omega)
        (fun i hi j hj e => by rw [← qd i hi, ← qd j hj, e]) (fun i hi j hj1 hj2 e => by
          have h7 := qd j hj2.le
          rcases p'd i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
          · rw [e, h7] at h3
            subst h3
            rw [h2] at e
            have k1 := along p f pa j h1
            have k2 := along q f qa j h1
            rw [pf] at k1
            rw [qf, ← e] at k2
            have k3 := tri s (p j) a
            have k4 := tri s (p j) b
            rw [pd j h1] at k3 k4
            have := (ih (f - j) (by omega)).1 (p j) a b hab (by omega) (by omega)
            omega
          · rw [← e, h2, hb] at h7; omega)
      exact hg _ (by omega) (by omega) c hcyc
    · intro s a b b' hab hab' hne hb hb' ha
      by_contra hlt
      obtain ⟨m, rfl⟩ : ∃ m, f = m + 1 := ⟨f - 1, by omega⟩
      obtain ⟨p, p0, pf, pa, pd⟩ := exists_geodesic hc s m b (by omega)
      obtain ⟨q, q0, qf, qa, qd⟩ := exists_geodesic hc s m b' (by omega)
      have hm : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · exact absurd (by rw [← pf, p0, ← q0, qf]) hne
        · exact h
      have ext : ∀ (r : ℕ → V) (x : V), r m = x → G.Adj a x → r 0 = s → (∀ i < m, G.Adj (r i) (r (i + 1))) →
          (∀ i ≤ m, G.dist s (r i) = i) → ∃ r' : ℕ → V, r' 0 = s ∧ r' (m + 1) = a ∧ (∀ i ≤ m, r' i = r i) ∧
            (∀ i < m + 1, G.Adj (r' i) (r' (i + 1))) ∧ ∀ i ≤ m + 1, G.dist s (r' i) = i := by
        intro r x hx hax hr0 hra hrd
        refine ⟨fun i => if i ≤ m then r i else a, by simp [hr0], by simp, fun i hi => if_pos hi,
          fun i hi => ?_, fun i hi => ?_⟩
        · rcases Nat.lt_or_ge i m with h | h
          · simp only [if_pos h.le, if_pos (show i + 1 ≤ m by omega)]; exact hra i h
          · obtain rfl : i = m := by omega
            simp only [le_refl, if_true, if_neg (show ¬ i + 1 ≤ i by omega), hx]; exact hax.symm
        · rcases Nat.lt_or_ge m i with h | h
          · obtain rfl : i = m + 1 := by omega
            simp only [if_neg (show ¬ m + 1 ≤ m by omega)]; exact ha
          · simp only [if_pos h]; exact hrd i h
      obtain ⟨p', p'0, p'f, p'e, p'a, p'd⟩ := ext p b pf hab p0 pa pd
      obtain ⟨q', q'0, q'f, q'e, q'a, q'd⟩ := ext q b' qf hab' q0 qa qd
      obtain ⟨c, hcyc⟩ := cycle_of_paths (G := G) (N := 2 * (m + 1)) (L₁ := m + 1) (L₂ := m + 1)
        (p := p') (q := q') (by ring) (by omega) (by omega) p'a q'a (by rw [p'0, q'0])
        (by rw [p'f, q'f]) (fun i hi j hj e => by rw [← p'd i hi, ← p'd j hj, e])
        (fun i hi j hj e => by rw [← q'd i hi, ← q'd j hj, e]) (fun i hi j hj1 hj2 e => by
          have h7 := q'd j hj2.le
          rw [← e, p'd i hi] at h7
          subst h7
          have hj : i ≤ m := by omega
          rw [p'e i hj, q'e i hj] at e
          rcases Nat.eq_or_lt_of_le hj with rfl | hj3
          · rw [pf, qf] at e; exact hne e
          have k1 := along p m pa i hj
          have k2 := along q m qa i hj
          rw [pf] at k1
          rw [qf, ← e] at k2
          have k3 := tri s (p i) b
          have k4 := tri s (p i) b'
          have k5 := tri s (p i) a
          have k6 := tri (p i) b a
          rw [pd i hj] at k3 k4 k5
          rw [dist_eq_one_iff_adj.mpr hab.symm] at k6
          have := (ih (m + 1 - i) (by omega)).2 (p i) a b b' hab hab' hne (by omega) (by omega)
            (by omega)
          omega)
      exact hg _ (by omega) (by omega) c hcyc

/-- **`Geo` from the girth.** -/
theorem geo_of_girth {D₀ : ℕ} (hc : G.Connected) (hcub : IsCubic G) (hd : ∀ x w, G.dist x w ≤ D₀) {g : ℕ}
    (hg : ∀ m, 3 ≤ m → m < g → ∀ c : ZMod m → V, ¬ IsCycleMap G m c) : Geo G (Fintype.card V) g D₀ :=
  ⟨hc, hcub, hd, rfl, fun s a b hab he => (facts_of_girth hc hg _).1 s a b hab rfl he.symm,
    fun s a b b' hab hab' hne h1 h2 => (facts_of_girth hc hg _).2 s a b b' hab hab' hne h1 h2 rfl⟩

end LeapsInBounds.Proofs.CubicRegD

module

public import LeapsInBounds.Proofs.CubicLayers
import Mathlib.Tactic

/-!
# Non-backtracking walks and the excess bound

A non-backtracking walk from `x` is stored as the reversed list of its vertices (the head is
the current end). In a cubic graph there are exactly `3 · 2^(j-1)` of length `j ≥ 1`, so
`M(3, D) = 3 · 2^D - 2` of length at most `D`. Every vertex within distance `D` of `x` ends one
of them (a shortest path). Hence, for any set `S` of these walks,
`|S| - |ends of S| ≤ M(3, D) - n`: in a graph of defect `δ` the walks from a vertex can repeat
endpoints at most `δ` times. This is how "a vertex would lie on too many short cycles" is used.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicWalks

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Non-backtracking walks from `x` of length `j`, as reversed vertex lists. -/
noncomputable def nbw (x : V) : ℕ → Finset (List V)
  | 0 => {[x]}
  | j + 1 => (nbw x j).biUnion fun l =>
      ((G.neighborFinset (l.headD x)).filter fun u => some u ≠ l.tail.head?).image fun u => u :: l

/-- Non-backtracking walks from `x` of length at most `D`. -/
noncomputable def nbwLE (x : V) (D : ℕ) : Finset (List V) := (range (D + 1)).biUnion (nbw G x)

variable {G}

lemma mem_nbw_zero {x : V} {l : List V} : l ∈ nbw G x 0 ↔ l = [x] := by
  simp [nbw]

lemma mem_nbw_succ {x : V} {j : ℕ} {l : List V} :
    l ∈ nbw G x (j + 1) ↔ ∃ u l', l = u :: l' ∧ l' ∈ nbw G x j ∧ G.Adj (l'.headD x) u ∧
      some u ≠ l'.tail.head? := by
  simp only [nbw, mem_biUnion, mem_image, mem_filter, mem_neighborFinset]
  constructor
  · rintro ⟨l', hl', u, ⟨hadj, hne⟩, rfl⟩
    exact ⟨u, l', rfl, hl', hadj, hne⟩
  · rintro ⟨u, l', rfl, hl', hadj, hne⟩
    exact ⟨l', hl', u, ⟨hadj, hne⟩, rfl⟩

lemma length_of_mem_nbw {x : V} : ∀ {j : ℕ} {l : List V}, l ∈ nbw G x j → l.length = j + 1
  | 0, l, h => by rw [mem_nbw_zero.mp h]; rfl
  | j + 1, l, h => by
    obtain ⟨u, l', rfl, hl', -, -⟩ := mem_nbw_succ.mp h
    rw [List.length_cons, length_of_mem_nbw hl']

/-- The second vertex of a walk of positive length is adjacent to the end. -/
lemma adj_second_of_mem_nbw {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x (j + 1)) :
    ∃ s, l.tail.head? = some s ∧ G.Adj (l.headD x) s := by
  obtain ⟨u, l', rfl, hl', hadj, -⟩ := mem_nbw_succ.mp h
  have hlen := length_of_mem_nbw hl'
  match l', hlen with
  | a :: t, _ => exact ⟨a, rfl, hadj.symm⟩

lemma card_filter_ext (hcub : IsCubic G) {x : V} {j : ℕ} {l : List V} (hl : l ∈ nbw G x j) :
    #((G.neighborFinset (l.headD x)).filter fun u => some u ≠ l.tail.head?) =
      if j = 0 then 3 else 2 := by
  rcases j with _ | j
  · rw [mem_nbw_zero.mp hl]
    have h3 : ((G.neighborFinset (([x] : List V).headD x)).filter fun u =>
        some u ≠ ([x] : List V).tail.head?) = G.neighborFinset (([x] : List V).headD x) := by
      apply filter_true_of_mem
      intro u _
      simp
    rw [h3, card_neighborFinset_eq_degree]
    exact hcub x
  · obtain ⟨s, hs, hadj⟩ := adj_second_of_mem_nbw hl
    rw [hs, if_neg (by omega)]
    have : ((G.neighborFinset (l.headD x)).filter fun u => some u ≠ some s) =
        (G.neighborFinset (l.headD x)).erase s := by
      ext u; simp [mem_erase, and_comm]
    rw [this, card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hadj),
      card_neighborFinset_eq_degree, hcub (l.headD x)]

lemma card_nbw_succ (hcub : IsCubic G) (x : V) (j : ℕ) :
    #(nbw G x (j + 1)) = (if j = 0 then 3 else 2) * #(nbw G x j) := by
  rw [nbw, card_biUnion]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun l hl => ?_
    rw [card_image_of_injective _ (fun a b h => by simpa using h), card_filter_ext hcub hl]
  · intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w h₁ h₂
    simp only [mem_image] at h₁ h₂
    obtain ⟨u₁, -, rfl⟩ := h₁
    obtain ⟨u₂, -, h⟩ := h₂
    exact hne (List.cons.inj h).2.symm

lemma card_nbw (hcub : IsCubic G) (x : V) : ∀ j, #(nbw G x (j + 1)) = 3 * 2 ^ j
  | 0 => by rw [card_nbw_succ hcub]; simp [nbw]
  | j + 1 => by
    rw [card_nbw_succ hcub, card_nbw hcub x j, if_neg (by omega), pow_succ]; ring

lemma card_nbwLE (hcub : IsCubic G) (x : V) (D : ℕ) : #(nbwLE G x D) = 3 * 2 ^ D - 2 := by
  rw [nbwLE, card_biUnion]
  · induction D with
    | zero => simp [nbw]
    | succ D ih =>
      rw [sum_range_succ, ih, card_nbw hcub]
      have : 1 ≤ 2 ^ D := Nat.one_le_two_pow
      rw [pow_succ]; omega
  · intro i _ k _ hik
    rw [Function.onFun, Finset.disjoint_left]
    intro l hi hk
    have h1 := length_of_mem_nbw hi
    have h2 := length_of_mem_nbw hk
    exact hik (by omega)

/-- A shortest path to `w` is a non-backtracking walk. -/
lemma exists_nbw_of_dist (hc : G.Connected) (x : V) :
    ∀ j w, G.dist x w = j → ∃ l ∈ nbw G x j, l.headD x = w ∧
      ∀ s ∈ l.tail.head?, G.dist x s + 1 = j
  | 0, w, h => by
    have hw : w = x := by
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at h
      rcases h with h | h
      · exact h.symm
      · exact absurd (hc.preconnected _ _) h
    subst hw
    exact ⟨[w], mem_nbw_zero.mpr rfl, rfl, by simp⟩
  | j + 1, w, h => by
    have hwx : w ≠ x := by rintro rfl; rw [dist_self] at h; omega
    have hup := one_le_up hc hwx
    unfold up at hup
    obtain ⟨u, hu⟩ := card_pos.mp hup
    rw [mem_filter, mem_neighborFinset, h] at hu
    obtain ⟨l, hl, hhead, hsec⟩ := exists_nbw_of_dist hc x j u (by omega)
    refine ⟨w :: l, mem_nbw_succ.mpr ⟨w, l, rfl, hl, hhead ▸ hu.1.symm, ?_⟩, rfl, ?_⟩
    · intro heq
      have := hsec w (by rw [← heq]; rfl)
      omega
    · intro s hs
      simp only [List.tail_cons] at hs
      have hlen := length_of_mem_nbw hl
      match l, hlen, hs, hhead with
      | a :: t, _, hs, hhead =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs
        simp only [List.headD_cons] at hhead
        subst hs
        subst hhead
        omega

/-- **The excess bound.** For any set `S` of non-backtracking walks of length at most `D` from
`x`, in a connected cubic graph with every vertex within `D` of `x`:
`|S| - |ends of S| ≤ M(3, D) - n`. -/
theorem card_sub_card_ends_le (hc : G.Connected) (hcub : IsCubic G) (x : V) (D : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ D) (S : Finset (List V)) (hS : S ⊆ nbwLE G x D) :
    (#S : ℤ) - #(S.image fun l => l.headD x) ≤ 3 * 2 ^ D - 2 - Fintype.card V := by
  set T := nbwLE G x D
  set I := S.image fun l => l.headD x
  have hT : (#T : ℤ) = 3 * 2 ^ D - 2 := by
    rw [card_nbwLE hcub]
    have : 2 ≤ 3 * 2 ^ D := by have := Nat.one_le_two_pow (n := D); omega
    push_cast [this]; ring
  have key : ∀ w, #(S.filter fun l => l.headD x = w) + (if w ∈ I then 0 else 1) ≤
      #(T.filter fun l => l.headD x = w) := by
    intro w
    split_ifs with hw
    · exact card_le_card (filter_subset_filter _ hS)
    · have hS0 : (S.filter fun l => l.headD x = w) = ∅ := by
        rw [filter_eq_empty_iff]
        intro l hl hlw
        exact hw (mem_image.mpr ⟨l, hl, hlw⟩)
      rw [hS0, card_empty, zero_add]
      obtain ⟨l, hl, hhead, -⟩ := exists_nbw_of_dist hc x (G.dist x w) w rfl
      apply card_pos.mpr
      refine ⟨l, mem_filter.mpr ⟨?_, hhead⟩⟩
      exact mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le (hdiam w)), hl⟩
  have hsum := sum_le_sum fun w (_ : w ∈ (univ : Finset V)) => key w
  rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (fun l _ => mem_univ _),
    ← card_eq_sum_card_fiberwise (fun l _ => mem_univ _)] at hsum
  have h1 : ∑ w : V, (if w ∈ I then 1 else 0) = #I := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  have h2 : ∑ w : V, (if w ∈ I then 0 else 1) + ∑ w : V, (if w ∈ I then 1 else 0) =
      Fintype.card V := by
    rw [← sum_add_distrib]
    have : ∀ w : V, (if w ∈ I then 0 else 1) + (if w ∈ I then 1 else 0) = 1 := by
      intro w; split_ifs <;> rfl
    simp only [this, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [h1] at h2
  have : (#S : ℤ) + ((Fintype.card V : ℤ) - #I) ≤ #T := by
    have : #S + ∑ w : V, (if w ∈ I then 0 else 1) ≤ #T := hsum
    omega
  linarith

/-! ### Excess per endpoint -/

/-- The number of walks in `nbwLE` ending at `w`. -/
noncomputable def mult (x : V) (D : ℕ) (w : V) : ℕ := #((nbwLE G x D).filter fun l => l.headD x = w)

/-- **Excess bound, per endpoint.** For any set `W` of vertices,
`∑_{w ∈ W} (mult w - 1) ≤ M(3, D) - n`. -/
theorem sum_mult_sub_one_le (hc : G.Connected) (hcub : IsCubic G) (x : V) (D : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ D) (W : Finset V) :
    ∑ w ∈ W, ((mult (G := G) x D w : ℤ) - 1) ≤ 3 * 2 ^ D - 2 - Fintype.card V := by
  set T := nbwLE G x D
  have hT : (#T : ℤ) = 3 * 2 ^ D - 2 := by
    rw [card_nbwLE hcub]
    have : 2 ≤ 3 * 2 ^ D := by have := Nat.one_le_two_pow (n := D); omega
    push_cast [this]; ring
  have hpos : ∀ w, 1 ≤ mult (G := G) x D w := by
    intro w
    obtain ⟨l, hl, hhead, -⟩ := exists_nbw_of_dist hc x (G.dist x w) w rfl
    apply card_pos.mpr
    exact ⟨l, mem_filter.mpr ⟨mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le (hdiam w)), hl⟩,
      hhead⟩⟩
  have hfib : (#T : ℤ) = ∑ w : V, (mult (G := G) x D w : ℤ) := by
    rw [card_eq_sum_card_fiberwise (f := fun l => l.headD x) (t := univ) (fun _ _ => mem_univ _)]
    push_cast; rfl
  have hsplit : ∑ w : V, (mult (G := G) x D w : ℤ) =
      ∑ w ∈ W, (mult (G := G) x D w : ℤ) + ∑ w ∈ univ \ W, (mult (G := G) x D w : ℤ) := by
    rw [← sum_sdiff (subset_univ W), add_comm]
  have hrest : ((Fintype.card V : ℤ) - #W) ≤ ∑ w ∈ univ \ W, (mult (G := G) x D w : ℤ) := by
    have : ∑ w ∈ univ \ W, (1 : ℤ) ≤ ∑ w ∈ univ \ W, (mult (G := G) x D w : ℤ) :=
      sum_le_sum fun w _ => by have := hpos w; omega
    rw [sum_const, card_sdiff_of_subset (subset_univ W), card_univ] at this
    simp only [nsmul_eq_mul, mul_one] at this
    have hW : #W ≤ Fintype.card V := card_le_univ W
    push_cast [hW] at this
    linarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Two different walks to `w` make `mult w ≥ 2`. -/
lemma two_le_mult {x : V} {D : ℕ} {w : V} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbwLE G x D)
    (h₂ : l₂ ∈ nbwLE G x D) (hne : l₁ ≠ l₂) (he₁ : l₁.headD x = w) (he₂ : l₂.headD x = w) :
    2 ≤ mult (G := G) x D w := by
  unfold mult
  have : ({l₁, l₂} : Finset (List V)) ⊆ (nbwLE G x D).filter fun l => l.headD x = w := by
    intro l hl
    rw [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact mem_filter.mpr ⟨h₁, he₁⟩
    · exact mem_filter.mpr ⟨h₂, he₂⟩
  have := card_le_card this
  rwa [card_pair hne] at this

lemma mem_nbwLE {x : V} {D j : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hj : j ≤ D) :
    l ∈ nbwLE G x D :=
  mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), hl⟩

/-! ### Joining walks -/

lemma ne_nil_of_mem_nbw {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x j) : l ≠ [] := by
  intro h'; have := length_of_mem_nbw h; rw [h'] at this; simp at this

/-- **Join.** A walk `l` from `v`, followed by a walk `p` from the end of `l` (stored the same
way, so `p.dropLast` is the new part), is a walk from `v`, if the first new vertex is not the
vertex before the junction. -/
theorem append_mem_nbw {v : V} {j : ℕ} {l : List V} (hl : l ∈ nbw G v j) :
    ∀ {k : ℕ} {p : List V}, p ∈ nbw G (l.headD v) k →
      (∀ t ∈ p.dropLast.getLast?, some t ≠ l.tail.head?) →
      p.dropLast ++ l ∈ nbw G v (j + k) ∧ (p.dropLast ++ l).headD v = p.headD (l.headD v) ∧
        (k ≠ 0 → (p.dropLast ++ l).tail.head? = p.tail.head?)
  | 0, p, hp, _ => by
    rw [mem_nbw_zero.mp hp]
    simp [hl]
  | k + 1, p, hp, hj => by
    obtain ⟨u, p', rfl, hp', hadj, hnb⟩ := mem_nbw_succ.mp hp
    have hp'ne := ne_nil_of_mem_nbw hp'
    rw [List.dropLast_cons_of_ne_nil hp'ne] at hj ⊢
    have hj' : ∀ t ∈ p'.dropLast.getLast?, some t ≠ l.tail.head? := by
      intro t ht
      apply hj t
      rcases hd : p'.dropLast with _ | ⟨b, r⟩
      · rw [hd] at ht; simp at ht
      · rw [hd] at ht; rw [List.getLast?_cons_cons]; exact ht
    obtain ⟨ih1, ih2, ih3⟩ := append_mem_nbw hl hp' hj'
    refine ⟨?_, ?_, ?_⟩
    · rw [List.cons_append]
      refine mem_nbw_succ.mpr ⟨u, _, rfl, ih1, by rw [ih2]; exact hadj, ?_⟩
      rcases k with _ | k
      · -- p' = [a]: the second vertex is the one before the junction
        rw [mem_nbw_zero.mp hp'] at hj ⊢
        simp only [List.dropLast_singleton, List.nil_append]
        exact hj u (by simp)
      · rw [ih3 (by omega)]; exact hnb
    · simp
    · intro _
      rw [List.cons_append, List.tail_cons, List.tail_cons]
      rcases hd : p'.dropLast ++ l with _ | ⟨b, r⟩
      · exact absurd hd (by simp [ne_nil_of_mem_nbw hl])
      · rw [hd] at ih2
        simp only [List.headD_cons] at ih2
        rcases hp'' : p' with _ | ⟨c, r'⟩
        · exact absurd hp'' hp'ne
        · rw [hp''] at ih2; simp only [List.headD_cons] at ih2; simp [ih2]

lemma getLast?_dropLast_reverse (l : List V) : l.reverse.dropLast.getLast? = l.tail.head? := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.dropLast_append_of_ne_nil (by simp)]
    simp

/-- **Reversal.** A walk from `v` to `w`, read backwards, is a walk from `w` to `v`. -/
theorem reverse_mem_nbw : ∀ {j : ℕ} {v : V} {l : List V}, l ∈ nbw G v j →
    l.reverse ∈ nbw G (l.headD v) j ∧ l.reverse.headD (l.headD v) = v
  | 0, v, l, h => by rw [mem_nbw_zero.mp h]; simp [nbw]
  | j + 1, v, l, h => by
    obtain ⟨u, l', rfl, hl', hadj, hnb⟩ := mem_nbw_succ.mp h
    obtain ⟨ih1, ih2⟩ := reverse_mem_nbw hl'
    set s := l'.headD v
    have hq : [s, u] ∈ nbw G u 1 :=
      mem_nbw_succ.mpr ⟨s, [u], rfl, mem_nbw_zero.mpr rfl, hadj.symm, by simp⟩
    have hjoin : ∀ t ∈ l'.reverse.dropLast.getLast?, some t ≠ ([s, u] : List V).tail.head? := by
      intro t ht
      rw [getLast?_dropLast_reverse] at ht
      simp only [List.tail_cons, List.head?_cons, ne_eq]
      intro heq
      rw [Option.mem_def] at ht
      exact hnb (by rw [ht, heq])
    obtain ⟨h1, -, -⟩ := append_mem_nbw hq (k := j) (p := l'.reverse) (by simpa using ih1) hjoin
    have hne := ne_nil_of_mem_nbw hl'
    have hrev : l'.reverse.dropLast ++ [s, u] = (u :: l').reverse := by
      have hlast : l'.reverse.getLast (by simpa using hne) = s := by
        rw [List.getLast_reverse]
        rcases l' with _ | ⟨a, t⟩
        · exact absurd rfl hne
        · rfl
      conv_rhs => rw [List.reverse_cons, ← List.dropLast_append_getLast (l := l'.reverse)
        (by simpa using hne), hlast]
      simp
    refine ⟨?_, ?_⟩
    · rw [← hrev, show j + 1 = 1 + j by omega]
      exact h1
    · rw [List.reverse_cons]
      rcases hr : l'.reverse with _ | ⟨a, t⟩
      · exact absurd (List.reverse_eq_nil_iff.mp hr) hne
      · rw [hr] at ih2
        simpa using ih2

/-! ### Uniqueness of short walks -/

lemma dist_head_le (hc : G.Connected) {x : V} : ∀ {j : ℕ} {l : List V}, l ∈ nbw G x j →
    G.dist x (l.headD x) ≤ j
  | 0, l, h => by rw [mem_nbw_zero.mp h]; simp
  | j + 1, l, h => by
    obtain ⟨u, l', rfl, hl', hadj, -⟩ := mem_nbw_succ.mp h
    have ih := dist_head_le hc hl'
    have := (hc.preconnected x _).dist_triangle_left (v := l'.headD x) u
    rw [dist_eq_one_iff_adj.mpr hadj] at this
    simp only [List.headD_cons]
    omega

lemma sum_A_eq {x : V} (R : ℕ) (h0 : A (G := G) x 0 = 1)
    (hA : ∀ i, i < R → A (G := G) x (i + 1) = 3 * 2 ^ i) :
    ∑ i ∈ range (R + 1), A (G := G) x i = 3 * 2 ^ R - 2 := by
  induction R with
  | zero => simp [h0]
  | succ R ih =>
    rw [sum_range_succ, ih (fun i hi => hA i (by omega)), hA R (by omega), pow_succ]; ring

/-- **Short walks are unique.** If the losses `g j` vanish for `1 ≤ j < R`, two
non-backtracking walks of length at most `R` from `x` with the same end are equal. -/
theorem eq_of_headD_eq (hc : G.Connected) (hcub : IsCubic G) (x : V) (R : ℕ)
    (hg : ∀ j, 1 ≤ j → j < R → g (G := G) x j = 0) {l₁ l₂ : List V}
    (h₁ : l₁ ∈ nbwLE G x R) (h₂ : l₂ ∈ nbwLE G x R) (he : l₁.headD x = l₂.headD x) : l₁ = l₂ := by
  classical
  set B := univ.filter fun w => G.dist x w ≤ R
  set T := nbwLE G x R
  -- the ball has `3 · 2^R - 2` vertices
  have hA : ∀ i, i < R → A (G := G) x (i + 1) = 3 * 2 ^ i := by
    intro i hi
    have h0 : A (G := G) x 0 = 1 := by simp [A, layer_zero hc]
    have h1 : A (G := G) x 1 = 3 := by
      have := A_succ hcub x 0
      rw [h0] at this
      have hg0 : g (G := G) x 0 = -1 := by
        rw [g, F_one hc x]
        simp [F, S, layer_zero hc, up_self, side_self hc]
      rw [hg0] at this; linarith
    have hcl := seq_closed (A (G := G) x) (g (G := G) x) h1 (fun i _ => A_succ hcub x i) i
    have : ∑ j ∈ range i, g (G := G) x (j + 1) * 2 ^ (i - (j + 1)) = 0 :=
      sum_eq_zero fun j hj => by
        rw [mem_range] at hj; rw [hg (j + 1) (by omega) (by omega), zero_mul]
    linarith
  have hB : (#B : ℤ) = 3 * 2 ^ R - 2 := by
    have : #B = ∑ i ∈ range (R + 1), #(layer G x i) := by
      rw [card_eq_sum_card_fiberwise (f := fun w => G.dist x w) (t := range (R + 1))]
      · refine sum_congr rfl fun i hi => ?_
        congr 1; ext w
        simp only [B, mem_filter, mem_univ, true_and, mem_layer]
        rw [mem_range] at hi; omega
      · intro w hw
        have hw' := (mem_filter.mp hw).2
        simp only [coe_range, Set.mem_Iio]; omega
    rw [this]
    push_cast
    have h0 : A (G := G) x 0 = 1 := by simp [A, layer_zero hc]
    exact sum_A_eq R h0 hA
  have hT : (#T : ℤ) = 3 * 2 ^ R - 2 := by
    rw [card_nbwLE hcub]
    have : 2 ≤ 3 * 2 ^ R := by have := Nat.one_le_two_pow (n := R); omega
    push_cast [this]; ring
  -- every walk ends in the ball, and every vertex of the ball is an end
  have hmaps : ∀ l ∈ T, l.headD x ∈ B := by
    intro l hl
    obtain ⟨j, hj, hl⟩ := mem_biUnion.mp hl
    rw [mem_range] at hj
    simp only [B, mem_filter, mem_univ, true_and]
    have := dist_head_le hc hl; omega
  have hpos : ∀ w ∈ B, 1 ≤ #(T.filter fun l => l.headD x = w) := by
    intro w hw
    simp only [B, mem_filter, mem_univ, true_and] at hw
    obtain ⟨l, hl, hhead, -⟩ := exists_nbw_of_dist hc x (G.dist x w) w rfl
    exact card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_nbwLE hl hw, hhead⟩⟩
  have hsum : #T = ∑ w ∈ B, #(T.filter fun l => l.headD x = w) :=
    card_eq_sum_card_fiberwise hmaps
  -- so every fibre has exactly one walk
  have hone : ∀ w ∈ B, #(T.filter fun l => l.headD x = w) = 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w₀, hw₀, hne⟩ := hcon
    have hlt : #B < #T := by
      rw [hsum, card_eq_sum_ones B]
      apply sum_lt_sum (fun w hw => hpos w hw) ⟨w₀, hw₀, by have := hpos w₀ hw₀; omega⟩
    omega
  have := hone _ (hmaps l₁ h₁)
  rw [card_eq_one] at this
  obtain ⟨l, hl⟩ := this
  have e1 : l₁ ∈ T.filter (fun l => l.headD x = l₁.headD x) := mem_filter.mpr ⟨h₁, rfl⟩
  have e2 : l₂ ∈ T.filter (fun l => l.headD x = l₁.headD x) := mem_filter.mpr ⟨h₂, he.symm⟩
  rw [hl, mem_singleton] at e1 e2
  rw [e1, e2]

/-! ### Sub-walks and rebalancing -/

/-- Dropping the last `t` steps of a walk leaves a walk from the same start. -/
lemma drop_mem_nbw {v : V} : ∀ {t j : ℕ} {l : List V}, l ∈ nbw G v j → t ≤ j →
    l.drop t ∈ nbw G v (j - t)
  | 0, j, l, h, _ => by simpa using h
  | t + 1, j + 1, l, h, ht => by
    obtain ⟨u, l', rfl, hl', -, -⟩ := mem_nbw_succ.mp h
    rw [List.drop_succ_cons, show j + 1 - (t + 1) = j - t by omega]
    exact drop_mem_nbw hl' (by omega)
  | t + 1, 0, l, h, ht => by omega

/-- The last `t` steps of a walk form a walk from the vertex `t` steps before the end. -/
lemma take_mem_nbw {v : V} : ∀ {j t : ℕ} {l : List V}, l ∈ nbw G v j → t ≤ j →
    l.take (t + 1) ∈ nbw G (l.getD t v) t
  | j, 0, l, h, _ => by
    have hne := ne_nil_of_mem_nbw h
    rcases l with _ | ⟨u, l'⟩
    · exact absurd rfl hne
    · simp [nbw]
  | j + 1, t + 1, l, h, ht => by
    obtain ⟨u, l', rfl, hl', hadj, hnb⟩ := mem_nbw_succ.mp h
    have ih := take_mem_nbw hl' (show t ≤ j by omega)
    rw [List.take_succ_cons, List.getD_cons_succ]
    refine mem_nbw_succ.mpr ⟨u, _, rfl, ih, ?_, ?_⟩
    · have hne := ne_nil_of_mem_nbw hl'
      rcases l' with _ | ⟨a, r⟩
      · exact absurd rfl hne
      · simpa using hadj
    · rcases t with _ | t
      · simp
      · have hne := ne_nil_of_mem_nbw hl'
        rcases l' with _ | ⟨a, r⟩
        · exact absurd rfl hne
        · have hlen := length_of_mem_nbw hl'
          rcases r with _ | ⟨b, r'⟩
          · simp at hlen; omega
          · simpa using hnb
  | 0, t + 1, l, h, ht => by omega

/-- The first step of a walk, read from its start: `l[length - 2]`. -/
def firstStep (l : List V) : Option V := l[l.length - 2]?

lemma firstStep_drop {l : List V} {t : ℕ} (h : t + 2 ≤ l.length) :
    firstStep (l.drop t) = firstStep l := by
  unfold firstStep
  rw [List.getElem?_drop, List.length_drop]
  congr 1; omega

lemma firstStep_append {q l : List V} (h : 2 ≤ l.length) : firstStep (q ++ l) = firstStep l := by
  unfold firstStep
  rw [List.length_append, List.getElem?_append_right (by omega)]
  congr 1; omega

lemma headD_drop_eq (v : V) : ∀ (t : ℕ) (l : List V), t < l.length → (l.drop t).headD v = l.getD t v
  | 0, a :: r, _ => by simp
  | t + 1, a :: r, h => by
    simp only [List.drop_succ_cons, List.getD_cons_succ]
    exact headD_drop_eq v t r (by simp at h; omega)
  | _, [], h => by simp at h

lemma headD_reverse_take_eq (v w : V) : ∀ (t : ℕ) (l : List V), t < l.length →
    (l.take (t + 1)).reverse.headD w = l.getD t v
  | 0, a :: r, _ => by simp
  | t + 1, a :: r, h => by
    have hr : t < r.length := by rw [List.length_cons] at h; omega
    rw [List.take_succ_cons, List.reverse_cons, List.getD_cons_succ]
    have hr' : r ≠ [] := by rintro rfl; simp at hr
    have hne : (r.take (t + 1)).reverse ≠ [] := by
      simp [List.take_eq_nil_iff, hr']
    rcases hx : (r.take (t + 1)).reverse with _ | ⟨b, q⟩
    · exact absurd hx hne
    · have := headD_reverse_take_eq v w t r hr
      rw [hx] at this
      simpa using this
  | _, [], h => by simp at h

/-- **Rebalancing.** Two walks from `v` with different first steps and the same end, arriving
there from different vertices, of total length at most `2R`, can be shortened and lengthened
into two different walks of length at most `R` with a common end, keeping their first steps. -/
theorem rebalance {v : V} {R L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G v L₁)
    (h₂ : W₂ ∈ nbw G v L₂) (hhead : W₁.headD v = W₂.headD v)
    (hjunc : W₁.tail.head? ≠ W₂.tail.head?) (hfirst : firstStep W₁ ≠ firstStep W₂)
    (hL : L₁ + L₂ ≤ 2 * R) (hle : L₂ ≤ L₁) (hL₂ : 1 ≤ L₂) :
    ∃ U₁ U₂, U₁ ∈ nbwLE G v R ∧ U₂ ∈ nbwLE G v R ∧ U₁.headD v = U₂.headD v ∧
      firstStep U₁ = firstStep W₁ ∧ firstStep U₂ = firstStep W₂ ∧ U₁ ≠ U₂ := by
  set t := L₁ - R with ht
  have hlen₁ := length_of_mem_nbw h₁
  have hlen₂ := length_of_mem_nbw h₂
  have htL : t ≤ L₁ := by omega
  -- the shortened walk
  have hU₁ := drop_mem_nbw h₁ htL
  -- the lengthened walk: `W₂` followed by the last `t` steps of `W₁`, backwards
  have htake := take_mem_nbw h₁ htL
  have hp := reverse_mem_nbw htake
  set p := (W₁.take (t + 1)).reverse
  have hpbase : (W₁.take (t + 1)).headD (W₁.getD t v) = W₂.headD v := by
    rw [← hhead]
    have hne := ne_nil_of_mem_nbw h₁
    rcases W₁ with _ | ⟨a, r⟩
    · exact absurd rfl hne
    · simp
  rw [hpbase] at hp
  have hjoin : ∀ s ∈ p.dropLast.getLast?, some s ≠ W₂.tail.head? := by
    intro s hs
    rw [getLast?_dropLast_reverse] at hs
    rcases t with _ | t
    · simp at hs
    · have hne := ne_nil_of_mem_nbw h₁
      rcases W₁ with _ | ⟨a, r⟩
      · exact absurd rfl hne
      · simp only [List.take_succ_cons, List.tail_cons] at hs
        rcases r with _ | ⟨b, r'⟩
        · simp at hs
        · simp only [List.take_succ_cons, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hs
          subst hs
          simpa using hjunc
  obtain ⟨hU₂, hU₂head, -⟩ := append_mem_nbw h₂ hp.1 hjoin
  refine ⟨W₁.drop t, p.dropLast ++ W₂, mem_nbwLE hU₁ (by omega), mem_nbwLE hU₂ (by omega), ?_,
    firstStep_drop (by omega), firstStep_append (by omega), ?_⟩
  · rw [hU₂head, headD_drop_eq v t W₁ (by omega), headD_reverse_take_eq v _ t W₁ (by omega)]
  · intro heq
    have := congrArg firstStep heq
    rw [firstStep_drop (by omega), firstStep_append (by omega)] at this
    exact hfirst this

/-- Dropping the start of a walk leaves a walk from its second vertex. -/
lemma dropLast_mem_nbw {v : V} {j : ℕ} {l : List V} (h : l ∈ nbw G v (j + 1)) :
    ∃ s, firstStep l = some s ∧ l.dropLast ∈ nbw G s j ∧ l.dropLast.headD s = l.headD v := by
  obtain ⟨hr, hrhead⟩ := reverse_mem_nbw h
  have hd := drop_mem_nbw hr (show 1 ≤ j + 1 by omega)
  have hd2 := reverse_mem_nbw hd
  simp only [Nat.add_sub_cancel] at hd hd2
  have hlen := length_of_mem_nbw h
  have hrev : (l.reverse.drop 1).reverse = l.dropLast := by
    rw [List.reverse_drop, List.reverse_reverse]
    simp [List.dropLast_eq_take]
  rw [hrev] at hd2
  refine ⟨(l.reverse.drop 1).headD (l.headD v), ?_, hd2.1, ?_⟩
  · unfold firstStep
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_reverse (by omega)]
    have : l.length - 1 - 1 = l.length - 2 := by omega
    rw [this]
    have hlt : l.length - 2 < l.length := by omega
    simp [List.getElem?_eq_getElem hlt]
  · exact hd2.2

lemma getLast?_of_mem_nbw {x : V} : ∀ {j : ℕ} {l : List V}, l ∈ nbw G x j → l.getLast? = some x
  | 0, l, h => by rw [mem_nbw_zero.mp h]; rfl
  | j + 1, l, h => by
    obtain ⟨u, l', rfl, hl', -, -⟩ := mem_nbw_succ.mp h
    have ih := getLast?_of_mem_nbw hl'
    rcases l' with _ | ⟨a, r⟩
    · exact absurd rfl (ne_nil_of_mem_nbw hl')
    · rw [List.getLast?_cons_cons]; exact ih

lemma eq_of_dropLast_eq {x : V} {j₁ j₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x j₁)
    (h₂ : l₂ ∈ nbw G x j₂) (h : l₁.dropLast = l₂.dropLast) : l₁ = l₂ := by
  rw [← List.dropLast_append_getLast? x (getLast?_of_mem_nbw h₁),
    ← List.dropLast_append_getLast? x (getLast?_of_mem_nbw h₂), h]

/-- The first step of a walk of positive length goes to a neighbour of its start. -/
lemma firstStep_adj {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x (j + 1)) :
    ∃ s, firstStep l = some s ∧ G.Adj x s := by
  obtain ⟨hr, hrh⟩ := reverse_mem_nbw h
  obtain ⟨s, hs, hadj⟩ := adj_second_of_mem_nbw hr
  rw [hrh] at hadj
  refine ⟨s, ?_, hadj⟩
  have hlen := length_of_mem_nbw h
  rw [← hs]
  unfold firstStep
  rw [List.head?_tail, List.getElem?_reverse (by omega), show l.length - 1 - 1 = l.length - 2 by omega]

/-! ### Positions along a walk -/

/-- The vertex `k` steps from the start of the walk `l` (from `x`). -/
def pos (x : V) (l : List V) (k : ℕ) : V := (l.drop (l.length - 1 - k)).headD x

/-- The first `k` steps of a walk of length `j ≥ k` form a walk from `x` ending at `pos x l k`. -/
lemma prefix_mem_nbw {x : V} {j k : ℕ} {l : List V} (h : l ∈ nbw G x j) (hk : k ≤ j) :
    l.drop (j - k) ∈ nbw G x k ∧ (l.drop (j - k)).headD x = pos x l k := by
  have hlen := length_of_mem_nbw h
  refine ⟨by simpa [show j - (j - k) = k by omega] using drop_mem_nbw h (show j - k ≤ j by omega), ?_⟩
  unfold pos; rw [hlen]; congr 2

lemma pos_zero {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x j) : pos x l 0 = x := by
  obtain ⟨h0, hh⟩ := prefix_mem_nbw h (Nat.zero_le j)
  rw [← hh, mem_nbw_zero.mp h0]; rfl

lemma pos_length {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x j) : pos x l j = l.headD x := by
  obtain ⟨_, hh⟩ := prefix_mem_nbw h le_rfl
  rw [← hh, Nat.sub_self, List.drop_zero]

/-- Consecutive positions are adjacent. -/
lemma adj_pos {x : V} {j k : ℕ} {l : List V} (h : l ∈ nbw G x j) (hk : k < j) :
    G.Adj (pos x l k) (pos x l (k + 1)) := by
  obtain ⟨h1, hh1⟩ := prefix_mem_nbw h (show k + 1 ≤ j by omega)
  obtain ⟨-, hh0⟩ := prefix_mem_nbw h hk.le
  obtain ⟨u, l', heq, hl', hadj, -⟩ := mem_nbw_succ.mp h1
  have htail : (l.drop (j - (k + 1))).tail = l.drop (j - k) := by
    rw [List.tail_drop]; congr 1; omega
  rw [heq, List.tail_cons] at htail
  rw [← hh1, ← hh0, heq, ← htail]
  simpa using hadj

/-- The first step of a prefix of positive length is the first step of the walk. -/
lemma firstStep_prefix {x : V} {j k : ℕ} {l : List V} (h : l ∈ nbw G x j) (hk : 1 ≤ k)
    (hkj : k ≤ j) : firstStep (l.drop (j - k)) = firstStep l :=
  firstStep_drop (by have := length_of_mem_nbw h; omega)

/-- The vertex before `pos x l k` on the prefix of length `k`. -/
lemma pred_prefix {x : V} {j k : ℕ} {l : List V} (h : l ∈ nbw G x j) (hk1 : 1 ≤ k) (hkj : k ≤ j) :
    (l.drop (j - k)).tail.head? = some (pos x l (k - 1)) := by
  obtain ⟨hp, hph⟩ := prefix_mem_nbw h (show k - 1 ≤ j by omega)
  rw [List.tail_drop, show j - k + 1 = j - (k - 1) by omega]
  have hne := ne_nil_of_mem_nbw hp
  rw [← hph]
  rcases hd : l.drop (j - (k - 1)) with _ | ⟨b, r⟩
  · exact absurd hd hne
  · rfl

/-- **First hit.** A walk from `x ∉ S` ending in `S` has a first position in `S`. -/
lemma first_hit {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x j) (S : V → Prop)
    [DecidablePred S] (hend : S (l.headD x)) (hx : ¬ S x) :
    ∃ k, 1 ≤ k ∧ k ≤ j ∧ S (pos x l k) ∧ ∀ i, i < k → ¬ S (pos x l i) := by
  have hex : ∃ k, k ≤ j ∧ S (pos x l k) := ⟨j, le_rfl, by rwa [pos_length h]⟩
  classical
  refine ⟨Nat.find hex, ?_, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  · by_contra h0
    have h0' : Nat.find hex = 0 := by omega
    have := (Nat.find_spec hex).2
    rw [h0', pos_zero h] at this
    exact hx this
  · intro i hi hSi
    exact Nat.find_min hex hi ⟨by have := (Nat.find_spec hex).1; omega, hSi⟩

/-- **First hit after the start.** A walk of positive length ending in `S` has a first position
`k ≥ 1` in `S`. -/
lemma first_hit_after {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x j) (hj : 1 ≤ j)
    (S : V → Prop) [DecidablePred S] (hend : S (l.headD x)) :
    ∃ k, 1 ≤ k ∧ k ≤ j ∧ S (pos x l k) ∧ ∀ i, 1 ≤ i → i < k → ¬ S (pos x l i) := by
  have hex : ∃ k, 1 ≤ k ∧ k ≤ j ∧ S (pos x l k) := ⟨j, hj, le_rfl, by rwa [pos_length h]⟩
  classical
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, h3, ?_⟩
  intro i hi1 hi hSi
  exact Nat.find_min hex hi ⟨hi1, by omega, hSi⟩

/-- The first step is the vertex at position `1`. -/
lemma firstStep_pos_one {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x j) (hj : 1 ≤ j) :
    firstStep l = some (pos x l 1) := by
  have hlen := length_of_mem_nbw h
  unfold firstStep pos
  rw [headD_drop_eq x _ l (by omega), List.getElem?_eq_getElem (by omega),
    show l.length - 1 - 1 = l.length - 2 by omega]
  simp [List.getD, List.getElem?_eq_getElem (show l.length - 2 < l.length by omega)]

/-- Positions on a prefix are positions on the walk. -/
lemma pos_prefix {x : V} {j k i : ℕ} {l : List V} (h : l ∈ nbw G x j) (hk : k ≤ j) (hi : i ≤ k) :
    pos x (l.drop (j - k)) i = pos x l i := by
  have hlen := length_of_mem_nbw h
  unfold pos
  rw [List.length_drop, List.drop_drop, hlen]
  congr 2; omega

/-- Positions on the first part of a joined walk. -/
lemma pos_append_left {x : V} {j k : ℕ} {l p : List V} (hl : l ∈ nbw G x j)
    (hp : p ∈ nbw G (l.headD x) k) {i : ℕ} (hi : i ≤ j) :
    pos x (p.dropLast ++ l) i = pos x l i := by
  have hll := length_of_mem_nbw hl
  have hpl := length_of_mem_nbw hp
  unfold pos
  rw [List.length_append, List.length_dropLast, hpl, hll, List.drop_append,
    List.drop_eq_nil_of_le (by rw [List.length_dropLast, hpl]; omega), List.nil_append,
    List.length_dropLast, hpl]
  congr 2; omega

/-- Positions on the second part of a joined walk. -/
lemma pos_append_right {x : V} {j k : ℕ} {l p : List V} (hl : l ∈ nbw G x j)
    (hp : p ∈ nbw G (l.headD x) k) {i : ℕ} (hi1 : j ≤ i) (hi2 : i ≤ j + k) :
    pos x (p.dropLast ++ l) i = pos (l.headD x) p (i - j) := by
  have hll := length_of_mem_nbw hl
  have hpl := length_of_mem_nbw hp
  have hdl : p.dropLast.length = k := by rw [List.length_dropLast, hpl]; omega
  unfold pos
  rw [List.length_append, hdl, hll, hpl,
    List.drop_append_of_le_length (by rw [hdl]; omega)]
  set t := k + (j + 1) - 1 - i with ht
  rw [show k + 1 - 1 - (i - j) = t by omega]
  rcases Nat.lt_or_ge t k with htk | htk
  · have hne : p.dropLast.drop t ≠ [] := by
      intro h0; have := congrArg List.length h0; simp [hdl] at this; omega
    rcases hd : p.dropLast.drop t with _ | ⟨a, r⟩
    · exact absurd hd hne
    · simp only [List.cons_append, List.headD_cons]
      have e1 := headD_drop_eq x t p.dropLast (by omega)
      have e2 := headD_drop_eq (l.headD x) t p (by omega)
      rw [hd, List.headD_cons] at e1
      rw [e1, e2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_dropLast,
        if_pos (by omega), List.getElem?_eq_getElem (show t < p.length by omega)]
      rfl
  · have htk' : t = k := by omega
    rw [htk', List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [headD_drop_eq (l.headD x) k p (by omega)]
    have hlast := getLast?_of_mem_nbw hp
    rw [List.getLast?_eq_getElem?, hpl, show k + 1 - 1 = k by omega] at hlast
    rw [List.getD_eq_getElem?_getD, hlast]
    rfl

lemma tail_head?_dropLast {l : List V} (hl : 3 ≤ l.length) : l.dropLast.tail.head? = l.tail.head? := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · simp

/-- `rebalance`, also recording that the new walks agree with the old ones at the start. -/
theorem rebalance' {v : V} {R L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G v L₁)
    (h₂ : W₂ ∈ nbw G v L₂) (hhead : W₁.headD v = W₂.headD v)
    (hjunc : W₁.tail.head? ≠ W₂.tail.head?) (hfirst : firstStep W₁ ≠ firstStep W₂)
    (hL : L₁ + L₂ ≤ 2 * R) (hle : L₂ ≤ L₁) (hL₂ : 1 ≤ L₂) :
    ∃ U₁ U₂, U₁ ∈ nbwLE G v R ∧ U₂ ∈ nbwLE G v R ∧ U₁.headD v = U₂.headD v ∧
      firstStep U₁ = firstStep W₁ ∧ firstStep U₂ = firstStep W₂ ∧ U₁ ≠ U₂ ∧
      (∀ i, i ≤ L₁ → i ≤ R → pos v U₁ i = pos v W₁ i) ∧
      (∀ i, i ≤ L₂ → pos v U₂ i = pos v W₂ i) := by
  set t := L₁ - R with ht
  have hlen₁ := length_of_mem_nbw h₁
  have hlen₂ := length_of_mem_nbw h₂
  have htL : t ≤ L₁ := by omega
  have hU₁ := drop_mem_nbw h₁ htL
  have htake := take_mem_nbw h₁ htL
  have hp := reverse_mem_nbw htake
  set p := (W₁.take (t + 1)).reverse
  have hpbase : (W₁.take (t + 1)).headD (W₁.getD t v) = W₂.headD v := by
    rw [← hhead]
    have hne := ne_nil_of_mem_nbw h₁
    rcases W₁ with _ | ⟨a, r⟩
    · exact absurd rfl hne
    · simp
  rw [hpbase] at hp
  have hjoin : ∀ s ∈ p.dropLast.getLast?, some s ≠ W₂.tail.head? := by
    intro s hs
    rw [getLast?_dropLast_reverse] at hs
    rcases t with _ | t
    · simp at hs
    · have hne := ne_nil_of_mem_nbw h₁
      rcases W₁ with _ | ⟨a, r⟩
      · exact absurd rfl hne
      · simp only [List.take_succ_cons, List.tail_cons] at hs
        rcases r with _ | ⟨b, r'⟩
        · simp at hs
        · simp only [List.take_succ_cons, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hs
          subst hs
          simpa using hjunc
  obtain ⟨hU₂, hU₂head, -⟩ := append_mem_nbw h₂ hp.1 hjoin
  refine ⟨W₁.drop t, p.dropLast ++ W₂, mem_nbwLE hU₁ (by omega), mem_nbwLE hU₂ (by omega), ?_,
    firstStep_drop (by omega), firstStep_append (by omega), ?_, ?_, ?_⟩
  · rw [hU₂head, headD_drop_eq v t W₁ (by omega), headD_reverse_take_eq v _ t W₁ (by omega)]
  · intro heq
    have := congrArg firstStep heq
    rw [firstStep_drop (by omega), firstStep_append (by omega)] at this
    exact hfirst this
  · intro i hi hiR
    have := pos_prefix h₁ (show L₁ - t ≤ L₁ by omega) (show i ≤ L₁ - t by omega)
    rwa [show L₁ - (L₁ - t) = t by omega] at this
  · intro i hi
    exact pos_append_left h₂ hp.1 hi

end LeapsInBounds.Proofs.CubicWalks

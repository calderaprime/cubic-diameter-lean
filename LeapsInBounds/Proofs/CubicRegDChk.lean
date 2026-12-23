module

public import LeapsInBounds.Proofs.CubicRegDTab
import Mathlib.Tactic
/-!
# The region of a short cycle: the table check in pieces

The check of the region distances of a large table is cut into blocks of `k` rows, so that the kernel
needs less memory at once; `ok_of` puts the pieces together.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegD

lemma allB_of_blk {f : ℕ → Bool} {n k : ℕ} (m : ℕ) (hk : 0 < k) (hn : n ≤ k * m)
    (h : ∀ i < m, blk f n k i = true) : allB n f = true := by
  refine allB_iff.mpr fun x hx => ?_
  have h1 : x / k < m := Nat.div_lt_of_lt_mul (hx.trans_le hn)
  have h2 := allB_iff.mp (h _ h1) (x % k) (Nat.mod_lt _ hk)
  have h3 : Nat.add (Nat.mul k (x / k)) (x % k) = x := Nat.div_add_mod x k
  rw [h3, Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · have := Nat.le_of_ble_eq_true h2; omega
  · exact h2

namespace RegT

variable {T : RegT}

theorem ok_of (h1 : T.ckNb = true) (h2 : T.ckCode = true) (h3 : T.ckSrc = true) (h4 : allB T.K T.rdRow = true)
    (h5 : T.ckOnto = true) (h6 : T.ckLeaf = true) : T.ok = true := by
  have h4' : T.ckRd = true := h4
  unfold ok
  rw [h1, h2, h3, h4', h5, h6]; rfl

theorem cand_of (h : allB T.K T.candRow = true) : T.ckCand = true := h

end RegT

end LeapsInBounds.Proofs.CubicRegD

module

public import LeapsInBounds.Proofs.CubicRegionXDefs

/-!
# The region of a short cycle: blocks of pointers (definitions only)

A second extension of the model, on top of `CubicRegionXDefs`: the variables `VarX` (through `emb`) and one more kind,
`pb w v`: "`pt w z` for some node `z` of the block of `v`", the block being `v`, its children and their children (`blkL`).
* `pbd` … `pbl`: what `pb w v` means; `ptcb`, `ptlb`: the clauses `ptc`, `ptlf` with the blocks in place of their members;
* `sam`, `smp`, `smq`: if two nodes have the same image, the later one is redundant and points to the earlier one.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

open SatKernel

/-- The variables. -/
inductive VarY where
  /-- as in `VarX` -/
  | le (a b f : Nat)
  /-- as in `VarX` -/
  | red (x : Nat)
  /-- as in `VarX` -/
  | pt (w z : Nat)
  /-- as in `VarX` -/
  | cnt (s t lo hi j : Nat)
  /-- as in `VarX` -/
  | ek (x i : Nat)
  /-- as in `VarX` -/
  | xc (s f l lo hi j : Nat)
  /-- `pt w z` for some `z` in the block of `v` -/
  | pb (w v : Nat)

/-- The variables of `VarX`. -/
noncomputable def emb (v : VarX) : VarY := VarX.rec (motive := fun _ => VarY) .le .red .pt .cnt .ek .xc v

/-- A clause of the old variables. -/
noncomputable def mapE (l : List (Bool × VarX)) : List (Bool × VarY) := l.map fun q => (q.1, emb q.2)

/-- `z` is a child of `x`. -/
def kidB' (T : RegT) (x z : Nat) : Bool := Nat.beq (T.nb z 0) x

/-- The children number `1`, `2` of `x`, before `a`. -/
def kds (T : RegT) (x : Nat) (a : List Nat) : List Nat :=
  let b := cond (kidB' T x (T.nb x 2)) (T.nb x 2 :: a) a
  cond (kidB' T x (T.nb x 1)) (T.nb x 1 :: b) b

/-- The children of the child number `i` of `v`, before `a`. -/
def kks (T : RegT) (v i : Nat) (a : List Nat) : List Nat := cond (kidB' T v (T.nb v i)) (kds T (T.nb v i) a) a

/-- **The block of `v`**: `v`, its children, their children, in increasing order. -/
def blkL (T : RegT) (v : Nat) : List Nat := v :: kds T v (kks T v 1 (kks T v 2 []))

/-- The literals `pt w z`, `z` a possible target of `w` in the list. -/
noncomputable def ptsY (T : RegT) (w : Nat) (l : List Nat) : List (Bool × VarY) :=
  List.rec (motive := fun _ => List (Bool × VarY)) []
    (fun z _ r => cond (tgB T w z) ((true, .pt w z) :: r) r) l

/-- The number of possible targets of `w` in the list. -/
noncomputable def ntg (T : RegT) (w : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun z _ r => cond (tgB T w z) (Nat.succ r) r) l

/-- The block of `v` is used for `w`: `v` has depth `3`, and the block has at least three possible targets. -/
noncomputable def useB (T : RegT) (w v : Nat) : Bool := and (Nat.beq (T.rd v 0) 3) (Nat.ble 3 (ntg T w (blkL T v)))

/-- `z` is in the block of `v`, and this block is used for `w`. -/
noncomputable def inuB (T : RegT) (w v z : Nat) : Bool := and (Nat.blt v T.K) (and (useB T w v) (memB (blkL T v) z))

/-- `z` is in a used block (of itself, its parent or the parent of that). -/
noncomputable def covB (T : RegT) (w z : Nat) : Bool :=
  or (inuB T w z z) (or (inuB T w (T.nb z 0) z) (inuB T w (T.nb (T.nb z 0) 0) z))

/-- The literals `pb w v` for the used blocks, `v < n`, in increasing order, before `a`. -/
noncomputable def pbsY (T : RegT) (w n : Nat) : List (Bool × VarY) → List (Bool × VarY) :=
  Nat.rec (motive := fun _ => List (Bool × VarY) → List (Bool × VarY)) (fun a => a)
    (fun v r a => r (cond (useB T w v) ((true, .pb w v) :: a) a)) n

/-- The literals `pt w z`, `z < n` a possible target in no used block, in increasing order, before `a`. -/
noncomputable def ptrY (T : RegT) (w n : Nat) : List (Bool × VarY) → List (Bool × VarY) :=
  Nat.rec (motive := fun _ => List (Bool × VarY) → List (Bool × VarY)) (fun a => a)
    (fun z r a => r (cond (tgB T w z) (cond (covB T w z) a ((true, .pt w z) :: a)) a)) n

/-- Every possible target of `w` in the list has region distance at most `h` from `s`. -/
noncomputable def farB (T : RegT) (w s h : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun z _ r => and (or (not (tgB T w z)) (Nat.ble (T.rd z s) h)) r) l

/-- **The clause families**, with the assumptions `pos`, `neg`, `root` on variables of `VarX`. The families of `InputsX` and
the assumptions `pos`, `neg` are used through `base`; `rtE`, `seesE`, `totxE` are `rt`, `sees`, `totx` for the larger type. -/
structure InputsY (T : RegT) (n : Nat) (ks gx : List Nat) (pos neg root : List VarX) (V : VarY → Prop) : Prop where
  base : CInpX T n ks gx pos neg root (fun v => V (emb v))
  rtE : not root.isEmpty = true → Refutes V (mapE (root.map fun v => (true, v)))
  seesE : ∀ w z, and (Nat.blt 0 w) (Nat.blt w T.N) = true → Refutes V (mapE ((false, .pt w z) ::
    (true, .red (T.nb w 0)) :: pt1X T (T.nb z 0) (T.nb w 0) (pt1X T (T.nb z 1) (T.nb w 0)
      (pt1X T (T.nb z 2) (T.nb w 0) []))))
  totxE : ∀ s p₁ p₂ p₃ p₄, Nat.blt 94 (Nat.add n (Nat.add (Nat.mul 15 p₁) (Nat.add (Nat.mul 7 p₂)
      (Nat.add (Nat.mul 3 p₃) p₄)))) = true →
    Refutes V (mapE (xlt T s 1 p₁ (xlt T s 2 p₂ (xlt T s 3 p₃ (xlt T s 4 p₄ [])))))
  ptcb : ∀ w, Nat.blt w T.K = true → Refutes V ((false, .red w) :: pbsY T w T.K (ptrY T w T.K []))
  ptlb : ∀ w, and (Nat.ble T.K w) (Nat.blt w T.N) = true →
    Refutes V ((true, .red (T.nb w 0)) :: pbsY T w T.K (ptrY T w T.K []))
  pbd : ∀ w v, Nat.blt w T.N = true → Refutes V ((false, .pb w v) :: ptsY T w (blkL T v))
  pbu : ∀ w v z, memB (blkL T v) z = true → V (.pt w z) → ¬ V (.pb w v) → False
  pbh : ∀ w v s h, and (Nat.blt w T.N) (and (Nat.blt s T.K) (farB T w s h (blkL T v))) = true →
    V (.pb w v) → ¬ V (emb (leX w s h)) → False
  pbr : ∀ w v, Nat.blt w T.K = true → V (.pb w v) → ¬ V (.red w) → False
  pbl : ∀ w v p, and (Nat.ble T.K w) (Nat.beq (T.nb w 0) p) = true → V (.pb w v) → V (.red p) → False
  sam : ∀ x z, and (Nat.blt z x) (Nat.blt x T.K) = true → V (emb (leX x z 0)) → ¬ V (.red x) → False
  smp : ∀ x z, and (Nat.blt z x) (Nat.blt x T.K) = true →
    V (emb (leX x z 0)) → ¬ V (.red z) → ¬ V (.pt x z) → False
  smq : ∀ x z p, and (Nat.blt z T.K) (and (Nat.ble T.K x) (Nat.beq (T.nb x 0) p)) = true →
    V (emb (leX x z 0)) → ¬ V (.red z) → ¬ V (.red p) → ¬ V (.pt x z) → False

end LeapsInBounds.Proofs.CubicRegion

module

public import LeapsInBounds.Proofs.SatKernel
/-!
# The region of a short cycle: the propositional model (definitions only)

The refutations speak about the region of a cycle of length `g`: nodes `0, …, N - 1`, sorted by depth
(distance from node `0` in the region), the nodes `c k` of the cycle and their third neighbours `y k`
first in each depth; `0, …, K - 1` are the inner nodes (depth `≤ d`), which have three neighbours.
`RegT` holds the tables of a region as single naturals: neighbours `A`, region distances `D`, sources `Q`
(`c 0, …, c (g-1), y 0, …`) and their positions `S`, names `C` (`1024 k + m`, see `CubicRegionMap`);
`R8`, `R9` are the regions for `g = 8, 9`.

`Var`: the variables of the refutations (n35/lean88/ENCODING-88.md, version 3, section 2; here `Φ` is a
map from the nodes to the vertices of a graph). `Inputs T n ex root V`: the valuation `V` satisfies all
clause families (section 3) for the region `T` and `n` vertices; `ex`, `root` are the pairs of nodes of
the case (section 4): no pair of `ex` is at distance at most `4`, some pair of `root` is.
Side conditions are `Bool`s that the kernel computes from the tables.
That every graph gives such a valuation is proved in `CubicRegionVal`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegD

open SatKernel

/-- Tables of a region, packed into naturals. -/
structure RegT where
  /-- length of the cycle -/
  g : Nat
  /-- the diameter -/
  d : Nat
  /-- number of nodes -/
  N : Nat
  /-- number of inner nodes -/
  K : Nat
  /-- neighbours, 16 bits each, 3 per node -/
  A : Nat
  /-- position + 1 in the list of sources, 8 bits each -/
  S : Nat
  /-- the sources, 16 bits each -/
  Q : Nat
  /-- names `1024 k + m`, 16 bits each (not used in the clauses) -/
  C : Nat
  /-- nodes that can be redundant, as a bit mask -/
  M : Nat
  /-- region distances, 4 bits each, `K` per node -/
  D : Nat

/-- Read a packed table: entry `i` of width 8. -/
def fld8 (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul 8 i)) 256
/-- Entry `i` of width 4. -/
def fld4 (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul 4 i)) 16
/-- Entry `i` of width 16. -/
def fld16 (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul 16 i)) 65536

namespace RegT

variable (T : RegT)

/-- Neighbour `i` of the node `x` (`i = 0`: its parent; an outer node has only that one). -/
def nb (x i : Nat) : Nat := fld16 T.A (Nat.add (Nat.mul 3 x) i)
/-- Region distance of the node `w` from the inner node `z`. -/
def rd (w z : Nat) : Nat :=
  fld4 (Nat.mod (Nat.shiftRight T.D (Nat.mul (Nat.mul 4 T.K) w)) (Nat.pow 2 (Nat.mul 4 T.K))) z
/-- Position (plus one) of `a` among the sources, `0` for none. -/
def si (a : Nat) : Nat := fld8 T.S a
/-- Source number `j`. -/
def sr (j : Nat) : Nat := fld16 T.Q j
/-- The name of a node. -/
def cd (x : Nat) : Nat := fld16 T.C x

/-- `b` is a neighbour of the inner node `a`. -/
def nbB (a b : Nat) : Bool := and (Nat.blt a T.K)
  (or (Nat.beq (T.nb a 0) b) (or (Nat.beq (T.nb a 1) b) (Nat.beq (T.nb a 2) b)))

/-- Region adjacency. -/
def adB (a b : Nat) : Bool := or (T.nbB a b) (T.nbB b a)

end RegT

/-- Lower bound for the distance of two images at region distance `d`: `min d (g - d)`. -/
def lo0 (g d : Nat) : Nat := cond (Nat.ble d (Nat.sub g d)) d (Nat.sub g d)

/-- The variables. -/
inductive Var where
  /-- `dist (Φ a) (Φ b) ≤ f`, `a ≤ b` -/
  | le (a b f : Nat)
  /-- an earlier inner node has the same image as `x` -/
  | red (x : Nat)
  /-- `z ≠ w` is the first node with the image of `w` (and the parent of `w`, if `w` is an outer node,
  is not redundant) -/
  | pt (w z : Nat)
  /-- at least `j` of the nodes `lo ≤ x < hi` are not redundant and within `t` of `s`, not counting the
  nodes that are so by the region distance (`t = 0`: at least `j` of them are redundant) -/
  | cnt (s t lo hi j : Nat)
  /-- the two children of `x` have the same distances to `c 0, …, c (i - 1)` -/
  | eq (x i : Nat)

/-- `dist (Φ a) (Φ b) ≤ f`. -/
def leV (a b f : Nat) : Var := cond (Nat.ble a b) (.le a b f) (.le b a f)

/-- `z` is a possible target of `w`. -/
def tgB (T : RegT) (w z : Nat) : Bool :=
  and (Nat.blt z w) (and (Nat.blt z T.K) (Nat.ble T.g (T.rd w z)))

/-- The literals `pt w z`, `z < n` a possible target of `w`, in increasing order, before `a`. -/
def ptl (T : RegT) (w n : Nat) : List (Bool × Var) → List (Bool × Var) :=
  Nat.rec (motive := fun _ => List (Bool × Var) → List (Bool × Var)) (fun a => a)
    (fun z r a => r (cond (tgB T w z) ((true, .pt w z) :: a) a)) n

/-- The literal `pt w z` if `z` is a possible target of `w`. -/
def pt1 (T : RegT) (w z : Nat) (a : List (Bool × Var)) : List (Bool × Var) :=
  cond (tgB T w z) ((true, .pt w z) :: a) a

/-- `x` can be redundant. -/
def cdB (T : RegT) (x : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight T.M x) 2) 1

/-- `x` cannot be redundant and has region distance at most `t` from `s`: always counted. -/
def fixB (T : RegT) (s t x : Nat) : Bool := and (not (cdB T x)) (Nat.ble (T.rd x s) t)

/-- The number of `i < n` with `f i`. -/
def cntB (n : Nat) (f : Nat → Bool) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i r => cond (f i) (Nat.succ r) r) n

/-- `x` is an inner node with two children of its own, `w₁` and `w₂`. -/
def kidB (T : RegT) (x w₁ w₂ : Nat) : Bool := and (Nat.blt x T.K) <|
  and (not (Nat.beq (Nat.mod (T.cd x) 1024) 0)) (and (Nat.beq (T.nb x 1) w₁) (Nat.beq (T.nb x 2) w₂))

/-- `c` is the cycle node number `i`. -/
def cycB (T : RegT) (i c : Nat) : Bool := and (Nat.blt i T.g) (Nat.beq (T.sr i) c)

/-- `(a, b)` is in the list. -/
noncomputable def pairB (l : List (Nat × Nat)) (a b : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun p _ r => or (and (Nat.beq p.1 a) (Nat.beq p.2 b)) r) l

/-- **The clause families.** `V v →` is the literal "not `v`", `¬ V v →` the literal `v`. -/
structure Inputs (T : RegT) (n : Nat) (ex root : List (Nat × Nat)) (V : Var → Prop) : Prop where
  doml : ∀ a b f, and (Nat.blt a T.K) (and (Nat.blt b T.N) (Nat.blt f (lo0 T.g (T.rd b a)))) = true →
    V (leV a b f) → False
  domh : ∀ a b f, and (Nat.blt a T.K) (and (Nat.blt b T.N) (or (Nat.ble T.d f) (Nat.ble (T.rd b a) f))) = true →
    ¬ V (leV a b f) → False
  excl : ∀ a b, pairB ex a b = true → V (leV a b 4) → False
  root : not root.isEmpty = true → Refutes V (root.map fun p => (true, leV p.1 p.2 4))
  mon : ∀ a b f, V (leV a b f) → ¬ V (leV a b (Nat.succ f)) → False
  adj : ∀ a b e f, T.adB a b = true → V (leV a e f) → ¬ V (leV b e (Nat.succ f)) → False
  nbr : ∀ a b₁ b₂ b₃ e f, and (Nat.blt a T.K) (and (Nat.beq (T.nb a 0) b₁) (and (Nat.beq (T.nb a 1) b₂)
      (Nat.beq (T.nb a 2) b₃))) = true →
    V (leV a e (Nat.succ f)) → ¬ V (leV a e 0) → ¬ V (leV b₁ e f) → ¬ V (leV b₂ e f) → ¬ V (leV b₃ e f) → False
  uniq : ∀ a b₁ b₂ e f, and (T.nbB a b₁) (and (T.nbB a b₂) (and (not (Nat.beq b₁ b₂))
      (Nat.blt (Nat.mul 2 (Nat.succ f)) T.g))) = true →
    V (leV b₁ e f) → V (leV b₂ e f) → ¬ V (leV a e f) → False
  flat : ∀ a b e f, and (T.adB a b) (Nat.blt (Nat.succ (Nat.mul 2 (Nat.succ f))) T.g) = true →
    V (leV a e (Nat.succ f)) → V (leV b e (Nat.succ f)) → ¬ V (leV a e f) → ¬ V (leV b e f) → False
  nored : ∀ x, and (Nat.blt x T.K) (not (cdB T x)) = true → V (.red x) → False
  lfb : ∀ x s t lo hi, and (Nat.blt 0 t) (and (not (fixB T s t x)) (and (Nat.ble lo x) (Nat.blt x hi))) = true →
    ¬ V (.red x) → V (leV x s t) → ¬ V (.cnt s t lo hi 1) → False
  lfr : ∀ x lo hi, and (Nat.ble lo x) (Nat.blt x hi) = true →
    V (.red x) → ¬ V (.cnt 0 0 lo hi 1) → False
  wid : ∀ s t lo hi lo' hi' j, and (Nat.ble lo' lo) (Nat.ble hi hi') = true →
    V (.cnt s t lo hi j) → ¬ V (.cnt s t lo' hi' j) → False
  sum : ∀ s t lo mid hi i j k, and (Nat.ble lo mid) (and (Nat.ble mid hi) (Nat.ble k (Nat.add i j))) = true →
    V (.cnt s t lo mid i) → V (.cnt s t mid hi j) → ¬ V (.cnt s t lo hi k) → False
  totb : ∀ s t m, and (Nat.blt 0 t) (and (Nat.blt s T.K) (Nat.ble (Nat.mul 3 (Nat.pow 2 t))
      (Nat.succ (Nat.add m (cntB T.K (fixB T s t)))))) = true →
    V (.cnt s t 0 T.K m) → False
  totr : ∀ m, Nat.blt T.K (Nat.add m n) = true → V (.cnt 0 0 0 T.K m) → False
  ptc : ∀ w, Nat.blt w T.K = true → Refutes V ((false, .red w) :: ptl T w T.K [])
  ptlf : ∀ w, and (Nat.ble T.K w) (Nat.blt w T.N) = true →
    Refutes V ((true, .red (T.nb w 0)) :: ptl T w T.K [])
  rdc : ∀ w z, Nat.blt w T.K = true → V (.pt w z) → ¬ V (.red w) → False
  rdl : ∀ w z p, and (Nat.ble T.K w) (Nat.beq (T.nb w 0) p) = true → V (.pt w z) → V (.red p) → False
  rep : ∀ w z, V (.pt w z) → V (.red z) → False
  cpu : ∀ w z s f, V (.pt w z) → V (leV w s f) → ¬ V (leV z s f) → False
  cpd : ∀ w z s f, V (.pt w z) → V (leV z s f) → ¬ V (leV w s f) → False
  sees : ∀ w z, and (Nat.blt 0 w) (Nat.blt w T.N) = true → Refutes V ((false, .pt w z) ::
    (true, .red (T.nb w 0)) :: pt1 T (T.nb z 0) (T.nb w 0) (pt1 T (T.nb z 1) (T.nb w 0)
      (pt1 T (T.nb z 2) (T.nb w 0) [])))
  one : ∀ w z₁ z₂, not (Nat.beq z₁ z₂) = true → V (.pt w z₁) → V (.pt w z₂) → False
  sib : ∀ x w₁ w₂ z, and (not (Nat.beq w₁ w₂)) (and (T.nbB x w₁) (T.nbB x w₂)) = true →
    V (.pt w₁ z) → V (.pt w₂ z) → False
  eq0 : ∀ x, ¬ V (.eq x 0) → False
  lexa : ∀ x w₁ w₂ c i f, and (kidB T x w₁ w₂) (cycB T i c) = true →
    V (.eq x i) → V (leV w₂ c f) → ¬ V (leV w₁ c f) → False
  lexb : ∀ x w₁ w₂ c i f, and (kidB T x w₁ w₂) (cycB T i c) = true →
    V (.eq x i) → V (leV w₂ c (Nat.succ f)) → ¬ V (leV w₁ c f) → ¬ V (.eq x (Nat.succ i)) → False

end LeapsInBounds.Proofs.CubicRegD

module

public import LeapsInBounds.Proofs.CubicRegionTables

/-!
# The region of a short cycle: the extended model (definitions only)

The clause families of `CubicRegionDefs`, over a larger type of variables, with further families:
* `gxa`, `gxj`, `gxf`: a property that no labelled cycle of length `g` has is absent from every such cycle
  through a source, not only from the given cycle; `gx` is the list of these properties (`pk`);
* `eka`, `ekb`: the order of the two children of a node, by the distances to a list `ks` of keys (any of the
  `c k`, `y k`; the old families have the keys `c 0, c 1, …`);
* `cmb`, `cmc`: for `2 f < g`, as many neighbours of `a` are within `f` of `b` as neighbours of `b` within
  `f` of `a`;
* `xla`, `xlb`, `xwid`, `xsum`, `totx`: the excess of the distance layers around a vertex `s`. The items `2 x + b`
  (`x` an inner node, `b = 0, 1`) of `(s, f, l)`: `x` is not redundant, at distance at least `f` from `s` (exactly `l`,
  if `l` is not `0`), and at least `b + 2` neighbours of `x` are within `f` of `s`.
`InputsA` adds the choice of a labelled cycle with the property `am` for which a statistic of `c 0` is largest.
That every graph gives such valuations is proved in `CubicRegionXVal` and the files after it.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

open SatKernel

/-- The variables. -/
inductive VarX where
  /-- `dist (Φ a) (Φ b) ≤ f`, `a ≤ b` -/
  | le (a b f : Nat)
  /-- an earlier inner node has the same image as `x` -/
  | red (x : Nat)
  /-- `z ≠ w` is the first node with the image of `w` (and the parent of `w` is not redundant, if `w` is an
  outer node) -/
  | pt (w z : Nat)
  /-- as in `Var` -/
  | cnt (s t lo hi j : Nat)
  /-- the two children of `x` have the same distances to the first `i` keys -/
  | ek (x i : Nat)
  /-- at least `j` of the items `lo ≤ i < hi` of `(s, f, l)` hold -/
  | xc (s f l lo hi j : Nat)

/-- `dist (Φ a) (Φ b) ≤ f`. -/
def leX (a b f : Nat) : VarX := cond (Nat.ble a b) (.le a b f) (.le b a f)

/-- The literals `pt w z`, `z < n` a possible target of `w`, in increasing order, before `a`. -/
def ptlX (T : RegT) (w n : Nat) : List (Bool × VarX) → List (Bool × VarX) :=
  Nat.rec (motive := fun _ => List (Bool × VarX) → List (Bool × VarX)) (fun a => a)
    (fun z r a => r (cond (tgB T w z) ((true, .pt w z) :: a) a)) n

/-- The literal `pt w z` if `z` is a possible target of `w`. -/
def pt1X (T : RegT) (w z : Nat) (a : List (Bool × VarX)) : List (Bool × VarX) :=
  cond (tgB T w z) ((true, .pt w z) :: a) a

/-! ### Properties of labelled cycles, keys -/

/-- The property "`u` is within `f` of a vertex `k` steps behind `y j`", `u = c 0` for `l = 0`, `u = y 0` for `l = 1`,
as a number. -/
def pk (j l k f : Nat) : Nat := Nat.add j (Nat.mul 16 (Nat.add l (Nat.mul 16 (Nat.add k (Nat.mul 16 f)))))

/-- `q` is in the list. -/
noncomputable def memB (l : List Nat) (q : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun p _ r => or (Nat.beq p q) r) l

/-- `c` is entry `i` of the list. -/
noncomputable def keyB (l : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun k _ r i c => Nat.rec (motive := fun _ => Bool) (Nat.beq k c) (fun i _ => r i c) i) l

/-- `u₁`, `u₂`, `u₃` are the neighbours number `i`, `j`, `k` of `u`. -/
def nb3B (T : RegT) (u u₁ u₂ u₃ i j k : Nat) : Bool :=
  and (Nat.beq (T.nb u i) u₁) (and (Nat.beq (T.nb u j) u₂) (Nat.beq (T.nb u k) u₃))

/-- `u₁`, `u₂`, `u₃` are the neighbours of the inner node `u`, in the order number `p < 6`. -/
def pmB (T : RegT) (u u₁ u₂ u₃ p : Nat) : Bool := and (Nat.blt u T.K) <|
  cond (Nat.beq p 0) (nb3B T u u₁ u₂ u₃ 0 1 2) <| cond (Nat.beq p 1) (nb3B T u u₁ u₂ u₃ 0 2 1) <|
  cond (Nat.beq p 2) (nb3B T u u₁ u₂ u₃ 1 0 2) <| cond (Nat.beq p 3) (nb3B T u u₁ u₂ u₃ 1 2 0) <|
  cond (Nat.beq p 4) (nb3B T u u₁ u₂ u₃ 2 0 1) <| cond (Nat.beq p 5) (nb3B T u u₁ u₂ u₃ 2 1 0) false

/-- `z` is reached from `a` by `m` steps that do not turn back, the first one not to `p`; step number `i` goes to the
neighbour number `c / 4 ^ i % 4`. -/
def stpB (T : RegT) (m : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ a _ z => Nat.beq a z)
    (fun _ r p a c z => and (Nat.blt a T.K) <| and (Nat.blt (Nat.mod c 4) 3) <|
      and (not (Nat.beq (T.nb a (Nat.mod c 4)) p)) (r a (T.nb a (Nat.mod c 4)) (Nat.div c 4) z)) m

/-- The end `a` of the property: `u` for `l = 0`, its third neighbour `u₂` for `l = 1`. -/
def endB (u u₂ l a : Nat) : Bool := or (and (Nat.beq l 0) (Nat.beq a u)) (and (Nat.beq l 1) (Nat.beq a u₂))

/-- Side condition of a cycle through `u₁, u, u₃, …, x₃, x, x₁, …, z₁`, with `j` steps from `u` to `x`, `v` steps from `x₁`
to `z₁` and `w` steps back to `u₁`; `a` and `z₂` are the ends of the property `(j, l, k, f)` in `gx`. -/
noncomputable def gxB (T : RegT) (gx : List Nat) (u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂ : Nat) : Bool :=
  and (memB gx (pk j l k f)) <| and (Nat.blt 0 w) <| and (Nat.blt w (Nat.add (Nat.add j 2) v)) <|
  and (Nat.beq (Nat.add w (Nat.add (Nat.add j 2) v)) T.g) <|
  and (pmB T u u₁ u₂ u₃ p₁) <| and (pmB T x x₁ x₂ x₃ p₂) <| and (endB u u₂ l a) <|
  and (stpB T v x x₁ c₁ z₁) <| and (stpB T k x x₂ c₂ z₂) (Nat.blt k 16)

/-! ### Items of the excess -/

/-- `x` has the neighbours `w₁ ≠ w₂`, and the item `2 x` is in the block. -/
def xiB (T : RegT) (x w₁ w₂ lo hi : Nat) : Bool := and (T.nbB x w₁) <| and (T.nbB x w₂) <|
  and (not (Nat.beq w₁ w₂)) <| and (Nat.ble lo (Nat.mul 2 x)) (Nat.blt (Nat.mul 2 x) hi)

/-- `w₁`, `w₂`, `w₃` are the neighbours of `x`, and the item `2 x + 1` is in the block. -/
def xjB (T : RegT) (x w₁ w₂ w₃ lo hi : Nat) : Bool := and (Nat.blt x T.K) <|
  and (nb3B T x w₁ w₂ w₃ 0 1 2) <| and (Nat.ble lo (Nat.succ (Nat.mul 2 x))) (Nat.blt (Nat.succ (Nat.mul 2 x)) hi)

/-- "`x` is not within `e` of `s`" gives the distance condition of `(s, f, l)`, given a neighbour within `f`. -/
def xeB (f l e : Nat) : Bool := or (and (Nat.beq l 0) (Nat.beq (Nat.succ e) f)) (and (Nat.beq l (Nat.succ f)) (Nat.beq e f))

/-- The literal "fewer than `m` items of `(s, f)`" before `a`; nothing if `m = 0`. -/
def xlt (T : RegT) (s f m : Nat) (a : List (Bool × VarX)) : List (Bool × VarX) :=
  cond (Nat.beq m 0) a ((false, .xc s f 0 0 (Nat.mul 2 T.K) m) :: a)

/-! ### The families -/

/-- **The clause families.** `V v →` is the literal "not `v`", `¬ V v →` the literal `v`. The first part is `Inputs`
without `excl`, `root`, `eq0`, `lexa`, `lexb`. -/
structure InputsX (T : RegT) (n : Nat) (ks gx : List Nat) (V : VarX → Prop) : Prop where
  doml : ∀ a b f, and (Nat.blt a T.K) (and (Nat.blt b T.N) (Nat.blt f (lo0 T.g (T.rd b a)))) = true →
    V (leX a b f) → False
  domh : ∀ a b f, and (Nat.blt a T.K) (and (Nat.blt b T.N) (or (Nat.ble 5 f) (Nat.ble (T.rd b a) f))) = true →
    ¬ V (leX a b f) → False
  mon : ∀ a b f, V (leX a b f) → ¬ V (leX a b (Nat.succ f)) → False
  adj : ∀ a b e f, T.adB a b = true → V (leX a e f) → ¬ V (leX b e (Nat.succ f)) → False
  nbr : ∀ a b₁ b₂ b₃ e f, and (Nat.blt a T.K) (and (Nat.beq (T.nb a 0) b₁) (and (Nat.beq (T.nb a 1) b₂)
      (Nat.beq (T.nb a 2) b₃))) = true →
    V (leX a e (Nat.succ f)) → ¬ V (leX a e 0) → ¬ V (leX b₁ e f) → ¬ V (leX b₂ e f) → ¬ V (leX b₃ e f) → False
  uniq : ∀ a b₁ b₂ e f, and (T.nbB a b₁) (and (T.nbB a b₂) (and (not (Nat.beq b₁ b₂))
      (Nat.blt (Nat.mul 2 (Nat.succ f)) T.g))) = true →
    V (leX b₁ e f) → V (leX b₂ e f) → ¬ V (leX a e f) → False
  flat : ∀ a b e f, and (T.adB a b) (Nat.blt (Nat.succ (Nat.mul 2 (Nat.succ f))) T.g) = true →
    V (leX a e (Nat.succ f)) → V (leX b e (Nat.succ f)) → ¬ V (leX a e f) → ¬ V (leX b e f) → False
  nored : ∀ x, and (Nat.blt x T.K) (not (cdB T x)) = true → V (.red x) → False
  lfb : ∀ x s t lo hi, and (Nat.blt 0 t) (and (not (fixB T s t x)) (and (Nat.ble lo x) (Nat.blt x hi))) = true →
    ¬ V (.red x) → V (leX x s t) → ¬ V (.cnt s t lo hi 1) → False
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
  ptc : ∀ w, Nat.blt w T.K = true → Refutes V ((false, .red w) :: ptlX T w T.K [])
  ptlf : ∀ w, and (Nat.ble T.K w) (Nat.blt w T.N) = true →
    Refutes V ((true, .red (T.nb w 0)) :: ptlX T w T.K [])
  rdc : ∀ w z, Nat.blt w T.K = true → V (.pt w z) → ¬ V (.red w) → False
  rdl : ∀ w z p, and (Nat.ble T.K w) (Nat.beq (T.nb w 0) p) = true → V (.pt w z) → V (.red p) → False
  rep : ∀ w z, V (.pt w z) → V (.red z) → False
  cpu : ∀ w z s f, V (.pt w z) → V (leX w s f) → ¬ V (leX z s f) → False
  cpd : ∀ w z s f, V (.pt w z) → V (leX z s f) → ¬ V (leX w s f) → False
  sees : ∀ w z, and (Nat.blt 0 w) (Nat.blt w T.N) = true → Refutes V ((false, .pt w z) ::
    (true, .red (T.nb w 0)) :: pt1X T (T.nb z 0) (T.nb w 0) (pt1X T (T.nb z 1) (T.nb w 0)
      (pt1X T (T.nb z 2) (T.nb w 0) [])))
  one : ∀ w z₁ z₂, not (Nat.beq z₁ z₂) = true → V (.pt w z₁) → V (.pt w z₂) → False
  sib : ∀ x w₁ w₂ z, and (not (Nat.beq w₁ w₂)) (and (T.nbB x w₁) (T.nbB x w₂)) = true →
    V (.pt w₁ z) → V (.pt w₂ z) → False
  -- sibling order by the keys `ks`
  ek0 : ∀ x, ¬ V (.ek x 0) → False
  eka : ∀ x w₁ w₂ c i f, and (kidB T x w₁ w₂) (keyB ks i c) = true →
    V (.ek x i) → V (leX w₂ c f) → ¬ V (leX w₁ c f) → False
  ekb : ∀ x w₁ w₂ c i f, and (kidB T x w₁ w₂) (keyB ks i c) = true →
    V (.ek x i) → V (leX w₂ c (Nat.succ f)) → ¬ V (leX w₁ c f) → ¬ V (.ek x (Nat.succ i)) → False
  -- no labelled cycle has a property of `gx`: `u = c' 0`, `x = c' j`, `x₃` next to `u₃` or equal for `j = 2, 3`
  gxj : ∀ u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ j l k f v w p₁ p₂ c₁ c₂,
    gxB T gx u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ (Nat.succ (Nat.succ j)) l k f v w p₁ p₂ c₁ c₂ = true →
    V (leX u₃ x₃ j) → ¬ V (leX u x (Nat.succ j)) → V (leX u₁ z₁ w) → V (leX a z₂ f) → False
  gxa : ∀ u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ l k f v w p₁ p₂ c₁ c₂,
    gxB T gx u u₁ u₂ u₃ x x₁ x₂ x₃ a z₁ z₂ 1 l k f v w p₁ p₂ c₁ c₂ = true →
    V (leX u₃ x 0) → V (leX u x₃ 0) → V (leX u₁ z₁ w) → V (leX a z₂ f) → False
  gxf : ∀ u x x₁ x₂ x₃, and (memB gx (pk 4 0 0 4)) (and (Nat.beq T.g 9) (and (Nat.blt x T.K) (nb3B T x x₁ x₂ x₃ 0 1 2))) = true →
    V (leX x u 4) → ¬ V (leX x u 3) → V (leX x₁ u 4) → V (leX x₂ u 4) → V (leX x₃ u 4) → False
  -- as many neighbours of `a` within `f` of `b` as neighbours of `b` within `f` of `a`
  cmb : ∀ a b a₁ a₂ b₁ b₂ f, and (T.nbB a a₁) (and (T.nbB a a₂) (and (not (Nat.beq a₁ a₂)) (and (T.nbB b b₁) (and (T.nbB b b₂)
      (and (not (Nat.beq b₁ b₂)) (Nat.blt (Nat.mul 2 f) T.g)))))) = true →
    V (leX a₁ b f) → V (leX a₂ b f) → ¬ V (leX a b₁ f) → ¬ V (leX a b₂ f) → False
  cmc : ∀ a b a₁ a₂ a₃ b₁ f, and (Nat.blt a T.K) (and (nb3B T a a₁ a₂ a₃ 0 1 2) (and (T.nbB b b₁)
      (Nat.blt (Nat.mul 2 f) T.g))) = true →
    V (leX a₁ b f) → V (leX a₂ b f) → V (leX a₃ b f) → ¬ V (leX a b₁ f) → False
  -- the excess
  xla : ∀ x w₁ w₂ s f l e lo hi, and (xeB f l e) (xiB T x w₁ w₂ lo hi) = true →
    ¬ V (.red x) → ¬ V (leX x s e) → V (leX w₁ s f) → V (leX w₂ s f) → ¬ V (.xc s f l lo hi 1) → False
  xlb : ∀ x w₁ w₂ w₃ s f l e lo hi, and (xeB f l e) (xjB T x w₁ w₂ w₃ lo hi) = true →
    ¬ V (.red x) → ¬ V (leX x s e) → V (leX w₁ s f) → V (leX w₂ s f) → V (leX w₃ s f) →
      ¬ V (.xc s f l lo hi 1) → False
  xwid : ∀ s f l lo hi lo' hi' j, and (Nat.ble lo' lo) (Nat.ble hi hi') = true →
    V (.xc s f l lo hi j) → ¬ V (.xc s f l lo' hi' j) → False
  xsum : ∀ s f l lo mid hi i j k, and (Nat.ble lo mid) (and (Nat.ble mid hi) (Nat.ble k (Nat.add i j))) = true →
    V (.xc s f l lo mid i) → V (.xc s f l mid hi j) → ¬ V (.xc s f l lo hi k) → False
  totx : ∀ s p₁ p₂ p₃ p₄, Nat.blt 94 (Nat.add n (Nat.add (Nat.mul 15 p₁) (Nat.add (Nat.mul 7 p₂)
      (Nat.add (Nat.mul 3 p₃) p₄)))) = true →
    Refutes V (xlt T s 1 p₁ (xlt T s 2 p₂ (xlt T s 3 p₃ (xlt T s 4 p₄ []))))

/-- Entry `i` of a list of variables. -/
noncomputable def nthX (l : List VarX) : Nat → VarX :=
  List.rec (motive := fun _ => Nat → VarX) (fun _ => .red 0)
    (fun v _ r i => Nat.rec (motive := fun _ => VarX) v (fun k _ => r k) i) l

/-- The clause families together with assumptions: the variables of `pos` are true, those of `neg` are false, one of
`root` is true if `root` is not empty. -/
structure CInpX (T : RegT) (n : Nat) (ks gx : List Nat) (pos neg root : List VarX) (V : VarX → Prop) : Prop where
  base : InputsX T n ks gx V
  pos : ∀ i, Nat.blt i pos.length = true → ¬ V (nthX pos i) → False
  neg : ∀ i, Nat.blt i neg.length = true → V (nthX neg i) → False
  rt : not root.isEmpty = true → Refutes V (root.map fun v => (true, v))

end LeapsInBounds.Proofs.CubicRegion

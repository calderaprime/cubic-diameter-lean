module

public import LeapsInBounds.Proofs.CubicRegDDefs
/-!
# The region of a short cycle: nodes and the check of the tables (definitions only, no Mathlib)
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegD

/-- The three neighbours of the node `x`: `0` is the previous cycle vertex or the parent, `1` and
`2` are the next cycle vertex and the pendant one, or the two children. -/
def nb (L x : Nat) : Nat → Nat
  | 0 => cond (Nat.beq (x % 1024) 0) (1024 * ((x / 1024 + (L - 1)) % L)) (1024 * (x / 1024) + x % 1024 / 2)
  | 1 => cond (Nat.beq (x % 1024) 0) (1024 * ((x / 1024 + 1) % L)) (1024 * (x / 1024) + 2 * (x % 1024))
  | _ => cond (Nat.beq (x % 1024) 0) (x + 1) (1024 * (x / 1024) + 2 * (x % 1024) + 1)

/-- Interior nodes: those whose three neighbours are nodes. -/
def intB (L x : Nat) : Bool := Nat.blt x (1024 * L) && Nat.blt (x % 1024) 512

/-- The index of the neighbour `a` of `v` (`3` if `a` is none). -/
def ix (L v a : Nat) : Nat :=
  cond (Nat.beq (nb L v 0) a) 0 (cond (Nat.beq (nb L v 1) a) 1 (cond (Nat.beq (nb L v 2) a) 2 3))

/-- `a` is a neighbour of the interior node `v`. -/
def nbB (L v a : Nat) : Bool := intB L v && Nat.blt (ix L v a) 3

/-- `f i` for all `i < n`. -/
def allB (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => and (f i) r) n

namespace RegT

variable (T : RegT)

/-- Neighbours are nodes, in increasing order; adjacency is symmetric. -/
def ckNb : Bool := and (Nat.ble T.K T.N) <| allB T.K fun x =>
  and (allB 3 fun i => or (and (Nat.ble T.K (T.nb x i)) (Nat.beq (T.nb (T.nb x i) 0) x))
    (T.nbB (T.nb x i) x)) <|
  and (Nat.blt (T.nb x 0) (T.nb x 1)) (and (Nat.blt (T.nb x 1) (T.nb x 2)) (Nat.blt (T.nb x 2) T.N))

/-- The names respect the neighbours. -/
def ckCode : Bool := allB T.K fun x => and (intB T.g (T.cd x)) <|
  and (allB 3 fun i => CubicRegD.nbB T.g (T.cd x) (T.cd (T.nb x i))) <|
  and (not (Nat.beq (T.cd (T.nb x 0)) (T.cd (T.nb x 1)))) <|
  and (not (Nat.beq (T.cd (T.nb x 0)) (T.cd (T.nb x 2)))) <|
  and (not (Nat.beq (T.cd (T.nb x 1)) (T.cd (T.nb x 2)))) <|
  or (Nat.beq (Nat.mod (T.cd x) 1024) 0) <|
    and (Nat.beq (T.cd (T.nb x 1)) (CubicRegD.nb T.g (T.cd x) 1))
      (Nat.beq (T.cd (T.nb x 2)) (CubicRegD.nb T.g (T.cd x) 2))

/-- The sources are the `c k` and the `y k`. -/
def ckSrc : Bool := allB T.g fun j => and (Nat.beq (T.cd (T.sr j)) (Nat.mul 1024 j))
  (Nat.beq (T.cd (T.sr (Nat.add T.g j))) (Nat.add (Nat.mul 1024 j) 1))

/-- `u` is the first step from `w` towards `z`. -/
def hopB (w z u : Nat) : Bool := and (T.nbB u w) <| and (Nat.beq (Nat.succ (T.rd u z)) (T.rd w z)) <|
  or (not (Nat.beq (T.rd u z) 0)) (Nat.beq u z)

/-- The table of region distances is realised by paths. -/
def ckRd : Bool := allB T.K fun z => and (Nat.beq (T.rd z z) 0) <| allB T.N fun w =>
  or (Nat.beq w z) (or (T.hopB w z (T.nb w 0)) (or (T.hopB w z (T.nb w 1)) (T.hopB w z (T.nb w 2))))

/-- The inner nodes contain everything within distance `5` of node `0`. -/
def ckOnto : Bool := and (Nat.blt 0 T.K) <| allB T.K fun x => or (Nat.ble T.d (T.rd x 0)) <|
  allB 3 fun i => and (Nat.blt (T.nb x i) T.K) (Nat.ble (T.rd (T.nb x i) 0) (Nat.succ (T.rd x 0)))

/-- Outer nodes hang at their parent. -/
def ckLeaf : Bool := allB T.N fun w => or (Nat.beq w 0) (and (T.nbB (T.nb w 0) w) (Nat.blt (T.nb w 0) w))

/-- An inner node outside the mask `M` has no earlier node at region distance `g` or more. -/
def ckCand : Bool := allB T.K fun x => or (Nat.beq (Nat.mod (Nat.shiftRight T.M x) 2) 1) <|
  allB x fun z => Nat.blt (T.rd x z) T.g

/-- All checks of the tables. -/
def ok : Bool := and T.ckNb <| and T.ckCode <| and T.ckSrc <| and T.ckRd <| and T.ckOnto T.ckLeaf

/-- Row `z` of the check `ckRd`. -/
def rdRow (z : Nat) : Bool := and (Nat.beq (T.rd z z) 0) <| allB T.N fun w =>
  or (Nat.beq w z) (or (T.hopB w z (T.nb w 0)) (or (T.hopB w z (T.nb w 1)) (T.hopB w z (T.nb w 2))))

/-- Row `x` of the check `ckCand`. -/
def candRow (x : Nat) : Bool := or (Nat.beq (Nat.mod (Nat.shiftRight T.M x) 2) 1) <|
  allB x fun z => Nat.blt (T.rd x z) T.g

end RegT

/-- Block number `i` of length `k` of the check `f x` for `x < n`. -/
def blk (f : Nat → Bool) (n k i : Nat) : Bool := allB k fun j => or (Nat.ble n (Nat.add (Nat.mul k i) j)) (f (Nat.add (Nat.mul k i) j))

end LeapsInBounds.Proofs.CubicRegD

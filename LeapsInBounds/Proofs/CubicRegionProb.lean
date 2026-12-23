module

public import LeapsInBounds.Proofs.CubicRegionDefs

/-!
# The region of a short cycle: the cases for 88 vertices

Girth 8 is one case. For girth 9: `P4`, `A4`, `P3` are the pairs of nodes `(c i, y (i ± 4))`,
`(y i, y (i ± 4))`, `(y i, y (i ± 3))`; case `P4`: `(c 0, y 4)` is at distance at most `4`; case `A4`:
`(y 0, y 4)` is, and no pair of `P4`; case `P3`: `(y 0, y 3)` is, and no pair of `P4`, `A4`; last
case: no pair of the three lists is.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

/-- The pairs `(c i, y (i ± 4))`, `g = 9`. -/
def exP4 : List (Nat × Nat) := [(0, 46), (0, 47), (1, 25), (1, 47), (2, 23), (2, 46), (3, 22), (3, 24),
  (4, 13), (4, 25), (5, 12), (5, 24), (6, 11), (6, 23), (7, 10), (7, 22), (10, 13), (11, 12)]

/-- The pairs `(y i, y (i ± 4))`, `g = 9`. -/
def exA4 : List (Nat × Nat) := [(3, 46), (3, 47), (5, 25), (5, 47), (7, 23), (7, 46), (11, 13), (11, 25), (13, 23)]

/-- The pairs `(y i, y (i ± 3))`, `g = 9`. -/
def exP3 : List (Nat × Nat) := [(3, 23), (3, 25), (5, 13), (5, 46), (7, 11), (7, 47), (11, 47), (13, 46), (23, 25)]

/-- Girth 8. -/
def InpG8 : (Var → Prop) → Prop := Inputs R8 88 [] []
/-- Girth 9, `(c 0, y 4)` close. -/
def InpP4 : (Var → Prop) → Prop := Inputs R9 88 [] [(0, 46)]
/-- Girth 9, `(y 0, y 4)` close, no pair of `exP4`. -/
def InpA4 : (Var → Prop) → Prop := Inputs R9 88 exP4 [(3, 46)]
/-- Girth 9, `(y 0, y 3)` close, no pair of `exP4`, `exA4`. -/
def InpP3 : (Var → Prop) → Prop := Inputs R9 88 (exP4 ++ exA4) [(3, 23)]
/-- Girth 9, no pair of `exP4`, `exA4`, `exP3` close. -/
def InpN : (Var → Prop) → Prop := Inputs R9 88 (exP4 ++ exA4 ++ exP3) []

sat_problem G8 : InpG8
sat_family G8 doml := fun V (h : InpG8 V) => Inputs.doml h
sat_family G8 domh := fun V (h : InpG8 V) => Inputs.domh h
sat_family G8 excl := fun V (h : InpG8 V) => Inputs.excl h
sat_family G8 root := fun V (h : InpG8 V) => Inputs.root h
sat_family G8 mon := fun V (h : InpG8 V) => Inputs.mon h
sat_family G8 adj := fun V (h : InpG8 V) => Inputs.adj h
sat_family G8 nbr := fun V (h : InpG8 V) => Inputs.nbr h
sat_family G8 uniq := fun V (h : InpG8 V) => Inputs.uniq h
sat_family G8 flat := fun V (h : InpG8 V) => Inputs.flat h
sat_family G8 nored := fun V (h : InpG8 V) => Inputs.nored h
sat_family G8 lfb := fun V (h : InpG8 V) => Inputs.lfb h
sat_family G8 lfr := fun V (h : InpG8 V) => Inputs.lfr h
sat_family G8 wid := fun V (h : InpG8 V) => Inputs.wid h
sat_family G8 sum := fun V (h : InpG8 V) => Inputs.sum h
sat_family G8 totb := fun V (h : InpG8 V) => Inputs.totb h
sat_family G8 totr := fun V (h : InpG8 V) => Inputs.totr h
sat_family G8 ptc := fun V (h : InpG8 V) => Inputs.ptc h
sat_family G8 ptlf := fun V (h : InpG8 V) => Inputs.ptlf h
sat_family G8 rdc := fun V (h : InpG8 V) => Inputs.rdc h
sat_family G8 rdl := fun V (h : InpG8 V) => Inputs.rdl h
sat_family G8 rep := fun V (h : InpG8 V) => Inputs.rep h
sat_family G8 cpu := fun V (h : InpG8 V) => Inputs.cpu h
sat_family G8 cpd := fun V (h : InpG8 V) => Inputs.cpd h
sat_family G8 sees := fun V (h : InpG8 V) => Inputs.sees h
sat_family G8 one := fun V (h : InpG8 V) => Inputs.one h
sat_family G8 sib := fun V (h : InpG8 V) => Inputs.sib h
sat_family G8 eq0 := fun V (h : InpG8 V) => Inputs.eq0 h
sat_family G8 lexa := fun V (h : InpG8 V) => Inputs.lexa h
sat_family G8 lexb := fun V (h : InpG8 V) => Inputs.lexb h

sat_problem P4 : InpP4
sat_family P4 doml := fun V (h : InpP4 V) => Inputs.doml h
sat_family P4 domh := fun V (h : InpP4 V) => Inputs.domh h
sat_family P4 excl := fun V (h : InpP4 V) => Inputs.excl h
sat_family P4 root := fun V (h : InpP4 V) => Inputs.root h
sat_family P4 mon := fun V (h : InpP4 V) => Inputs.mon h
sat_family P4 adj := fun V (h : InpP4 V) => Inputs.adj h
sat_family P4 nbr := fun V (h : InpP4 V) => Inputs.nbr h
sat_family P4 uniq := fun V (h : InpP4 V) => Inputs.uniq h
sat_family P4 flat := fun V (h : InpP4 V) => Inputs.flat h
sat_family P4 nored := fun V (h : InpP4 V) => Inputs.nored h
sat_family P4 lfb := fun V (h : InpP4 V) => Inputs.lfb h
sat_family P4 lfr := fun V (h : InpP4 V) => Inputs.lfr h
sat_family P4 wid := fun V (h : InpP4 V) => Inputs.wid h
sat_family P4 sum := fun V (h : InpP4 V) => Inputs.sum h
sat_family P4 totb := fun V (h : InpP4 V) => Inputs.totb h
sat_family P4 totr := fun V (h : InpP4 V) => Inputs.totr h
sat_family P4 ptc := fun V (h : InpP4 V) => Inputs.ptc h
sat_family P4 ptlf := fun V (h : InpP4 V) => Inputs.ptlf h
sat_family P4 rdc := fun V (h : InpP4 V) => Inputs.rdc h
sat_family P4 rdl := fun V (h : InpP4 V) => Inputs.rdl h
sat_family P4 rep := fun V (h : InpP4 V) => Inputs.rep h
sat_family P4 cpu := fun V (h : InpP4 V) => Inputs.cpu h
sat_family P4 cpd := fun V (h : InpP4 V) => Inputs.cpd h
sat_family P4 sees := fun V (h : InpP4 V) => Inputs.sees h
sat_family P4 one := fun V (h : InpP4 V) => Inputs.one h
sat_family P4 sib := fun V (h : InpP4 V) => Inputs.sib h
sat_family P4 eq0 := fun V (h : InpP4 V) => Inputs.eq0 h
sat_family P4 lexa := fun V (h : InpP4 V) => Inputs.lexa h
sat_family P4 lexb := fun V (h : InpP4 V) => Inputs.lexb h

sat_problem A4 : InpA4
sat_family A4 doml := fun V (h : InpA4 V) => Inputs.doml h
sat_family A4 domh := fun V (h : InpA4 V) => Inputs.domh h
sat_family A4 excl := fun V (h : InpA4 V) => Inputs.excl h
sat_family A4 root := fun V (h : InpA4 V) => Inputs.root h
sat_family A4 mon := fun V (h : InpA4 V) => Inputs.mon h
sat_family A4 adj := fun V (h : InpA4 V) => Inputs.adj h
sat_family A4 nbr := fun V (h : InpA4 V) => Inputs.nbr h
sat_family A4 uniq := fun V (h : InpA4 V) => Inputs.uniq h
sat_family A4 flat := fun V (h : InpA4 V) => Inputs.flat h
sat_family A4 nored := fun V (h : InpA4 V) => Inputs.nored h
sat_family A4 lfb := fun V (h : InpA4 V) => Inputs.lfb h
sat_family A4 lfr := fun V (h : InpA4 V) => Inputs.lfr h
sat_family A4 wid := fun V (h : InpA4 V) => Inputs.wid h
sat_family A4 sum := fun V (h : InpA4 V) => Inputs.sum h
sat_family A4 totb := fun V (h : InpA4 V) => Inputs.totb h
sat_family A4 totr := fun V (h : InpA4 V) => Inputs.totr h
sat_family A4 ptc := fun V (h : InpA4 V) => Inputs.ptc h
sat_family A4 ptlf := fun V (h : InpA4 V) => Inputs.ptlf h
sat_family A4 rdc := fun V (h : InpA4 V) => Inputs.rdc h
sat_family A4 rdl := fun V (h : InpA4 V) => Inputs.rdl h
sat_family A4 rep := fun V (h : InpA4 V) => Inputs.rep h
sat_family A4 cpu := fun V (h : InpA4 V) => Inputs.cpu h
sat_family A4 cpd := fun V (h : InpA4 V) => Inputs.cpd h
sat_family A4 sees := fun V (h : InpA4 V) => Inputs.sees h
sat_family A4 one := fun V (h : InpA4 V) => Inputs.one h
sat_family A4 sib := fun V (h : InpA4 V) => Inputs.sib h
sat_family A4 eq0 := fun V (h : InpA4 V) => Inputs.eq0 h
sat_family A4 lexa := fun V (h : InpA4 V) => Inputs.lexa h
sat_family A4 lexb := fun V (h : InpA4 V) => Inputs.lexb h

sat_problem P3 : InpP3
sat_family P3 doml := fun V (h : InpP3 V) => Inputs.doml h
sat_family P3 domh := fun V (h : InpP3 V) => Inputs.domh h
sat_family P3 excl := fun V (h : InpP3 V) => Inputs.excl h
sat_family P3 root := fun V (h : InpP3 V) => Inputs.root h
sat_family P3 mon := fun V (h : InpP3 V) => Inputs.mon h
sat_family P3 adj := fun V (h : InpP3 V) => Inputs.adj h
sat_family P3 nbr := fun V (h : InpP3 V) => Inputs.nbr h
sat_family P3 uniq := fun V (h : InpP3 V) => Inputs.uniq h
sat_family P3 flat := fun V (h : InpP3 V) => Inputs.flat h
sat_family P3 nored := fun V (h : InpP3 V) => Inputs.nored h
sat_family P3 lfb := fun V (h : InpP3 V) => Inputs.lfb h
sat_family P3 lfr := fun V (h : InpP3 V) => Inputs.lfr h
sat_family P3 wid := fun V (h : InpP3 V) => Inputs.wid h
sat_family P3 sum := fun V (h : InpP3 V) => Inputs.sum h
sat_family P3 totb := fun V (h : InpP3 V) => Inputs.totb h
sat_family P3 totr := fun V (h : InpP3 V) => Inputs.totr h
sat_family P3 ptc := fun V (h : InpP3 V) => Inputs.ptc h
sat_family P3 ptlf := fun V (h : InpP3 V) => Inputs.ptlf h
sat_family P3 rdc := fun V (h : InpP3 V) => Inputs.rdc h
sat_family P3 rdl := fun V (h : InpP3 V) => Inputs.rdl h
sat_family P3 rep := fun V (h : InpP3 V) => Inputs.rep h
sat_family P3 cpu := fun V (h : InpP3 V) => Inputs.cpu h
sat_family P3 cpd := fun V (h : InpP3 V) => Inputs.cpd h
sat_family P3 sees := fun V (h : InpP3 V) => Inputs.sees h
sat_family P3 one := fun V (h : InpP3 V) => Inputs.one h
sat_family P3 sib := fun V (h : InpP3 V) => Inputs.sib h
sat_family P3 eq0 := fun V (h : InpP3 V) => Inputs.eq0 h
sat_family P3 lexa := fun V (h : InpP3 V) => Inputs.lexa h
sat_family P3 lexb := fun V (h : InpP3 V) => Inputs.lexb h

sat_problem N : InpN
sat_family N doml := fun V (h : InpN V) => Inputs.doml h
sat_family N domh := fun V (h : InpN V) => Inputs.domh h
sat_family N excl := fun V (h : InpN V) => Inputs.excl h
sat_family N root := fun V (h : InpN V) => Inputs.root h
sat_family N mon := fun V (h : InpN V) => Inputs.mon h
sat_family N adj := fun V (h : InpN V) => Inputs.adj h
sat_family N nbr := fun V (h : InpN V) => Inputs.nbr h
sat_family N uniq := fun V (h : InpN V) => Inputs.uniq h
sat_family N flat := fun V (h : InpN V) => Inputs.flat h
sat_family N nored := fun V (h : InpN V) => Inputs.nored h
sat_family N lfb := fun V (h : InpN V) => Inputs.lfb h
sat_family N lfr := fun V (h : InpN V) => Inputs.lfr h
sat_family N wid := fun V (h : InpN V) => Inputs.wid h
sat_family N sum := fun V (h : InpN V) => Inputs.sum h
sat_family N totb := fun V (h : InpN V) => Inputs.totb h
sat_family N totr := fun V (h : InpN V) => Inputs.totr h
sat_family N ptc := fun V (h : InpN V) => Inputs.ptc h
sat_family N ptlf := fun V (h : InpN V) => Inputs.ptlf h
sat_family N rdc := fun V (h : InpN V) => Inputs.rdc h
sat_family N rdl := fun V (h : InpN V) => Inputs.rdl h
sat_family N rep := fun V (h : InpN V) => Inputs.rep h
sat_family N cpu := fun V (h : InpN V) => Inputs.cpu h
sat_family N cpd := fun V (h : InpN V) => Inputs.cpd h
sat_family N sees := fun V (h : InpN V) => Inputs.sees h
sat_family N one := fun V (h : InpN V) => Inputs.one h
sat_family N sib := fun V (h : InpN V) => Inputs.sib h
sat_family N eq0 := fun V (h : InpN V) => Inputs.eq0 h
sat_family N lexa := fun V (h : InpN V) => Inputs.lexa h
sat_family N lexb := fun V (h : InpN V) => Inputs.lexb h

end LeapsInBounds.Proofs.CubicRegion

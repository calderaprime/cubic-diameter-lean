# The new clause families, and why each one is true

A companion to `../docs/ENCODING.md` (setting, region, the map Φ, the first variables and families) for the refutations at 84 and 82
vertices. The definitions are in `LeapsInBounds/Proofs/CubicRegionXDefs.lean` and `CubicRegionYDefs.lean`; that every graph satisfies them is
proved in `CubicRegionXVal.lean` (`SetupX.inputs`) and `CubicRegionYPlan.lean` (`SetupX.inputsY`). The Lean files are the authority; this text
is an explanation.

**Setting.** G is a connected cubic graph on n vertices, all distances at most 5, no cycle shorter than g, and c is a labelled cycle of length g;
y_k is the third neighbour of c_k. d is the distance, S_f(s) the set of vertices at distance f from s. Nodes of the region are written
like vertices: "d(a, b)" for two nodes means the distance of their images. A *source* is a node from which distances are used: the c_k, the
y_k, and all inner nodes up to depth 3. The old families speak about arbitrary nodes, so more sources need no new proof.

## 1. A property that no cycle has (`gxj`, `gxa`, `gxf`)
The case split (`CasesX`) goes through a list of properties of a labelled g-cycle C, each of the form "d(u, z) ≤ f for some z that lies k steps behind y_j",
with u = c_0 or u = y_0. In case number i, C has property i and **no** labelled g-cycle of G has one of the properties before it. The older
proof used this only for the 2g labellings of C itself. Now it is used for every g-cycle through a source:
let u be a vertex with neighbours u₁, u₂, u₃ and x one with neighbours x₁, x₂, x₃, let d(u, x) = j with a shortest path through u₃ and x₃, let
z₁ be reached from x₁ in v steps that do not turn back, and d(u₁, z₁) ≤ w with w + (j + 2 + v) = g and 0 < w < j + 2 + v. The walk
u₁, u, u₃, …, x₃, x, x₁, …, z₁ does not turn back and has j + 2 + v steps; closed by a shortest path from z₁ to u₁ it is a g-cycle C′
(`Geo.lab_of_geod`) with c′_0 = u, c′_j = x, y′_0 = u₂, y′_j = x₂. If C′ had an excluded property, the case would be wrong. So the clause is: not all
of these distances together with the distance that makes the property. `gxa` is the case j = 1; `gxf` is a short form for g = 9: a vertex x
at distance 4 from u has a neighbour at distance more than 4 from u, if "d(c_0, y_4) ≤ 4" is excluded.

## 2. The order of the children (`ek0`, `eka`, `ekb`)
Φ is built from the root outwards, and the two children of a node may be ordered by any key. Here the key is the list of distances to a list of
sources that depends on the case (first the ends of the property), compared lexicographically. The variable `ek x i` says that the two
children of x have the same distances to the first i keys.

## 3. As many near neighbours on both sides (`cmb`, `cmc`)
For 2f < g and any vertices a, b: as many neighbours of a are within f of b as neighbours of b within f of a. Up to half the girth the matrix
A_i = "distance is i" satisfies A·A_i = A_{i+1} + 2A_{i−1} (3A_0 for i = 1), because a vertex at distance i < g/2 has one neighbour nearer
by and none at the same distance if 2i + 1 < g; so it is a polynomial in the adjacency matrix A and commutes with it (`Geo.comm`). The clauses say: if two
(three) neighbours of a are near b, then of any two (one) neighbours of b at least one is near a.

## 4. The excess of the layers (`xla`, `xlb`, `xwid`, `xsum`, `totx`)
Fix s. For a vertex x at distance f or f + 1 let m be the number of its neighbours within f of s, and let D_f(s) be the sum of m − 1. Counting edges
between the layers gives D_f = 2|S_f| − |S_{f+1}|, and since the graph has diameter 5,
15 D_1 + 7 D_2 + 3 D_3 + D_4 = 94 − n (`Geo.excess`). The variable `xc s f l lo hi j` says that at least j *items* between lo and hi hold; the
items 2x and 2x + 1 say that x is not a repetition, is at distance at least f from s, and has at least two (three) neighbours within f. The
images of the nodes that are not repetitions are all vertices, each once, so the items count D_f(s), and the weighted sum is at most 94 − n.

## 5. Blocks of pointers (82 vertices only: `pbd`, `pbu`, `pbh`, `pbr`, `pbl`, `ptcb`, `ptlb`)
`pt w z` says that z is the first node with the image of w. The variable `pb w v` says that `pt w z` holds for some z among v, its
children and their children. These are definitions, with two consequences: if every possible z in the block has region distance at most h
from s, then d(w, s) ≤ h; and the long clause "w is not a repetition, or `pt w z` for some z" can go through the blocks.

## 6. Equal images (82 vertices only: `sam`, `smp`, `smq`)
If d(x, z) = 0 for two nodes and z comes before x, then x is a repetition, and if z is not one, x points to z.

## 7. Cubes
Some cases are split further by distinctions on single variables (`RefY.split`, the theorems `tree_*` in `CubicCasesX_82.lean`): one refutation for each
leaf, under assumptions that lie on its path.

# The clause families: what the variables mean and why each clause is true

A reader's companion to `LeapsInBounds/Proofs/CubicRegionDefs.lean` (the definitions: `Var`, `Inputs`), `CubicRegionVal.lean` (the proofs that
every graph satisfies them), `CubicRegionPlan.lean` (the case splits). The Lean files are the authority; this text is an explanation.
It is written for 88 vertices and girth 8 and 9, the large cases. Section 5 says what changes for the other girths and orders.

## 1. Setting
G cubic, 88 vertices, dist <= 5 for all pairs, girth >= g (g = 8 or 9); c : ZMod g -> V a g-cycle; y_k = the neighbour of c_k other than c_{k-1}, c_{k+1}.
**Region.** Nodes: walks from c_0 of length <= 6 without backtracking, those along C merged into nodes c_j (depth min(j, g-j)) and those that leave C by their last step into y_j (depth + 1).
**Node names: the numbers 64 k + m** (c_k: m = 0; y_k: m = 1; children of m: 2m, 2m+1). **Order `ord`** (depth, then c/y nodes first, then breadth first): inner nodes = depth <= 5 = positions
0..K-1 (K = 90 for g = 8, 92 for g = 9), three neighbours each; leaves = depth 6, positions K..N-1, one neighbour. own(x) = parent = the first neighbour in `ord`.
In the Lean files a node is its position in the order `ord`; the tables `R7` to `R11` hold the adjacency and the region distances. RD(a,b) = region distance. SRC = {c_k, y_k} (16 resp. 18 nodes). "x < y" for nodes means: earlier in `ord`.
**phi : nodes -> V** with phi(c_k) = c k, phi(y_k) = y_k and **(T1)**: for every inner x, phi is a bijection from adj(x) onto the neighbours of phi(x).
Built top-down: the two untagged children of x get the two remaining neighbours of phi(x), the first child (2m) the one with the lexicographically smaller vector (dist(c_0,v), ..., dist(c_{g-1},v)).
Consequences: **(SEP)** a != b, RD(a,b) < g -> phi a != phi b [the region path is a non-backtracking walk]. **(ONTO)** every vertex is phi x for an inner x [dist(c_0,v) <= 5, (T1)].

R := K - 88 (2 for g = 8, 4 for g = 9). TG(w) := {z inner : z < w, RD(w,z) >= g}. CAND := {x inner : TG(x) nonempty} (63 resp. 46 nodes).
rep(v) := the first inner x with phi x = v. For an inner x either rep(phi x) = x or rep(phi x) is in TG(x), by (SEP).

## 2. Variables
| name | meaning |
|---|---|
| `le a b f` (a <= b as numbers, one of them in SRC, 0 <= f <= 5) | dist(phi a, phi b) <= f |
| `red x` (x inner) | rep(phi x) != x |
| `pt w z` (w in CAND or a leaf, z in TG(w)) | rep(phi w) = z, and if w is a leaf: not red (own w) |
| `cnt s t lo hi j`, t >= 1 (s in SRC) | at least j inner nodes x with lo <= pos x < hi, x not in CONST(s,t), not red x, dist(phi x, phi s) <= t |
| `cnt 0 0 lo hi j` | at least j inner nodes x with lo <= pos x < hi are red |
| `eq x i` (x with two untagged children w1 = 2m, w2 = 2m+1; 0 <= i < g) | dist(phi w1, c_k) = dist(phi w2, c_k) for all k < i |
CONST(s,t) := {x inner : x not in CAND and min(RD(x,s), 5) <= t}: these are never red and always within t, by the region distance alone (not by the case).

## 3. Families (one clause per line of the tag file; literals in the order of the statement)
Conventions: a clause that contains a literal true by DOML/DOMH/EXCL/ROOT is not written. `le` is symmetric in its two nodes (written with the smaller number first).
| family and parameters | statement | proof |
|---|---|---|
| DOML a b f | not `le a b f`, if f < RD(a,b) <= 4 or f < g - RD(a,b), RD >= 5 | two walks of lengths d and RD with d + RD < g would close a short cycle |
| DOMH a b f | `le a b f`, if min(RD(a,b), 5) <= f | region path is a walk; diameter 5 |
| EXCL a b | not `le a b 4` | exclusion of earlier cases, for C and its 18 relabellings (section 4) |
| ROOT | `le a b 4` or ... for the pairs (a,b) of the case property | hypothesis of the case |
| MON a b f, f <= 4 | le a b f -> le a b (f+1) | |
| ADJ a b e f, f <= 4 | a, b region neighbours: le a e f -> le b e (f+1) | triangle inequality |
| NBR a b1 b2 b3 e f, f <= 4 | {b1,b2,b3} = adj a: le a e (f+1) -> le a e 0 or le b1 e f or le b2 e f or le b3 e f | (T1), second vertex of a geodesic |
| UNIQ a b1 b2 e f, f <= 2 (g = 8), f <= 3 (g = 9) | b1 != b2 in adj a: le b1 e f and le b2 e f -> le a e f | else dist(a,e) = f+1 with two geodesics: cycle of length <= 2f+2 < g (`up <= 1`) |
| FLAT a b e f, f <= 2 | a, b region neighbours: le a e (f+1) and le b e (f+1) -> le a e f or le b e f | else an edge inside layer f+1: cycle of length <= 2f+3 <= 7 (`side = 0`) |
| NORED x | not red x, if x is inner and not in CAND | (SEP) |
| LFB x s t lo hi, lo <= pos x < hi | red x or [le x s t -> cnt s t lo hi 1], x not in CONST(s,t) | definition |
| LFR x lo hi | red x -> cnt 0 0 lo hi 1 | definition |
| WID s t lo hi lo' hi' j | [lo,hi) inside [lo',hi'): cnt s t lo hi j -> cnt s t lo' hi' j | |
| SUM s t lo mid hi i j k, k <= i + j | cnt s t lo mid i and cnt s t mid hi j -> cnt s t lo hi k | count is additive |
| TOTB s t n, n = 3*2^t - 1 - #CONST(s,t); t <= 3 (g = 8), t <= 4 (g = 9) | not cnt s t 0 K n: at most 3*2^t - 2 vertices lie within distance t | phi is injective on the inner nodes that are not red; Moore count |
| TOTR n, n = R + 1 | not cnt 0 0 0 K n: at most R = K - 88 inner nodes are red | (ONTO): the others are in bijection with V |
| PTC w (w in CAND) | red w -> some pt w z, z in TG(w) | (SEP) for z = rep(phi w) |
| PTL w (w leaf) | red (own w) or some pt w z, z in TG(w) | (SEP) |
| RDC w z (w in CAND) | pt w z -> red w | |
| RDL w z p (w leaf, p = own w) | pt w z -> not red p | |
| REP w z | pt w z -> not red z | |
| CPU w z s f; CPD w z s f, f <= 4 | pt w z -> le w s f -> le z s f; pt w z -> le z s f -> le w s f | phi w = phi z |
| SEES w z, p := own w | pt w z -> red p or some pt u p, u in adj z with p in TG(u) (u increasing in `ord`) | p not red; phi p is a neighbour of phi z, so = phi u, u in adj z (T1); u != p, else w, z are two neighbours of p with one image; p = rep, so p < u, and p in TG(u) by (SEP); if u is a leaf its parent is z, which is not red |
| ONE w z1 z2 | not (pt w z1 and pt w z2) | rep is a function |
| SIB x w1 w2 z | w1 != w2 children of x: not (pt w1 z and pt w2 z) | (T1) |
| EQ0 x | eq x 0 | |
| LEXA x w1 w2 c_i i f, f <= 4 | eq x i and le w2 c_i f -> le w1 c_i f | choice of phi |
| LEXB x w1 w2 c_i i f, f <= 4, i < g-1 | eq x i and le w2 c_i (f+1) -> le w1 c_i f or eq x (i+1) | choice of phi: dist(w1,c_i) <= dist(w2,c_i), so equal if also dist(w1) >= f+1 >= dist(w2) |

## 4. Case split for girth 9
A property is a list of pairs; "C has Q" = dist <= 4 for one of the pairs.
P4: (c_0, y_4). A4: (y_0, y_4). P3: (y_0, y_3). So each property is one pair, and ROOT is one unit clause. For the order Q1, Q2, Q3 = P4, A4, P3: case k = "C has Q_k in the given labelling, and no labelled 9-cycle of G has Q_1 .. Q_{k-1}"; last case "none". Exclusions are used only for the 18 relabellings
i -> r +- i of C itself (family EXCL). The case changes only EXCL and ROOT; all other clauses are the same for all cases of girth 9. Girth 8: one case, no EXCL, no ROOT.
EXCL pairs: after P4: (c_i, y_{i+-4}), 18 pairs; after A4: also (y_i, y_{i+4}), 9 pairs; after P3: also (y_i, y_{i+3}), 9 pairs.

## 5. Other girths and numbers of vertices

The same families serve every girth g from 7 to 11 and every number of vertices n. The differences:

* n enters only through TOTR: at most R = K_g - n inner nodes are redundant, where K_g = 88, 90, 92, 93, 94 is the number of inner nodes for g = 7, ..., 11.
* DOML: not `le a b f` whenever f < min(RD(a,b), g - RD(a,b)) (a shorter walk of length d' < RD would close a walk of length d' + RD < g).
* UNIQ: for f <= floor((g - 3)/2), that is while 2f + 2 < g. FLAT: for f with 2f + 3 < g.
* TOTB: the Moore count 3 * 2^t - 2 for the ball of radius t, for t = 1, ..., floor((g - 1)/2).
* The sources (the first node of a `cnt` variable, and one of the two nodes of a `le`) are the inner nodes among c_k, y_k.
  For g = 10 the node y_5 lies at depth 6 and is not inner.

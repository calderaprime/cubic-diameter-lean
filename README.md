# N(3,5) ≤ 86: a graph of maximum degree 3 and diameter 5 has at most 86 vertices

A Lean 4 proof. The statement, with Mathlib's definitions only (`Challenge.lean`):

```lean
theorem n35_le_86 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 86
```

It is, by definition (`Iff.rfl`, see `Check.lean`), the statement `DegreeDiameter.UpperBound 3 5 86` of the
[Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds) registry. The proof uses no axiom besides `propext`,
`Classical.choice` and `Quot.sound`: no `sorry`, no `native_decide`, no `bv_decide`. SAT solvers were used to find it, but
their answers are not trusted: every step of every refutation is a theorem that Lean's kernel checks.

## What was known

`N(3,5)` is the largest number of vertices of a graph of maximum degree 3 and diameter 5 (the degree–diameter problem).

| bound | source |
| --- | --- |
| `N(3,5) ≥ 70` | von Conta (1983); found again by computer searches |
| `N(3,5) ≤ 94` | the Moore bound (Hoffman and Singleton 1960) |
| `≤ 92` | Bannai and Ito (1981) |
| `≤ 90` | Jørgensen (1992) |
| `≤ 88` | Miller and Pineda-Villavicencio (2009) |
| `≤ 86` | this proof |

As far as we know (the registry's table of literature bounds, and the survey of Miller and Širáň) 88 was the best upper bound.
The proof here does not use the theorems of 1992 or 2009; it starts from the Moore bound.

## Check it yourself

Needed: Linux (WSL2 will do), [elan](https://github.com/leanprover/elan), `git`, @@DISK@@ of disk and @@RAM@@ of free memory.
Only Lean is needed: the refutations are committed as Lean files, and no SAT solver or script of ours has to run.

```sh
git clone <this repository> n35 && cd n35
./build.sh                  # @@TIME@@
lake env lean Check.lean    # the statement and the axioms (build.sh ends with this)
lake comparator             # optional second check in a sandbox, see below
```

`build.sh` fetches the Mathlib build cache and builds everything, a few modules at a time, then runs `Check.lean`. It can be
interrupted and run again. `JOBS=n` sets the number of Lean processes (about 1.1 GB each); `SKIP_CACHE=1` skips the download if Mathlib
is already there. The log, with times and peak memory, goes to `logs/`. (`lake exe cache get && lake build` does the same, but runs as
many modules at once as there are cores.)

`lake comparator` is part of Lake since Lean 4.36 and needs [bubblewrap](https://github.com/containers/bubblewrap). Following
`comparator.json`, it builds `Challenge.lean` and `Solution.lean` in a sandbox, checks that `n35_le_86` has the same statement in both,
that only the three axioms are used, and replays the proof through the kernel. With `--paranoid` it also runs the other
checkers that come with the toolchain (`lean4lean`, `nanoda` and others). @@COMPARATOR@@

Measured on the machine of the authors (@@HOST@@): @@MEASURED@@

## The idea of the proof

Let G have maximum degree 3, diameter at most 5 and more than 86 vertices.

**1. Reductions.** A ball of radius 5 has at most 1 + 3 + 6 + 12 + 24 + 48 = 94 vertices, so n ≤ 94. A vertex of degree at most 2 has a ball
of at most 63 vertices, so G is cubic, and n is even: n is 88, 90, 92 or 94.

**2. The shortest cycle.** Let C = c₀ … c_{g−1} be a shortest cycle and y_k the third neighbour of c_k. Every vertex is within distance 5 of
c₀. Walking out from c₀ without turning back gives a fixed finite pattern, the *region* of a g-cycle: the cycle, with a binary tree
hanging from each y_k, cut at distance 5 from c₀. There is a map Φ from the region onto the vertices of G. Its number K_g of nodes at
distance at most 5 is 84, 88, 90, 92, 93, 94 for g = 6, …, 11, so n ≤ K_g. Girth 11 forces n = 94, and girth 12 or more is impossible
for so many vertices. What is left is: n = 88 with g = 7, 8, 9, 10; n = 90 with g = 8, 9, 10; n = 92 with g = 9, 10; n = 94 with g = 11.

**3. Almost a picture of G.** In each case Φ identifies at most R = K_g − n of the nodes with earlier ones: R ≤ 5 in all cases used, and R = 0, 2, 4, 5 for
n = 88. So G is the region, up to a few identifications and the edges at the leaves. Two nodes whose distance in the region is less than g
have different images.

**4. A finite propositional description.** The variables are statements about G: "dist(Φa, Φb) ≤ f" (with a or b on or next to the cycle),
"node x repeats an earlier node", "the image of w first occurs at node z", and unary counters "at least j nodes of this block are within
distance t of s". The clauses come in about thirty families, each a fact that holds in every such graph: the triangle inequality along
region edges; the girth (a vertex near s has only one neighbour nearer to s, and there are no edges inside a distance layer); a ball of
radius t has at most 3·2ᵗ − 2 vertices; at most R nodes repeat; and one choice made in the definition of Φ (which of the two children is
first). All of this is proved by hand in Lean, once, for every graph (`CubicRegionVal.lean`); `docs/ENCODING.md` explains the families.

**5. Case splits.** For n = 88 and g = 9 the problem is split by which pairs of nodes near the cycle are at distance at most 4, using the
rotations and reflections of the cycle (`CubicRegionPlan.lean`). That gives four cases, and 13 sets of clauses in all.

**6. Refutations as proof terms.** Each of the 13 clause sets is unsatisfiable. CaDiCaL found proofs of this in the LRAT format: a list of
new clauses, each with the earlier clauses from which it follows by unit propagation. `SatKernel.lean` turns each new clause into a Lean
theorem, proved by a term with one function application for each of those earlier clauses; each initial clause is an instance of one of
the families of step 4, with its side conditions computed by the kernel. So the kernel checks an ordinary (very large) proof. There is no
verified checker and no reflection, and nothing that is executed is believed. The files of the refutations are compact text (which clauses
each step uses); `SatKernelRup.lean` reads it and builds the terms.

### The 13 refutations

| folder | vertices | girth | case | input clauses | derived clauses | unit propagation steps | parts | source |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `N88_G7` | 88 | 7 |  | 5,176 | 4,735 | 13,846 | 1 | 0.23 MB |
| `N88_G8` | 88 | 8 |  | 14,889 | 16,469 | 523,890 | 3 | 2.02 MB |
| `N88_G9_P4` | 88 | 9 | P4 | 21,467 | 12,765 | 500,013 | 3 | 1.96 MB |
| `N88_G9_A4` | 88 | 9 | A4 | 45,179 | 60,244 | 4,350,379 | 11 | 13.49 MB |
| `N88_G9_P3` | 88 | 9 | P3 | 14,875 | 8,610 | 174,409 | 2 | 0.95 MB |
| `N88_G9_None` | 88 | 9 | none | 107,326 | 275,649 | 13,824,878 | 33 | 46.40 MB |
| `N88_G10` | 88 | 10 |  | 23,150 | 15,774 | 265,344 | 2 | 1.47 MB |
| `N90_G8` | 90 | 8 |  | 1,448 | 1,227 | 3,481 | 1 | 0.06 MB |
| `N90_G9` | 90 | 9 |  | 67,636 | 68,639 | 5,011,174 | 13 | 16.07 MB |
| `N90_G10` | 90 | 10 |  | 6,742 | 3,485 | 35,526 | 1 | 0.29 MB |
| `N92_G9` | 92 | 9 |  | 5,995 | 5,517 | 16,336 | 1 | 0.27 MB |
| `N92_G10` | 92 | 10 |  | 3,322 | 1,688 | 12,841 | 1 | 0.13 MB |
| `N94_G11` | 94 | 11 |  | 588 | 424 | 1,223 | 1 | 0.02 MB |
| **13** | | | | 317,793 | 475,226 | 24,733,340 | 73 | 83.4 MB |

Cases for 88 vertices and girth 9: P4: the cycle has dist(c₀, y₄) ≤ 4. A4: no labelled 9-cycle has that, and this one has dist(y₀, y₄) ≤ 4.
P3: no labelled 9-cycle has either, and this one has dist(y₀, y₃) ≤ 4. none: no labelled 9-cycle has any of the three.

## What has to be trusted

Lean's kernel, the three axioms, the Mathlib definitions that `Challenge.lean` mentions, and your reading of `Challenge.lean`. Not the
SAT solver, and not the programs that wrote the files of the refutations: if any of them were wrong, the build would fail. The commands
`sat_problem`, `sat_family`, `sat_rup` and `sat_end` do run code at build time; `lake comparator` replays the result through the kernel
without running it.

## Layout

| path | content |
| --- | --- |
| `Challenge.lean`, `Solution.lean`, `Check.lean`, `comparator.json` | statement, proof of it, checks |
| `LeapsInBounds/Proofs/Bound86.lean` | the theorem: general theorem + refutations |
| `LeapsInBounds/Proofs/CubicRegion*.lean` | the general theorem: from a graph to the clauses, case splits, the bounds 90, 88, 86 from refutations |
| `LeapsInBounds/Proofs/SatKernel.lean`, `SatKernelRup.lean` | refutations as proof terms |
| `LeapsInBounds/Proofs/Refutations/<case>/` | one folder per case, 13 in all: `Part0.lean`, ... (the refutation, in order), `Refutation.lean` (imports the last part); the smaller cases also `Base.lean` (the clause set) and `Main.lean` |
| `tools/` | how the refutation files were written from solver output, for reference (`regenerate.py`); not needed to check the proof |
| `docs/ENCODING.md` | the clause families, with the reason each one is true |

Copied unchanged from the Leaps in Bounds registry (commit `2671a42`, MIT licence): `Statements/DegreeDiameter.lean` (the statement) and
`Proofs/DegreeDiameterMoore.lean`, `DegreeDiameterCubicReduce.lean`, `CubicLayers.lean`, `CubicWalks.lean`, `CubicCycles.lean`.

A sharper bound would be added the same way: new folders in `Refutations/`, a file putting the case lists together as in
`CubicRegionEightySix.lean`, and a `Bound<n>.lean`.

## Credits

The proof was found, written and checked by Claude AI agents (Claude Code), directed by
[calderaprime](https://github.com/calderaprime). The refutations were found with [CaDiCaL](https://github.com/arminbiere/cadical) and
trimmed with [lrat-trim](https://github.com/arminbiere/lrat-trim) (Armin Biere and co-authors). It is built on
[Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).

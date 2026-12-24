# N(3,5) ≤ 84 and N(3,6) ≤ 182: Lean 4 proofs

`N(d,k)` is the largest number of vertices of a graph of maximum degree `d` and diameter `k` (the degree–diameter problem).
The two theorems, with Mathlib's definitions only (`Challenge.lean`):

```lean
theorem n35_le_84 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 84

theorem n36_le_182 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 6) → n ≤ 182
```

They are, by definition (`Iff.rfl`, see `Check.lean`), the statements `DegreeDiameter.UpperBound 3 5 84` and `UpperBound 3 6 182` of the
[Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds) registry. The proofs use no axiom besides `propext`,
`Classical.choice` and `Quot.sound`: no `sorry`, no `native_decide`, no `bv_decide`. SAT solvers were used to find them, but their
answers are not trusted: every step of every refutation is a theorem that Lean's kernel checks.

**Later addition: N(3,5) ≤ 80**, in the folder [`n80/`](n80/README.md), with its own statement, check and list of what was run. It builds on the proof described
here, which is unchanged. The rest of this page is about the two theorems above.

## What was known

| | diameter 5 | diameter 6 |
| --- | --- | --- |
| largest known graph | 70 vertices | 132 vertices (Exoo 1998) |
| Moore bound `3·2^k − 2` | 94 | 190 |
| Bannai and Ito (1981) | ≤ 92 | ≤ 188 |
| Jørgensen (1992) | ≤ 90 | ≤ 186 |
| Miller and Pineda-Villavicencio (2009) | ≤ 88 | ≤ 184 |
| **this proof** | **≤ 84** | **≤ 182** |

To our knowledge 88 and 184 were the best published upper bounds (from the table of literature bounds of the registry). The proofs do
not use the theorems of 1992 or 2009; they start from the Moore bound. On the way they also prove `N(3,5) ≤ 86`, `≤ 88` and `≤ 90`.

## The idea of the proof

Let G have maximum degree 3, diameter at most k (5 or 6) and more vertices than the bound claimed.

**1. Reductions.** A ball of radius k has at most M = 3·2^k − 2 vertices (94 or 190), and fewer if some vertex has degree at most 2. So G
is cubic, its number of vertices n is even, and only a few values of n are left: 86 to 94, or 184 to 190.

**2. The shortest cycle.** Let C = c₀ … c_{g−1} be a shortest cycle and y_i the third neighbour of c_i. Every vertex is within distance k
of c₀. Walking out from c₀ without turning back gives a fixed finite pattern, the *region* of a g-cycle: the cycle with a binary tree
hanging from each y_i, cut at distance k from c₀. A map Φ sends the region onto the vertices of G, so n is at most the number K_g of
nodes of the region within distance k. Short girths give K_g < n and are excluded; very long girths contradict the Moore bound. What is
left is a short list of pairs (n, g).

**3. Almost a picture of G.** In each case Φ identifies at most R = K_g − n nodes with earlier ones, and R is small. So G is the region,
up to a few identifications and the edges at the leaves. Two nodes whose distance in the region is less than g have different images.

**4. A finite propositional description.** The variables are statements about G: "dist(Φa, Φb) ≤ f" (with a or b on or next to the cycle),
"node x repeats an earlier node", "the image of w first occurs at node z", and unary counters "at least j nodes of this block are within
distance t of s". The clauses come in about thirty families, each a fact that holds in every such graph: the triangle inequality along
region edges; the girth (a vertex near s has only one neighbour nearer to s, and there are no edges inside a distance layer); the number
of vertices in a ball; at most R nodes repeat; and a choice made in the definition of Φ (which of the two children comes first). This is
proved by hand in Lean, once, for every graph (`CubicRegionVal.lean`, `CubicRegDVal.lean`); `docs/ENCODING.md` explains the families.

**5. Case splits.** Large cases are split by which pairs of nodes near the cycle are at which distance, using the rotations and
reflections of the cycle, and where needed further by cases on single variables (`CubicRegionPlan.lean`, `CubicCases_*.lean`).

**6. Refutations as proof terms.** Each clause set is unsatisfiable. CaDiCaL found proofs of this in the LRAT format: new clauses, each
with the earlier clauses from which it follows by unit propagation. `SatKernel.lean` (and `SatKernelRup.lean`, a shorter text form)
turn each new clause into a Lean theorem, proved by a term with one function application for each of those earlier clauses; each initial
clause is an instance of one of the families of step 4. So the kernel checks an ordinary, very large proof. There is no verified checker
and no reflection. The commands `sat_part` and `sat_rup` are small elaborators that only write terms: nothing rests on their being right,
because the kernel rejects a wrong term.

### The refutations

| diameter | vertices | girth | refutations | part files | sources |
| --- | --- | --- | --- | --- | --- |
| 5 | 86 | 7 | 10 | 13 | 4 MB |
| 5 | 86 | 8 | 11 | 36 | 48 MB |
| 5 | 86 | 9 | 145 | 954 | 1067 MB |
| 5 | 86 | 10 | 1 | 7 | 9 MB |
| 5 | 88 | 7 | 1 | 1 | 0.23 MB |
| 5 | 88 | 8 | 1 | 3 | 2 MB |
| 5 | 88 | 9 | 4 | 49 | 63 MB |
| 5 | 88 | 10 | 1 | 2 | 1 MB |
| 5 | 90 | 8 | 1 | 1 | 0.06 MB |
| 5 | 90 | 9 | 1 | 13 | 16 MB |
| 5 | 90 | 10 | 1 | 1 | 0.29 MB |
| 5 | 92 | 9 | 1 | 1 | 0.27 MB |
| 5 | 92 | 10 | 1 | 1 | 0.13 MB |
| 5 | 94 | 11 | 1 | 1 | 0.02 MB |
| 6 | 184 | 9 | 1 | 3 | 1 MB |
| 6 | 184 | 10 | 1 | 10 | 11 MB |
| 6 | 184 | 11 | 33 | 592 | 795 MB |
| 6 | 184 | 12 | 1 | 4 | 3 MB |
| 6 | 186 | 10 | 1 | 1 | 0.21 MB |
| 6 | 186 | 11 | 11 | 39 | 28 MB |
| 6 | 186 | 12 | 1 | 2 | 1 MB |
| 6 | 188 | 11 | 1 | 2 | 1 MB |
| 6 | 188 | 12 | 1 | 1 | 0.28 MB |
| 6 | 190 | 13 | 1 | 1 | 0.03 MB |
| | | | **232** | 1,738 | 2.05 GB |

At diameter 5 the rows for 88 to 94 vertices give `N(3,5) ≤ 86`; the rows for 86 vertices give the step to `≤ 84`.

## Check it yourself

Needed: Linux (WSL2 will do), [elan](https://github.com/leanprover/elan), `git`, `python3` (standard library only), about 25 GB of free disk
space and 8 GB of memory. No SAT solver is needed.

```sh
git clone https://github.com/calderaprime/cubic-diameter-lean && cd cubic-diameter-lean
./build.sh                  # every declaration through the kernel once
./build.sh --replay         # and every module through the kernel once more (the stronger check)
```

`build.sh` fetches the Mathlib build cache, checks the shape of the generated files (`tools/audit.py`), builds with `tools/build.py` and
ends by printing the statements and their axioms (`Check.lean`), after making sure that every `.lean` file of the repository was built.
It can be interrupted and run again; `--jobs N` sets the number of Lean processes (about 1 GB each).

Compiled, the proof is far larger than its sources: about 65 GB if everything is kept, which is what `lake build` does. So
`tools/build.py` calls `lean` itself, in dependency order, and deletes the compiled files of a refutation once nothing loads them any
more; `--keep` keeps everything.

Measured (16 threads and 8 GB of memory given to Linux under Windows, Ubuntu 24.04, Lean 4.36.0; 6 jobs, `--replay`): about 4 hours
of wall time, over several resumed runs. The largest single process used 4.5 GB besides mapped library files (the refutation parts
take about 1 GB each); at least 2.8 GB stayed available in the last run. The build folder peaked at about 12 GB (sampled) and is
about 90 MB when done. Sources: 2.1 GB (git: 1.1 GB); Mathlib with its cache: about 7 GB. Without `--replay` it has not been timed.

**Smaller checks.** One case can be checked on its own, for example

```sh
python3 tools/build.py --replay LeapsInBounds.Proofs.Refutations.N94_G11.Main
```

and a small theorem with [Comparator](https://github.com/leanprover/comparator) (`lake comparator`, part of Lake since Lean 4.36, needs
[bubblewrap](https://github.com/containers/bubblewrap)): `lake exe cache get && lake comparator --config=comparator-small.json` checks
`N(3,5) ≤ 90` in a sandbox.

## What was run, and what was not

Run by the authors (machine as above):
* a clean build from the committed files of every one of the 2,299 `.lean` files;
* a second pass of every one of these modules through the kernel, without running code of this project. 2,278 modules were
  replayed by `leanchecker`, which comes with Lean: it reads a compiled module and replays its declarations on top of what the
  module imports. The other 21 are those above the refutations (case lists, bounds, the two theorems); there `leanchecker`
  would load every refutation at once, because it follows private imports all the way down;
* those 21 modules were replayed by `tools/replay.lean` (the same `Lean.Environment.replay`) against the public statements of
  the modules below them, which is what Lean loads to compile them. A public file holds statements without proofs, so
  `tools/compare.lean` compared every public declaration of the 375 modules involved (those 21 and what they load) with the one
  of the same name in the private file, which is the one that was replayed (same type and universe parameters; equal contents
  where both files have them). No difference. Each of the three tools
  rejected a deliberately wrong module of the kind it is there to catch;
* `Check.lean`: the two statements, their match with the registry's statements by `Iff.rfl`, and the axioms;
* `lake comparator` on two small theorems only: `N(3,5) ≤ 90` from this repository (67 seconds, 1.3 GB of memory besides mapped
  library files) and, on an earlier state of the proof, `N(3,5) ≤ 86` with its five large refutations as hypotheses (5.4 million
  propagation steps; 9.4 minutes, 1.7 GB).

Not run:
* **`lake comparator` on the two main theorems** (`comparator.json`). It exports the whole proof, about 500 million propagation steps,
  into one process. A straight line through the two measurements above gives more than 100 GB of memory (a guess, not a measurement).
* **The registry's `scripts/check_lean.lean`** on the main theorems. It loads every proof module at once, proofs included (about 65 GB of
  compiled files), and replays them in one kernel environment; we expect tens of GB of memory.

On a machine with enough memory, `./build.sh --keep` followed by `lake comparator` (also with `--paranoid`, which runs the other checkers
that come with the toolchain) is the check to run.

## What has to be trusted

Lean's kernel, the three axioms, the Mathlib definitions that `Challenge.lean` mentions, and your reading of `Challenge.lean`. Not the
SAT solver, and not the programs that wrote the files of the refutations. With `--replay` you also need not trust that the commands of
`SatKernel.lean` and `SatKernelRup.lean` go through the kernel; without it, read those two files (the generated files contain nothing
but data for them, which `tools/audit.py` checks).

A search for the word `sorry` finds it once, in `Refutations/N184_G11_y32/Part9.lean`: five letters inside a string of proof data.

## Layout

| path | content |
| --- | --- |
| `Challenge.lean`, `Solution.lean`, `Check.lean`, `comparator.json` | statements, their proofs, checks |
| `ChallengeSmall.lean`, `SolutionSmall.lean`, `comparator-small.json` | the small Comparator check (`≤ 90`) |
| `LeapsInBounds/Proofs/Bound84.lean`, `CubicRegDUpper182.lean` | the two theorems, from the general theory and the refutations |
| `LeapsInBounds/Proofs/CubicRegion*.lean`, `CubicRegD*.lean` | from graphs to clauses, case splits (diameter 5, diameter 6: two parallel developments) |
| `LeapsInBounds/Proofs/CubicCases_*.lean` | the case lists for each order and girth |
| `LeapsInBounds/Proofs/SatKernel.lean`, `SatKernelRup.lean` | refutations as proof terms |
| `LeapsInBounds/Proofs/Refutations/<case>/` | one folder per case `N<vertices>_G<girth>[_<split>]`: `Base.lean` (the clause set), `Part0.lean`, ... (the refutation), `Main.lean` (the statement used by the case lists) |
| `tools/` | `build.py`, `audit.py`, `replay.lean`, `compare.lean`, and for reference the programs that wrote the refutation files |
| `docs/ENCODING.md` | the clause families, with the reason each one is true (written for diameter 5) |
| `n80/` | the later theorem N(3,5) ≤ 80; `build.sh`, `tools/build.py` and `tools/audit.py` leave this folder out |

Copied unchanged from the Leaps in Bounds registry (commit `2671a42`, MIT licence): `Statements/DegreeDiameter.lean` and
`Proofs/DegreeDiameterMoore.lean`, `DegreeDiameterCubicReduce.lean`, `CubicLayers.lean`, `CubicWalks.lean`, `CubicCycles.lean`.

## Credits

The proofs were found, written and checked by Claude AI agents (Claude Code), directed by
[calderaprime](https://github.com/calderaprime). The refutations were found with [CaDiCaL](https://github.com/arminbiere/cadical) and
trimmed with [lrat-trim](https://github.com/arminbiere/lrat-trim) (Armin Biere and co-authors). Built on
[Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4). MIT licence.

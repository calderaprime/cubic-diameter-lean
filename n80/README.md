# N(3,5) ≤ 80

```lean
theorem n35_le_80 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ((∀ v, (G.neighborSet v).ncard ≤ 3) ∧ ∀ u v, ∃ p : G.Walk u v, p.length ≤ 5) → n ≤ 80
```

Every graph of maximum degree at most 3 and diameter at most 5 has at most 80 vertices (`Challenge80.lean`, Mathlib's definitions only; by
`Iff.rfl` the statement `DegreeDiameter.UpperBound 3 5 80` of the [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds)
registry, see `Check80.lean`). The proof stands on the one of N(3,5) ≤ 84 in the rest of this repository and excludes the orders 84 and 82. It uses
the axioms `propext`, `Classical.choice` and `Quot.sound` only: no `sorry`, no `native_decide`, no `bv_decide`. The largest known graph has 70 vertices.

## The idea

The same as for 86 to 94 vertices (`../README.md`): what lies within distance 5 of a vertex on a shortest cycle is a fixed pattern that maps onto the
graph with few identifications; facts that hold in every graph are clauses, and the clause set of every case is refuted. New are facts that make
the refutations much shorter (`ENCODING.md` has the reasons):

* a property excluded by an earlier case is absent from **every** shortest cycle through the vertices looked at, not only from the given one;
* the order of the children in the pattern is taken by the distances to the ends of the case's property;
* up to half the girth, a has as many neighbours near b as b has near a;
* for each vertex, the numbers of vertices in the distance layers around it fall short of the largest possible ones by a weighted sum that is exactly 94 − n;
* for 82 vertices: variables for blocks of possible identifications, and case distinctions on single distances ("cubes").

Each of these is proved in Lean, once, for every graph. The refutations were found with CaDiCaL; every step of them is a theorem that Lean's
kernel checks, as before.

## Where the files are

| path | content |
| --- | --- |
| `Challenge80.lean`, `Solution80.lean`, `Check80.lean` | the statement, its proof, its match with the registry |
| `LeapsInBounds/Proofs/CubicRegionX*.lean`, `CubicRegionY*.lean` | the new clause families, their proofs for graphs, the case lists |
| `LeapsInBounds/Proofs/CubicCasesX_84.lean`, `CubicCasesX_82.lean` | one statement about graphs per case; the orders 84 and 82 are excluded |
| `LeapsInBounds/Proofs/CubicUpper82.lean`, `CubicUpper80.lean` | the bounds 82 and 80 |
| `LeapsInBounds/Proofs/Refutations/<case>/` | `Base.lean` (the clause set), `Main.lean` (its unsatisfiability, as used by the case lists) |
| release [`n35-le-80`](https://github.com/calderaprime/cubic-diameter-lean/releases/tag/n35-le-80) | `<case>.tar`: the steps of one refutation, `Part0.lean`, `Part1.lean`, … (compressed; too large for git) |
| `SHA256SUMS`, `PARTS.txt` | the sha256 sums of the release files, and of the text of every part |
| `check.py` | the check (next section) |
| `satck2.lean` | a program that sends the steps of a refutation to Lean's kernel |
| `second_kernel.py`, `satnd.cpp`, `glue.cpp` | the same theorem through nanoda, an independent kernel |
| `generate/` | for reference: the programs that wrote the clause sets and the refutation files. Not needed for a check and not trusted |

The refutations of the orders 86 to 94 are those of the rest of this repository (`../LeapsInBounds/Proofs/Refutations/`).

## Check it yourself

Needed: Linux (WSL2 will do), [elan](https://github.com/leanprover/elan), `git`, `python3` (standard library only), 15 GB of free disk space for the
repository, Mathlib's compiled files and the work in progress (measured: 14.5 GB with 8 processes), about 3 GB more if this Lean version is not installed yet, and 8 GB of memory. No SAT solver.

```sh
git clone https://github.com/calderaprime/cubic-diameter-lean && cd cubic-diameter-lean
python3 n80/check.py
```

It fetches the Mathlib build cache, compiles `satck2` and the general theory, takes the refutations one by one (download, sums, check, delete), compiles the
theorem on top and prints its axioms. It can be interrupted and run again. `--jobs N` sets the number of processes; `--assets DIR` takes the release
files from a folder instead of downloading them; `--help` has the rest.

One refutation alone, which downloads only its own file:

```sh
python3 n80/check.py --list
python3 n80/check.py --only N82_G10
```

**With ordinary Lean, without `satck2`.** A part file is an ordinary Lean file with one command, `sat_rup`, defined in
`../LeapsInBounds/Proofs/SatKernelRup.lean`, that builds one theorem for each step and adds it through the kernel. So `lean` compiles it, and `leanchecker`, which comes with
Lean, replays the compiled file through the kernel without running the command:

```sh
python3 n80/check.py --plain N82_G10
```

does both for all parts of one refutation, in order, compiles its `Main.lean` on top and prints the axioms of its theorem. This is how the refutations of N(3,5) ≤ 84 are checked
(`../build.sh`); for all of N(3,5) ≤ 80 it would take much longer than `satck2`: measured on
the small refutation `N82_G7_3`, 121 s for its five parts, one after the other, against 12 s.

**With an independent kernel.** After `check.py`:

```sh
python3 n80/second_kernel.py            # needs g++; also takes --jobs and --assets
```

exports the part above the refutations, with Mathlib, and every refutation, in pieces, to [nanoda](https://github.com/ammkrn/nanoda_lib) (it comes with the Lean toolchain), and
puts the pieces together: every refutation that the theorem uses was proved with the same statement and the same definitions, and the
statement is that of `Challenge80.lean`. The script's header describes the steps.

## What has to be trusted

* **Always:** the three axioms, Mathlib's definitions that `Challenge80.lean` mentions, and your reading of `Challenge80.lean`.
* **With `check.py`:** Lean's kernel, and **`satck2.lean`** (about 700 lines), with the Lean compiler that compiles it. `satck2` is a Lean program into which Lean's own
  kernel is linked. It reads the text of the parts, builds the same theorems as `sat_rup`, and gives each one to the kernel (`addDeclCore`). It keeps only the statements of accepted theorems, and drops
  those that are not used any more; at the end it writes a compiled file that contains the statement of the last theorem, which the files above import. So a mistake in
  `satck2` that let a theorem into the environment without the kernel would not be noticed by Lean afterwards: that is why it has to be read, or the next line used.
* **With `second_kernel.py`:** nanoda, `glue.cpp` (it compares statements and definitions through 128-bit hashes that are not cryptographic: good against mistakes, not against
  an attacker), the order of the pieces in the script, and Lean's exporter for `Challenge80.lean` alone. Not trusted there: Lean's kernel, `satck2`, `satnd`, and every compiled file.
* **Never:** the SAT solver and the programs in `generate/`. `check.py` also compares the shape of every generated file with the patterns of `../tools/audit.py`: data for `sat_rup` and nothing else.

## What was run, and what was not

**`check.py`, the whole theorem: passed on 2026-12-25**, 00:55 to 03:49 UTC (175 minutes), in one uninterrupted run from a new clone of commit
`2ce3d1d8071d9590467d05659a212dd58d0549b0`, with nothing else running on the PC.

* Result: 1,078 modules compiled; 516 refutations accepted (16,827 part files, 114,507,049 derived clauses, 7,421,929,320 hints): the 336 of the orders 84 and 82, and
  the 180 of the orders 86 to 94 that the theorem builds on. Axioms of `n35_le_80`: `propext`, `Classical.choice`, `Quot.sound`.
* PC: 16 threads, WSL2 with 8 GB of memory (Ubuntu 24.04.5, Linux 6.18.58.1), Lean 4.36.0, Python 3.12.3; 8 processes, chosen by the script. The largest process
  had 3.1 GB, mapped files included; at least 2.5 GB of memory stayed available. The folder, with Mathlib's download cache, had at most 14.5 GB (looked at once a minute).
* Mathlib's compiled files were downloaded into an empty cache. **The release files came from a web server on the same PC (`--url`), not from GitHub.**
* A first run, on the commit before, had stopped at `N82_G8_5c145`: the pattern for part files did not allow a part that uses no clause family. The pattern was
  corrected (`2ce3d1d`), and the run started again from nothing.

The commits after `2ce3d1d` change only `second_kernel.py` (the same case, an empty list of families) and this page. `check.py` reads neither.

**Ordinary Lean:** `check.py --plain N82_G7_3` passed in the same clone (`lean` and `leanchecker` for each of its five parts). The other new refutations were not checked this way.

**`second_kernel.py`, the whole theorem: passed on 2026-12-25**, 03:59 to 09:18 UTC (19,110 seconds, `--jobs 12`), in one uninterrupted run at commit
`27fc1da0845f7549655856871fe2e051ce65a4cd`, in the clone in which `check.py` had passed, on the same PC with nothing else running.

* Result: nanoda accepted all 516 refutations (16,827 part files) and the part above them, with what it uses of Mathlib. Every refutation that the theorem assumes was
  proved with the same statement, no axioms are left but the three standard ones, and the statement and its definitions (5,478 constants) are those of `Challenge80.lean`.
* At least 2.6 GB of memory stayed available; the work folder had at most 4.4 GB (looked at once a minute), on top of what `check.py` needs.
* The release files came from the web server on the same PC again. The commit after `27fc1da` changes this page only.

Not run: `lake comparator` on this theorem and the registry's `scripts/check_lean.lean`. Both load every proof at once; compiled in the ordinary way the refutations would take
hundreds of gigabytes.

## Credits

As in `../README.md`: found, written and checked by Claude AI agents (Claude Code), directed by [calderaprime](https://github.com/calderaprime), with
[CaDiCaL](https://github.com/arminbiere/cadical), [lrat-trim](https://github.com/arminbiere/lrat-trim), [Lean 4](https://lean-lang.org),
[Mathlib](https://github.com/leanprover-community/mathlib4) and nanoda. MIT licence.

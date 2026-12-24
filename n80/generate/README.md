# How the refutation files were written (for reference)

Nothing here is needed to check the proof, and nothing here is trusted: a wrong clause, a wrong step or a wrong file is rejected by Lean's kernel.

1. `enc20.py` (84 vertices and some cases for 82) or `enc24.py` (the rest) writes the clauses of a case as a CNF, with the family and the parameters of every clause and the meaning of every variable. `CASES.txt` has
   the arguments for every refutation. With `--graph` it evaluates every clause in a given graph instead (a test: each has to be true). Its comments refer to working notes that are not
   part of this repository; `../ENCODING.md` and `../../docs/ENCODING.md` explain the families.
2. [CaDiCaL](https://github.com/arminbiere/cadical) (`--lrat --unsat`) refutes the CNF; [lrat-trim](https://github.com/arminbiere/lrat-trim) keeps the clauses and steps that are used.
   Large cases for 82 vertices were split into cubes: distinctions on single variables, as in the theorems `tree_*` of `CubicCasesX_82.lean`; a leaf has its assumptions as unit clauses.
3. `emit.py` with `sat2rup.cpp` writes the Lean files. `../../tools/sat2rup.py` is the same emitter in Python.

CaDiCaL's proofs depend on its version and on time limits in the splitting, so repeating this gives other refutations of the same clause sets.

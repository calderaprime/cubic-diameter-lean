#!/usr/bin/env python3
"""For reference: how LeapsInBounds/Proofs/Refutations/ was written. Not needed to check the proof.

  python3 tools/regenerate.py DATA [CASE ...]

DATA holds, for every case, the files CASE.cnf, CASE.lrat (ascii, trimmed), CASE.tags, CASE.vars as written by the encoder
(clauses, LRAT proof, the clause family of every clause, the meaning of every variable). They are not part of this
repository; any pair of a CNF and an LRAT proof of it with these families will do. Nothing here is trusted: Lean's kernel
checks what is written, and a wrong file does not compile.
"""
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOLS = os.path.join(ROOT, 'tools')
P = 'LeapsInBounds.Proofs.'
SIZE = '600000'  # work per part: about 1 GB of memory
BIG = {'N88_G8': ('G8', 8), 'N88_G9_P4': ('P4', 9), 'N88_G9_A4': ('A4', 9), 'N88_G9_P3': ('P3', 9), 'N88_G9_None': ('N', 9)}
SMALL = {'N88_G7': (7, 88), 'N88_G10': (10, 88), 'N90_G8': (8, 90), 'N90_G9': (9, 90), 'N90_G10': (10, 90),
         'N92_G9': (9, 92), 'N92_G10': (10, 92), 'N94_G11': (11, 94)}


def run(script, *args):
    r = subprocess.run([sys.executable, os.path.join(TOOLS, script), *map(str, args)], capture_output=True, text=True)
    if r.returncode:
        sys.exit(f'{script} failed:\n{r.stdout}{r.stderr}')
    return r.stdout.strip()


def write(path, text):
    with open(path, 'w', newline='\n') as f:
        f.write(text)


def finish(out, mod, parts):
    write(os.path.join(out, 'Refutation.lean'),
          f'module\n\npublic import {mod}.Part{parts - 1}\n\n/-! The last of the {parts} parts of this refutation. -/\n')


def big(data, case, out, mod, tmp):
    prob, g = BIG[case]
    run('l3tags.py', os.path.join(data, case), os.path.join(tmp, case), g)
    s = run('sat2rup.py', '--cnf', os.path.join(data, case + '.cnf'), '--lrat', os.path.join(data, case + '.lrat'),
            '--tags', os.path.join(tmp, case + '.tags'), '--vars', os.path.join(tmp, case + '.vars'), '--ctors', 'le,red,pt,cnt,eq',
            '--base', P + 'CubicRegionProb', '--pkg', mod, '--ns', P + 'CubicRegion', '--prob', prob, '--thm', 'no_' + prob,
            '--out', out, '--mod', 'Part', '--size', SIZE, '--trimmed')
    finish(out, mod, int(s.split()[0]))
    return s


def small(data, case, out, mod, tmp):
    g, n = SMALL[case]
    name = f'n{n}g{g}'
    s = run('l3case2.py', os.path.join(data, case), g, n, name, tmp, '--form', 'rup', '--size', SIZE)
    parts = int(s.split()[1])

    def move(src, dst):
        with open(os.path.join(tmp, src)) as f:
            text = f.read()
        text = text.replace(f'public import {P}CubicReg_{name}\n', f'public import {mod}.Base\n')
        for k in range(parts):
            text = text.replace(f'public import {P}CubicReg_{name}_{k}\n', f'public import {mod}.' + ('Refutation\n' if dst == 'Main' else f'Part{k}\n'))
        write(os.path.join(out, dst + '.lean'), text)

    move(f'CubicReg_{name}.lean', 'Base')
    for k in range(parts):
        move(f'CubicReg_{name}_{k}.lean', f'Part{k}')
    move(f'CubicRef_{name}.lean', 'Main')
    finish(out, mod, parts)
    return s


def main():
    data = os.path.abspath(sys.argv[1])
    for case in sys.argv[2:] or [*SMALL, *BIG]:
        out = os.path.join(ROOT, 'LeapsInBounds', 'Proofs', 'Refutations', case)
        shutil.rmtree(out, ignore_errors=True)
        os.makedirs(out)
        with tempfile.TemporaryDirectory() as tmp:
            print(case, (big if case in BIG else small)(data, case, out, f'{P}Refutations.{case}', tmp), flush=True)


if __name__ == '__main__':
    main()

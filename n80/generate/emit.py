#!/usr/bin/env python3
"""For reference: how the refutation files for 84 and 82 vertices were written. Not needed to check the proof, and not trusted: Lean's kernel checks what is written, and a wrong file is rejected.

  python3 emit.py IN g n NAME OUT [--size S]

IN.cnf, IN.tags, IN.vars: the clauses of enc20.py or enc24.py that the proof uses, the family and parameters of each, the meaning of the variables; IN.lrat: the LRAT proof, trimmed (lrat-trim, ascii);
IN.done: a line `args ` + the arguments of the encoder (CASES.txt has them for every refutation); or IN.keys: the list of keys of the sibling order.
Writes into OUT: CubicReg_NAME.lean (the clause set), CubicReg_NAME_0.lean, .. (the steps, by sat2rup, compiled from sat2rup.cpp and named in the environment variable SAT2RUP), CubicRef_NAME.lean (`ref_NAME`). In the package these are
Refutations/<case>/Base.lean, Part0.lean, .., Main.lean; only the module names in the import lines differ."""
import sys, os, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', '..', 'tools'))
import l3tags
A = sys.argv[1:6]; I, g, n, NAME, OUT = A[0], int(A[1]), int(A[2]), A[3], A[4]
SIZE = sys.argv[sys.argv.index('--size') + 1] if '--size' in sys.argv else '600000'
CODES = l3tags.codes(g); POS = {h: i for i, h in enumerate(CODES)}; N = len(CODES)
def nbrs():                                       # region neighbours, by positions, increasing
    adj = [set() for _ in range(N)]
    for x, h in enumerate(CODES):
        k, m = divmod(h, 64)
        for t in ([64 * ((k + 1) % g), 64 * ((k - 1) % g), h + 1] if m == 0 else [64 * k + m // 2] + ([h + m, h + m + 1] if m < 32 else [])):
            if t in POS: adj[x].add(POS[t]); adj[POS[t]].add(x)
    return [sorted(a) for a in adj]
NB = nbrs(); K = sum(len(a) == 3 for a in NB); assert all(len(a) == (3 if x < K else 1) for x, a in enumerate(NB))
PERM = {(0, 1, 2): 0, (0, 2, 1): 1, (1, 0, 2): 2, (1, 2, 0): 3, (2, 0, 1): 4, (2, 1, 0): 5}
def perm(u, us): return PERM[tuple(NB[u].index(t) for t in us)]
def code(path):                                   # indices of the steps of a path, base 4
    c = 0
    for i, (a, b) in enumerate(zip(path, path[1:])): c += NB[a].index(b) * 4 ** i
    return c
def pk(j, l, k, f): return j + 16 * (l + 16 * (k + 16 * f))
ND = dict(l3tags.ND, COMM2=2, COMM3=2)
def conv(t, k, srt):
    a = [POS[int(x)] for x in t[1:1 + k]]
    if srt and a[0] > a[1]: a[0], a[1] = a[1], a[0]
    return a + [int(x) for x in t[1 + k:]]
P_ = lambda xs: [POS[int(x)] for x in xs]; Z = lambda xs: [int(x) for x in xs]
def keys():                                       # KEY: from pack4.py, or by the rule of `--lex auto` from the arguments in IN.done; every LEXA, LEXB tag is compared with it
    if os.path.exists(I + '.keys'): return open(I + '.keys').read().split()
    a = next(l for l in open(I + '.done') if l.startswith('args')).split(); assert '--lex' not in a and ('--std' in a or '--std2' in a) or a[a.index('--lex') + 1] == 'auto'; q = a[a.index('--case') + 1] if '--case' in a else 'none'
    q = {'P4': 'c4.0:4', 'A4': 'y4.0:4', 'P3': 'y3.0:4', 'B3': 'y3.1:4', 'P2': 'y2.1:4', 'P1': 'y1.2:4', 'B2': 'y2.2:4', 'B1': 'y1.3:4'}.get(q, q)
    if q == 'none': return [64 * i for i in range(g)]
    j = int(q[1:].split('.')[0]); cd = lambda i: min((i - j) % g, (j - i) % g)
    return [64 * j + 1] + [1] * (q[0] == 'y') + [64 * i for i in sorted(range(g), key=lambda i: (q[0] == 'c' and i == 0, cd(i), i > j))]
BLK = any(l.startswith('pb ') for l in open(I + '.vars')) or '--blk' in sys.argv        # the model with blocks (CubicRegionYDefs): --std2 of enc24.py
VN = [None]; tmp = tempfile.mkdtemp(); T = os.path.join(tmp, NAME)
with open(T + '.vars', 'w') as f:
    for l in open(I + '.vars'):
        t = l.split(); k = t[0]
        if k == 'eq': a = ['ek', POS[int(t[1])], int(t[2])]
        elif k == 'cx': a = ['xc', POS[int(t[1])], int(t[2]), 0] + Z(t[3:])
        elif k == 'pb': a = ['pb'] + P_(t[1:3])
        elif k == 'cm': a = ['xc', POS[int(t[1])], 4, int(t[2])] + Z(t[3:])
        else: a = [k] + conv(t, l3tags.VD[k], k == 'le')
        s = ' '.join(map(str, a)); VN.append('.' + s); f.write(s + '\n')
pos = []; neg = []; root = []; rootline = None; gx = []; KEYS = P_(keys())
def idx(L, v):
    if v not in L: L.append(v)
    return L.index(v)
def cnf():
    for l in open(I + '.cnf'):
        if l[0] not in 'cp': yield l
def tag(t, line):
    k = t[0]
    if k == 'EXCL': a = conv(t, 2, True); return f'neg {idx(neg, f".le {a[0]} {a[1]} 4")}'
    if k == 'ASM': a = conv(t, 2, True); v = f'.le {a[0]} {a[1]} {a[2]}'; return f'pos {idx(pos, v)}' if a[3] else f'neg {idx(neg, v)}'
    if k == 'CUBE':
        c = Z(line.split()[:-1]); assert len(c) == 1, 'a cube literal must be a unit clause'
        return f'pos {idx(pos, VN[c[0]])}' if c[0] > 0 else f'neg {idx(neg, VN[-c[0]])}'
    if k == 'VAR': v = VN[int(t[1])]; assert not v.startswith('.pb'); return f'pos {idx(pos, v)}' if t[2] == '1' else f'neg {idx(neg, v)}'
    if k == 'ROOT': root[:] = [VN[int(x)] for x in line.split()[:-1]]; return 'rtE' if BLK else 'rt'
    if BLK and k in ('PTC', 'PTL', 'SEES'): return ' '.join(map(str, [{'PTC': 'ptcb', 'PTL': 'ptlb', 'SEES': 'seesE'}[k]] + P_(t[1:])))
    if k in ('PBD', 'PBU', 'PBR'): return ' '.join(map(str, [k.lower()] + P_(t[1:])))
    if k == 'PBH': return ' '.join(map(str, ['pbh'] + P_(t[1:4]) + [int(t[4])]))
    if k == 'PBL': w, v = P_(t[1:3]); return f'pbl {w} {v} {NB[w][0]}'
    if k == 'SAME': return ' '.join(map(str, ['sam'] + P_(t[1:3])))
    if k == 'SAMP': x, z = P_(t[1:3]); return f'smp {x} {z}' if x < K else f'smq {x} {z} {NB[x][0]}'
    if k in ('LEXA', 'LEXB'):
        a = conv(t, 4, False); assert KEYS[a[4]] == a[3]; return ' '.join(map(str, [{'LEXA': 'eka', 'LEXB': 'ekb'}[k]] + a))
    if k == 'EQ0': return f'ek0 {POS[int(t[1])]}'
    if k in ('GX4', 'AMX4'): a = P_(t[1:6]); idx(gx, pk(4, 0, 0, 4)); return ' '.join(map(str, ['gxf'] + a))
    if k == 'GX':
        l, j, kk, f, w, v = Z(t[1:7]); u, u1, u2, u3, x, x3 = P_(t[7:13]); p = P_(t[13:14 + v]); q = P_(t[14 + v:]); assert len(q) == kk + 1
        idx(gx, pk(j, l, kk, f)); a = [u, u1, u2, u3, x, p[0], q[0], x3, u2 if l else u, p[-1], q[-1]] + ([j - 2] if j >= 2 else []) + [l, kk, f, v, w, perm(u, (u1, u2, u3)), perm(x, (p[0], q[0], x3)), code(p), code(q)]
        return ' '.join(map(str, ['gxj' if j >= 2 else 'gxa'] + a))
    if k == 'COMM2': return ' '.join(map(str, ['cmb'] + P_(t[1:3]) + P_(t[4:8]) + [int(t[3])]))
    if k == 'COMM3': return ' '.join(map(str, ['cmc'] + P_(t[1:3]) + P_(t[4:8]) + [int(t[3])]))
    if k == 'EXD':
        s, x = POS[int(t[1])], POS[int(t[3])]; f, i = int(t[2]), int(t[4]); w = P_(t[5:5 + i]); lo, hi = Z(t[5 + i:]); return ' '.join(map(str, [{2: 'xla', 3: 'xlb'}[i], x] + w + [s, f, 0, f - 1, lo, hi]))
    if k in ('XWID', 'XSUM'): return ' '.join(map(str, [k.lower(), POS[int(t[1])], int(t[2]), 0] + Z(t[3:])))
    if k == 'TOTX': F = int(t[2]); p = [0] * (F - 1) + Z(t[3:]); assert len(p) == 4; return ' '.join(map(str, ['totxE' if BLK else 'totx', POS[int(t[1])]] + p))
    return ' '.join(map(str, ['ptlf' if k == 'PTL' else k.lower()] + conv(t, l3tags.ND[k], k in ('DOML', 'DOMH', 'MON'))))
DAM = sys.argv[sys.argv.index('--damage') + 1].split(':') if '--damage' in sys.argv else None       # negative tests only (neg4.py): LINE:FIELD:VALUE, a wrong parameter in one clause
with open(T + '.tags', 'w') as f:
    for i, (t, l) in enumerate(zip(open(I + '.tags'), cnf()), 1):
        u = tag(t.split(), l)
        if DAM and i == int(DAM[0]): a = u.split(); old = u; a[int(DAM[1])] = DAM[2]; u = ' '.join(a); assert u != old; print('DAMAGED', old, '->', u)
        f.write(u + '\n')
if '--tagsonly' in sys.argv: sys.stdout.write(open(T + '.tags').read()); sys.exit()
os.makedirs(OUT, exist_ok=True); P = 'LeapsInBounds.Proofs.'
lst = lambda L: '[' + ', '.join(map(str, L)) + ']'
FAMS = '''doml domh mon adj nbr uniq flat nored lfb lfr wid sum totb totr ptc ptlf rdc rdl rep cpu cpd sees one sib ek0 eka ekb gxj gxa gxf'''.split()
FAMS += 'cmb cmc xla xlb xwid xsum totx'.split(); X = 'Y' if BLK else 'X'
FAM2 = 'rtE seesE totxE ptcb ptlb pbd pbu pbh pbr pbl sam smp smq'.split()
if BLK: FAMS = [x for x in FAMS if x not in ('ptc', 'ptlf', 'sees', 'totx')]
with open(f'{OUT}/CubicReg_{NAME}.lean', 'w', newline='\n') as f:
    f.write(f'''module

public import {P}CubicRegion{X}Defs

/-! Generated by l4case.py: the extended clause families for girth {g} and {n} vertices, with the assumptions of the case `{NAME}`. -/

@[expose] public section

namespace {P}CubicRegion

/-- The clause families of the case `{NAME}`. -/
def Inp_{NAME} : (Var{X} → Prop) → Prop := {'InputsY' if BLK else 'CInpX'} R{g} {n}
  {lst(KEYS)}
  {lst(gx)}
  {lst(pos)}
  {lst(neg)}
  {lst(root)}

sat_problem C_{NAME} : Inp_{NAME}
''')
    h = '(InputsY.base h)' if BLK else 'h'
    for x in FAMS: f.write(f'sat_family C_{NAME} {x} := fun V (h : Inp_{NAME} V) => InputsX.{x} (CInpX.base {h})\n')
    for x in ('pos', 'neg') + (() if BLK else ('rt',)): f.write(f'sat_family C_{NAME} {x} := fun V (h : Inp_{NAME} V) => CInpX.{x} {h}\n')
    for x in FAM2 if BLK else (): f.write(f'sat_family C_{NAME} {x} := fun V (h : Inp_{NAME} V) => InputsY.{x} h\n')
    f.write(f'\nend {P}CubicRegion\n')
r = subprocess.run([os.environ['SAT2RUP'], '--cnf', I + '.cnf', '--lrat', I + '.lrat', '--tags', T + '.tags', '--vars', T + '.vars', '--ctors', 'le,red,pt,cnt,ek,xc' + (',pb' if BLK else ''), '--base', f'{P}CubicReg_{NAME}',
                    '--ns', f'{P}CubicRegion', '--prob', f'C_{NAME}', '--thm', f'no_{NAME}', '--out', OUT, '--mod', f'CubicReg_{NAME}_', '--size', SIZE, '--trimmed'], capture_output=True, text=True)
if r.returncode: sys.exit(r.stdout + r.stderr)
parts = int(r.stdout.split()[0])
with open(f'{OUT}/CubicRef_{NAME}.lean', 'w', newline='\n') as f:
    f.write(f'''module

public import {P}CubicRegion{X}Plan
import {P}CubicReg_{NAME}_{parts - 1}

/-! Generated by l4case.py: the refutation of the case `{NAME}` (girth {g}, {n} vertices) in the form used by `CubicRegion{X}Plan`. -/

@[expose] public section

namespace {P}CubicRegion

theorem ref_{NAME} : Ref{X} R{g} {n}
    {lst(KEYS)}
    {lst(gx)}
    {lst(pos)}
    {lst(neg)}
    {lst(root)} := no_{NAME}

end {P}CubicRegion
''')
for x in (T + '.tags', T + '.vars'): os.remove(x)
os.rmdir(tmp); print(NAME, r.stdout.strip(), '| pos', len(pos), 'neg', len(neg), 'root', len(root), 'gx', gx)

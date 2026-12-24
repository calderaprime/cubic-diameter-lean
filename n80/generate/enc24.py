"""enc24.py (S1, version 2, frozen: enc20.py + --blk 3, --same; tags: S1.md, section G) -- cubic graph on n vertices, diameter <= D (default 5), girth >= g with a g-cycle C, 5 <= g <= 2D+1.  Old families: ENCODING-88.md, L3.md section N.  New families and their tags: S1.md, section F.
  python3 enc20.py --g G --n N [--case Q --order Q1,Q2,..] [options] --out F.cnf [--tags F.tags --vars F.vars --region F.json]
Old options: --xsrc T, --assume a:b:f:+,.., --cube "Q@i,e,+;..", --tmax T, --drop FAM,.., --graph G.json [--shift r,e].   Without the new options the output is byte for byte that of enc7.py.
New options: --gx (an excluded property is absent from every g-cycle: GX4, GX)   --lex auto | u0,u1,.. (sources used for the sibling order: LEXA, LEXB, eq)   --ex (excess of every source: EXD, XWID, XSUM, TOTX)
  --comm (COMM2, COMM3)   --xs auto | auto0 | 2,3,.. (extra sources)   --amax A (extremal choice of C: MXD, MWID, MSUM, LOW9, AMAX, AMX4, AMX)   --at r,e (case property at another labelling of C; only for tests)
  --blk 3 (blocks of pointers: PBD, PBU, PBH, PBR, PBL; PTC, PTL go through them)   --same (SAME, SAMP)
  --std2 = --gx --lex auto --ex --comm --xsrc 3 --blk 3 --same (production for n = 82)
  --std = --gx --lex auto --ex --comm --xs auto
Case properties: uj.k:f (u = c or y) = dist(u_0, z) <= f for some node z that lies k steps behind y_j;  P4 = c4.0:4, A4 = y4.0:4, P3 = y3.0:4, B3 = y3.1:4, P2 = y2.1:4, P1 = y1.2:4.
"""
import sys, json, itertools
A = sys.argv[1:]
if '--std2' in A: i_ = A.index('--std2'); A[i_:i_ + 1] = '--gx --lex auto --ex --comm --xsrc 3 --blk 3 --same'.split()
if '--std' in A: i_ = A.index('--std'); A[i_:i_ + 1] = [t for t, d in (('--gx', 0), ('--ex', 0), ('--comm', 0)) if t not in A] + (['--lex', 'auto'] if '--lex' not in A else []) + (['--xs', 'auto'] if '--xs' not in A else [])
def opt(n, d=None, c=str): return c(A[A.index(n) + 1]) if n in A else d
D = opt('--D', 5, int); g = opt('--g', 9, int); L = g; NV = opt('--n', None, int); assert 5 <= g <= 2 * D + 1
OUT = opt('--out'); GRAPH = opt('--graph'); CASE = opt('--case', '')
DROP = set(filter(None, opt('--drop', '').split(',')))
XSRC = opt('--xsrc', 0, int)                             # untagged nodes of depth <= XSRC are sources too
if NV is None: NV = json.load(open(GRAPH))['n'] if GRAPH else 88
def cd(a, b): d = (a - b) % L; return min(d, L - d)
# region: walks of length <= 6 from c_0, walks along C merged ----------------------------------------------------------
tag = []; depth = []; adj = []; T = {}
def node(tg, dp):
    if tg is not None and tg in T: return T[tg]
    tag.append(tg); depth.append(dp); adj.append([])
    if tg is not None: T[tg] = len(tag) - 1
    return len(tag) - 1
def edge(a, b):
    if b not in adj[a]: adj[a].append(b); adj[b].append(a)
front = [node(('c', 0), 0)]
while front:
    nxt = []
    for x in front:
        if depth[x] > D: continue
        if tag[x] is not None and tag[x][0] == 'c':
            j = tag[x][1]
            for tg in (('c', (j + 1) % L), ('c', (j - 1) % L), ('y', j)):
                new = tg not in T; y = node(tg, depth[x] + 1); edge(x, y)
                if new: nxt.append(y)
        else:
            for _ in range(2): y = node(None, depth[x] + 1); edge(x, y); nxt.append(y)
    front = nxt
N = len(tag); order = sorted(range(N), key=lambda x: (depth[x], tag[x] is None, x)); new = {x: i for i, x in enumerate(order)}
tag = [tag[x] for x in order]; depth = [depth[x] for x in order]; adj = [sorted(new[w] for w in adj[x]) for x in order]
T = {t: new[x] for t, x in T.items()}
K = sum(d <= D for d in depth); R = K - NV
if R < 0: sys.exit(f'trivial: the region has only {K} inner nodes, so no such graph has {NV} > {K} vertices; no CNF written')
def c(k): return T[('c', k % L)]
def y(k): return T[('y', k % L)]
assert all(len(adj[x]) == (3 if x < K else 1) for x in range(N))
def rdist(a):
    d = {a: 0}; q = [a]
    for u in q:
        for w in adj[u]:
            if w not in d: d[w] = d[u] + 1; q.append(w)
    return d
RD = [rdist(a) for a in range(N)]                    # region distance
own = [min(adj[x]) if x else None for x in range(N)] # parent: the smallest neighbour
SRC = [x for x in [c(k) for k in range(L)] + [y(k) for k in range(L)] if x < K]     # inner nodes only: y_j with j = D (g >= 2D) is a leaf, not a source
SRC += [x for x in range(K) if tag[x] is None and depth[x] <= XSRC]
XS = opt('--xs', '')                                    # extra sources by the numbers 64 k + m; auto: the inner nodes of the second path of the case property and their other neighbours; auto0: without the neighbours
if XS[:4] == 'auto':
    q_ = {'P4': 'c4.0:4', 'A4': 'y4.0:4', 'P3': 'y3.0:4', 'B3': 'y3.1:4', 'P2': 'y2.1:4', 'P1': 'y1.2:4', 'B2': 'y2.2:4', 'B1': 'y1.3:4'}.get(CASE, CASE); LQ = []
    if q_ not in ('', 'none'):
        a_, f_ = q_[1:].split(':'); j_, k_ = map(int, a_.split('.')); f_ = int(f_) - (q_[0] == 'c'); w_ = max(64, 1 << (D + 1))
        LQ = [t for i in range(1, f_) for t in ([2 ** i] if XS == 'auto0' else [2 ** i, 2 ** i + 1])] + [j_ * w_ + t for i in range(1, k_ + 1) for t in ([2 ** i] if XS == 'auto0' else [2 ** i, 2 ** i + 1])]
    XS = LQ
else: XS = [int(t) for t in XS.split(',') if t]
def byhp(q):
    k, m = divmod(q, max(64, 1 << (D + 1))); x = y(k)
    for b in bin(m)[3:]: x = [w for w in adj[x] if w > x and tag[w] is None][int(b)]
    return x
SRC += [x for x in map(byhp, XS) if x not in SRC]; SS = set(SRC)
assert len(SS) == len(SRC) and all(x < K for x in SRC), 'a source must be an inner node'
def dmin(d): return min(d, g - d)                     # lower bound for the true distance at region distance d: two walks of lengths d' < d need d' + d >= g
LEX = opt('--lex', ','.join(f'c{i}' for i in range(L)))         # keys of the sibling order: distances to these sources, in this order
if LEX == 'auto':                                     # by the case property uj.k:f: y_j, (y_0), c_j, c_(j-1), c_(j+1), ..., c_0 last if u = c
    q_ = {'P4': 'c4.0:4', 'A4': 'y4.0:4', 'P3': 'y3.0:4', 'B3': 'y3.1:4', 'P2': 'y2.1:4', 'P1': 'y1.2:4', 'B2': 'y2.2:4', 'B1': 'y1.3:4'}.get(CASE, CASE)
    if q_ in ('', 'none'): LEX = ','.join(f'c{i}' for i in range(L))
    else:
        j_ = int(q_[1:].split('.')[0]); r_ = sorted(range(L), key=lambda i: (q_[0] == 'c' and i == 0, cd(i, j_), i > j_)); LEX = ','.join([f'y{j_}'] + ['y0'] * (q_[0] == 'y') + [f'c{i}' for i in r_])
LK = [{'c': c, 'y': y}[u[0]](int(u[1:])) for u in LEX.split(',')]; assert all(x < K for x in LK) and len(set(LK)) == len(LK)
# real graph -----------------------------------------------------------------------------------------------------------
if GRAPH:
    G = json.load(open(GRAPH)); ga = G['adj']; cyc = G['cycle']; assert len(cyc) == L and G['n'] == NV == len(ga)
    assert all(len(set(ga[v])) == 3 and v not in ga[v] and all(v in ga[w] for w in ga[v]) for v in range(NV)), 'graph not cubic'
    assert len(set(cyc)) == L and all(cyc[(i + 1) % L] in ga[cyc[i]] for i in range(L)), 'not a g-cycle'
    for s0 in range(NV):                                 # girth >= g
        dd = {s0: 0}; par = {s0: -1}; q = [s0]
        for u in q:
            for w in ga[u]:
                if w not in dd: dd[w] = dd[u] + 1; par[w] = u; q.append(w)
                else: assert par[u] == w or dd[u] + dd[w] + 1 >= g, 'girth below g'
    if '--shift' in A:                               # relabel the cycle: "r,e"
        r, e = map(int, opt('--shift').split(',')); cyc = [cyc[(r + e * i) % L] for i in range(L)]
    def dists(a):
        d = [None] * NV; d[a] = 0; q = [a]
        for u in q:
            for w in ga[u]:
                if d[w] is None: d[w] = d[u] + 1; q.append(w)
        return d
    phi = {c(j): cyc[j] for j in range(L)}
    for j in range(L): phi[y(j)] = next(w for w in ga[cyc[j]] if w not in (cyc[(j + 1) % L], cyc[(j - 1) % L]))
    ds = [dists(cyc[k]) for k in range(L)]
    for x in range(K):
        ks = [w for w in adj[x] if w not in phi]
        if ks:
            rest = [v for v in ga[phi[x]] if v not in [phi[w] for w in adj[x] if w in phi]]
            rest.sort(key=lambda v: [dists(phi[k])[v] for k in LK])
            for w, v in zip(ks, rest): phi[w] = v
    DG = [dists(v) for v in range(NV)]; assert all(None not in DG[phi[s]] and max(DG[phi[s]]) <= D for s in SRC), 'eccentricity of a source above D'
    rep_ = {}
    for x in range(K): rep_.setdefault(phi[x], x)
    assert len(rep_) == NV
    RP = [rep_[phi[x]] for x in range(N)]
TV = [None]
def tv(l): return l if isinstance(l, bool) else TV[l] if l > 0 else not TV[-l]
# writer ---------------------------------------------------------------------------------------------------------------
SAT = set()                                          # literals that are true by DOML, DOMH
nvar = ncl = 0; NAME = [None]
class Tags:                                          # streamed: the list would need over 1 GB at D = 6
    def __init__(s): s.fam = {}; s.cnt = {}; s.code = bytearray(); s.f = open(opt('--tags'), 'w', buffering=1 << 20) if opt('--tags') else None
    def append(s, t):
        k = s.fam.setdefault(t[0], len(s.fam)); s.code.append(48 + k); s.cnt[t[0]] = s.cnt.get(t[0], 0) + 1
        if s.f: s.f.write(' '.join(map(str, t)) + '\n')
TAGS = Tags()
fout = open(OUT, 'w', buffering=1 << 22); fout.write('c' + ' ' * 62 + '\n')
def var(name, truth):
    global nvar
    nvar += 1; NAME.append(name)
    if GRAPH: TV.append(bool(truth()))
    return nvar
def neg(l): return (not l) if isinstance(l, bool) else -l
def C(tg, *lits):                                    # tg = (family, parameters...)
    global ncl
    if tg[0] in DROP: return
    if GRAPH: assert any(tv(l) for l in lits), ('FALSE CLAUSE', tg, [(l if isinstance(l, bool) else (NAME[abs(l)], tv(l))) for l in lits])
    o = []
    if any(l in SAT for l in lits) and tg[0] not in ('DOML', 'DOMH'): return
    ncl += 1; TAGS.append(tg); fout.write(' '.join(map(str, lits)) + ' 0\n')
# numbers of the nodes in the output: 64 k + m, c_k: m = 0, y_k: m = 1, children of m: 2m, 2m + 1 (the smaller node first) --------------------------
hp = {}
BASE = max(64, 1 << (D + 1))                          # 64 for D <= 5: L3's numbers
for k in range(L): hp[c(k)] = BASE * k; hp[y(k)] = BASE * k + 1
def kids(x): return [w for w in adj[x] if w > x and tag[w] is None]
for x in range(N):
    if tag[x] is None or tag[x][0] == 'y':
        for i, w in enumerate(kids(x)): hp[w] = BASE * (hp[x] // BASE) + 2 * (hp[x] % BASE) + i
assert len(set(hp.values())) == N
h = lambda *xs: tuple(hp[x] for x in xs)
# distances ------------------------------------------------------------------------------------------------------------------
def srt(a, b): return (a, b) if hp[a] <= hp[b] else (b, a)
PAIR = sorted({srt(a, s) for a in range(N) for s in SRC})
def isp(a, b): return srt(a, b) in PS
PS = set(PAIR); V = {}
def le(a, b, f):
    a, b = srt(a, b)
    if (a, b, f) not in V: V[a, b, f] = var(('le',) + h(a, b) + (f,), lambda: DG[phi[a]][phi[b]] <= f)
    return V[a, b, f]
for a, b in PAIR:
    d = RD[a][b]
    for f in range(D + 1):
        if f < dmin(d): l = le(a, b, f); C(('DOML',) + h(a, b) + (f,), -l); SAT.add(-l)
        if f >= min(d, D): l = le(a, b, f); C(('DOMH',) + h(a, b) + (f,), l); SAT.add(l)
def below(j, k):                                     # untagged nodes at region distance k below y_j
    r = [y(j)]
    for _ in range(k): r = [w for x in r for w in kids(x)]
    return r
ALIAS = {'P4': 'c4.0:4', 'A4': 'y4.0:4', 'P3': 'y3.0:4', 'B3': 'y3.1:4', 'P2': 'y2.1:4', 'P1': 'y1.2:4', 'B2': 'y2.2:4', 'B1': 'y1.3:4'}
def prop(q, i, e):
    """property token uj.k:f (u = c or y): dist(u_i, z) <= f for one of the nodes z at region distance k below y_(i+ej); returns [(node, node, f)]"""
    q = ALIAS.get(q, q); u, r = q[0], q[1:]; jk, f = r.split(':'); jj, k = map(int, jk.split('.')); f = int(f); a = {'c': c, 'y': y}[u](i)
    return [(a, z, f) for z in below(i + e * jj, k)]
ORDER = [q for q in opt('--order', 'P4,A4,P3').split(',') if q]
if CASE:
    EXC = {}
    for q in (ORDER if CASE == 'none' else ORDER[:ORDER.index(CASE)]):
        for i in range(L):
            for e in (1, -1):
                for a, b, f in prop(q, i, e):          # each pair is excluded on its own, so pairs without a source may be left out
                    if a in SS or b in SS: k_ = srt(a, b); EXC[k_] = max(f, EXC.get(k_, -1))
    for a, b in sorted(EXC):
        f = EXC[a, b]; l = le(a, b, f)
        if l in SAT: sys.exit(f'vacuous case: an exclusion contradicts a region distance, nodes {h(a, b)}')
        if -l not in SAT:
            C(('EXCL',) + h(a, b) if f == 4 else ('ASM',) + h(a, b) + (f, 0), -l)      # both end up in the list neg
            for f1 in range(f + 1): SAT.add(-le(a, b, f1))
    if CASE != 'none':
        AT = tuple(map(int, opt('--at', '0,1').split(','))); P0 = prop(CASE, *AT); assert len(P0) == 2 ** int(ALIAS.get(CASE, CASE).split(':')[0].split('.')[1]), 'root nodes missing'; assert all(isp(a, b) for a, b, f in P0); ls = [le(a, b, f) for a, b, f in P0]; C(('ROOT',), *ls)
        if len(ls) == 1: a, b, f = P0[0]; SAT |= {le(a, b, f1) for f1 in range(f, D + 1)}
ASMS = []                                            # --cube "tok@i,e,+/-" (;-separated): property tok holds / fails for the labelling i, e of C (a plain cube)
for t in filter(None, opt('--cube', '').split(';')):
    q, r = t.split('@'); i, e, sg = r.split(','); ls = [le(a, b, f) for a, b, f in prop(q, int(i), int(e))]
    ASMS += [ls] if sg == '+' else [[-l] for l in ls]
for a, b in PAIR:
    for f in range(D): C(('MON',) + h(a, b) + (f,), -le(a, b, f), le(a, b, f + 1))
for e in range(N):                                   # e fixed, a - b a region edge, all pairs with a source
    for a in range(N):
        if not isp(a, e): continue
        nb = [b for b in adj[a] if isp(b, e)]
        for b in nb:
            for f in range(D): C(('ADJ',) + h(a, b, e) + (f,), -le(a, e, f), le(b, e, f + 1))
            if a < b:
                for f in range(min((g - 2) // 2, D)): C(('FLAT',) + h(a, b, e) + (f,), -le(a, e, f + 1), -le(b, e, f + 1), le(a, e, f), le(b, e, f))
        if len(nb) == 3:
            for f in range(D): C(('NBR',) + h(a, *nb, e) + (f,), -le(a, e, f + 1), le(a, e, 0), *[le(b, e, f) for b in nb])
        for b1, b2 in itertools.combinations(nb, 2):
            for f in range(min((g - 1) // 2, D)): C(('UNIQ',) + h(a, b1, b2, e) + (f,), -le(b1, e, f), -le(b2, e, f), le(a, e, f))
# COMM: #{i : d(a_i, b) <= f} = #{j : d(a, b_j) <= f}, f = floor((g-1)/2) or less (the matrix "distance <= f" is a polynomial in A), a_i, b_j = the neighbours.   m of the first are true -> every 4 - m of the second contain a true one
if '--comm' in A:
    CC = {a for a in SRC if all(w in SS for w in adj[a])}
    todo = [(a, b) for a in SRC if a in CC for b in range(K) if b not in CC or a < b] + [(a, b) for a in SRC for b in SRC if a < b and a not in CC and b not in CC]
    for a0, b0 in todo:
        for f in range(1, (g - 1) // 2 + 1):
            for a, b in ((a0, b0), (b0, a0)):
                for S1 in itertools.combinations(adj[a], 2):
                    for S2 in itertools.combinations(adj[b], 2): C(('COMM2',) + h(a, b) + (f,) + h(*S1, *S2), *[-le(w, b, f) for w in S1], *[le(a, w, f) for w in S2])
                for w in adj[b]: C(('COMM3',) + h(a, b) + (f,) + h(*adj[a], w), *[-le(t, b, f) for t in adj[a]], le(a, w, f))
# GX: an excluded property is absent from EVERY g-cycle C' (not only from the 2g labellings of C): u = c'_0 a source, x = c'_j any inner node, u3, x3 on the short way from u to x, u1 = c'_-1, x1 = c'_(j+1), u2 = y'_0, x2 = y'_j
def gx(q, fam, ext=lambda u: ([], ())):               # clauses: no g-cycle C' with property q and c'_0 = u [or the literals ext(u)[0], with tag parameters ext(u)[1]]
    q = ALIAS.get(q, q); r, f = q[1:].split(':'); j, k_ = map(int, r.split('.')); f = int(f); n0 = ncl
    lv = max(0, (g - 2 * j - 4) // 2 + 1); w = g - j - 2 - lv     # the rest of C' from u1 to x1 has length g - j - 2 = w + lv; w < j + 2 + lv, so it is not the short way
    def low(a, x, m):                                  # nodes m steps behind a, away from x
        r = [(a,)]                                     # as paths a .. z
        for _ in range(m): r = [p + (b,) for p in r for b in adj[p[-1]] if b != (p[-2] if len(p) > 1 else x)] if all(p[-1] < K for p in r) else []
        return r
    for u in SRC:
        e = ext(u)
        if e is None: continue
        e, et = e
        if q == 'c4.0:4' and g == 9:
            for x in range(K):
                if all(isp(t, u) for t in adj[x] + [x]): C((fam + '4',) + h(u, x, *adj[x]) + et, *e, -le(x, u, 4), le(x, u, 3), *[-le(t, u, 4) for t in adj[x]])
            continue
        for u1, u2, u3 in itertools.permutations(adj[u]):
            U = u if q[0] == 'c' else u2
            if not (u1 in SS and U in SS): continue
            for x in range(K):
                for x1, x2, x3 in itertools.permutations(adj[x]):
                    if j >= 2:
                        if not isp(u3, x3): continue
                        base = [-le(u3, x3, j - 2), le(u, x, j - 1)]
                    else:
                        if not (isp(u3, x) and isp(u, x3)): continue
                        base = [-le(u3, x, 0), -le(u, x3, 0)]
                    for p1 in low(x1, x, lv):
                        for p2 in low(x2, x, k_):
                            z1 = p1[-1]; z2 = p2[-1]
                            if f == w and U == u2 and k_ == lv and u1 > u2: continue            # symmetric in the two cycles
                            C((fam, int(q[0] == 'y'), j, k_, f, w, lv) + h(u, u1, u2, u3, x, x3, *p1, *p2) + et, *e, *base, -le(u1, z1, w), -le(U, z2, f))
    return ncl - n0
if '--gx' in A: print('GX', {q: gx(q, 'GX') for q in ((ORDER if CASE == 'none' else ORDER[:ORDER.index(CASE)]) if CASE else [])})
# redundant nodes, pointers ----------------------------------------------------------------------------------------------------
TG = {w: [z for z in range(min(w, K)) if RD[w][z] >= g] for w in range(N)}
CAND = [x for x in range(K) if TG[x]]; CS = set(CAND); LEAF = range(K, N)
red = {x: var(('red',) + h(x), lambda: RP[x] != x) for x in range(K)}
for x in range(K):
    if x not in CS: C(('NORED',) + h(x), -red[x])
P = {}
for w in CAND + list(LEAF):
    for z in TG[w]: P[w, z] = var(('pt',) + h(w, z), lambda: RP[w] == z and (w < K or RP[own[w]] == own[w]))
# blocks of pointers (option --blk d): pb w v = pt w z for some z in the subtree of v, v of depth d
BLK = opt('--blk', 0, int); assert BLK in (0, 3); PB = {}; BL = {}
def anc(z):
    while depth[z] > BLK: z = own[z]
    return z
if BLK:
    for w in CAND + list(LEAF):
        B_ = {}
        for z in TG[w]:
            if depth[z] >= BLK: B_.setdefault(anc(z), []).append(z)
        for v, zs in sorted(B_.items()):
            if len(zs) < 3: continue
            BL[w, v] = zs; PB[w, v] = b = var(('pb',) + h(w, v), lambda: any(tv(P[w, z]) for z in zs))
            C(('PBD',) + h(w, v), -b, *[P[w, z] for z in zs])
            for z in zs: C(('PBU',) + h(w, v, z), -P[w, z], b)
            for s in SRC:
                H_ = max(RD[z][s] for z in zs)
                if H_ <= D - 1: C(('PBH',) + h(w, v, s) + (H_,), -b, le(w, s, H_))
            if w < K: C(('PBR',) + h(w, v), -b, red[w])
            else: C(('PBL',) + h(w, v), -b, -red[own[w]])
def ptl(w):
    vs = [v for (x, v) in BL if x == w]; cov = {z for v in vs for z in BL[w, v]}
    return [PB[w, v] for v in vs] + [P[w, z] for z in TG[w] if z not in cov]
for w in CAND + list(LEAF):
    p = own[w]; ls = ptl(w)
    if w < K:
        C(('PTC',) + h(w), -red[w], *ls)
        for z in TG[w]: C(('RDC',) + h(w, z), -P[w, z], red[w])
    else:
        C(('PTL',) + h(w), red[p], *ls)
        for z in TG[w]: C(('RDL',) + h(w, z, p), -P[w, z], -red[p])
    for z in TG[w]:
        C(('REP',) + h(w, z), -P[w, z], -red[z])
        for s in SRC:
            for f in range(D): C(('CPU',) + h(w, z, s) + (f,), -P[w, z], -le(w, s, f), le(z, s, f)); C(('CPD',) + h(w, z, s) + (f,), -P[w, z], -le(z, s, f), le(w, s, f))
        C(('SEES',) + h(w, z), -P[w, z], red[p], *[P[u, p] for u in adj[z] if (u, p) in P])
    if 'ONE' not in DROP:
        for z1, z2 in itertools.combinations(TG[w], 2): C(('ONE',) + h(w, z1, z2), -P[w, z1], -P[w, z2])
for x in range(K):
    for w1, w2 in itertools.combinations([w for w in adj[x] if own[w] == x], 2):
        for z in TG[w1]:
            if (w1, z) in P and (w2, z) in P: C(('SIB',) + h(x, w1, w2, z), -P[w1, z], -P[w2, z])
# SAME: two nodes with one image are not both representatives (option --same)
if '--same' in A:
    for a, b in PAIR:
        x, z = max(a, b), min(a, b)                    # z earlier in ord
        l0 = le(a, b, 0)
        if a == b or -l0 in SAT or RD[a][b] < g: continue
        assert z < K
        if x < K: C(('SAME',) + h(x, z), -l0, red[x])
        C(('SAMP',) + h(x, z), -l0, red[z], *([red[own[x]]] if x >= K else []), P[x, z])
# counting: cnt s t lo hi j = at least j nodes x in [lo, hi), x not in CONST(s,t), not red, dist(x,s) <= t;   cnt 0 0 lo hi j = at least j red x in [lo, hi)
def block(st, xs, cap, leaf):                        # returns (lo, hi, [o_1 .. o_m])
    B = [0] + xs[1:] + [K]
    def rec(i, n):
        lo, hi = B[i], B[i + n]
        if n == 1: o = [var(('cnt',) + st + (lo, hi, 1), lambda: leaf(xs[i], lo, hi, None))]; leaf(xs[i], lo, hi, o[0]); return lo, hi, o
        k = n // 2; _, mid, a = rec(i, k); _, _, b = rec(i + k, n - k); m = min(len(a) + len(b), cap)
        o = [var(('cnt',) + st + (lo, hi, j + 1), lambda: sum(map(tv, a)) + sum(map(tv, b)) > j) for j in range(m)]
        for j in range(len(a)): C(('WID',) + st + (lo, mid, lo, hi, j + 1), -a[j], o[j])
        for j in range(len(b)): C(('WID',) + st + (mid, hi, lo, hi, j + 1), -b[j], o[j])
        for p in range(len(a)):
            for q in range(len(b)): C(('SUM',) + st + (lo, mid, hi, p + 1, q + 1, min(p + q + 2, cap)), -a[p], -b[q], o[min(p + q + 2, cap) - 1])
        return lo, hi, o
    return rec(0, len(xs))[2]
def lfr(x, lo, hi, v): return RP[x] != x if v is None else C(('LFR',) + h(x) + (lo, hi), -red[x], v)
if len(CAND) > R:
    o = block((0, 0), CAND, R + 1, lfr); C(('TOTR', R + 1), -o[R])     # else TOTR is vacuous
for s in SRC:
    for t in range(1, opt('--tmax', (g - 1) // 2, int) + 1):          # valid for every t <= D (Moore bound)
        cs = [x for x in range(K) if x not in CS and min(RD[x][s], D) <= t]
        xs = [x for x in range(K) if x not in cs and dmin(RD[x][s]) <= t]
        n = 3 * 2 ** t - 1 - len(cs)                 # n more would make 3 * 2^t - 1 vertices within distance t
        if len(xs) < n: continue
        assert n >= 1
        def lfb(x, lo, hi, v): return tv(le(x, s, t)) and RP[x] == x if v is None else C(('LFB',) + h(x, s) + (t, lo, hi), red[x], -le(x, s, t), v)
        o = block((hp[s], t), xs, n, lfb); C(('TOTB', hp[s], t, n), -o[n - 1])
# upper counters over items (x, i), x inner, i = 2, 3, at the position 2 * pos(x) + i - 2;   var nm + (lo, hi, j): at least j items with lo <= position < hi hold;   leaf(x, i, lo, hi, v): the clauses item -> v
def ucount(nm, wid, summ, its, cap, val, leaf):
    P2_ = [2 * x + i - 2 for x, i in its]; B = [0] + P2_[1:] + [2 * K]
    def rec(i, n):
        lo, hi = B[i], B[i + n]
        if n == 1: x, q = its[i]; v = var(nm + (lo, hi, 1), lambda: val(x, q)); leaf(x, q, lo, hi, v); return lo, hi, [v]
        k = n // 2; _, mid, a = rec(i, k); _, _, b = rec(i + k, n - k); m = min(len(a) + len(b), cap)
        o = [var(nm + (lo, hi, j + 1), lambda: sum(map(tv, a)) + sum(map(tv, b)) > j) for j in range(m)]
        for j in range(len(a)): C((wid,) + nm[1:] + (lo, mid, lo, hi, j + 1), -a[j], o[j])
        for j in range(len(b)): C((wid,) + nm[1:] + (mid, hi, lo, hi, j + 1), -b[j], o[j])
        for p in range(len(a)):
            for q in range(len(b)): C((summ,) + nm[1:] + (lo, mid, hi, p + 1, q + 1, min(p + q + 2, cap)), -a[p], -b[q], o[min(p + q + 2, cap) - 1])
        return lo, hi, o
    return rec(0, len(its))[2] if its else []
# EXCESS: for every vertex s:  sum over f = 1..D-1 of (2^(D-f) - 1) * D_f(s) = M - n,  M = 3 * 2^D - 2,  D_f(s) = 2|S_f| - |S_(f+1)| = sum over x with d(x,s) in {f, f+1} of (number of neighbours of x within distance f of s) - 1
# item (x, i) of cx s f: x not red, d(x,s) >= f, at least i neighbours of x within distance f of s
DL = 3 * 2 ** D - 2 - NV; OUTX = {}; FMIN = max(1, (g + 1) // 2 - 1)        # D_f > 0 needs a cycle of length <= 2f + 2
if '--ex' in A:
    for s in SRC:
        lev = {}
        for f in range(D - 1, FMIN - 1, -1):
            its = []
            for x in range(K):
                if x == s or not isp(x, s) or not all(isp(w, s) for w in adj[x]) or le(x, s, f - 1) in SAT or sum(-le(w, s, f) not in SAT for w in adj[x]) < 2: continue
                its += [(x, 2), (x, 3)]
            def leaf(x, i, lo, hi, v):
                for S1 in itertools.combinations(adj[x], i): C(('EXD',) + h(s) + (f,) + h(x) + (i,) + h(*S1) + (lo, hi), red[x], le(x, s, f - 1), *[-le(w, s, f) for w in S1], v)
            lev[f] = OUTX[s, f] = ucount(('cx', hp[s], f), 'XWID', 'XSUM', its, DL // (2 ** (D - f) - 1) + 1, lambda x, i: RP[x] == x and DG[phi[x]][phi[s]] >= f and sum(DG[phi[w]][phi[s]] <= f for w in adj[x]) >= i, leaf)
        def comb(f, tot, ls, ps):                      # minimal combinations of outputs with total weight > M - n
            if tot > DL: yield ls, ps; return
            if f > D - 1: return
            wt = 2 ** (D - f) - 1
            for p in range(len(lev[f]) + 1):
                yield from comb(f + 1, tot + p * wt, ls + ([-lev[f][p - 1]] if p else []), ps + (p,))
                if tot + p * wt > DL: break
        for ls, ps in comb(FMIN, 0, [], ()): ps += (0,) * (D - FMIN - len(ps)); C(('TOTX', hp[s], FMIN) + ps, *ls)
# AMAX: --amax A: among all labelled g-cycles with the case property take one with the largest value of a statistic of c_0.
# g = 9: c9(s) = number of 9-cycles through s = half the number of items of cm s 4: x not red, d(x,s) = 4, at least i neighbours within distance 4 of s;  cm s 5: the same with d(x,s) = 5;  g <= 8: D_3(s) = 24 - |S_4(s)|, counted by cx s 3
AMAX = opt('--amax', ''); OUT9 = {}
if AMAX:
    ALL = AMAX[-1] == '+'; AM = int(AMAX.rstrip('+'))
    if g == 9 and D == 5:
        for s in SRC:
            for lay in ([4, 5] if s == c(0) else [4]):
                its = []
                for x in range(K):
                    if x == s or not isp(x, s) or not all(isp(w, s) for w in adj[x]) or le(x, s, lay - 1) in SAT or (lay == 4 and -le(x, s, 4) in SAT) or (lay == 5 and le(x, s, 4) in SAT): continue
                    if sum(-le(w, s, 4) not in SAT for w in adj[x]) >= 2: its += [(x, 2), (x, 3)]
                def leaf(x, i, lo, hi, v):
                    for S1 in itertools.combinations(adj[x], i): C(('MXD',) + h(s) + (lay,) + h(x) + (i,) + h(*S1) + (lo, hi), red[x], le(x, s, lay - 1), *([-le(x, s, 4)] if lay == 4 else []), *[-le(w, s, 4) for w in S1], v)
                cap = DL - 2 * AM + 1 if lay == 5 else 2 * AM + 1; o = ucount(('cm', hp[s], lay), 'MWID', 'MSUM', its, cap, lambda x, i: RP[x] == x and DG[phi[x]][phi[s]] == lay and sum(DG[phi[w]][phi[s]] <= 4 for w in adj[x]) >= i, leaf)
                if len(o) < cap: continue
                if lay == 5: C(('LOW9', hp[s], cap), -o[-1])
                else: OUT9[s] = -o[-1]
    else:
        assert D == 5 and g in (7, 8) and '--ex' in A; cap = DL - 3 * AM + 1; o = OUTX[c(0), 4]
        if len(o) >= cap: C(('LOW3', hp[c(0)], cap), -o[cap - 1])
        for s in SRC:
            if len(OUTX.get((s, 3), [])) > AM: OUT9[s] = -OUTX[s, 3][AM]
    for s in OUT9:
        if ALL or s == c(0): C(('AMAX', hp[s], AM), OUT9[s])
    if not ALL: print('AMX', gx(CASE or opt('--amaxq', 'P4'), 'AMX', lambda u: ([OUT9[u]], (AM,)) if u in OUT9 else None))
# sibling order: eq x i = the untagged children w1 < w2 of x have the same distance to c_0 .. c_{i-1}; vector of w1 <= vector of w2 ------------------------
for x in range(K):
    if len(kids(x)) != 2: continue
    w1, w2 = kids(x)
    q = [var(('eq',) + h(x) + (i,), lambda: all(DG[phi[w1]][phi[LK[k]]] == DG[phi[w2]][phi[LK[k]]] for k in range(i))) for i in range(len(LK))]
    C(('EQ0',) + h(x), q[0])
    for i in range(len(LK)):
        for f in range(D): C(('LEXA',) + h(x, w1, w2, LK[i]) + (i, f), -q[i], -le(w2, LK[i], f), le(w1, LK[i], f))
        if i < len(LK) - 1:
            for f in range(D): C(('LEXB',) + h(x, w1, w2, LK[i]) + (i, f), -q[i], -le(w2, LK[i], f + 1), le(w1, LK[i], f), q[i + 1])
for ls in ASMS: ncl += 1; TAGS.append(('CUBE',)); fout.write(' '.join(map(str, ls)) + ' 0\n')
inv = {hp[x]: x for x in range(N)}
for t in filter(None, opt('--assume', '').split(',')):       # a:b:f:+  or  a:b:f:-
    a, b, f, sg = t.split(':'); a, b, f = inv[int(a)], inv[int(b)], int(f); assert a in SS or b in SS, 'one node of --assume must be a source'
    l = le(a, b, f) if sg == '+' else -le(a, b, f)
    if GRAPH: assert tv(l), ('assumption false in the graph', t)
    ncl += 1; TAGS.append(('ASM',) + h(*srt(a, b)) + (f, int(sg == '+'))); fout.write(f'{l} 0\n')
hd = f'p cnf {nvar} {ncl}\n'; fout.seek(0); fout.write('c' + ' ' * (62 - len(hd)) + '\n' + hd); fout.close()
if opt('--fams'): open(opt('--fams'), 'w').write(json.dumps(sorted(TAGS.fam, key=TAGS.fam.get)) + '\n' + TAGS.code.decode('latin-1') + '\n')
if TAGS.f: TAGS.f.close()
if '--stat' in A: print(' '.join(f'{k}:{v}' for k, v in sorted(TAGS.cnt.items(), key=lambda t: -t[1])))
if opt('--vars'): open(opt('--vars'), 'w').write('\n'.join(' '.join(map(str, t)) for t in NAME[1:]) + '\n')
if opt('--region'): json.dump(dict(g=g, K=K, order=[hp[x] for x in range(N)], src=[hp[x] for x in SRC], cand=[hp[x] for x in CAND], tg={hp[w]: [hp[z] for z in TG[w]] for w in TG}), open(opt('--region'), 'w'))
print(f"g={g} n={NV} R={R} nodes {N} inner {K} cand {len(CAND)} pointers {len(P)} sources {len(SRC)}; {hd.strip()}")

"""l3tags.py IN OUT [g]: rewrite IN.tags, IN.vars (enc4/enc5: nodes 64 k + m) for lean-upper/CubicRegionDefs.lean: nodes = positions 0..N-1, families in lower case.
The CNF and the LRAT file stay as they are. g (6..10) is read from the first word group of IN's name if not given. Checks that every node argument is a node."""
import sys
from collections import deque
def codes(L, D=5):
    """list of the numbers 64 k + m in the order (depth, c/y first, breadth first); same construction as enc4.py"""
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
    tag = [tag[x] for x in order]; adj = [sorted(new[w] for w in adj[x]) for x in order]; hp = {}
    for x in range(N):
        if tag[x]: hp[x] = 64 * tag[x][1] + (tag[x][0] == 'y')
    for x in range(N):
        if tag[x] is None or tag[x][0] == 'y':
            for i, w in enumerate(w for w in adj[x] if w > x and tag[w] is None): hp[w] = 64 * (hp[x] // 64) + 2 * (hp[x] % 64) + i
    return [hp[x] for x in range(N)]
ND = dict(DOML=2, DOMH=2, EXCL=2, ROOT=0, MON=2, ADJ=3, NBR=5, UNIQ=4, FLAT=3, NORED=1, LFB=2, LFR=1, WID=1, SUM=1, TOTB=1, TOTR=0, PTC=1, PTL=1, RDC=2, RDL=3, REP=2, CPU=3, CPD=3,
          SEES=2, ONE=3, SIB=4, EQ0=1, LEXA=4, LEXB=4)          # the first ND arguments are nodes
VD = dict(le=2, red=1, pt=2, cnt=1, eq=1)
if __name__ == '__main__':
    I, O = sys.argv[1:3]; g = int(sys.argv[3]) if len(sys.argv) > 3 else int(''.join(ch for ch in I.split('/')[-1].split('.')[0].split('_')[0][1:3] if ch.isdigit()) if not I.split('/')[-1].startswith('g9') else 9)
    pos = {h: i for i, h in enumerate(codes(g))}
    def conv(t, k, srt):
        a = [pos[int(x)] for x in t[1:1 + k]]
        if srt and a[0] > a[1]: a[0], a[1] = a[1], a[0]
        return a + t[1 + k:]
    with open(O + '.tags', 'w', newline='\n') as f:
        for l in open(I + '.tags'):
            t = l.split(); f.write(' '.join(map(str, ['ptlf' if t[0] == 'PTL' else t[0].lower()] + conv(t, ND[t[0]], t[0] in ('DOML', 'DOMH', 'EXCL', 'MON')))) + '\n')
    with open(O + '.vars', 'w', newline='\n') as f:
        for l in open(I + '.vars'):
            t = l.split(); f.write(' '.join(map(str, [t[0]] + conv(t, VD[t[0]], t[0] == 'le'))) + '\n')

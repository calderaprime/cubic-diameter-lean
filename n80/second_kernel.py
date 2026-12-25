#!/usr/bin/env python3
"""The whole theorem N(3,5) <= 80 through nanoda, a kernel that is independent of Lean's, in pieces, resumable.

  python3 n80/second_kernel.py [--jobs N] [--assets DIR] [--work DIR]

Run n80/check.py first: this script needs its compiled modules (n80/build/lib). `nanoda_bin` and `leanexport` come with the Lean
toolchain; n80/satnd.cpp and n80/glue.cpp are compiled with g++.

1. top: the theorem and everything it needs (Mathlib included), with the theorem `no_X` of every refutation X as an axiom, exported by
   leanexport and checked by nanoda. (For this export the compiled files of the refutations are replaced by stubs, in DIR/lib only.)
2. every refutation: its part files, compared with the sums as in check.py; satnd writes one stream per part in Lean's export format,
   clauses of earlier parts as axioms; nanoda checks every stream; `glue digest` sees the same bytes, and must count as many constants
   as nanoda says it has checked.
3. `glue check` per refutation: every axiom is one of the three standard ones or was proved by an earlier stream with the same
   statement; equal names have equal contents. Result: DIR/ref/X/reduced, and DIR/ref/X/ok with the sha256 of the texts and of `reduced`.
4. All sums are computed again; `glue check` over all refutations and the top: every `no_X` that the theorem assumes was proved, with the
   same statement and the same definitions.
5. `glue same`: the statement and all its definitions are those of Challenge80.lean (exported on its own, with `sorry` as proof).
To trust: nanoda; glue.cpp (it compares through 128-bit hashes that are not cryptographic: good against mistakes, not against an attacker);
the order of the pieces here; leanexport and `lean` for Challenge80.lean only; your reading of Challenge80.lean.
Not to trust: Lean's kernel, satck2, satnd, leanexport elsewhere, the compiled files.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check
from check import BUILD, HERE, LIB, PART, RM, fsha, mem_mb, nparts, out, say

STAR = 'SatKernel.a SatKernel.b SatKernel.mkA SatKernel.mkB SatKernel.finish Eq.refl Bool.true Nat Not'.split()


class Ref:
    """a refutation: names of its problem and its theorem, from the text of its last part"""
    def __init__(s, m, work):
        s.m, s.case, s.np = m, PART.match(m)[1], int(PART.match(m)[2]) + 1
        s.base, s.dir, s.files, s.left, s.t, s.lock = check.base_of(s.case), os.path.join(work, 'ref', PART.match(m)[1]), None, 0, 0.0, threading.Lock()

    def names(s, last):
        ns = re.search(r'^namespace (\S+)', last, re.M)[1]
        x = re.search(r'^sat_end (\S+) (\S+) \d+', last, re.M)
        s.prob, s.thm = f'{ns}.{x[1]}', f'{ns}.{x[2]}'


def key(files):
    h = hashlib.sha256()
    for f in files:
        with open(f, 'rb') as x:
            h.update(x.read())
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--jobs', type=int, default=max(1, min(os.cpu_count() or 1, (mem_mb() - 2500) // 500)))
    ap.add_argument('--assets')
    ap.add_argument('--url', default=open(os.path.join(HERE, 'RELEASE_URL')).read().strip())
    ap.add_argument('--work', default=os.path.join(BUILD, 'nanoda'))
    ap.add_argument('--theorem', default='n35_le_80')
    ap.add_argument('--module', default='Solution80')
    ap.add_argument('--challenge', default='Challenge80')
    a = ap.parse_args()
    a.keep_assets, a.assets = False, a.assets and os.path.abspath(a.assets)
    os.environ['SKIP_CACHE'] = '1'
    w, e, t0 = os.path.abspath(a.work), check.Env(a), time.time()
    os.makedirs(w + '/ref', exist_ok=True)
    g = check.Graph([a.module] + ([a.challenge] if a.challenge else []))
    lost = [m for m in g.order if not os.path.exists(out(m) + '.olean')]
    if lost:
        sys.exit(f'{len(lost)} modules are not compiled ({lost[0]}, ...): run n80/check.py first')
    for f in ('satnd', 'glue'):
        c, p = os.path.join(HERE, f + '.cpp'), os.path.join(BUILD, f)
        if not (os.path.exists(p) and os.path.exists(p + '.src') and open(p + '.src').read() == fsha(c)):
            subprocess.run(['g++', '-O2', '-std=c++17', '-o', p, c], check=True)
            open(p + '.src', 'w').write(fsha(c))
    satnd, glue, conf, stream = BUILD + '/satnd', BUILD + '/glue', w + '/nanoda.json', w + '/stream.sh'
    with open(conf, 'w') as f:
        json.dump({'use_stdin': True, 'unpermitted_axiom_hard_error': False, 'unsafe_permit_all_axioms': True, 'nat_extension': True,
                   'string_extension': True, 'print_success_message': True}, f)
    with open(stream, 'w') as f:                       # stdin: a stream; $1: digest. Accepts only if nanoda does and has counted every constant
        f.write(f'''#!/bin/bash
set -o pipefail; rm -f "$1"
"{glue}" digest "$1.tmp" 2>"$1.err" | "{e.bin}nanoda_bin" "{conf}" >"$1.log" 2>&1 || {{ tail -3 "$1.err" "$1.log"; exit 1; }}
n=$(sed -n 's/^glue: \\([0-9]*\\) constants$/\\1/p' "$1.err"); m=$(sed -n 's/^Checked \\([0-9]*\\) declarations with no typechecker errors.*/\\1/p' "$1.log")
[ -n "$n" ] && [ "$n" = "$m" ] || {{ echo "constants in the stream: $n, checked: $m"; exit 1; }}
rm -f "$1.err" "$1.log" "$1.tmp.names"; mv "$1.tmp" "$1"
''')
    os.chmod(stream, 0o755)

    def sh(cmd, lib=LIB):
        return e.run(['bash', '-c', 'set -o pipefail; ' + cmd], cmd[:200], lib)
    refs = [Ref(m, w) for m in g.order if PART.match(m)]
    tmp = os.path.join(w, 'tmp')
    shutil.rmtree(tmp, ignore_errors=True)
    # ---- 2., 3.
    lock, tasks, bad, count = threading.Condition(), [], [], [0]

    def finished(r):
        return os.path.exists(r.dir + '/ok') and os.path.exists(r.dir + '/reduced')
    todo = [r for r in refs if not finished(r)]
    say(f'{len(refs)} refutations with {sum(r.np for r in refs)} parts; {len(refs) - len(todo)} refutations checked before; jobs {a.jobs}')
    for r in todo:                                     # satnd reads every part up to the last one of its task: few long tasks
        q = max(6, min(80, -(-r.np // a.jobs)))
        for i in range(0, r.np, q):
            tasks.append((r, i, min(i + q, r.np) - 1))
            r.left += 1
    tasks.sort(key=lambda t: (-t[0].np, t[0].case, t[1]))

    def unpack(r):
        if r.files:
            return
        r.files = check.texts(r.case, a, f'{tmp}/{r.case}')
        r.names(open(r.files[-1]).read())
        r.key = key(r.files)
        os.makedirs(r.dir, exist_ok=True)
        if os.path.exists(r.dir + '/key') and open(r.dir + '/key').read() != r.key:
            for f in os.listdir(r.dir):
                os.remove(f'{r.dir}/{f}')
        open(r.dir + '/key', 'w').write(r.key)
        if not os.path.exists(r.dir + '/pre'):
            fams = sorted({x.strip() for f in r.files for x in re.search(r'^sat_(?:rup|part) \S+ \[(.*?)\] "', open(f).read(5000), re.M)[1].split(',') if x.strip()})
            n = [r.prob + '.inp', r.prob + '.F'] + [f'{r.prob}.fam.{x}' for x in fams] + [f'{r.prob}.d.{k}.{j}' for k in range(1, 9) for j in range(k)] + STAR
            sh(f'leanexport {r.base} -- {" ".join(n)} > "{r.dir}/pre.tmp" && mv "{r.dir}/pre.tmp" "{r.dir}/pre"')

    def work():
        while True:
            with lock:
                while tasks and not bad and mem_mb() < 1500 and count[0]:
                    lock.wait(5)
                if bad or not tasks:
                    return
                r, i, j = tasks.pop(0)
                count[0] += 1
            try:
                t = time.time()
                with r.lock:
                    unpack(r)
                i = next((k for k in range(i, j + 1) if not os.path.exists(f'{r.dir}/dig.{k}')), None)
                if i is not None:
                    sh(f'"{satnd}" -from {i} -to {j} "{r.dir}/pre" "{stream} {r.dir}/dig.{{}}" ' + ' '.join(r.files))
                with lock:
                    r.t += time.time() - t
                    r.left -= 1
                    last = not r.left
                if last:
                    o = sh(f'"{glue}" check -o "{r.dir}/reduced.tmp" {" ".join(f"{r.dir}/dig.{k}" for k in range(r.np))} +{r.thm} = && mv "{r.dir}/reduced.tmp" "{r.dir}/reduced"')
                    open(r.dir + '/ok', 'w').write(f'{r.key}\n{r.t:.1f} s\n{fsha(r.dir + "/reduced")}\n')
                    for k in range(r.np):
                        os.remove(f'{r.dir}/dig.{k}')
                    shutil.rmtree(f'{tmp}/{r.case}', ignore_errors=True)
                    say(f'{r.case}: {r.np} parts; {o.strip()}')
            except Exception as x:
                with lock:
                    bad.append(f'{r.case}: {x}')
            with lock:
                count[0] -= 1
                lock.notify_all()
    th = [threading.Thread(target=work) for _ in range(a.jobs)]
    for t in th:
        t.start()
    for t in th:
        t.join()
    if bad:
        sys.exit('REJECTED: ' + '\n'.join(bad))

    # ---- 4., 5.
    def verify(r):
        d = f'{tmp}/v-{r.case}'
        fs = check.texts(r.case, a, d)
        r.names(open(fs[-1]).read())
        o = open(r.dir + '/ok').read().split('\n')
        good = o[0] == key(fs) and o[2] == fsha(r.dir + '/reduced')
        shutil.rmtree(d, ignore_errors=True)
        return good
    with ThreadPoolExecutor(a.jobs) as ex:
        wrong = [r.case for r, v in zip(refs, ex.map(verify, refs)) if not v]
    if wrong:
        sys.exit(f'other texts than those that were checked: {" ".join(wrong[:20])}')
    say(f'the sha256 sums of the texts of all {len(refs)} refutations, computed again: equal')
    lib = w + '/lib'
    shutil.rmtree(lib, ignore_errors=True)
    for m in g.order:
        os.makedirs(os.path.dirname(out(m, lib)), exist_ok=True)
        if not PART.match(m):
            for x in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean'):
                if os.path.exists(out(m) + x):
                    os.symlink(out(m) + x, out(m, lib) + x)
    with ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(lambda r: e.run([BUILD + '/satck2', '-stub', out(r.m, lib) + '.olean', r.m, r.base, r.prob, r.thm], 'stub ' + r.case, lib), refs))
    top = w + '/top'
    t = time.time()
    sh(f'leanexport {a.module} -- {a.theorem} > "{top}.txt"', lib)
    t1 = time.time()
    sh(f'"{stream}" "{top}.dig" < "{top}.txt"', lib)
    say(f'the part above the refutations: exported in {t1 - t:.0f} s, checked by nanoda in {time.time() - t1:.0f} s')
    names, ax = {0: ''}, set()
    for line in open(top + '.txt'):
        if line.startswith('{"in"'):
            j = json.loads(line)
            q = j.get('str') or j['num']
            p = names[q['pre']]
            names[j['in']] = (p + '.' if p else '') + str(q['str'] if 'str' in q else q['i'])
        elif line.startswith('{"axiom"'):
            ax.add(names[json.loads(line)['axiom']['name']])
    need = [r for r in refs if r.thm in ax]
    more = ax - {r.thm for r in refs} - {'propext', 'Classical.choice', 'Quot.sound'}
    if more:
        sys.exit(f'the theorem depends on other axioms: {sorted(more)}')
    say(f'{len(need)} refutations needed;', sh(f'"{glue}" check {" ".join(r.dir + "/reduced" for r in need)} "{top}.dig" +{a.theorem} ' + ' '.join('+' + r.thm for r in need)).strip())
    if a.challenge:
        sh(f'leanexport {a.challenge} -- {a.theorem} | "{glue}" digest "{w}/challenge.dig" > /dev/null')
        say(f'{a.challenge}.lean:', sh(f'"{glue}" same "{w}/challenge.dig" "{top}.dig" {a.theorem}').strip())
    shutil.rmtree(lib)
    say(f'{a.theorem}: checked by nanoda from the three standard axioms; {time.time() - t0:.0f} s in this run')


if __name__ == '__main__':
    main()

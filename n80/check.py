#!/usr/bin/env python3
"""Check the proof of N(3,5) <= 80 from nothing: one command, resumable, with little disk.

  python3 n80/check.py [--jobs N] [--assets DIR]        the whole theorem
  python3 n80/check.py --only N82_G10 [N82_G7_4 ...]    some refutations only
  python3 n80/check.py --plain N82_G10                  one refutation with ordinary `lean` and `leanchecker`, without satck2
  python3 n80/check.py --list                           the refutations with their sizes

1. `lake exe cache get` fetches Mathlib's compiled files (not with SKIP_CACHE=1 or DEPS_PATH).
2. n80/satck2.lean is compiled to a native program (`lean -c`, `leanc`; Lean's own kernel is linked in).
3. The general theory is compiled with `lean`, module by module in dependency order.
4. Every refutation: its part files (the big ones come from the release of this repository, or from DIR) are compared with the sha256 sums
   in n80/SHA256SUMS and n80/PARTS.txt, their shape is checked (data for one command and nothing else), and satck2 sends every step
   to Lean's kernel. It writes a compiled file with the final statement only. Then the part files are deleted again.
5. The case lists and the theorem are compiled on top, and n80/Check80.lean prints the statement and its axioms.
Safe to interrupt and run again: what is finished is remembered by the hashes of its sources (n80/build/done.txt).

Environment: DEPS_PATH  where Mathlib and its dependencies are compiled (default: `lake env printenv LEAN_PATH`)
             MEM_MB     memory to leave free (default 1000)        DISK_GB  stop below this much free disk (default 5)
"""
import argparse
import gzip
import hashlib
import importlib.util
import os
import re
import resource
import shutil
import subprocess
import sys
import tarfile
import threading
import time
import urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
BUILD = os.path.join(HERE, 'build')
LIB = os.path.join(BUILD, 'lib')
TMP = os.path.join(BUILD, 'tmp')
LOGS = os.path.join(BUILD, 'log')
RD = 'LeapsInBounds/Proofs/Refutations'
RM = 'LeapsInBounds.Proofs.Refutations.'
IMPORT = re.compile(r'^(public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»]+)\s*$', re.M)
PART = re.compile(re.escape(RM) + r'(\w+)\.Part(\d+)$')
STD = '[propext, Classical.choice, Quot.sound]'


def now():
    return time.strftime('%d %H:%M:%SZ', time.gmtime())


def say(*x):
    print(f'[{now()}]', *x, flush=True)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def fsha(f):
    h = hashlib.sha256()
    with open(f, 'rb') as x:
        for b in iter(lambda: x.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def mem_mb():
    try:
        for line in open('/proc/meminfo'):
            if line.startswith('MemAvailable'):
                return int(line.split()[1]) // 1024
    except OSError:
        pass
    return 10 ** 9


def src(m):
    """the source of a module: here, or in the repository around this folder"""
    p = os.path.join(*m.split('.')) + '.lean'
    for d in (HERE, ROOT):
        if os.path.exists(os.path.join(d, p)):
            return os.path.join(d, p)
    return None


def out(m, lib=LIB):
    return os.path.join(lib, *m.split('.'))


# ---- the refutations ------------------------------------------------------------------------------------------------

def parts_table():
    """CASE -> [(sha256, bytes)] for the refutations whose part files are not in git (PARTS.txt)"""
    t = {}
    for line in open(os.path.join(HERE, 'PARTS.txt')):
        if line.startswith('#') or not line.strip():
            continue
        c, k, h, n = line.split()
        if int(k) != len(t.setdefault(c, [])):
            sys.exit(f'PARTS.txt: {c} part {k} out of order')
        t[c].append((h, int(n)))
    return t


def release_table():
    """file of the release -> sha256 (SHA256SUMS)"""
    return {f: h for h, f in (line.split() for line in open(os.path.join(HERE, 'SHA256SUMS')) if line.strip() and line[0] != '#')}


PARTS = parts_table()
RELEASE = release_table()


def shape():
    """the patterns of tools/audit.py: what a file of a refutation may contain"""
    s = importlib.util.spec_from_file_location('audit', os.path.join(ROOT, 'tools', 'audit.py'))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


AUDIT = shape()


def nparts(case):
    if case in PARTS:
        return len(PARTS[case])
    d = os.path.join(ROOT, RD, case)
    n = sorted(int(x[4:-5]) for x in os.listdir(d) if re.fullmatch(r'Part\d+\.lean', x)) if os.path.isdir(d) else []
    if not n or n != list(range(len(n))):
        sys.exit(f'{case}: unknown refutation, or a part is missing')
    return len(n)


def fetch(case, a, to):
    """the release file of a refutation, compared with SHA256SUMS; returns its path and whether to delete it afterwards"""
    f = case + '.tar'
    if f not in RELEASE:
        raise RuntimeError(f'{f} is not in SHA256SUMS')
    if a.assets:
        p, mine = os.path.join(a.assets, f), False
        if not os.path.exists(p):
            raise RuntimeError(f'{p} does not exist')
    else:
        p, mine, url = os.path.join(to, f), True, a.url.rstrip('/') + '/' + f
        for t in range(6):
            try:
                with urllib.request.urlopen(url, timeout=60) as r, open(p, 'wb') as w:
                    shutil.copyfileobj(r, w, 1 << 20)
                if fsha(p) == RELEASE[f]:
                    break
                e = 'wrong sha256'
            except OSError as x:
                e = str(x)
            say(f'{f}: {e}, trying again')
            time.sleep(5 * 2 ** t)
    if fsha(p) != RELEASE[f]:
        raise RuntimeError(f'{p}: its sha256 is not the one in SHA256SUMS')
    return p, mine


def texts(case, a, to):
    """write the part files of a refutation into the folder `to` (those in git are used where they are); returns their paths.
    Every text must have the sha256 of PARTS.txt and the shape of tools/audit.py."""
    if case not in PARTS:
        fs = [os.path.join(ROOT, RD, case, f'Part{k}.lean') for k in range(nparts(case))]
        for f in fs:
            if not AUDIT.PART.fullmatch(open(f, encoding='utf-8', newline='').read()):
                raise RuntimeError(f'{f}: something else than data for the refutation')
        return fs
    os.makedirs(to, exist_ok=True)
    p, mine = fetch(case, a, to)
    fs = []
    with tarfile.open(p) as t:
        for k, (h, n) in enumerate(PARTS[case]):
            m = t.next()
            if m is None or not m.isfile() or m.name != f'{case}/Part{k}.lean.gz':
                raise RuntimeError(f'{p}: expected {case}/Part{k}.lean.gz')
            b = gzip.GzipFile(fileobj=t.extractfile(m)).read(n + 1)
            if len(b) != n or sha(b) != h:
                raise RuntimeError(f'{case} part {k}: its sha256 is not the one in PARTS.txt')
            if not AUDIT.PART.fullmatch(b.decode()):
                raise RuntimeError(f'{case} part {k}: something else than data for the refutation')
            fs.append(os.path.join(to, f'Part{k}.lean'))
            with open(fs[-1], 'wb') as w:
                w.write(b)
        if t.next() is not None:
            raise RuntimeError(f'{p}: more files than expected')
    if mine and not a.keep_assets:
        os.remove(p)
    return fs


# ---- programs -------------------------------------------------------------------------------------------------------

class Env:
    def __init__(s, a):
        if not shutil.which('lean') and os.path.exists(os.path.expanduser('~/.elan/bin/lean')):
            os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH']
        if not shutil.which('lean'):
            sys.exit('`lean` not found: install elan, https://github.com/leanprover/elan')
        deps = os.environ.get('DEPS_PATH')
        if not deps:
            if not os.environ.get('SKIP_CACHE'):
                subprocess.run(['lake', 'exe', 'cache', 'get'], cwd=ROOT, check=True)
            r = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, capture_output=True, text=True, check=True)
            deps = ':'.join(p for p in r.stdout.strip().split(':') if not p.startswith(os.path.join(ROOT, '.lake', 'build')))
        s.deps = deps
        s.root = subprocess.run(['lean', '--print-prefix'], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
        s.bin = s.root + '/bin/'
        s.env = dict(os.environ, LEAN_PATH=LIB + ':' + deps, LEAN_NUM_THREADS='1', LEAN_SYSROOT=s.root, PATH=s.bin + ':' + os.environ['PATH'])

    def run(s, cmd, what, lib=None):
        env = dict(s.env, LEAN_PATH=lib + ':' + s.deps) if lib else s.env
        p = subprocess.run(['bash', '-c', 'ulimit -c 0; ulimit -s unlimited 2>/dev/null; exec "$@"', '-', *cmd], cwd=ROOT, env=env, capture_output=True, text=True)
        if p.returncode:
            raise RuntimeError(f'{what}: exit {p.returncode}\n' + (p.stdout + p.stderr)[-3000:])
        return p.stdout

    def lean(s, m, f=None, lib=LIB):
        o = out(m, lib)
        os.makedirs(os.path.dirname(o), exist_ok=True)
        return s.run([s.bin + 'lean', '-o', o + '.olean', '-i', o + '.ilean', f or src(m)], m, lib)


def satck2(e):
    """compile n80/satck2.lean, unless it is there already"""
    f, p = os.path.join(HERE, 'satck2.lean'), os.path.join(BUILD, 'satck2')
    k = fsha(f)
    if not (os.path.exists(p) and os.path.exists(p + '.src') and open(p + '.src').read() == k):
        say('compiling satck2')
        e.run([e.bin + 'lean', '-c', p + '.c', '-o', p + '.olean', f], 'satck2.lean')
        e.run([e.bin + 'leanc', '-O3', '-DNDEBUG', '-o', p, p + '.c'], 'satck2.c')
        os.remove(p + '.c')
        open(p + '.src', 'w').write(k)
    return p


def refutation(m, e, a, ck):
    """check the refutation whose last part is the module m; writes the compiled file of m with its statement"""
    case, last = PART.match(m)[1], int(PART.match(m)[2])
    if last != nparts(case) - 1:
        raise RuntimeError(f'{m} is imported, but it is not the last part')
    to = os.path.join(TMP, case)
    shutil.rmtree(to, ignore_errors=True)
    try:
        fs = texts(case, a, to)
        os.makedirs(os.path.dirname(out(m)), exist_ok=True)
        o = e.run([ck, '-o', out(m) + '.olean', m, base_of(case), *fs], m)
    finally:
        shutil.rmtree(to, ignore_errors=True)
    lines = o.strip().split('\n')
    if ': accepted; ' not in lines[-2] or lines[-1] != 'axioms: ' + STD:
        raise RuntimeError(f'{m}: unexpected output of satck2\n' + o[-2000:])
    os.makedirs(LOGS, exist_ok=True)
    with open(os.path.join(LOGS, case + '.txt'), 'w') as f:
        f.write(o)
    return lines[-2]


def base_of(case):
    """the module with the clause set: the public import of part 0"""
    if case in PARTS:
        return RM + case + '.Base'
    with open(os.path.join(ROOT, RD, case, 'Part0.lean'), encoding='utf-8') as f:
        return [x for p, x in IMPORT.findall(f.read(3000)) if p][0]


# ---- the order of work ----------------------------------------------------------------------------------------------

class Graph:
    def __init__(s, targets):
        s.deps, s.order, seen, stack = {}, [], set(), [(t, False) for t in targets]
        own = fsha(os.path.join(HERE, 'satck2.lean'))
        while stack:
            m, done = stack.pop()
            if done:
                s.order.append(m)
                continue
            if m in seen:
                continue
            seen.add(m)
            if PART.match(m):
                s.deps[m] = [base_of(PART.match(m)[1])]
            else:
                if not src(m):
                    sys.exit(f'missing module: {m}')
                with open(src(m), encoding='utf-8') as f:
                    s.deps[m] = [x for _, x in IMPORT.findall(f.read(300000)) if x.startswith('LeapsInBounds.') or src(x)]
            stack.append((m, True))
            stack += [(x, False) for x in s.deps[m] if x not in seen]
        s.key = {}
        for m in s.order:
            c = PART.match(m)
            if c and c[1] in PARTS:
                k = own + ' '.join(h for h, _ in PARTS[c[1]])
            elif c:
                k = own + ' '.join(fsha(os.path.join(ROOT, RD, c[1], f'Part{i}.lean')) for i in range(nparts(c[1])))
            else:
                k = fsha(src(m))
            s.key[m] = sha((k + ' ' + ' '.join(s.key[x] for x in s.deps[m])).encode())

    def need(s, m):
        """memory for the job, in MB (measured: 340 MB for 82 parts, 740 MB for 279)"""
        return 250 + 2 * nparts(PART.match(m)[1]) if PART.match(m) else 900


def check_shapes(cases):
    """Base.lean and Main.lean of the refutations: imports, the clause set, `theorem ref_.. := no_..`, nothing else"""
    for c in cases:
        for f in ('Base', 'Main', 'Refutation'):
            p = src(RM + c + '.' + f)
            if p:
                code = AUDIT.COMMENT.sub('', open(p, encoding='utf-8').read())
                lines = [x.rstrip() for x in code.split('\n') if x.strip() and not x[0].isspace()]
                if AUDIT.FORBIDDEN.search(code) or not all(AUDIT.START.match(x) for x in lines):
                    sys.exit(f'{p}: something else than a clause set')


def build(targets, e, a):
    g, state = Graph(targets), os.path.join(BUILD, 'done.txt')
    os.makedirs(LIB, exist_ok=True)
    done = {m for m, k in (x.split() for x in (open(state) if os.path.exists(state) else [])) if g.key.get(m) == k and os.path.exists(out(m) + '.olean')}
    for m in g.order:                                  # on top of something that has to be done again: again
        if m in done and not all(x in done for x in g.deps[m]):
            done.discard(m)
    refs = [m for m in g.order if PART.match(m)]
    check_shapes({PART.match(m)[1] for m in refs})
    say(f'{len(g.order) - len(refs)} modules and {len(refs)} refutations ({sum(nparts(PART.match(m)[1]) for m in refs)} parts), '
        f'{len([m for m in g.order if m in done])} of them done before; jobs {a.jobs}')
    ck = satck2(e) if any(m not in done for m in refs) else None
    if os.path.isdir(TMP):
        shutil.rmtree(TMP)
    users = {m: [] for m in g.order}
    for m in g.order:
        for x in g.deps[m]:
            users[x].append(m)
    wait = {m: sum(x not in done for x in g.deps[m]) for m in g.order if m not in done}
    ready, running, failed = [m for m in wait if not wait[m]], {}, []
    lock, reserve, low = threading.Condition(), int(os.environ.get('MEM_MB', '1000')), [mem_mb(), shutil.disk_usage(BUILD).free / 2 ** 30]
    room, disk = mem_mb() - reserve, float(os.environ.get('DISK_GB', '5'))
    ndone, nmod = [sum(1 for m in refs if m in done)], [0, sum(1 for m in wait if not PART.match(m))]

    def worker():
        while True:
            with lock:
                while True:
                    if failed or not wait:
                        return
                    free = shutil.disk_usage(BUILD).free / 2 ** 30
                    low[0], low[1] = min(low[0], mem_mb()), min(low[1], free)
                    if free < disk:
                        failed.append(f'only {free:.1f} GB of disk left')
                        lock.notify_all()
                        return
                    fit = [m for m in ready if not running or sum(running.values()) + g.need(m) <= room and mem_mb() >= g.need(m) + reserve]
                    if fit:                            # the general theory first, then the longest refutations
                        m = max(fit, key=lambda m: (not PART.match(m) and '.Refutations.' not in m, nparts(PART.match(m)[1]) if PART.match(m) else 1000))
                        break
                    lock.wait(3)
                ready.remove(m)
                running[m] = g.need(m)
            t = time.time()
            try:
                r = refutation(m, e, a, ck) if PART.match(m) else e.lean(m)
            except Exception as x:
                with lock:
                    failed.append(str(x))
                    lock.notify_all()
                return
            with lock:
                del running[m], wait[m]
                with open(state, 'a') as f:
                    f.write(f'{m} {g.key[m]}\n')
                for x in users[m]:
                    if x in wait:
                        wait[x] -= 1
                        if not wait[x]:
                            ready.append(x)
                if PART.match(m):
                    ndone[0] += 1
                    say(f'{PART.match(m)[1]}: {r.split(": ", 1)[1].split(" variables")[0]} variables; {time.time() - t:.0f} s ({ndone[0]} of {len(refs)} refutations)')
                else:
                    nmod[0] += 1
                    if nmod[0] % 20 == 0 or nmod[0] == nmod[1]:
                        say(f'{nmod[0]} of {nmod[1]} modules compiled')
                lock.notify_all()
    th = [threading.Thread(target=worker) for _ in range(a.jobs)]
    for t in th:
        t.start()
    for t in th:
        t.join()
    if failed:
        sys.exit(f'[{now()}] STOPPED: ' + '\n'.join(failed))
    if not refs:
        return say(f'{len(g.order)} modules compiled')
    h = [re.search(r': accepted; (\d+) lemmas, (\d+) hints', open(os.path.join(LOGS, PART.match(m)[1] + '.txt')).read()) for m in refs]
    say(f'all done: {len(g.order) - len(refs)} modules, {len(refs)} refutations with {sum(int(x[1]) for x in h)} lemmas and {sum(int(x[2]) for x in h)} hints. '
        f'In this run: lowest available memory {low[0]} MB, lowest free disk {low[1]:.0f} GB, largest process {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024} MB (with mapped files)')


def axioms(e, names, imports):
    """what `#print axioms` says about the theorems"""
    f = os.path.join(BUILD, 'axioms.lean')
    with open(f, 'w') as w:
        w.write('module\n' + ''.join(f'public import {m}\n' for m in imports) + ''.join(f'#print axioms {n}\n' for n in names))
    o = e.run([e.bin + 'lean', f], 'axioms')
    print(o.strip(), flush=True)
    for n in names:
        if f"'{n}' depends on axioms: {STD}" not in o.split('\n'):
            sys.exit(f'{n}: other axioms than the three standard ones')


def statement(f):
    s = open(os.path.join(HERE, f), encoding='utf-8').read()
    return re.search(r'theorem n35_le_80 : (.*?) :=', s, re.S)[1].split()


def plain(case, e, a):
    """one refutation with `lean` alone (sat_rup is an ordinary command of SatKernelRup.lean) and `leanchecker`, in a library of its own"""
    lib, m = os.path.join(BUILD, 'plain'), RM + case
    build([base_of(case)] + [x for x in Graph([m + '.Main']).order if not x.startswith(RM)] + ['LeapsInBounds.Proofs.SatKernelRup'], e, a)
    shutil.rmtree(lib, ignore_errors=True)
    for d, _, fs in os.walk(LIB):
        if 'Refutations' in d.split(os.sep) and not d.startswith(out(base_of(case)).rsplit(os.sep, 1)[0]):
            continue
        for f in fs:
            if not re.match(r'(Part\d+|Main)\.', f):
                t = os.path.join(lib, os.path.relpath(os.path.join(d, f), LIB))
                os.makedirs(os.path.dirname(t), exist_ok=True)
                os.symlink(os.path.join(d, f), t)
    to = os.path.join(TMP, 'plain-' + case)
    shutil.rmtree(to, ignore_errors=True)
    for k, f in enumerate(texts(case, a, to)):
        t = time.time()
        e.lean(f'{m}.Part{k}', f, lib)
        e.run([e.bin + 'leanchecker', f'{m}.Part{k}'], f'leanchecker {m}.Part{k}', lib)
        say(f'{case} part {k}: compiled by lean, replayed by leanchecker, {time.time() - t:.0f} s')
    e.lean(m + '.Main', None, lib)
    s = open(src(m + '.Main'), encoding='utf-8').read()
    n = re.search(r'^theorem (ref_\w+) :', s, re.M)[1]
    f = os.path.join(BUILD, 'plain.lean')
    open(f, 'w').write(f'module\npublic import {m}.Main\n#print axioms LeapsInBounds.Proofs.CubicRegion.{n}\n')
    o = e.run([e.bin + 'lean', f], 'axioms', lib)
    print(o.strip())
    if f"depends on axioms: {STD}" not in o:
        sys.exit('other axioms than the three standard ones')
    shutil.rmtree(to, ignore_errors=True)
    shutil.rmtree(lib)
    say(f'{case}: every part compiled by lean and replayed by leanchecker; Main.lean compiled on top')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--jobs', type=int, default=max(1, min(os.cpu_count() or 1, (mem_mb() - 1000) // 700)))
    ap.add_argument('--assets', help='folder with the files of the release (default: download each file when it is needed)')
    ap.add_argument('--url', default=open(os.path.join(HERE, 'RELEASE_URL')).read().strip())
    ap.add_argument('--keep-assets', action='store_true', help='keep downloaded files with --only or --plain (n80/build/tmp)')
    ap.add_argument('--only', nargs='+', metavar='CASE')
    ap.add_argument('--plain', metavar='CASE')
    ap.add_argument('--modules', nargs='+', metavar='MODULE', help='compile these modules and what they need, e.g. LeapsInBounds.Proofs.CubicRegionNinety')
    ap.add_argument('--list', action='store_true')
    a = ap.parse_args()
    if a.assets:
        a.assets = os.path.abspath(a.assets)
    if a.list:
        for c in sorted(PARTS, key=lambda c: [int(x) if x.isdigit() else x for x in re.split(r'(\d+)', c)]):
            print(f'{c:14} {len(PARTS[c]):4} parts {sum(n for _, n in PARTS[c]) / 1e6:8.1f} MB of text')
        return
    os.makedirs(BUILD, exist_ok=True)
    e = Env(a)
    git = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    say(f'commit {git or "unknown"}; {subprocess.run([e.bin + "lean", "--version"], capture_output=True, text=True).stdout.strip()}; {os.cpu_count()} threads')
    if a.plain:
        return plain(a.plain, e, a)
    if a.modules:
        return build(a.modules, e, a)
    if a.only:
        for c in a.only:
            nparts(c)
        build([RM + c + ('.Main' if src(RM + c + '.Main') else '.Refutation') for c in a.only], e, a)
        ns = {}
        for c in a.only:
            s = src(RM + c + '.Main')
            if s:
                ns['LeapsInBounds.Proofs.CubicRegion.' + re.search(r'^theorem (ref_\w+) :', open(s, encoding='utf-8').read(), re.M)[1]] = RM + c + '.Main'
        return axioms(e, list(ns), list(ns.values()))
    if statement('Challenge80.lean') != statement('Solution80.lean'):
        sys.exit('Challenge80.lean and Solution80.lean have different statements')
    build(['Solution80', 'Challenge80', 'LeapsInBounds.Statements.DegreeDiameter'], e, a)
    o = e.run([e.bin + 'lean', os.path.join(HERE, 'Check80.lean')], 'Check80.lean')
    print(o.strip(), flush=True)
    if f"'n35_le_80' depends on axioms: {STD}" not in o.split('\n'):
        sys.exit('Check80.lean did not print the expected axioms')
    say('N(3,5) <= 80: checked. The statement is the one in n80/Challenge80.lean')


if __name__ == '__main__':
    main()

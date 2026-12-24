#!/usr/bin/env python3
"""Build (and optionally replay) the whole proof with little disk and bounded memory.

  python3 tools/build.py [--jobs N] [--replay] [--keep] [TARGET ...]        (default targets: all of the repository)

`lake build` also works, but keeps every compiled file: about 70 GB. This builder calls `lean` itself, one module per job, in
dependency order, and deletes the compiled parts of a refutation as soon as nothing more needs them:
* a part's `.olean.private` (its proofs, the bulk) right after it is compiled: later modules are compiled with a `--setup`
  file that lists only the public `.olean`, which is all that the statements of a part need;
* with --replay: every module is also replayed through the kernel, by `leanchecker` (which reads the private files of
  the imports) or, for the few modules above the refutations, by tools/replay.lean; a refutation's files are deleted
  when all modules that load it are built and replayed; before a module above the refutations is replayed, the public
  statements of everything it loads are compared with the replayed declarations (tools/compare.lean);
* --keep: delete nothing (for `lake comparator`, `leanchecker` later, or an editor).
Safe to interrupt and run again: finished modules are remembered (by the hash of their sources).

Environment: DEPS_PATH  where Mathlib and its dependencies are compiled (default: `lake env printenv LEAN_PATH`)
             MEM_MB     start another job only if this much memory is available (default 1500)
             DISK_PATH, DISK_GB   stop starting jobs below this free space on this file system (default: here, 3)
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean')
TARGETS = ['Solution', 'Challenge', 'Check', 'SolutionSmall', 'ChallengeSmall']
AXIOMS = [f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" for t in ('n35_le_84', 'n36_le_182')]
IMPORT = re.compile(r'^(public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»]+)\s*$', re.M)
PART = re.compile(r'\.Refutations\.\w+\.Part\d+$')
EXTS = ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']


def src(m):
    return os.path.join(ROOT, *m.split('.')) + '.lean'


def base(m):
    return os.path.join(OUT, *m.split('.'))


def now():
    return time.strftime('%H:%M:%SZ', time.gmtime())


def mem_mb():
    try:
        for line in open('/proc/meminfo'):
            if line.startswith('MemAvailable'):
                return int(line.split()[1]) // 1024
    except OSError:
        pass
    return 10 ** 9


def repository_modules():
    """every .lean file of the repository (as committed, if this is a git clone), without n80/, which has its own check"""
    r = subprocess.run(['git', 'ls-files', '*.lean'], cwd=ROOT, capture_output=True, text=True)
    files = r.stdout.split() if r.returncode == 0 and r.stdout else [
        os.path.relpath(os.path.join(d, f), ROOT) for d, _, fs in os.walk(ROOT) for f in fs
        if f.endswith('.lean') and '.lake' not in d]
    return [f[:-5].replace(os.sep, '.').replace('/', '.') for f in files if not f.replace(os.sep, '/').startswith(('tools/', 'n80/'))]


class Graph:
    def __init__(s, targets):
        s.pub, s.priv, order, seen = {}, {}, [], set()
        stack = [(t, False) for t in targets]
        while stack:
            m, done = stack.pop()
            if done:
                order.append(m)
                continue
            if m in seen:
                continue
            seen.add(m)
            with open(src(m), encoding='utf-8') as f:
                head = f.read(300000)
            imps = [(bool(p), x) for p, x in IMPORT.findall(head) if x.startswith('LeapsInBounds.') or os.path.exists(src(x))]
            for _, x in imps:
                if not os.path.exists(src(x)):
                    sys.exit(f'{m} imports {x}, which is not in this repository')
            s.pub[m] = [x for p, x in imps if p]
            s.priv[m] = [x for p, x in imps if not p]
            stack.append((m, True))
            stack += [(x, False) for _, x in imps if x not in seen]
        s.order = order
        s.deps = {m: s.pub[m] + s.priv[m] for m in order}
        # exported[m]: what importing m loads (m and its public imports, transitively)
        exported = {}
        for m in order:
            e = {m}
            for x in s.pub[m]:
                e |= exported[x]
            exported[m] = frozenset(e)
        s.load = {m: frozenset().union(*(exported[x] for x in s.deps[m])) for m in order}
        s.users = {m: set() for m in order}
        for m in order:
            for x in s.load[m]:
                s.users[x].add(m)
        # modules above the refutations: not one of them, but they import a part somewhere down (also privately)
        has = {}
        for m in order:
            has[m] = bool(PART.search(m)) or any(has[x] for x in s.deps[m])
        s.above = {m for m in order if has[m] and '.Refutations.' not in m}
        s.key = {}
        for m in order:
            h = hashlib.sha256()
            with open(src(m), 'rb') as f:
                h.update(f.read())
            for x in s.deps[m]:
                h.update(s.key[x].encode())
            s.key[m] = h.hexdigest()


def remove(m, exts):
    for e in exts:
        try:
            os.remove(base(m) + e)
        except OSError:
            pass


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('targets', nargs='*', default=TARGETS)
    ap.add_argument('--jobs', type=int, default=max(1, min(8, (mem_mb() - 1000) // 1200)))
    ap.add_argument('--replay', action='store_true')
    ap.add_argument('--keep', action='store_true')
    a = ap.parse_args()
    deps_path = os.environ.get('DEPS_PATH')
    if not deps_path:
        r = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, capture_output=True, text=True, check=True)
        deps_path = ':'.join(p for p in r.stdout.strip().split(':') if not p.startswith(os.path.join(ROOT, '.lake', 'build')))
    env = dict(os.environ, LEAN_PATH=OUT + ':' + deps_path, LEAN_NUM_THREADS='1')
    bindir = subprocess.run(['lean', '--print-prefix'], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip() + '/bin/'
    min_mem = int(os.environ.get('MEM_MB', '1500'))
    disk_path, disk_gb = os.environ.get('DISK_PATH', ROOT), float(os.environ.get('DISK_GB', '3'))
    g = Graph(a.targets)
    state = os.path.join(ROOT, '.lake', 'build', 'done' + ('-replay' if a.replay else '') + '.txt')
    os.makedirs(OUT, exist_ok=True)
    done = set()
    if os.path.exists(state):
        for line in open(state):
            m, k = line.split()
            if g.key.get(m) == k:
                done.add(m)
    total, t0 = len(g.order), time.time()
    lock = threading.Condition()
    running, failed = set(), []
    stats = {'built': 0, 'mem': 10 ** 9, 'disk': 10 ** 9}
    print(f'[{now()}] {total} modules, {len(done)} done, jobs {a.jobs}, replay {a.replay}'
          + (f' (leanchecker: {total - len(g.above)}, tools/replay.lean: {len(g.above)})' if a.replay else ''), flush=True)

    def lean(cmd, m):
        p = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
        if p.returncode:
            raise RuntimeError(f'{os.path.basename(cmd[0])} {m} exit {p.returncode}\n' + (p.stdout + p.stderr)[-3000:])
        return p.stdout

    # The modules above the refutations are replayed on top of the public statements of the modules they load, so each
    # of those is compared with what was replayed (its private declarations), before anything can be deleted.
    loaded = set()
    for m in g.above:
        loaded |= g.load[m] | {m}
    compared_file = os.path.join(ROOT, '.lake', 'build', 'compared.txt')
    compared = set()
    if os.path.exists(compared_file):
        for line in open(compared_file):
            m, k = line.split()
            if g.key.get(m) == k:
                compared.add(m)

    if a.replay:  # a module above the refutations counts as replayed only with the comparison
        done -= {m for m in done & g.above if not (g.load[m] | {m}) <= compared}
    # What a module still to be built will read must be there (a run for part of the modules may have deleted it):
    # leanchecker reads the private files of everything below, compiling and replay.lean the public files of the load.
    full = {}
    for m in g.order:
        full[m] = frozenset(g.deps[m]).union(*(full[x] for x in g.deps[m]))

    def gone(x, ext):
        return x in done and not os.path.exists(base(x) + ext)
    changed = True
    while changed:
        changed = False
        for m in reversed(g.order):
            if m in done:
                continue
            if a.replay and m not in g.above:
                lost = [x for x in full[m] if gone(x, '.olean.private')]
            else:
                lost = [x for x in g.load[m] if gone(x, '.olean')]
                if a.replay:
                    lost += [x for x in g.load[m] - compared if gone(x, '.olean.private')]
            if lost:
                done.difference_update(lost)
                changed = True

    def compare(mods, why):
        if not mods:
            return
        with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
            f.write('\n'.join(mods) + '\n')
        try:
            out = lean([bindir + 'lean', '--run', 'tools/compare.lean', '@' + f.name], why)
        finally:
            os.remove(f.name)
        last = out.strip().split('\n')[-1]
        if not last.startswith(f'compared {len(mods)} modules, 0 failures'):
            raise RuntimeError(f'compare {why}: unexpected result: {out[-3000:]}')
        print(f'[{now()}] {why}: {last}', flush=True)
        with lock:
            compared.update(mods)
            with open(compared_file, 'a') as f:
                f.writelines(f'{m} {g.key[m]}\n' for m in mods)

    # height: length of the longest chain of modules that waits for m
    height = {}
    for m in reversed(g.order):
        height[m] = 1 + max((height[u] for u in g.users[m]), default=0)
    waiting = {m: sum(x not in done for x in g.deps[m]) for m in g.order if m not in done}
    rdeps = {m: [] for m in g.order}
    for m in g.order:
        for x in g.deps[m]:
            rdeps[x].append(m)
    ready = [m for m in waiting if waiting[m] == 0]
    started = {m: any(PART.search(x) for x in g.load[m]) for m in g.order}
    def build(m):
        os.makedirs(os.path.dirname(base(m)), exist_ok=True)
        cmd = [bindir + 'lean', '-o', base(m) + '.olean', '-i', base(m) + '.ilean']
        setup = None
        pruned = [x for x in g.load[m] if PART.search(x)]
        if pruned and not a.keep:  # compiling needs only the public files of the parts; leanchecker reads the private ones
            arts = {x: [[base(x) + '.olean'], [base(x) + e for e in ('.ir.sig', '.ir') if os.path.exists(base(x) + e)]] for x in pruned}
            setup = base(m) + '.setup.json'
            with open(setup, 'w') as f:
                json.dump({'name': m, 'isModule': True, 'importArts': arts, 'dynlibs': [], 'plugins': [], 'options': {}}, f)
            cmd.append('--setup=' + setup)
        try:
            lean(cmd + [os.path.relpath(src(m), ROOT)], m)
        finally:
            if setup:
                os.remove(setup)
        if a.replay:
            if m in g.above:
                compare(sorted((g.load[m] | {m}) - compared), m.split('.')[-1])
            # leanchecker loads every private import all the way down, which above the refutations means all of them
            # at once (some 65 GB): those few modules are replayed by tools/replay.lean, the same kernel replay
            lean([bindir + 'lean', '--run', 'tools/replay.lean', m] if m in g.above else [bindir + 'leanchecker', m], m)
        elif PART.search(m) and not a.keep:
            remove(m, ['.olean.private', '.olean.server', '.ilean'])

    def worker():
        while True:
            with lock:
                while True:
                    if failed or (not ready and not running):
                        lock.notify_all()
                        return
                    free = shutil.disk_usage(disk_path).free / 2 ** 30
                    stats['disk'] = min(stats['disk'], free)
                    if free < disk_gb:
                        failed.append(f'only {free:.1f} GB free on {disk_path}')
                        lock.notify_all()
                        return
                    avail = mem_mb()
                    stats['mem'] = min(stats['mem'], avail)
                    if ready and (not running or avail >= min_mem):
                        break
                    lock.wait(3)
                # the general theory first (every refutation needs it to be finished off), then what is started (its
                # files can then be deleted), then the longest chain
                m = max(ready, key=lambda x: ('.Refutations.' not in x, started[x], height[x]))
                ready.remove(m)
                running.add(m)
            try:
                build(m)
            except Exception as e:  # report and stop scheduling
                with lock:
                    failed.append(str(e))
                    running.discard(m)
                    lock.notify_all()
                return
            with lock:
                running.discard(m)
                done.add(m)
                with open(state, 'a') as f:
                    f.write(f'{m} {g.key[m]}\n')
                stats['built'] += 1
                for x in rdeps[m]:
                    if x in waiting:
                        waiting[x] -= 1
                        if waiting[x] == 0:
                            ready.append(x)
                if not a.keep:
                    for x in g.load[m]:
                        if PART.search(x) and g.users[x] <= done:
                            remove(x, EXTS)
                if stats['built'] % 50 == 0 or len(done) == total:
                    print(f'[{now()}] {len(done)}/{total}, running {len(running)}, lowest memory {stats["mem"]} MB, '
                          f'lowest free disk {stats["disk"]:.1f} GB', flush=True)
                lock.notify_all()
            time.sleep(0.5)

    threads = [threading.Thread(target=worker) for _ in range(a.jobs)]
    for t in threads:
        t.start()
        time.sleep(1)
    for t in threads:
        t.join()
    if failed or len(done) != total:
        sys.exit(f'[{now()}] stopped with {len(done)}/{total} modules built: ' + '\n'.join(failed))
    if a.replay:
        compare(sorted(loaded - compared), 'the rest')
        if not loaded <= compared:
            sys.exit(f'only {len(loaded & compared)} of {len(loaded)} modules were compared')
        print(f'[{now()}] replayed by leanchecker: {total - len(g.above)} modules, by tools/replay.lean: {len(g.above)}; public statements '
              f'compared with the replayed declarations: {len(loaded & compared)} of the {len(loaded)} modules those {len(g.above)} load', flush=True)
    if a.targets == TARGETS:
        missing = sorted(set(repository_modules()) - done)
        if missing:
            sys.exit(f'{len(missing)} modules of the repository were not built: {missing[:10]}')
        out = os.path.join(ROOT, '.lake', 'build', 'check.olean')
        p = subprocess.run([bindir + 'lean', '-o', os.path.join(ROOT, '.lake', 'build', 'check.olean'), 'Check.lean'], cwd=ROOT, env=env, capture_output=True, text=True)
        print(p.stdout.strip(), flush=True)
        lines = p.stdout.split('\n')
        if p.returncode or not all(x in lines for x in AXIOMS):
            sys.exit('Check.lean did not print the expected axiom lines')
        print(f'[{now()}] complete: {total} modules = every .lean file of the repository; both theorems use only the three standard axioms')
    print(f'[{now()}] all {total} modules built{" and replayed" if a.replay else ""} in {time.time() - t0:.0f} s (this run)', flush=True)


if __name__ == '__main__':
    main()

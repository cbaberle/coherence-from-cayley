#!/usr/bin/env python3
"""Check the whole development in parallel.

    python3 src/tools/check_all.py [--agda agda] [--memory GB] [--jobs N]

Runs one Agda process per module, in dependency order, and lets as many run
side by side as the memory budget allows.  The expected time and memory of
each module are read from check_costs.tsv, next to this script (measured on
an earlier run); modules it does not list count as 4 GB.

What has been checked is recorded in .check/ next to the sources: a second
run repeats only the modules that have changed, or that import, directly or
not, one that has.  Logs, times, and peak memory are kept there too.
Exit status 0 means that every module was checked.
"""
import argparse, collections, hashlib, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument('--src', default=os.path.dirname(HERE), help='directory with EverythingMeta.agda')
ap.add_argument('--root', default='EverythingMeta', help='check this module and what it imports')
ap.add_argument('--agda', default='agda')
ap.add_argument('--memory', type=float, help='memory budget in GB (default: 3/4 of the machine)')
ap.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 2) - 2))
ap.add_argument('--hold', default='', help='comma-separated modules to leave out, with all that import them')
ap.add_argument('--costs', default=os.path.join(HERE, 'check_costs.tsv'))
A = ap.parse_args()
SRC = os.path.abspath(A.src); STATE = os.path.join(SRC, '.check'); LOGS = os.path.join(STATE, 'log')
os.makedirs(LOGS, exist_ok=True)
AGDA = shutil.which(os.path.expanduser(A.agda)) or sys.exit(f'{A.agda}: not found')
if A.memory is None: A.memory = os.sysconf('SC_PAGE_SIZE') * os.sysconf('SC_PHYS_PAGES') / 2**30 * .75

path = lambda m: os.path.join(SRC, *m.split('.')) + '.agda'
version = subprocess.run([AGDA, '--version'], capture_output=True, text=True).stdout.split('\n')[0]
def interface(m):
    """Where Agda keeps what it has checked: with a library file, in _build next to that file."""
    d = SRC
    while d != os.path.dirname(d):
        if any(f.endswith('.agda-lib') for f in os.listdir(d)):
            return os.path.join(d, '_build', version.split()[-1], 'agda', os.path.relpath(path(m), d)) + 'i'
        d = os.path.dirname(d)
    return path(m) + 'i'
def source(m):
    """The bytes of a module, and the modules of the development it imports."""
    b = open(path(m), 'rb').read(); s = b.decode('utf8'); out = []; depth = pos = 0
    for t in re.finditer(r'\{-|-\}', s):
        if not depth: out.append(s[pos:t.start()])
        depth = depth + 1 if t.group() == '{-' else max(0, depth - 1); pos = t.end()
    if not depth: out.append(s[pos:])
    code = re.sub(r'(^|(?<=\s))--.*', '', ''.join(out), flags=re.M)
    names = set(re.findall(r'(?<!\S)import\s+([^\s;()]+)', code))
    return b, {n for n in names if not n.startswith('Agda.')}

deps, text, todo = {}, {}, [A.root]
while todo:
    m = todo.pop()
    if m not in deps: text[m], deps[m] = source(m); todo += deps[m]
held = set(filter(None, A.hold.split(',')))
order = []                                              # imports before importers
sys.setrecursionlimit(20000)
def visit(m, path_=()):
    if m in seen: return
    seen.add(m)
    for d in sorted(deps[m]): visit(d)
    order.append(m)
seen = set(); visit(A.root)
for m in order:
    if deps[m] & held: held.add(m)
key = {}
for m in order:
    h = hashlib.sha256(version.encode() + text[m])
    for d in sorted(deps[m]): h.update(key[d].encode())
    key[m] = h.hexdigest()

cost = {}                                               # module -> (seconds, GB)
def read(f, col):
    if os.path.exists(f):
        for l in open(f, encoding='utf8'):
            w = l.rstrip('\n').split('\t')
            if len(w) > col + 1 and w[0] in deps: cost[w[0]] = (float(w[col]), float(w[col + 1]))
read(A.costs, 1)
done, record = set(), os.path.join(STATE, 'done.tsv')
if os.path.exists(record):
    for l in open(record, encoding='utf8'):
        m, k, sec, gb = l.rstrip('\n').split('\t')
        if m in deps: cost[m] = (float(sec), float(gb))
        if key.get(m) == k and os.path.exists(interface(m)): done.add(m)
sec = lambda m: cost.get(m, (10, 4))[0]
mem = lambda m: min(cost.get(m, (10, 4))[1] * 1.1 + .3, A.memory)
users = collections.defaultdict(set)
for m in deps:
    for d in deps[m]: users[d].add(m)
urgency = {}                                            # seconds of work that wait for m
for m in reversed(order): urgency[m] = sec(m) + max((urgency[u] for u in users[m]), default=0)

goal = [m for m in order if m not in held]
print(f'{version}; {len(goal)} modules, {len(done & set(goal))} already checked; budget {A.memory:.0f} GB, {A.jobs} jobs', flush=True)
if held: print(f'{len(held)} modules held back', flush=True)
running, failed, t0, told, retry = {}, {}, time.time(), time.time(), {}
def start(m):
    cap = int(retry.get(m, max(10, mem(m) + 2)))     # a tight cap keeps the peak down
    log = open(os.path.join(LOGS, m + '.log'), 'w')
    p = subprocess.Popen([AGDA, '+RTS', f'-M{cap}G', '-RTS', os.path.relpath(path(m), SRC)], cwd=SRC, stdout=log, stderr=subprocess.STDOUT)
    running[p.pid] = (m, p, time.time(), cap)
while True:
    ready = sorted((m for m in goal if m not in done and m not in failed and deps[m] <= done
                    and all(m != r[0] for r in running.values())), key=lambda m: -urgency[m])
    if os.path.exists(os.path.join(STATE, 'STOP')): ready = []
    for m in ready:
        used = sum(mem(r[0]) for r in running.values())
        if len(running) < A.jobs and (not running or used + mem(m) <= A.memory): start(m)
    if not running: break
    pid, status, usage = os.wait4(-1, 0)
    if pid not in running: continue
    m, p, t, cap = running.pop(pid); p.returncode = code = os.waitstatus_to_exitcode(status)
    gb = usage.ru_maxrss / (1e9 if sys.platform == 'darwin' else 1e6); took = time.time() - t
    out = open(os.path.join(LOGS, m + '.log'), encoding='utf8', errors='replace').read()
    if code == 0:
        done.add(m); cost[m] = (took, gb)
        with open(record, 'a', encoding='utf8') as f: f.write(f'{m}\t{key[m]}\t{took:.1f}\t{gb:.2f}\n')
    elif re.search('heap overflow|Heap exhausted', out, re.I) and cap < A.memory:
        retry[m] = min(A.memory, cap * 2); cost[m] = (sec(m), retry[m] * .8); print(f'{m}: more than {cap} GB, trying again', flush=True)
    else:
        failed[m] = code; print(f'FAILED {m} (exit {code}):\n' + '\n'.join(out.strip().split('\n')[-12:]), flush=True)
    if time.time() - told > 300:
        told = time.time(); left = sum(sec(m) for m in goal if m not in done)
        print(f'{time.strftime("%H:%M")}  {len(done & set(goal))}/{len(goal)} checked, {len(running)} running, {len(failed)} failed; about {left / 3600:.1f} h of process time left', flush=True)
n = len(done & set(goal))
print(f'{n}/{len(goal)} modules checked, {len(failed)} failed, {(time.time() - t0) / 60:.0f} min', flush=True)
sys.exit(n < len(goal))

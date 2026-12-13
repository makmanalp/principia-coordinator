"""Negative controls for check40.py: mutated copies must fail. usage: python3 -I controls.py DATA_DIR LEAN_DIR"""
import os, shutil, subprocess, sys, tempfile
data, lean = sys.argv[1], sys.argv[2]
here = os.path.dirname(os.path.abspath(__file__))
def run(mut, label):
    d = tempfile.mkdtemp(prefix='ax40ctl')
    for n in ('permits.json', 'used_helpers_closed.tsv', 'labels_closed.txt', 'labels_pruned.txt', 'edges_closed.tsv', 'wit_pruned.txt', 'leaves_rd.txt'):
        shutil.copy(os.path.join(data, n), d)
    mut(d)
    p = subprocess.run([sys.executable, '-I', os.path.join(here, 'check40.py'), d, lean, '--no-replay'], capture_output=True, text=True)
    out = (p.stdout + p.stderr).strip().splitlines()
    key = [l for l in out if 'FAIL' in l or 'Error' in l]
    print(label, '-> rc', p.returncode, '|', ' || '.join(k[:150] for k in key[:2]) if key else out[-1][:160])
    shutil.rmtree(d)
def edit(name, fn):
    def m(d):
        f = os.path.join(d, name); L = open(f).read().split('\n'); fn(L); open(f, 'w').write('\n'.join(L))
    return m
def helper(i, dx=0, dy=0, pid=None):
    def fn(L):
        X, Y, p = map(int, L[i].split()); L[i] = '%d %d %d' % (X + dx, Y + dy, p if pid is None else pid)
    return fn
def firstof(tag):
    import json
    P = json.load(open(os.path.join(data, 'permits.json')))
    L = open(os.path.join(data, 'used_helpers_closed.tsv')).read().split('\n')
    return next(i for i in range(1, len(L)) if L[i] and P[int(L[i].split()[2])][0][0] == tag)
run(edit('used_helpers_closed.tsv', helper(1, dx=1)), 'X+1 (low residue)')
run(edit('used_helpers_closed.tsv', helper(1, dy=2**61 * 3**12 * 2304)), 'Y beyond budget')
run(edit('used_helpers_closed.tsv', helper(firstof('P'), dx=2304 * 3**12 * 2**20)), 'P helper moved off its foot')
run(edit('used_helpers_closed.tsv', helper(firstof('I'), pid=0 if True else 0)), 'I helper given permit 0')
def wit(fn):
    return edit('wit_pruned.txt', fn)
def swapq(L):
    i = next(j for j, l in enumerate(L) if l.startswith('C '))
    w = L[i].split(); w[2] = str((int(w[2]) + 1)); L[i] = ' '.join(w)
run(wit(swapq), 'join q index +1')

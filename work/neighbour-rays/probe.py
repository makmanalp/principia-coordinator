#!/usr/bin/env python3
"""(3c) Sample the classes still open at depth D0 and probe each one deeper with mycheck (node budget), to separate
'closes later' from 'still open at the probe limit'.  Usage: python3 -I probe.py MYCHECK LABELS OPENFILE NSAMPLE LIMIT MAXNODES
OPENFILE: lines 'residue depth' (output of OPEN=...).  Deterministic sample: every (len/NSAMPLE)-th line."""
import sys, subprocess, os, tempfile
from collections import Counter
chk, labels, openfile, ns, limit, maxn = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
rows = [tuple(map(int, l.split())) for l in open(openfile) if len(l.split()) == 2]
stepn = max(1, len(rows) // ns); sample = rows[stepn // 2::stepn][:ns]
tmp = tempfile.NamedTemporaryFile('w', suffix='.cls', delete=False); res = Counter(); openmass = 0.0; still = []
for r, d in sample:
    open(tmp.name, 'w').write('%d %d\n' % (r, d))
    out = subprocess.run([chk, str(limit), tmp.name], stdin=open(labels), capture_output=True, text=True, env=dict(os.environ, MAXNODES=maxn)).stdout
    if out.startswith('ABORT'): res['node budget hit (large open subtree)'] += 1; still.append(r); openmass += 1  # counted as open (upper bound)
    else:
        w = out.split(); op = int(w[w.index('open') + 1])
        if op == 0: res['closed by depth %d' % limit] += 1
        else: res['open at depth %d' % limit] += 1; openmass += op / 2.0**(limit - d); still.append(r)
os.unlink(tmp.name)
print('open classes at depth %d: %d; sampled %d; outcome %s' % (rows[0][1], len(rows), len(sample), dict(res)))
print('estimated share of the depth-%d open mass that is still open at depth %d (budget hits counted as fully open): %.4f' % (rows[0][1], limit, openmass / len(sample)))
print('still-open samples by residue mod 8:', sorted(Counter(r % 8 for r in still).items()), ' mod 64:', Counter(r % 64 for r in still).most_common(8))
print('all depth-%d open classes by residue mod 8:' % rows[0][1], sorted(Counter(r % 8 for r, d in rows).items()))

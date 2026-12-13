"""Per-call time-first table for the 1,970 primitive height-one calls; cross-check vs DoC's call list (data)."""
import json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from table import analyse, h1, endtest, lam_set
nodes = json.load(open(sys.argv[1]))
out = open(sys.argv[3], 'w')
cols = ['page','gnode','D0','D1','J','m','pos','B0','B1','k','bw','orient','do','dh','i','ip','lam_rank_o','lam_rank_h']
out.write('\t'.join(cols) + '\n')
g = -1; mine = set(); n_orient = {'lo': 0, 'hi': 0, 'none': 0}; drops = {'lo': [], 'hi': []}
for P in 'ABCDEFG':
    for idx, n in enumerate(nodes[P]):
        g += 1
        D0, D1, J, dlo, dhi, gates = analyse(n)
        m = len(gates)
        for r, (e, en, ex) in enumerate(gates):
            if not (h1(e) and e['ref'] is None): continue
            pos = r + 1
            mine.add((P, g, r, e['c0'], e['c1']))  # g = global node index (DoC's node_idx)
            if pos == 1: orient, t = 'lo', endtest(D0, D1, J, dlo, e, en, 'lo')
            elif pos == m: orient, t = 'hi', endtest(D0, D1, J, dhi, e, ex, 'hi')
            else: orient, t = 'none', None
            n_orient[orient] += 1
            if t:
                lo_ = lam_set(t, 'o'); lh = lam_set(t, 'h')
                row = [P, g, D0, D1, J, m, pos, e['c0'], e['c1'], e['k'], int(e['bw']), orient, t['do'], t['dh'], t['i'], t['ip'],
                       '%s %s' % lo_, '%s %s' % lh]
                if lo_[0] != 'none': drops[orient].append((P, idx, pos, lo_, t['do'], t['dh']))
            else:
                row = [P, g, D0, D1, J, m, pos, e['c0'], e['c1'], e['k'], int(e['bw']), 'none'] + ['-'] * 6
            out.write('\t'.join(map(str, row)) + '\n')
theirs = set()
for line in open(sys.argv[2]):
    if line.startswith('#') or line.startswith('call'): continue
    f = line.rstrip('\n').split('\t')
    theirs.add((f[1], int(f[2]), int(f[7]), int(f[10]), int(f[11])))
print('mine', len(mine), 'theirs', len(theirs), 'equal', mine == theirs)
print('reachable orientation per call:', n_orient)
print('one-orientation drops (rank o-first): lo', len(drops['lo']), 'hi', len(drops['hi']))
print('first lo drops', drops['lo'][:3]); print('first hi drops', drops['hi'][:3])
from collections import Counter
print('hi lam bounds', Counter(str(d[3]) for d in drops['hi']))

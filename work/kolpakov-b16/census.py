import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from b16lib import *
H = header(); N = nodes(); Tm = terminals(); S = Selector()
print('headers', len(H), 'nodes', len(N), 'edges', sum(len(n['edges']) for n in N),
      'primitive edges', sum(1 for n in N for e in n['edges'] if e[3] is None),
      'terminal forms (per node, deduped)', sum(len(t) for t in Tm))
# 1. possible occurrences: primitive edges whose form meets the row for some u >= 0
occ = []
for i, n in enumerate(N):
    for ei, (g, j, back, prior) in enumerate(n['edges']):
        if prior is None:
            hit = meets(g[0], g[1], ROW_R, ROW_M)
            if hit: occ.append((i, ei, g, hit))
print('possible occurrences:', len(occ))
for i, ei, g, hit in occ: print('  node %d edge %d form %d + %d u, on row iff u = %d mod %d' % (i, ei, g[0], g[1], hit[0], hit[1]))
# 2. the whole selector, symbolically
ch = S.charts()
from fractions import Fraction
print('charts', len(ch), 'distinct nodes', len(set(c[2] for c in ch)), 'density sum', sum(Fraction(1, c[1]) for c in ch))
# pick_spec on each chart: value header_i (p0 + p1 w) = 2098 + 2304 (r + M w)
for r, M, i, p0, p1 in ch:
    (c, s), fee = H[i]
    assert c + s * p0 == 2098 + 2304 * r and s * p1 == 2304 * M, 'pick_spec'
    assert fee <= S.root[46][1]
# 3. selected sources: charts x Used terminals meeting the row
sel = []; nrec = 0
for r, M, i, p0, p1 in ch:
    for (C, Sl, rn, re_) in Tm[i]:
        nrec += 1
        c0, c1 = C + Sl * p0, Sl * p1
        hit = meets(c0, c1, ROW_R, ROW_M)
        if hit:
            w0, per = hit
            sel.append(dict(chart=(r, M), node=i, param=(p0, p1), root=(rn, re_), term=(c0, c1), w=(w0, per),
                            t=(r + M * w0, M * per), owner=(2098 + 2304 * (r + M * w0), 2304 * M * per),
                            buyer=(c0 + c1 * w0, c1 * per), fee=H[i][1]))
print('Used terminal records over charts:', nrec)
print('selected sources:', len(sel))
for s in sel:
    j0 = (s['buyer'][0] - ROW_R) // ROW_M; jm = s['buyer'][1] // ROW_M
    assert (s['buyer'][0] - ROW_R) % ROW_M == 0 and s['buyer'][1] % ROW_M == 0
    s['j'] = (j0, jm)
    print('  root %d[%d] selected node %d  owner O = %d + %d w  buyer B = %d + %d w  (j = %d + %d w)  fee %d' % (
        s['root'][0], s['root'][1], s['node'], s['owner'][0], s['owner'][1], s['buyer'][0], s['buyer'][1], j0, jm, s['fee']))
json.dump(sel, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'selected.json'), 'w'), indent=1)
# which occurrence roots are never selected on the row
print('occurrence roots:', sorted(set((o[0], o[1]) for o in occ)), ' selected roots:', sorted(set(tuple(s['root']) for s in sel)))

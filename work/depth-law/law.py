"""Depth law for the height-one Shield near b = 82 (2-adically).

Every Edge gate g(u) = g0 + g1*u of Row314CarrySix.Book (7,619 (caller, gate) pairs in H1 = 82 mod 576) is either
  THROUGH: g0 = 82 mod 2^a, a = v2(g1)  (it meets every depth class C_k = 82 + 288*2^k*N), or
  WIDE at exact depth kappa = v2(g0 - 82) - 5 < a - 5: every point of it has v2(h) = kappa exactly (b = 82 + 288 h).
Output: table per exact depth k of wide pairs, narrow rows (through pencil x CheapSix ticket), flattened Shield rows.
Exact integers; stdlib only.  Usage: law.py [kmin]  (rows computed for k >= kmin, default 8)"""
import sys, json
sys.path.insert(0, 'work/shield-screen')
import member
from apset import v, measure, crt_pair, preimage, image
from fractions import Fraction
from collections import Counter, defaultdict

kmin = int(sys.argv[1]) if len(sys.argv) > 1 else 8
pairs = []
for g1, d in member.EDGE.items():
    for res, ps in d.items():
        for g0, f0, f1, ctor, i in ps:
            pairs.append((g0, g1, f0, f1, ctor, i))
through, wide = [], defaultdict(list)
for p in pairs:
    g0, g1 = p[0], p[1]
    a = v(g1, 2)
    if g0 % 576 != 82: continue
    if (g0 - 82) % 2**a == 0: through.append(p)
    else: wide[v(g0 - 82, 2) - 5].append(p)
print('Edge pairs', len(pairs), 'in H1', len(through) + sum(map(len, wide.values())), 'through', len(through))
for p in through: print('   through:', p[4], p[5], 'g =', p[0], '+', p[1], 'u  a=%d' % v(p[1], 2), ' f =', p[2], '+', p[3], 'u')
# direct rays and Transition gates by exact depth
dd = Counter()
for c0, s in member.DIRECT:
    if c0 % 576 != 82: dd['off-H1'] += 1; continue
    a = v(s, 2); dd['through' if (c0 - 82) % 2**a == 0 else v(c0 - 82, 2) - 5] += 1
td = Counter()
for g1, d in member.TRANS.items():
    for res, ps in d.items():
        for g0, *_ in ps:
            a = v(g1, 2); td['through' if (g0 - 82) % 2**a == 0 else v(g0 - 82, 2) - 5] += 1
print('DirectImages rays by exact depth:', dict(sorted(dd.items(), key=str)))
print('Transition gates by exact depth:', dict(sorted(td.items(), key=str)))

def rows_exact(k):
    """Shield rows with v2(h) = k exactly, split into narrow (on a through gate) and wide (on a wide gate of depth k)."""
    cl = (82 + 288 * 2**k, 288 * 2**(k + 1))
    S, complete = member.shield_on(cl)
    S = S.prune()
    nar, wid, other = [], [], []
    wg = [(p[0], p[1]) for p in wide.get(k, [])]
    tg = [(p[0], p[1]) for p in through]
    for r, m in sorted(S.items()):
        onw = any(m % g1 == 0 and (r - g0) % g1 == 0 for g0, g1 in wg)
        ont = any(m % g1 == 0 and (r - g0) % g1 == 0 for g0, g1 in tg)
        (wid if onw else nar if ont else other).append((r, m))
    return nar, wid, other, complete

table = []
print('\n k | wide pairs | wide gates (distinct) | narrow rows | rows on wide gates | other | measure of Shield in exact depth k (rel. to the class) | complete')
for k in range(16, 0, -1):
    W = wide.get(k, [])
    dist = len(set((p[0], p[1]) for p in W))
    if k >= kmin:
        nar, wid, other, comp = rows_exact(k)
        mu = measure([(r % m, m) for r, m in nar + wid + other]) * 288 * 2**(k + 1)
        table.append({'k': k, 'wide_pairs': len(W), 'wide_gates': dist, 'narrow_rows': len(nar), 'wide_rows': len(wid), 'other_rows': len(other), 'measure': str(mu), 'complete': comp,
                      'narrow': nar, 'wide_list': [(p[0], p[1], p[2], p[3], p[4], p[5]) for p in W]})
        print(f'{k:3d} | {len(W):5d} | {dist:5d} | {len(nar):6d} | {len(wid):8d} | {len(other):4d} | {float(mu):.3e} | {comp}', flush=True)
    else:
        table.append({'k': k, 'wide_pairs': len(W), 'wide_gates': dist})
        print(f'{k:3d} | {len(W):5d} | {dist:5d} | (not run)')
json.dump({'through': through, 'table': table}, open('work/depth-law/out_law.json', 'w'))

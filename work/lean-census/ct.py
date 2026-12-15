import sys, json
sys.path.insert(0, '<repo>/work/kolpakov-b16')
from b16lib import *
from math import gcd
S = Selector(); H = header()
def disjoint(a, d, r): g = gcd(r[1], d); return a % g != r[0] % g
def sub(n, e, q): (c, s), fee = n; return ((c + s*e, s*q), fee)
def check(bad, tr, n, fails, k):
    if tr[0] == '.leaf':
        i = tr[1]; b = bad.get(i, [])
        if not b: return True
        if i >= len(H) or H[i] is None: fails.append((k, i, 'nohdr')); return False
        d = H[i]; (dc, ds), _ = d; (nc, ns), _ = n
        off = nc - dc; off = off // ds if nc >= dc else 0; st = ns // ds
        ok = all(disjoint(off, st, r) for r in b)
        if not ok: fails.append((k, i, off, st))
        return ok
    if tr[0] == '.prior': return True
    q = 2 if tr[0] == '.two' else 3
    return all([check(bad, tr[1+e], sub(n, e, q), fails, k) for e in range(q)])
bad = {int(k): [tuple(r) for r in v] for k, v in json.load(open(sys.argv[1])).items()}
keep = set(int(x) for x in sys.argv[2].split(',')) if len(sys.argv) > 2 else set(bad)
bad = {i: v for i, v in bad.items() if i in keep}
fails = []
for k in range(47): check(bad, S.tree[k], S.root[k], fails, k)
print('bad', bad); print('fails', len(fails), fails[:20])

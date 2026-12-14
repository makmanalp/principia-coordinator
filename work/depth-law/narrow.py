"""All narrow rows at once: the 7 through pencils x CheapSix tickets (x RShield), with the exact depth of each row.
A row P = {g(u): f(u) in T} has 2-adic modulus 2^E; depth = v2(P - 82) - 5 if v2(P - 82) < E, else 'through'."""
import sys, json
sys.path.insert(0, 'work/shield-screen')
import member
from apset import v, crt_pair, preimage, image, APSet
from collections import Counter
law = json.load(open('work/depth-law/out_law.json'))
rs_items = list(member.RS.items())
out = APSet(); per = {}
for g0, g1, f0, f1, ctor, i in law['through']:
    n = 0
    for ap in member.CHEAP_ITEMS:
        tc = preimage(f0, f1, ap)
        if tc is None: continue
        im = image(g0, g1, tc)
        if member.RS.covered(im): n += out.add(im)
        else:
            for q in rs_items:
                z = crt_pair(im[0], im[1], q[0], q[1])
                if z: n += out.add(z)
    per[f'{ctor}[{i}]'] = n
out = out.prune()
hist = Counter()
for r, m in out.items():
    E = v(m, 2); d = v(r - 82, 2) if r != 82 else 10**9
    hist['through' if d >= E else d - 5] += 1
print('tickets meeting each through pencil (before pruning):', per)
print('narrow rows total:', out.n, ' by exact depth:', dict(sorted(hist.items(), key=lambda x: -x[0] if x[0] != 'through' else 1)))
tab = {r['k']: r for r in law['table']}
chk = all(hist.get(k, 0) == tab[k]['narrow_rows'] for k in tab if 'narrow_rows' in tab[k])
print('agrees with law.py on the depths it ran:', chk)
json.dump({'per_pencil': per, 'hist': {str(k): c for k, c in hist.items()}}, open('work/depth-law/out_narrow.json', 'w'))

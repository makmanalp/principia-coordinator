"""Group the rows of out_depth{k}.json by 2-adic class of t; report 3-adic share of each group (exact)."""
import sys, json
sys.path.insert(0, 'work/shield-screen')
from apset import v, measure
from fractions import Fraction
from collections import defaultdict
for k in map(int, sys.argv[1:]):
    rows = [tuple(x) for x in json.load(open(f'work/depth-law/out_depth{k}.json'))['rows']]
    g = defaultdict(list)
    for t, s in rows:
        a = v(s, 2)
        g[(a, t % 2**a)].append((t, s))
    # merge 2-adic classes: only exact-depth part (t odd) shown separately
    print(f'k={k}: rows={len(rows)}, distinct 2-adic classes of t: {len(g)}; t odd classes: {sum(1 for (a,r) in g if r%2==1)}')
    tot = Fraction(0)
    for (a, r), L in sorted(g.items(), key=lambda x: (-len(x[1]), x[0])):
        # 3-adic share inside the 2-adic class: measure of union of t-classes times 2^a
        mu = measure([(t % s, s) for t, s in L]) * 2**a
        tot += mu / 2**a
        ks = sorted(set(v(s, 3) for t, s in L))
        if len(g) <= 60 or len(L) > 3:
            print(f'   t = {r} mod 2^{a}  v2(t)={v(r,2) if r else -1}  rows={len(L)}  3-adic depths {ks[0]}..{ks[-1]}  3-adic share={float(mu):.3e}')
    print(f'   measure of Shield inside C_{k} (exact) = {tot} = {float(tot):.3e}')

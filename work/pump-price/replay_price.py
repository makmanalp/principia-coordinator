#!/usr/bin/env python3
"""Exact replay of the price claims on real callers (Pandoro60, #133).  Stdlib.
Usage: python3 -I replay_price.py ../pump/families_L22.tsv [NFAM=3000] [seed=133]
For sampled gate-stable relay families and m in MS: callers B = the least caller rho_m of the cell, rho_m + 9*2^n*s for
s in 1..63 (all 64 residues of c mod 64 when s runs over 0..63 is too slow; we take 3 more: s=1 and two random ~100-bit s).
Checks by walking T directly: relay identity, gate c = 1 mod 9, and c < B against the predicted face verdict of price.py
(c<B on the whole cell <=> alpha<rho and gamma<=delta).  Also: H1 sub-cells (c = 82 mod 576) reached and c<B there."""
import sys, os, random, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pump'))
from walk import T, H1_FORCED
from price import compose, cellw, bottom

MS = (0, 1, 2, 3, 5, 8, 13, 21, 34, 60)
def main():
    path = sys.argv[1]; NF = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 133)
    fams = [l.rstrip('\n').split('\t') for l in open(path) if not l.startswith('#')]
    fams = [f for f in fams if f[0] == 'relay' and f[14] == 'yes']
    sample = rnd.sample(fams, min(NF, len(fams)))
    res = collections.Counter(); bad = []
    for f in sample:
        p = tuple(map(int, f[2])) if f[2] != '-' else (); w = tuple(map(int, f[3])); e = tuple(map(int, f[4])) if f[4] != '-' else ()
        orient = int(f[7]); lt = f[11]
        Cq, Cw, Ce = cellw(H1_FORCED + p), cellw(w), cellw(e); cur = Cq; mi = 0
        for m in range(max(MS) + 1):
            if m in MS:
                r, a, o, n = compose(cur, Ce)
                t0 = next(t for t in range(9) if (r + (t << n)) % 9 == 1)
                rho, delta = r + (t0 << n), 9 << n
                if orient == 0: alpha, gamma = a + 3 ** o * t0, 9 * 3 ** o
                else: alpha, gamma = (a + 3 ** o * t0 + 1) // 9, 3 ** o
                gate = gamma % 9 == 0 and alpha % 9 == 1
                face = gate and alpha < rho and gamma <= delta
                ss = [0, 1, rnd.randrange(1 << 99, 1 << 100), rnd.randrange(1 << 99, 1 << 100)]
                # one more caller forced into the H1 sub-cell c = 82 mod 576, if gated
                if gate:
                    for s in range(64):
                        if (alpha + gamma * s) % 576 == 82: ss.append(s); break
                for s in ss:
                    B = rho + delta * s; assert B % 576 == 82
                    x, y = B, 9 * B - 1
                    for _ in range(n): x, y = T(x), T(y)
                    if orient == 0: ident, c = (y == 9 * x - 1), x
                    else: ident, c = (x == 9 * y - 1), y
                    res[('identity', ident)] += 1
                    if c != alpha + gamma * s: bad.append(('c formula', f[:5], m, s))
                    if gate != (c % 9 == 1): bad.append(('gate', f[:5], m, s))
                    if gate:
                        res[(lt, 'c<B', c < B, 'predicted whole-cell', face)] += 1
                        if face and not c < B: bad.append(('face', f[:5], m, s))
                        if c % 576 == 82: res[(lt, 'H1 sub-cell c<B', c < B)] += 1
                        res[('c Bottom', bottom(c))] += 1
            cur = compose(cur, Cw)
    print('families sampled:', len(sample), ' m in', MS, ' callers: least caller, next, two ~100-bit, one in the H1 sub-cell')
    for k in sorted(res, key=str): print('  ', k, res[k])
    print('failures:', len(bad)); [print('   ', b) for b in bad[:10]]

if __name__ == '__main__':
    main()

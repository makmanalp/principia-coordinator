"""Collect helper candidates (as mu*n + c) seen by BFS from both roots on the far half at height a for several V;
keep those seen at >= 2 values of V. Output: json list of [p, q, c] meaning x = 2^p 3^q n + c (q may be negative, c rational)."""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row314-low"))
import lib314 as Lb
from fractions import Fraction as F
from collections import Counter
a, cap = int(sys.argv[1]), int(sys.argv[2]); Vs = [int(x) for x in sys.argv[3:]]
Gam = a//2+1; r81 = Lb.r81_of(a); seen = Counter()
def v(x, p):
    k = 0
    while x % p == 0: x //= p; k += 1
    return k
for V in Vs:
    K = V+2; mod = 1 << K
    w = pow(3**V, -1, 4)
    nn = ((pow(2, V)*w-1)*pow(3**Gam, -1, mod)) % mod
    r = next(nn+mod*s for s in range(81) if (nn+mod*s) % 81 == r81)
    L, U, B0, A = Lb.roots(a, r, K-1)
    done = {L, U}; fr = [L, U]; n = 0; loc = set()
    while fr and n < cap:
        root = fr.pop(0); n += 1
        for (al, aa, b, sd, other) in Lb.helpers(root[0], root[1], B0, A):
            # x = al + 2^aa 3^b m', n = r + 81*2^K m'
            p = aa - K; q = b - 4
            c = F(al) - F(2)**p * F(3)**q * r
            loc.add((p, q, str(c)))
            if other not in done: done.add(other); fr.append(other)
    for h in loc: seen[h] += 1
    print(f"a={a} V={V}: {n} roots, {len(loc)} helpers", file=sys.stderr, flush=True)
keep = [list(h) + [k] for h, k in seen.items() if k >= 2]
json.dump(keep, open(f"cand_{a}.json", "w"))
print(f"a={a}: {len(seen)} distinct, {len(keep)} seen at >=2 V")

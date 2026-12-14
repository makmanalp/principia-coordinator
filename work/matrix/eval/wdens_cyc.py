# For each 3x+d world: cycles found from starts 1..20000 (shortcut map), odd steps q, length l, mean inverse gap a = l/q.
# Word-count floor at a cycle point z: N(kl, kq, z/d) >= 1, average = C(kl-1, kq-1)/3^(kq).  F >= 3^(kq)/C(kl-1,kq-1).
import math, sys
from fractions import Fraction
sys.path.insert(0, '.')
from math import comb, log
# threshold alpha*: a ln a - (a-1) ln(a-1) = ln 3
lo, hi = 1.2, 2.0
for _ in range(80):
    mid = (lo + hi) / 2
    if mid * log(mid) - (mid - 1) * log(mid - 1) < log(3): lo = mid
    else: hi = mid
print('alpha* = %.6f  (odd fraction q/l > %.6f)' % (lo, 1 / lo))
def cycles(d, lim=20000):
    seen, out = {}, {}
    for n0 in range(1, lim):
        n, path = n0, []
        while n not in seen and len(path) < 100000:
            seen[n] = n0; path.append(n)
            n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
        if seen.get(n) == n0 and n in path:  # new cycle
            cyc = path[path.index(n):]
            m = min(x for x in cyc if x % 2) if any(x % 2 for x in cyc) else min(cyc)
            out[m] = (sum(1 for x in cyc if x % 2), len(cyc))
    return out
for d in [1, -1, 5, 7, 13, 31, 37, 233, 269, -139]:
    cs = cycles(d) if d > 0 else None
    if d < 0:
        # negative d: positive starts; orbits may go negative -> use abs-bounded search on positives only
        seen, cs = {}, {}
        for n0 in range(1, 20000):
            n, path, ok = n0, [], True
            while n not in seen and len(path) < 100000:
                seen[n] = n0; path.append(n)
                n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
            if seen.get(n) == n0 and n in path:
                cyc = path[path.index(n):]
                odd = [x for x in cyc if x % 2]
                cs[min(odd, key=abs) if odd else 0] = (len(odd), len(cyc))
    row = []
    for m, (q, l) in sorted(cs.items(), key=lambda t: abs(t[0])):
        if q == 0: continue
        g = math.gcd(abs(m), abs(d))
        a = l / q
        k = max(1, 60 // q)
        fl = Fraction(3 ** (k * q), comb(k * l - 1, k * q - 1))
        row.append('m=%d%s q/l=%d/%d a=%.3f %s F_floor(D=%d)=%.3g' % (m, '(scaled)' if g == abs(d) and abs(d) > 1 else '', q, l, a, 'ENH' if a < lo else 'flat', k * q, float(fl)))
    print('d=%d:' % d, '; '.join(row[:9]), '...' if len(row) > 9 else '', 'ncycles=%d enhanced=%d' % (len(row), sum('ENH' in r for r in row)))
# exact growth along k for 3x+5 m=347 (q=17,l=27), 3x-1 m=5 (2,3), m=17 (7,11), and Collatz m=1 (1,2)
for name, q, l in [('3x+5 m=347', 17, 27), ('3x-1 m=5', 2, 3), ('3x-1 m=17', 7, 11), ('3x+5 m=19', 3, 5), ('3x+1 m=1', 1, 2)]:
    ks = [k for k in (1, 2, 4, 8, 16, 32) if k * q <= 600]
    print(name, ' '.join('D=%d:%.3g' % (k * q, float(Fraction(3 ** (k * q), comb(k * l - 1, k * q - 1)))) for k in ks))

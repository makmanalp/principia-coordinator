import math, sys, collections
from cycles import cycle_from, find_cycles
from exchange import full_d1
H = collections.Counter(); ok = tot = cyc_all_ok = ncyc = 0
for line in open(sys.argv[1]):
    d, x = map(int, line.split()[:2]); c = cycle_from(x, d)
    S, K = len(c), sum(v % 2 for v in c); gg = math.gcd(S, K)
    if gg < 2 or K < 2: continue
    n = min(p for p in range(2, gg + 1) if gg % p == 0)
    o, t, hs = full_d1(c, d, n); ncyc += 1
    ok += o; tot += t; H.update(min(h, 9) for h in hs); cyc_all_ok += (o == t and t > 0)
print("cycles with gcd>=2:", ncyc, " reversals:", tot, " h histogram (9=9+):", sorted(H.items()))
print("reversals meeting the exact d=1 inequality 0<3(x_u-2^h x_v)<2^h-1:", ok, "; cycles with all reversals meeting it:", cyc_all_ok)

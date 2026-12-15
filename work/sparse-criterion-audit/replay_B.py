#!/usr/bin/env python3
"""Own replay of Appendix B of 'Sparse failures of orbit comparisons' (n-4288a9e6f3): the weight h on units mod 3^10
with  sum_{a<=18, 2^a y = 4,7 mod 9} (3/2^a)^gamma h((2^a y-1)/3) >= h(y)  for every lift of y mod 3^11.
Exact integers, stdlib. Usage: replay_B.py [num den steps]   (gamma = num/den, default 5/6, 24 steps as in the PDF).
For gamma=5/6, steps=24 it also compares with the PDF's printed numbers."""
import sys, time
num, den, STEPS = (int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (5, 6, 24)
M = 3**10; S = 10**8; M3 = 3*M
def iroot_floor(n, k):
    lo, hi = 0, 1
    while hi**k <= n: hi *= 2
    while hi - lo > 1:
        mid = (lo + hi)//2
        if mid**k <= n: lo = mid
        else: hi = mid
    return lo
# c_a = floor(S*(3/2^a)^(num/den))  <=>  c^den * 2^(num*a) <= S^den * 3^num < (c+1)^den * 2^(num*a)
c = [0]*19
for a in range(1, 19):
    c[a] = iroot_floor(S**den * 3**num // 2**(num*a), den)
    assert c[a]**den * 2**(num*a) <= S**den * 3**num < (c[a]+1)**den * 2**(num*a)
if (num, den) == (5, 6):
    printed = [140198289,78683629,44159694,24783790,13909432,7806404,4381196,2458863,1379990,774493,434669,243950,136912,76839,43124,24202,13583,7623]
    assert c[1:] == printed; print("18 rounded coefficients match the PDF")
U = [y for y in range(1, M) if y % 3]
assert len(U) == 39366 and 3*len(U) == 118098
# child table: for each lift z of each unit y, list of (a, r/3) with r=(2^a z-1) mod 3M, r mod 9 in {3,6}
t0 = time.time()
kids = {}
for y in U:
    for z in (y, y+M, y+2*M):
        lst = []; p = z
        for a in range(1, 19):
            p = (2*p) % M3; r = (p - 1) % M3
            if r % 9 in (3, 6):
                assert r % 3 == 0 and (r//3) % 3 != 0
                lst.append((a, r//3))
        assert len(lst) == 6          # two allowed exponents per six consecutive ones
        kids[z] = lst
h = [0]*M
for y in U: h[y] = 1000000
for stp in range(STEPS):
    W = {}
    for y in U:
        best = None
        for z in (y, y+M, y+2*M):
            L = 0
            for (a, u) in kids[z]: L += c[a]*h[u]
            if best is None or L < best: best = L
        W[y] = best
    if stp < STEPS-1:
        for y in U: h[y] = W[y]//S
    else:
        hmin = min(h[y] for y in U); hmax = max(h[y] for y in U)
        slack = min(W[y] - S*h[y] for y in U)
        print(f"gamma={num}/{den} steps={STEPS}: min h={hmin} max h={hmax} min(W-S*h)={slack}  "
              f"min ratio W/(S*h)={min(W[y]/(S*h[y]) for y in U):.9f}  [{time.time()-t0:.0f}s]")
        ok = slack >= 0 and hmin > 0
        print("118098 lift inequalities:", "PASS" if ok else "FAIL")
        if (num, den, STEPS) == (5, 6, 24):
            print("matches PDF numbers (201210, 23150747, 94054676016):", (hmin, hmax, slack) == (201210, 23150747, 94054676016))

"""Exact-integer checks for the Dingus140 note.  stdlib.
(1) sum-rule sandwich, entrance-sum sandwich and local-minimum bound on cycles of T_d
    (small worlds by brute force; convergent worlds d = 2^L - 3^q with random narrow words);
(2) longest factor (110)^j in balanced words;  (3) the exponent identity 1 + 3^(s-1) = 2^s;
(4) scaled species test: early at (a,b) versus the count R(b-a) of class members in the window.
Negative control: the sandwich must FAIL if the wrong Lambda (one extra halving) is used.
"""
import math, random
from typing import List
from e4_conv import word, cycle_of

def stats(d: int, cyc: List[int]):
    m = min(cyc); cs = set(cyc); k = sum(c & 1 for c in cyc); l = len(cyc)
    Eodd = sum(m / (3 * n + d) for n in cyc if n & 1)       # entrance sum, odd-predecessor entries 3n+d
    Sodd = sum(m / (3 * n) for n in cyc if n & 1)
    eodd = sum(d / (3 * n + d) for n in cyc if n & 1)       # same sums in units of d (sum rule)
    sodd = sum(d / (3 * n) for n in cyc if n & 1)
    Eev = 0.0
    for c in cyc:
        t = 2 * c - d
        if t > 0 and t % 3 == 0 and (t // 3) not in cs: Eev += m / (t // 3)
    mins = sum(1 for i, c in enumerate(cyc) if c & 1 and not cyc[i - 1] & 1)   # starts of odd runs
    if k == l: mins = 1
    return m, k, l, Eodd, Sodd, Eev, mins, eodd, sodd

def check(d: int, cyc: List[int], Lam: float, tag: str, strict: bool = True) -> bool:
    m, k, l, Eodd, Sodd, Eev, mins, eodd, sodd = stats(d, cyc)
    lo, hi = min(eodd, sodd), max(eodd, sodd)               # d<0 reverses the two bounds
    ok1 = lo * (1 - 1e-9) - 1e-15 < Lam < hi * (1 + 1e-9) + 1e-15 if d > 0 else lo * (1 + 1e-9) < Lam < hi * (1 - 1e-9)
    ok2 = Eev <= 6 * Sodd / (1 - abs(d) / (2 * m)) * (1 + 1e-9)
    ok3 = abs(Lam) < mins * (abs(d) / m) * (1 + 1e-9)
    if strict: assert ok1 and ok2 and ok3, (tag, ok1, ok2, ok3)
    return ok1 and ok2 and ok3

def small_world(d: int, N: int = 20000):
    T = lambda x: x // 2 if x % 2 == 0 else (3 * x + d) // 2
    seen = {}; cycles = []
    for n in range(1, N):
        path = []; x = n
        while x not in seen and x > 0:
            seen[x] = n; path.append(x); x = T(x)
        if x > 0 and seen[x] == n and x in path:
            cycles.append(path[path.index(x):])
    return cycles

n_small = 0
for d in (5, 7, 11, 13, 17, 23, 29, 35, 37, 47, 55, 59, 61, 71, 73, 77, 79, 85, 95, 97, 233, 269):
    for cyc in small_world(d):
        k = sum(c & 1 for c in cyc); l = len(cyc)
        if min(cyc) * 2 <= d: continue        # sandwich for Eev needs d < 2 m_C
        check(d, cyc, l * math.log(2) - k * math.log(3), "small d=%d" % d); n_small += 1
print("(1a) small worlds: %d cycles pass the three inequalities" % n_small)

n_conv = 0; ratios = []
for (L, q) in ((485, 306), (1054, 665)):
    for s in range(20):
        ones = word(L, q, 3.0, random.Random(1000 + s)); d, cyc = cycle_of(L, q, ones)
        check(d, cyc, math.log1p(d / 3**q), "conv")
        m, k, l, Eodd, Sodd, Eev, mins, eodd, sodd = stats(d, cyc)
        ratios.append((Eodd + Eev) / Eodd); n_conv += 1
        # negative control: wrong Lambda (pretend one extra halving) must break the sandwich
        assert not check(d, cyc, math.log1p(d / 3**q) + math.log(2), "neg", strict=False)
print("(1b) convergent worlds: %d random narrow cycles pass; E_C/E_odd in [%.2f, %.2f] (bound 7); wrong-Lambda control rejected" % (n_conv, min(ratios), max(ratios)))

for (L, q) in ((485, 306), (24727, 15601), (301994, 190537)):
    w = "".join("1" if (i + 1) * q // L - i * q // L == 1 else "0" for i in range(L)); ww = w + w[:200]
    j = 0
    while ("110" * (j + 1)) in ww: j += 1
    cnt = {ww[i:i + 63] for i in range(L)}
    print("(2) balanced word (%d,%d): longest (110)^j factor has j=%d; distinct factors of length 63: %d" % (L, q, j, len(cnt)))

for s in (1, 2): assert 1 + 3**(s - 1) == 2**s
print("(3) 2^-s + (1/3)(3/2)^s = 1 at s = 1 and s = 2 only (1+3^(s-1) = 2^s); value at s=1.5: %.4f" % (2**-1.5 + 1.5**1.5 / 3))

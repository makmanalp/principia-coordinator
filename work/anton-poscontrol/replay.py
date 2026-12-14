#!/usr/bin/env python3
"""Replay of anton's repeated-parity-window test (n-19d882f380) with our own code. Stdlib, exact integers only.
A. the planted (485,306) map of kolpakovalexander (construction copied from work/kolpakov-positivity/kolp_control.py);
B. constant-c controls with a genuine cycle: 3x-7153 head 1568693, 3x+13 head 319, 3x+5 head 171;
C. direct check of the claim (not of the proof): all 306 rotations, the unique 2-adic class of starts with that gap word.
The test, as we read it, has three steps:
  S0 size   : odd states of the window lie in an interval of diameter < 2*3^L        (uses +1 cap and 'all states >= R')
  S1 lemma  : two equal windows of L odd-to-odd gaps => equal terminal states         (uses a COMMON increment, any c)
  S2 period : a return with p odd steps, s shortcuts needs 3^p < 2^s <= (3+1/R)^p     (uses c = 1 and 'all states >= R')"""
from decimal import Decimal, getcontext
getcontext().prec = 80

def planted():
    o, h, N = 306, 485, 68711127
    a = [((i + 1) * h) // o - (i * h) // o for i in range(o)]
    r9 = [0] * o; x = 0
    for _ in range(3):
        for i in range(o):
            r9[i] = x; x = (3 * x + 1) * pow(2, -a[i], 9) % 9
    r16 = [0] * o; x = 1
    for _ in range(3):
        for i in reversed(range(o)):
            x = (pow(2, a[i], 16) * x - 1) * pow(3, -1, 16) % 16; r16[i] = x
    r = [next(v for v in range(144) if v % 9 == r9[i] and v % 16 == r16[i]) for i in range(o)]
    n = []
    for i in range(o):
        t = Decimal(N) * (Decimal(2) ** (Decimal((i * h) % o) / Decimal(o)))
        k = ((t - r[i]) / 144 + Decimal('0.5')).to_integral_value(rounding='ROUND_FLOOR')
        n.append(r[i] + 144 * int(k))
    c = [2**a[i] * n[(i + 1) % o] - 3 * n[i] for i in range(o)]
    return a, dict(zip(n, c))

def odd_chain(step, x, count):
    """from odd x: the next `count` odd states and gaps; returns (states[count+1], gaps[count], least state seen)"""
    xs, es, lo = [x], [], x
    for _ in range(count):
        x = step(x); e = 1; lo = min(lo, x)
        while x % 2 == 0: x //= 2; e += 1; lo = min(lo, x)
        xs.append(x); es.append(e)
    return xs, es, lo

def equal_windows(es, L):
    """pairs (i, i') of equal length-L windows, sorted by the index i'+L of the later terminal state"""
    W = [tuple(es[i:i + L]) for i in range(len(es) - L + 1)]
    return sorted(((i, j) for j in range(len(W)) for i in range(j) if W[i] == W[j]), key=lambda p: (p[1], p[0]))

def no_short_period(R, c, pmax):
    """S2 for increment c (c >= 1): every (p, s), p <= pmax, with 3^p < 2^s <= (3 + c/R)^p   (integers)"""
    return [(p, s) for p in range(1, pmax + 1) for s in range(p, 3 * p) if (3 * R)**p < 2**s * R**p <= (3 * R + c)**p]

# ---------------- A. planted map ----------------
print("A. planted (485,306) map, R = 704511")
a, C = planted(); R = 704511
T = lambda x: x // 2 if x % 2 == 0 else (3 * x + C.get(x, 1)) // 2
orb = [R]
for _ in range(80): orb.append(T(orb[-1]))
print(f"  state at clock 15: {orb[15]} (odd: {orb[15] % 2 == 1}, altered start: {orb[15] in C}); least state in clocks 0..74: {min(orb[:75])} (>= R: {min(orb[:75]) >= R})")
xs, es, lo = odd_chain(lambda x: (3 * x + C.get(x, 1)) // 2, orb[15], 37)
rot = [k for k in range(306) if all(es[i] == a[(k + i) % 306] for i in range(37))]
print(f"  37 gaps from clock 15: {''.join(map(str, es))}; sum {sum(es)}; last odd state at clock {15 + sum(es)}; rotation index of the mechanical word: {rot}")
print(f"  S0: x_0 <= (3/2)^15 (R+1): {2**15 * xs[0] <= 3**15 * (R + 1)} and < 310000000: {3**15 * (R + 1) < 310000000 * 2**15}; max x_j = {max(xs)} < 621000000 < 2*3^18 = {2 * 3**18}: {max(xs) < 621000000 < 2 * 3**18}")
allw = {tuple(a[(k + i) % 306] for i in range(18)) for k in range(306)}
W = [tuple(es[i:i + 18]) for i in range(20)]
print(f"  distinct length-18 windows over all 306 rotations: {len(allw)}; among the 20 windows read here: {len(set(W))}")
pairs = equal_windows(es, 18)
print(f"  equal window pairs (i,i'): {pairs}")
for i, j in pairs:
    E = sum(es[i:i + 18]); d0 = xs[i] - xs[j]; d1 = xs[i + 18] - xs[j + 18]
    print(f"   pair ({i},{j}): p = {j - i}, terminal states {xs[i + 18]}, {xs[j + 18]}; difference {d1}, mod 2*3^18 = {d1 % (2 * 3**18)};"
          f" +1 would force 2^{E}*diff - 3^18*(x_{i}-x_{j}) = 0, here it is {2**E * d1 - 3**18 * d0}; later terminal state at clock {15 + sum(es[:j + 18])}")
i, j = pairs[0]
print(f"  => S1 FAILS on the planted orbit: the two terminal states differ. Test complete at clock {15 + sum(es[:j + 18])} (first pair), <= 74.")
print(f"  S2 for c = 1, R = 704511: (p,s) with p <= 19 and 3^p < 2^s <= (3+1/R)^p: {no_short_period(R, 1, 19)} (none => no return of <= 19 odd steps)")
print(f"     2^19 < 3^12: {2**19 < 3**12}; (3R+1)^17 < 2^27 R^17: {(3 * R + 1)**17 < 2**27 * R**17}; 27*12 - 19*17 = {27 * 12 - 19 * 17}")
print(f"     at the full return (p,s) = (306,485): 3^306 < 2^485: {3**306 < 2**485}; 2^485 <= (3+1/R)^306: {2**485 * R**306 <= (3 * R + 1)**306}  (the sum rule of n-8a8bcd4323 with c = 1)")
# increments read by the test: which altered edges are inside the window
print(f"  altered odd starts among x_0..x_36: {sum(1 for x in xs[:37] if x in C)} of 37 (the test reads their gaps, not their increments)")

# ---------------- C. direct check of the claim ----------------
print("C. claim, checked directly: for each rotation, the ordinary-rule starts with exactly these 37 gaps form one class mod 2^(S+1)")
best = None; small = 0; ok = 0
for k in range(306):
    e = [a[(k + i) % 306] for i in range(37)]; S = sum(e)
    P = 0; sh = 0
    for i in range(37): P = 3 * P + 2**sh; sh += e[i]           # 2^S x_37 = 3^37 x_0 + P
    x0 = (-P * pow(3**37, -1, 2**S)) % 2**S
    if ((3**37 * x0 + P) >> S) % 2 == 0: x0 += 2**S
    ys, gs, lo = odd_chain(lambda x: (3 * x + 1) // 2, x0, 37)
    assert gs == e and x0 % 2 == 1
    if x0 < 310000000: small += 1
    if x0 < 2 * 3**18 and lo >= R: ok += 1
    if best is None or x0 < best[0]: best = (x0, k, S, lo)
print(f"  least such start over the 306 rotations: {best[0]} (rotation {best[1]}, S = {best[2]}, least state on its window {best[3]}); modulus 2^(S+1) >= 2^{min(58,59)+1}")
print(f"  rotations with a start below 310000000: {small}; with a start below 2*3^18 staying >= R: {ok}   (0 and 0 = the claim, for every rotation and every start clock)")

# ---------------- B. constant-c controls ----------------
print("B. genuine cycles in constant-c worlds (least element of its class as head)")
def control(c, Rh, nodd):
    step = lambda x: (3 * x + c) // 2
    x = Rh
    while x % 2 == 0: x //= 2
    xs, es, lo = odd_chain(step, x, nodd)
    diam = max(xs) - min(xs); L = 1
    while 2 * 3**L <= diam: L += 1
    pairs = equal_windows(es, L)
    i, j = pairs[0]; p = j - i; s = sum(es[i + L:j + L])
    s1 = xs[i + L] == xs[j + L]
    lit = 3**p < 2**s and 2**s * Rh**p <= (3 * Rh + 1)**p
    wc = (3**p < 2**s and 2**s * Rh**p <= (3 * Rh + c)**p) if c > 0 else ((3 * Rh + c)**p <= 2**s * Rh**p and 2**s < 3**p)
    cap = all(2**sum(es[:m]) * xs[m] * Rh**m <= xs[0] * (3 * Rh + 1)**m for m in range(1, len(xs)))   # 2^S_m x_m <= x_0 (3+1/R)^m
    print(f"  3x{c:+d}, head {Rh}: least state {lo} (>= head: {lo >= Rh}); odd states spread {diam} < 2*3^{L}; gaps {''.join(map(str, es[:24]))}...")
    print(f"    first equal pair of length-{L} windows: ({i},{j}), p = {p}, s = {s}; later terminal state after {sum(es[:j + L])} shortcuts")
    print(f"    S1 (common increment): terminal states equal: {s1}  ({xs[i + L]}, {xs[j + L]}) -> the return is real")
    print(f"    S2 literal +1: 3^p < 2^s: {3**p < 2**s}; 2^s <= (3+1/R)^p: {2**s * Rh**p <= (3 * Rh + 1)**p} -> holds: {lit}  => literal test {'SILENT' if lit else 'FIRES'}")
    print(f"    S2 with the world's own c: holds: {wc}  => world-c test {'SILENT' if (wc and s1) else 'FIRES'};  literal +1 growth cap on the odd states read: {cap}")
control(-7153, 1568693, 60)
control(13, 319, 40)
control(5, 171, 80)

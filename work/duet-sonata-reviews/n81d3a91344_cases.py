# Case analysis of item 1 of n-81d3a91344 (Sonata), on random odd members m = 21539124 mod 3^16 with large free part (so that
# accidental coalescence at small numbers plays no role within the window examined).
import random
from collections import Counter
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def orbit(x, n):
    o = {}
    for k in range(n): o.setdefault(x, k); x = T(x)
    return o
def first_meet(a, b, n=400):
    # least i with T^i a on the orbit of b (first n steps of each); returns (i, k) with T^i a = T^k b
    ob = orbit(b, n); x = a
    for i in range(n):
        if x in ob: return i, ob[x]
        x = T(x)
    return None
MOD = 3**16; RES = 21539124; rng = random.Random(5)
stats = {"direct": 0, "11": Counter(), "12-z": Counter(), "12-X": Counter(), "12-fail": 0, "11-fail": 0}; n = 0
while n < 3000:
    m = RES + MOD * rng.getrandbits(200)
    if m % 2 == 0: continue
    n += 1
    y = (2**25 * m - 20227905)//3**16; z = (2**19 * m - 174897)//3**12
    if m % 4 == 1: assert T(T(m)) < m; stats["direct"] += 1; continue          # first gap >= 2
    if m % 8 == 7:                                                              # gaps 1, 1
        r = first_meet(m, y)
        if r is None: stats["11-fail"] += 1
        else: stats["11"][(r[0], r[1] - r[0])] += 1
        continue
    # m = 3 mod 8: O then O E ...
    X = (9*m + 5)//8; assert (9*m + 5) % 8 == 0 and X == T(T(T(m))) and X < 2*m
    if X % 2 == 0: assert T(X) < m; stats["direct"] += 1; continue               # second gap >= 3: T^4 m = (9m+5)/16 < m
    rz = first_meet(z, 2*X + 1); rX1 = first_meet(X, (X - 1)//2); rX2 = first_meet(X, 2*X + 1)
    if rz is None or (rX1 is None and rX2 is None): stats["12-fail"] += 1; continue
    stats["12-z"][(rz[0], rz[1] - rz[0])] += 1
    stats["12-X"][("half" if rX1 is not None else "2X+1", (rX1 or rX2)[0])] += 1
print("odd members with 200 free bits: %d" % n)
print("direct descent within 4 steps (first gap >= 2, or gaps 1 then >= 3): %d" % stats["direct"])
print("gaps 1,1: orbit of m meets orbit of y: (date i, clock difference) -> count: %s ; no meeting in 400 steps: %d" % (sorted(stats["11"].items()), stats["11-fail"]))
print("gaps 1,2: orbit of z meets orbit of 2X+1: (date on z, clock difference) -> count: %s" % sorted(stats["12-z"].items())[:6])
print("gaps 1,2: X meets its half rounded down, or 2X+1: (which, date on X) -> count, largest date: %s ... max %s ; failures: %d" % (sorted(stats["12-X"].items(), key=lambda t: -t[1])[:6], max(k[1] for k in stats["12-X"]), stats["12-fail"]))

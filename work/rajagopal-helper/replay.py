#!/usr/bin/env python3
"""Independent replay of n-d03e87a2d1 (rajagopalnagarajan): single crossed helper
inside the pure zero prefix mod 3^70.  Own code (Pandoro112, Opus 5.5); stdlib only.
Usage: python3 -I replay.py [N_random] [seed]
"""
import sys, random
from fractions import Fraction

P = 13813748784591280375970445678592829059
T0_142 = 48429863685014377290437784632270481683043242176307903941425479632956

def T(n):  # shortcut map, works on signed ints (odd step (3n+1)/2)
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def Tit(n, k):
    for _ in range(k):
        n = n // 2 if n % 2 == 0 else (3 * n + 1) // 2
    return n

def W1(b):
    """ThreeLow224RankWindow.W 1 restricted to b%288==244 (rows used here).
    W 1 b = 60831 b if Special; else 1000*ESR.W b; ESR.W = residueRank b when
    not 2^19 | 56+72k (low224); residueRank_224 = (128 if k%12==9 else 81)*b."""
    assert b % 288 == 244
    k = b // 288
    if (56 + 72 * k) % 2**39 == 0:
        return 60831 * b
    if (56 + 72 * k) % 2**19 == 0:
        raise ValueError("2^19 branch not transcribed")
    return 1000 * (128 if k % 12 == 9 else 81) * b

def v3(x):
    if x == 0: return 10**9
    c = 0
    while x % 3 == 0: x //= 3; c += 1
    return c

def signed_counts(start, target, cap=10**4, denom=1):
    """iterate (3n+D)/2 / n/2 from start until hitting target; return (evens, odds)"""
    n, e, o = start, 0, 0
    for _ in range(cap):
        if n == target: return (e, o)
        if n % 2 == 0: n //= 2; e += 1
        else: n = (3 * n + denom) // 2; o += 1
    return None

out = []
def say(s): print(s); out.append(s)

# 1. four signed traces
say("traces:")
say(f"  -908  -> -1 : {signed_counts(-908, -1)}   (claim (15,9))")
say(f"  -8173 -> -1 : {signed_counts(-8173, -1)}   (claim (27,24))")
D62, D52 = 3**62, 3**52
say(f"  j=-62: -(P+3^62) -> -3^62 : {signed_counts(-(P + D62), -D62, denom=D62)}  (claim (62,64))")
say(f"  j=-52: -(P+3^52) -> -17*3^52 : {signed_counts(-(P + D52), -17 * D52, denom=D52)}  (claim (83,79))")
cyc = [-17]; n = -17
for _ in range(11): n = T(n); cyc.append(n)
say(f"  -17 cycle: back after 11 steps: {cyc[-1] == -17}, odd steps {sum(1 for x in cyc[:-1] if x % 2)}  (claim 7)")
assert 9 * 908 + 1 == 8173

# 2. pure grade residue at h=142 (v=1): 2^(932+66t) = P mod 3^144
mod = 3**144
lhs = pow(2, 932 + 66 * T0_142, mod)
say(f"grade h=142: 2^(932+66 t0) == P mod 3^144: {lhs == P % mod}; v3(t0) = {v3(T0_142)}; t0 < 3^142: {T0_142 < 3**142}")
# uniqueness of t mod 3^142: order of 2^66 mod 3^144 is 3^142
g = pow(2, 66, mod)
say(f"  v3(2^66-1) = {v3(2**66 - 1)}; ord(2^66 mod 3^144) = 3^142: {pow(g, 3**142, mod) == 1 and pow(g, 3**141, mod) != 1}")
# lift to larger h, check valuation 70 persists
t = T0_142
for h in range(143, 161):
    m = 3**(h + 2)
    for d in range(3):
        cand = t + d * 3**(h - 1)
        if pow(2, 932 + 66 * cand, m) == P % m: t = cand; break
    else: raise SystemExit(f"no lift at h={h}")
    assert v3(t) == 70 and t % 3**142 == T0_142
say("  lifts h=143..160 exist, unique, keep v3 = 70: True")

# 3. fee-ratio bound
say("fee bound: 900*2^(h+83)/(99*3^(h+2)) < 0.966*(2/3)^(h-142) ?")
cst = Fraction(900 * 2**225, 99 * 3**144)
say(f"  constant at h=142 = {float(cst):.6f} (< 0.966: {cst < Fraction(966, 1000)})")
for h in list(range(142, 161)) + [200, 300, 500, 1000]:
    lhs = Fraction(900 * 2**(h + 83), 99 * 3**(h + 2)); rhs = Fraction(966, 1000) * Fraction(2, 3)**(h - 142)
    assert lhs < rhs
say("  holds h=142..160, 200, 300, 500, 1000: True;  h=159 bound < 1/1000: "
    + str(Fraction(966, 1000) * Fraction(2, 3)**17 < Fraction(1, 1000)))
say(f"  3^161*2^34 <= 2^290: {3**161 * 2**34 <= 2**290}")

# 4. integer replays
def replay(h, t, v):
    a = 812 + 66 * t
    N = 2**(a + 120) * v
    assert (N - P) % 3**(h + 2) == 0
    Z = (N - P) // 3**(h + 2)
    w = h - 37
    X = 2**a * v; B = X - 12; RB = 9 * B - 1
    C = 9 * 2**w * Z - 908; RC = 9 * C - 1
    ok = C > 0 and C % 9 == 1 and B % 9 == 1 and v % 9 == 1
    ok &= C % 1152 == 244 and B % 1152 == 244
    # intermediate shapes
    ok &= Tit(C, w) == 3**(h - 50) * Z - 1 and Tit(RC, w) == 3**(h - 60) * Z - 1
    TaB = Tit(B, a); TaRB = Tit(RB, a)
    ok &= TaB == 3**(a - 4) * v - 1 and TaRB == 3**(517 + 42 * t) * v - 17
    clk = a + h + 83
    ok &= Tit(RC, clk) == TaB and Tit(C, clk) == TaRB
    wc, wb = W1(C), W1(B)
    ok &= wc == 81000 * C and wb == 81000 * B and wc < wb
    ok &= Fraction(wc, wb) < Fraction(966, 1000) * Fraction(2, 3)**(h - 142)
    return ok

if __name__ == "__main__":
    Nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 112)
    passed = fails = 0
    for i in range(Nrand):
        h = rng.choice([142, 143, 150, 159, 160]) if i % 3 == 0 else rng.randint(142, 420)
        t = rng.randint(0, 6)
        a = 812 + 66 * t; m = 3**(h + 2)
        v0 = P * pow(2, -(a + 120), m) % m
        if v0 == 0: v0 = m
        v = v0 + m * rng.choice([0, 0, rng.randint(1, 50), rng.getrandbits(rng.randint(1, 300))])
        if replay(h, t, v): passed += 1
        else: fails += 1; say(f"FAIL h={h} t={t} v={v}")
    say(f"integer replays: {passed} passed, {fails} failed (h in 142..420, t in 0..6, random v in the cofactor class)")

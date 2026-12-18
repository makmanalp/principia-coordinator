#!/usr/bin/env python3
"""Dingus129: CrestLadderFamily (DreamingOfClouds) vs tower-21 (SameCofactorCashTwentyOne). Python stdlib.

Reads the two landed Lean tables as DATA (regex on the list literals; nothing of theirs is run):
  usage: crest_vs_tower.py <CrestLadderFamily.lean> <CrestLadderFamilyDeep.lean>
Sections:
  A  parse + re-check rowOK on integers (two lifts per row)
  B  tower cell h = v2(243k+17) of every row; compatibility with deep cells (k = -17/243 mod 2^(t-4))
  C  pair-chain dictionary: arms (2,-1), crest (1,2), hard cut -> (2,2) -> arm relation (z, 9z-1)
  D  crest rows x absorbed classes of the delta=1 chain: exact shares A_s, replay of the combined meeting
  E  transplant: crest rows applied to z = (3x+4)/8 cross hard tower cuts
"""
import re, sys, random
from fractions import Fraction

def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def Tn(n, t):
    for _ in range(t): n = T(n)
    return n
def oc(n, t):
    c = 0
    for _ in range(t):
        c += n & 1; n = T(n)
    return c
def v2(n):
    c = 0
    while n % 2 == 0: n //= 2; c += 1
    return c

def parse(path):
    s = open(path).read()
    rows = []
    for name, o in (("mirrorRows", True), ("crestRows", False)):
        m = re.search(r"def %s : List \(ℕ × List ℕ\) := \[(.*?)\]\s*\n\s*(?:/--|def|set_option|theorem)" % name, s, re.S)
        body = m.group(1)
        for t, lst in re.findall(r"\((\d+),\s*\[([\d,\s]*)\]\)", body):
            for r in re.findall(r"\d+", lst):
                rows.append((int(t), 10 + 144 * int(r), o))
    return rows

def rowOK(t, B0, o):
    a, b = Tn(B0, t), Tn(9 * B0 - 1, t)
    if o: return a == 3 * b + 2 and oc(B0, t) == oc(9 * B0 - 1, t) + 3
    return b == 3 * a + 2 and oc(9 * B0 - 1, t) + 1 == oc(B0, t)

def arm(t, B0, o, m):
    if o: return Tn(9 * B0 - 1, t) + 3 ** oc(9 * B0 - 1, t) * 81 * m
    return Tn(B0, t) + 3 ** oc(B0, t) * 9 * m

def absorbed(s):
    """odd u mod 2^s with T^s(3u-1) == T^s(u-1) on the whole class (delta=1 chain from (1,2)); DFS, exact."""
    out = []
    M = 1 << s
    # DFS over residues: class u mod 2^b; absorbed at depth b if T^b(3u-1)==T^b(u-1) for u and u+2^b (affine => all)
    stack = [(1, 1)]  # (residue, bits)
    while stack:
        r, b = stack.pop()
        if b >= 2:
            ok = all(Tn(3 * u - 1, b) == Tn(u - 1, b) for u in (r + (1 << b), r + (2 << b), r + (3 << b)))
            if ok:
                out.append((r, b)); continue
        if b == s: continue
        stack.append((r, b + 1)); stack.append((r + (1 << b), b + 1))
    return out

def main():
    rows1 = parse(sys.argv[1]); rows2 = parse(sys.argv[2])
    print("A. rows parsed: %d + %d = %d" % (len(rows1), len(rows2), len(rows1) + len(rows2)))
    bad = 0
    for (t, B0, o) in rows1 + rows2:
        for m in (0, 1, 12345):
            B = B0 + 9 * 2 ** t * m
            a, b = Tn(B, t), Tn(9 * B - 1, t)
            if not ((a == 3 * b + 2) if o else (b == 3 * a + 2)): bad += 1
        if not rowOK(t, B0, o): bad += 1
    print("   crest relation at clock t on lifts m=0,1,12345 and rowOK: failures =", bad)

    print("B. tower cell h=v2(243k+17) of each row (k mod 2^(t-4)); 'free' = h not fixed by the row")
    hist = {}; dens = {}; free = 0
    k0 = lambda bits: (-17 * pow(243, -1, 1 << bits)) % (1 << bits)
    for (t, B0, o) in rows1 + rows2:
        r = (B0 - 10) // 144; bits = t - 4
        if r % (1 << bits) == k0(bits): free += 1; continue
        h = v2(243 * r + 17)
        assert h < bits
        hist[h] = hist.get(h, 0) + 1
        dens[h] = dens.get(h, Fraction(0)) + Fraction(1, 1 << bits)
    print("   rows compatible with a deep cell (h >= t-4):", free)
    tot = sum(dens.values())
    for h in sorted(hist):
        # density of cell h among parents is 2^-(h+1)
        print("   h=%2d rows=%4d  row density=%.6f  share of the cell=%.5f" % (h, hist[h], float(dens[h]), float(dens[h] * 2 ** (h + 1))))
    print("   total row density = %.6f ; with the 1/2 merge test = %.6f" % (float(tot), float(tot) / 2))
    print("   max h =", max(hist))

    print("C. pair-chain dictionary on integers")
    rnd = random.Random(7); bad = 0
    for _ in range(2000):
        # ladder self-loop of x'+1 = 3^d (x+1), x odd
        d = rnd.randrange(1, 30); x = rnd.getrandbits(80) | 1
        xp = 3 ** d * (x + 1) - 1
        if T(xp) + 1 != 3 ** d * (T(x) + 1): bad += 1
        # hard cut: x = 4 mod 8, x' = 3x+2 -> after 2 steps (s, 9s+2), after 3 steps (z, 9z-1)
        x = 8 * rnd.getrandbits(80) + 4; xp = 3 * x + 2
        s = Tn(x, 2)
        if Tn(xp, 2) != 9 * s + 2: bad += 1
        z = Tn(x, 3)
        if Tn(xp, 3) != 9 * z - 1 or 8 * z != 3 * x + 4: bad += 1
        # hard cut, x = 0 mod 8: (s, 9s+2) with s even -> (s/2, 9 s/2 + 1)
        x = 8 * rnd.getrandbits(80); xp = 3 * x + 2
        if Tn(xp, 3) != 9 * Tn(x, 3) + 1: bad += 1
        # free cut
        x = 4 * rnd.getrandbits(80) + 2; xp = 3 * x + 2
        if Tn(xp, 2) != Tn(x, 2): bad += 1
    print("   ladder self-loop, hard cut -> (s,9s+2) -> (z,9z-1), free cut: failures =", bad)

    print("D. crest rows x absorbed classes of the (1,2) chain")
    S = 20
    ab = absorbed(S)
    for s in (2, 8, 12, 16, 20):
        sh = sum(Fraction(1, 1 << (b - 1)) for (r, b) in ab if b <= s)
        print("   A_%d = %.6f (classes: %d)" % (s, float(sh), sum(1 for (r, b) in ab if b <= s)))
    abset = {}
    for (r, b) in ab: abset.setdefault(b, set()).add(r)
    rows = rows1 + rows2
    n = hit2 = hitS = fail = 0
    for _ in range(40000):
        (t, B0, o) = rows[rnd.randrange(len(rows))]
        m = rnd.getrandbits(90)
        B = B0 + 9 * 2 ** t * m
        a = arm(t, B0, o, m)
        j = v2(a + 1); q = (a + 1) >> j
        u = 3 ** j * q   # small arm after the ladder is u-1, large arm 3u-1
        n += 1
        if q % 4 == 3 ** (j + 1) % 4:
            hit2 += 1
        for b, rs in abset.items():
            if u % (1 << b) in rs:
                hitS += 1
                if Tn(B, t + j + b) != Tn(9 * B - 1, t + j + b): fail += 1
                break
    print("   draws=%d  crest test (2 letters): %.4f   absorbed within %d letters: %.4f   meeting failures=%d"
          % (n, hit2 / n, S, hitS / n, fail))

    print("E. transplant: rows applied to z=(3x+4)/8 at a hard tower cut")
    # x = 3^n w - 1 = 4 mod 8 (hard cut, s odd); z = T^3(x); if z = B0 mod 2^t for a row then (T^t z, T^t(9z-1)) is a crest pair
    bad = cnt = 0
    for _ in range(3000):
        (t, B0, o) = rows[rnd.randrange(len(rows))]
        z = B0 % (1 << t) + (1 << t) * rnd.getrandbits(70)
        a, b = Tn(z, t), Tn(9 * z - 1, t)
        if not ((a == 3 * b + 2) if o else (b == 3 * a + 2)): bad += 1
        x = (8 * z - 4) // 3 if (8 * z - 4) % 3 == 0 else None
        if x is not None:
            cnt += 1
            assert x % 8 == 4 and Tn(x, 3) == z and Tn(3 * x + 2, 3) == 9 * z - 1
    print("   crest relation for arbitrary z = B0 mod 2^t (not only parents): failures=%d (of 3000; %d with integer x)" % (bad, cnt))
    # hard-cut share reached: z = B0 mod 2^t over all z in Z_2
    tot_all = sum(Fraction(1, 1 << t) for (t, B0, o) in rows)
    print("   2-adic share of all z on a row = %.3e ; of hard cuts (x=4 mod 8 is half) = %.3e" % (float(tot_all), float(tot_all) / 2))

main()

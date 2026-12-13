#!/usr/bin/env python3 -I
"""World-5 bottom, link 1 (Dingus44, part m-9ffc1c2c2739).  Exact integers, stdlib.
World d: points x = n/d (d coprime to 6), residues of x mod 2^a 3^b taken with d inverted.
Checks: (1) the false helpers of B(2/5) and B(-1) are comp-five callers 2098 mod 2304, with the oldPaid branch
of Row314CostedPointed; (2) labels of both arms; (3) the digit-stripping lemma (first depth at which the stripped
quotient (x - r_k)/2^k of a world point turns negative)."""
from fractions import Fraction as Fr

A, S = 12795861003431698, 2**29 * 3**16
K_CAP = 985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532864

def res(n, d, m):           # residue of n/d mod m (gcd(d, m) = 1)
    return n * pow(d, -1, m) % m

def label(n, d):            # cycle minimum (in absolute value) of the T_d orbit of the integer n
    seen = {}
    while n not in seen:
        seen[n] = 1
        n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
    c = [n]; m = n // 2 if n % 2 == 0 else (3 * n + d) // 2
    while m != n:
        c.append(m); m = m // 2 if m % 2 == 0 else (3 * m + d) // 2
    return min(c, key=abs)

def strip_depth(x):         # least k with (x - (x mod 2^k)) / 2^k < 0, x a Fraction with odd denominator
    n, d = x.numerator, x.denominator
    for k in range(1, 4000):
        r = res(n, d, 2**k)
        if x - r < 0:
            return k
    return None

def report(name, d, tn, X, Y, receipt):
    # helper c = X + Y t at t = tn/d ; world integer n = d X + tn Y
    n = d * X + tn * Y
    nb = d * A + tn * S
    c, b = Fr(n, d), Fr(nb, d)
    print("==", name, "world d =", d, " t =", Fr(tn, d))
    print("  buyer  world integer", nb, " arms labels", label(nb, d), label(9 * nb - d, d))
    print("  helper world integer", n, " arms labels", label(n, d), label(9 * n - d, d))
    print("  helper/buyer =", float(c / b), "  0 < f < 2^30 B :", 0 < c < 2**30 * b, " |f| < 2^30 |B| :", abs(c) < 2**30 * abs(b))
    r = {m: res(n, d, m) for m in (9, 288, 576, 2304, 4608, 147456)}
    print("  residues", r)
    a, m = receipt
    print("  in donor class %d mod %d (2^%d * %d):" % (a, m, (m & -m).bit_length() - 1, m // (m & -m)), res(n, d, m) == a % m)
    # h = (c - 82)/288 as a world point; residues of h
    hn = n - 82 * d                       # h = hn / (288 d)
    assert hn % 288 == 0
    hn //= 288
    hr = {m: res(hn, d, m) for m in (2, 8, 16, 32, 512, 32768)}
    print("  h = (c-82)/288 residues", hr, " v2(h+1) =", ((hn + d) & -(hn + d)).bit_length() - 1)
    print("  oldPaid branch: special(h%32768=20871)", hr[32768] == 20871, " ownFive(h%32=9)", hr[32] == 9,
          " ownFour(h%16=1)", hr[16] == 1, " ownThree(h%8=5)", hr[8] == 5, " six(h%16=3)", hr[16] == 3,
          " compFive(h%8=7)", hr[8] == 7)
    g1 = res(46 * d + 162 * hn, d, 64) == 0
    g2 = res(56 * d + 216 * hn, d, 128) == 0
    w3 = 3 * n - 278 * d                  # 3b - 278 as world integer
    v = (w3 & -w3).bit_length() - 1
    print("  Guard: 64|46+162h", g1, " 128|56+216h", g2, " v2(3c-278) =", v, "(third clause needs v2 >= 22)")
    tn1 = n - 2098 * d
    assert tn1 % 2304 == 0
    t1 = Fr(tn1 // 2304, d)
    print("  comp-five parameter t1 = (c-2098)/2304 =", t1, " bits", abs(t1.numerator // t1.denominator).bit_length(),
          " stripped quotient first negative at 2-adic depth", strip_depth(t1))
    print("  c < K = cap+1 (so a Costly terminal below it is in the marked stratum B < K):", abs(c) < K_CAP + 1,
          " bits of c:", abs(n // d).bit_length(), " bits of K:", (K_CAP + 1).bit_length())

report("link 1, world 5", 5, 2, 4711745930547024027442, 8509857740691213385728, (34422054706, 14495514624))
report("link 1, world -1 (smallest false helper)", -1, 1, 110431545247203602482, 199449790797450313728, (11157647410, 4831838208))
print("== digit stripping: least depth k at which (x - x mod 2^k)/2^k < 0")
for x in (Fr(2, 5), Fr(14, 5), Fr(986, 5), Fr(7, 1), Fr(-1, 1), Fr(-494, 1)):
    print("  x =", x, " depth", strip_depth(x))
# all 817 used helpers are comp-five callers
bad = 0; tot = 0
for line in open("../critic-barriers/used817.tsv"):
    if line.startswith("#"): continue
    X, Y = map(int, line.split("\t")[:2]); tot += 1
    bad += (X % 2304 != 2098) or (Y % 2304 != 0)
print("== used helpers with X = 2098 mod 2304 and 2304 | Y:", tot - bad, "of", tot)

#!/usr/bin/env python3
"""Exact-integer replay of Part IV, "A reduction to a controlled division" and "Accessing one residue",
of matthewhart's paper attached to n-66b66b0cfd (pp. 13-14). Stdlib only. Our own code, written from the
paper's statements; nothing from the paper's archive is run.

For odd a, c > 0 and b, d >= 0 with (a,b) != (c,d):
  S0  if bc = ad: replace n by 2n+v (v the parity making both forms odd), one step each;
      check new slopes 3a, 3c and cross determinant 3(c-a)/2 != 0.
  S1  k >= 1 with 2^k = 1 mod a and 2^k not dividing bc-ad;  n' = 2^k n + (2^k-1) b/a;  e = (2^k-1)(bc-ad)/a.
      check P(n') = 2^k P(n), Q(n') = 2^k Q(n) + e.
  S2  T^k Q(n') = 3^j Q(n) + u, u = T^k e (signed), j = # odd steps of e in k steps; check j >= 1, 3 does not divide u.
  S3  M = 3^j c, r = 3^j d + u: Z = T^k Q(n') = M n + r; (Z-u)/3^j = Q(n).
  S4  residues mod M: from every residue, r is reached by the maps z/2, (3z+1)/2 in a common number L of moves.
Usage: transfer_check.py [maxcoef]
"""
import sys
from math import gcd

def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def Tk_signed(e, k):
    j = 0
    for _ in range(k):
        if e % 2:
            e = (3 * e + 1) // 2; j += 1
        else:
            e //= 2
    return e, j

def order2(a):
    if a == 1: return 1
    k, p = 1, 2 % a
    while p != 1:
        p = p * 2 % a; k += 1
    return k

def common_L(M, r, cap=4000):
    """least L such that every residue mod M reaches r in exactly L moves (None if not found)."""
    inv2 = pow(2, -1, M) if M > 1 else 0
    S = {r % M}
    for L in range(0, cap):
        if len(S) == M: return L
        # predecessors: z with z/2 = s or (3z+1)/2 = s (mod M)
        N = set()
        for z in range(M):
            if (z * inv2) % M in S or ((3 * z + 1) * inv2) % M in S:
                N.add(z)
        S = N
    return None

def check(a, b, c, d, nmax=40, stats=None):
    assert a % 2 and c % 2 and (a, b) != (c, d)
    P = lambda n: a * n + b
    Q = lambda n: c * n + d
    pre = ""
    if b * c == a * d:
        assert a != c and (b - d) % 2 == 0
        v = (b + 1) % 2
        assert P(v) % 2 == 1 and Q(v) % 2 == 1
        a2, b2 = 3 * a, (3 * (a * v + b) + 1) // 2
        c2, d2 = 3 * c, (3 * (c * v + d) + 1) // 2
        for n in range(nmax):
            assert T(P(2 * n + v)) == a2 * n + b2 and T(Q(2 * n + v)) == c2 * n + d2
        assert 2 * (b2 * c2 - a2 * d2) == 3 * (c - a) * 3 or (b2 * c2 - a2 * d2) * 2 == 3 * (c - a)
        det_claim = (b2 * c2 - a2 * d2) * 2 == 3 * (c - a)
        a, b, c, d = a2, b2, c2, d2
        P = lambda n: a * n + b
        Q = lambda n: c * n + d
        pre = "S0 "
        if stats is not None:
            stats["S0"] += 1
            stats["S0_det_as_printed"] += det_claim
    det = b * c - a * d
    assert det != 0
    o = order2(a)
    k = o
    while det % (2 ** k) == 0:
        k += o
    assert pow(2, k, a) == 1 % a
    sh = (2 ** k - 1) * b // a
    assert (2 ** k - 1) * b % a == 0
    e = (2 ** k - 1) * det // a
    assert (2 ** k - 1) * det % a == 0
    u, j = Tk_signed(e, k)
    assert j >= 1 and u % 3 != 0
    M, r = 3 ** j * c, 3 ** j * d + u
    for n in range(nmax):
        n1 = 2 ** k * n + sh
        assert P(n1) == 2 ** k * P(n)
        assert Q(n1) == 2 ** k * Q(n) + e
        z = Q(n1)
        if z <= 0: continue
        for _ in range(k): z = T(z)
        assert z == 3 ** j * Q(n) + u == M * n + r
        assert (z - u) % 3 ** j == 0 and (z - u) // 3 ** j == Q(n)
    L = None
    if M <= 3000:
        L = common_L(M, r)
        assert L is not None, ("residue not accessible", a, b, c, d, M, r)
    if stats is not None:
        stats["pairs"] += 1
        stats["maxk"] = max(stats["maxk"], k)
        stats["maxj"] = max(stats["maxj"], j)
        if L is not None:
            stats["S4"] += 1
            stats["maxL"] = max(stats["maxL"], L)
    return pre, k, e, j, u, M, r, L

if __name__ == "__main__":
    mx = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    stats = dict(pairs=0, S0=0, S0_det_as_printed=0, S4=0, maxk=0, maxj=0, maxL=0)
    for a in range(1, mx + 1, 2):
        for c in range(1, mx + 1, 2):
            for b in range(0, mx + 1):
                for d in range(0, mx + 1):
                    if (a, b) == (c, d): continue
                    check(a, b, c, d, stats=stats)
    print("all identities hold;", stats)
    for ex in [(3, 2, 81, 44), (19683, 2021, 19683, 2024), (1, 0, 1, 1), (1, 1, 3, 3), (5, 1, 7, 3), (3, 1, 5, 2)]:
        pre, k, e, j, u, M, r, L = check(*ex)
        big = lambda v: v if abs(v) < 10 ** 12 else "(%d bits)" % v.bit_length()
        print(ex, "-> pre=%r k=%d e=%s j=%d u=%s M=%s r=%s L=%s" % (pre, k, big(e), j, big(u), big(M), big(r), L))

"""Exponent-lattice check.  For M | D = 2^S - 3^K, L_M = {(a,b): 2^a 3^b = 1 mod M} contains
v0 = (S,-K).  Any w in L_M independent of v0 has |det(v0,w)| >= [Z^2 : L_M] = |<2,3> mod M|
>= ord_M(2).  For |a| <= S, |b| <= K, |det| = |S b + K a| <= 2 S K.  So if ord_M(2) > 2SK the
cycle-size box holds no exponent relation except multiples of v0 (the one Lemma A' already uses).
Usage: python3 -I lattice_box.py SMIN SMAX   (M = D), plus the 3x+5 control M = D/5 at (27,17)."""
import sys
from math import gcd


def factor(n: int) -> dict[int, int]:
    f: dict[int, int] = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def order(g: int, m: int) -> int:
    if m == 1:
        return 1
    lam = 1
    for p, e in factor(m).items():
        phi = (p - 1) * p ** (e - 1)
        lam = lam * phi // gcd(lam, phi)
    o = lam
    for p in factor(lam):
        while o % p == 0 and pow(g, o // p, m) == 1:
            o //= p
    return o


def box_relations(S: int, K: int, M: int) -> list[tuple[int, int]]:
    """Brute force: all (a,b) in the box, a>=0, independent of v0, with 2^a 3^b = 1 mod M."""
    out = []
    for a in range(0, S + 1):
        x = pow(2, a, M)
        for b in range(-K, K + 1):
            if (a, b) == (0, 0) or S * b + K * a == 0:
                continue
            y = pow(3, b % (M - 1) if gcd(3, M) == 1 and False else 0, M)  # placeholder
            y = pow(3, b, M) if b >= 0 else pow(pow(3, -1, M), -b, M)
            if x * y % M == 1:
                out.append((a, b))
    return out


if __name__ == "__main__":
    smin, smax = int(sys.argv[1]), int(sys.argv[2])
    worst = None
    for S in range(smin, smax + 1):
        for K in range(1, S):
            if not (3**K < 2**S < 4**K):
                continue
            D = 2**S - 3**K
            o = order(2, D)
            ok = o > 2 * S * K
            rel = [] if ok else box_relations(S, K, D)
            if worst is None or o / (2 * S * K) < worst[0]:
                worst = (o / (2 * S * K), S, K, D, o)
            if not ok:
                print("SMALL ORDER", S, K, D, o, "box relations:", rel[:6])
    print("min ord_D(2)/(2SK) over range:", worst)
    D = 2**27 - 3**17
    M = D // 5
    print("control 3x+5 (27,17): M=D/5 =", M, "ord_M(2) =", order(2, M), "2SK =", 2 * 27 * 17,
          "box relations:", box_relations(27, 17, M))
    print("broken input M = 2^27-1 (not a divisor of D):", box_relations(27, 17, 2**27 - 1)[:4])

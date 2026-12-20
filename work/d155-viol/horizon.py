"""Horizon Q(V) of the order inequality (Dingus155, stdlib, decimal 120 digits; brute-force cross-check for small V).

A terminal y >= V of 3x+1 (no orbit point below y) with q odd steps among its first j steps satisfies
2^j / 3^q <= (1 + 1/(3y))^q, so a contracting prefix (2^j > 3^q) needs 0 < j - q*log2(3) <= q / (3 V ln 2).
Q(V) = least q for which some j satisfies this.  For q < Q(V) every prefix of a terminal y >= V has 2^j < 3^q,
which is the 3x-1 form of the inequality: below the horizon the two signs impose the same constraint.
"""
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 120
LN2 = Decimal(2).ln()
ALPHA = Decimal(3).ln() / LN2


def cf(x: Decimal, n: int) -> list[int]:
    out = []
    for _ in range(n):
        a = int(x)
        out.append(a)
        x = 1 / (x - a)
    return out


def horizon(V: int) -> tuple[int, int]:
    eps = 1 / (3 * Decimal(V) * LN2)
    a = cf(ALPHA, 60)
    p0, q0, p1, q1 = 1, 0, a[0], 1  # convergents p_{k-1}/q_{k-1}, p_k/q_k
    for k in range(1, len(a)):
        # intermediates between p_{k-1} and p_{k+1} lie on the side of p_{k+1}; upper side when k+1 is odd
        if (k % 2) == 1:
            for t in range(1, a[k] + 1):
                p, q = p0 + t * p1, q0 + t * q1
                if 0 < Decimal(p) - q * ALPHA <= q * eps:
                    return q, p
        p0, q0, p1, q1 = p1, q1, a[k] * p1 + p0, a[k] * q1 + q0
    raise RuntimeError("increase the number of partial quotients")


def brute(V: int, d: int = 1) -> tuple[int, int]:
    """World 3x+d, d > 0: a terminal y >= V has 2^j / 3^q <= (1 + d/(3y))^q, so eps carries the factor d."""
    eps = d / (3 * Decimal(V) * LN2)
    q = 1
    while True:
        j = int(q * ALPHA) + 1
        if Decimal(j) - q * ALPHA <= q * eps:
            return q, j
        q += 1


if __name__ == "__main__":
    for e in (4, 8, 12, 16, 20):
        assert horizon(1 << e) == brute(1 << e), e
    print("cross-check with brute force at V = 2^4..2^20: ok")
    for e in (10, 20, 30, 40, 50, 60, 68, 71, 80, 100):
        q, j = horizon(1 << e)
        print(f"V = 2^{e:<3d}  Q(V) = {q}  (j = {j}, j/q - log2 3 = {float(Decimal(j) / q - ALPHA):.3e})")
    # control with teeth: the (65,41) world 3x + (2^65 - 3^41), whose balanced cycle has minimum about 2^68.3
    d = 2**65 - 3**41
    q, j = brute(int(2**68.3), d)
    print(f"world 3x+{d}: horizon at V = 2^68.3 is Q = {q} (j = {j}); in 3x+1 it is {horizon(1 << 68)[0]}")
    # where the real cycles sit: (j, q) = (2, 1) for the 3x+1 cycle {1, 2}
    print("trivial cycle: (j, q) = (2, 1), 2^2 - 3 = 1, y <= P/(2^j - 3^q) = 1")

"""Finite checks for the two first lemmas of the Tao §5 plan (stdlib only).

L2: sum_{M0<=M<=M1, M = a mod q} 1/M <= 1/M0 + log(M1/M0)/q  (needs M0 <= M1).
L3: for each tuple as of positive ints (length n, weight w), the odd N with
    syracuse valuation list a^(n)(N) = as form exactly one odd class mod 2^(w+1).
Bounds fixed in advance: L2 all q<=12, a<q, 1<=M0<=M1<=300; L3 all tuples with
w<=9 (n<=w), N odd < 2^(w+1) * 8 (eight periods).
"""
import itertools
import math
from fractions import Fraction


def syr(n: int) -> tuple[int, int]:
    m = 3 * n + 1
    a = 0
    while m % 2 == 0:
        m //= 2
        a += 1
    return m, a


def vals(N: int, n: int) -> tuple[int, ...]:
    out = []
    for _ in range(n):
        N, a = syr(N)
        out.append(a)
    return tuple(out)


def check_l2() -> None:
    worst = -1.0
    for q in range(1, 13):
        for a in range(q):
            for M0 in range(1, 301):
                s = 0.0
                for M1 in range(M0, 301):
                    if M1 % q == a:
                        s += 1.0 / M1
                    rhs = 1.0 / M0 + math.log(M1 / M0) / q
                    worst = max(worst, s - rhs)
                    assert s <= rhs + 1e-12, (q, a, M0, M1, s, rhs)
    print("L2 ok, max(LHS-RHS) =", worst)
    # negative control: drop M0 <= M1 -> RHS can be negative while LHS = 0
    M0, M1, q = 10**6, 1, 1
    print("L2 control (M1<M0): RHS =", 1 / M0 + math.log(M1 / M0) / q, "< 0 = LHS")


def compositions(w: int):
    for n in range(0, w + 1):
        if n == 0:
            if w == 0:
                yield ()
            continue
        for cuts in itertools.combinations(range(1, w), n - 1):
            parts = [b - a for a, b in zip((0,) + cuts, cuts + (w,))]
            yield tuple(parts)


def check_l3() -> None:
    count = 0
    for w in range(0, 10):
        mod = 2 ** (w + 1)
        for tup in compositions(w):
            n = len(tup)
            res = {N % mod for N in range(1, 8 * mod, 2) if vals(N, n) == tup}
            assert len(res) == 1, (tup, res)
            (r,) = res
            assert r % 2 == 1
            # every N in the class (within range) has this tuple
            assert all(vals(N, n) == tup for N in range(r, 8 * mod, mod))
            count += 1
    print("L3 ok on", count, "tuples (w<=9)")
    # negative control: modulus 2^w instead of 2^(w+1) must fail (class not exact)
    tup, w = (1, 2), 3
    bad = [N for N in range(3, 200, 2 ** w) if vals(N, 2) != tup]
    print("L3 control: N = 3 mod 2^w but tuple != (1,2):", bad[:4], "-> 2^w is too coarse")
    assert bad
    _ = Fraction


if __name__ == "__main__":
    check_l2()
    check_l3()

"""Apply @joshuaalsalihi's finite inequality (n-6f14ec9354, (1)-(2)) to cycles of the
a=1/2 delayed-jump family under Dingus174's height budget (n-a7b4441d80, Cor. C).

Coordinates: Dingus u_k (blocks (9u+7)/8 for b=0, (9u+5)/8 for b=1); Josh y with
8y' = 9y + e, e in {0,1}. Map y = (u+5)/2, e = 1 - b (checked below).
Budget: log2 u0 < 21.1*log2(S) + 4.5 with S <= 3.7 n (Dingus), so
log2(z0+1) <= 21.1*log2(3.7 n) + 4.5 (+1 slack) with z0 = y0 = (u0+5)/2 <= u0.

Rectangle: d rows of L labels from block 0; each row = free prefix of a letters +
suffix from a list of s words. Josh: if (z0+1) R^k <= A^w  (1), A=8^L, R=(9/8)^L,
then (H+1)^k <= (kH+1) [ (kH+1)^(s-1) (1 + kH 9^a) ]^w  (2), H+1 <= R, k+w-1 <= d.
A violation of (2) under (1) excludes the class.
"""
from math import log2, floor
from fractions import Fraction


def check_map(trials: int = 2000) -> None:
    import random
    rnd = random.Random(1)
    ok = 0
    for _ in range(trials):
        n = rnd.randint(1, 6)
        b = [rnd.randint(0, 1) for _ in range(n)]
        # least positive u0 that follows the blocks: brute force over residues mod 8^n
        for u0 in range(1, 8 ** n * 2 + 1, 2):
            u = u0
            good = True
            for bk in b:
                num = 9 * u + (7 if bk == 0 else 5)
                if num % 8:
                    good = False
                    break
                u = num // 8
            if good:
                break
        # replay with plain T and in y coordinates
        u = u0
        y = (u0 + 5) // 2
        assert (u0 + 5) % 2 == 0
        for idx, bk in enumerate(b):
            seq = [1, 0, 1] if bk == 0 else [1, 1, 0]
            for bit in seq:
                assert u % 2 == bit
                u = (3 * u + 1) // 2 if bit else u // 2
            if idx == n - 1:
                break  # u_n may be even: the y path has n-1 integral steps
            e = 1 - bk
            assert (9 * y + e) % 8 == 0
            y = (9 * y + e) // 8
            assert y == (u + 5) // 2
        ok += 1
        if n > 6:
            pass
    print(f"map check: {ok} random words, y=(u+5)/2 and e=1-b replay with plain T")


def budget_bits(n: int) -> float:
    return 21.1 * log2(3.7 * n) + 4.5 + 1.0


def violates(n: int, L: int, d: int, k: int, w: int, a: int, s: int) -> bool:
    """Log-scale test of (1) and a violation of (2)."""
    if k < 1 or w < 1 or k + w - 1 > d or d * L > n or a > L:
        return False
    lr = L * log2(9 / 8)
    if budget_bits(n) + k * lr > 3 * w * L:
        return False
    H1 = floor((9 / 8) ** L) if L < 400 else None
    lH1 = log2(H1) if H1 else lr  # log2(H+1); H+1 = floor(R) <= R
    lkH = log2(k) + lH1  # log2(kH+1) up to rounding
    rhs = lkH + w * ((s - 1) * lkH + max(lkH + a * log2(9), 0) + 1e-9)
    return k * lH1 > rhs + 1.0  # one bit margin


def best_alpha(n: int, s: int) -> tuple[float, tuple]:
    best = (0.0, None)
    for lgL in [x / 4 for x in range(16, 4 * int(log2(n)))]:
        L = int(2 ** lgL)
        if L < 8 or L > n:
            continue
        d = n // L
        if d < 2:
            continue
        for kf in [i / 40 for i in range(1, 40)]:
            k = max(1, int(kf * d))
            w = d + 1 - k
            # largest a with violation, binary search
            lo, hi = -1, L
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if violates(n, L, d, k, w, mid, s):
                    lo = mid
                else:
                    hi = mid
            if lo >= 0 and lo / L > best[0]:
                best = (lo / L, (L, d, k, w, lo))
    return best


def exact_check(n: int, L: int, d: int, k: int, w: int, a: int, s: int) -> bool:
    """Exact integer version of (1) with z0+1 = 2^ceil(budget) and of the violation of (2)."""
    A, B = 8 ** L, 9 ** L
    H = B // A - 1  # H+1 = floor(R) <= R
    zb = 2 ** int(budget_bits(n) + 1)  # >= z0+1
    c1 = zb * B ** k <= A ** k * A ** w  # (z0+1) R^k <= A^w  <=>  zb B^k <= A^(k+w)
    lhs = (H + 1) ** k
    rhs = (k * H + 1) * ((k * H + 1) ** (s - 1) * (1 + k * H * 9 ** a)) ** w
    return c1 and lhs > rhs and k + w - 1 <= d and d * L <= n


if __name__ == "__main__":
    check_map(300)
    print("limit (3 - s log2(9/8))/log2 9:", {s: round((3 - s * log2(9 / 8)) / log2(9), 3) for s in (1, 2, 4, 8, 17)})
    rows = []
    for lgn in (16, 20, 24, 30, 40, 60, 100):
        n = 2 ** lgn
        line = [f"n=2^{lgn} budget={budget_bits(n):.0f} bits"]
        for s in (1, 2, 4, 8, 17):
            al, par = best_alpha(n, s)
            ex = exact_check(n, *par, s) if par and lgn <= 24 else None
            line.append(f"s={s}: a/L<={al:.3f} {par} exact={ex}")
        print(" | ".join(line))

"""Balls of crossed equal-clock cells: read 'j a ap cr U V' lines (cells.c), keep usable ones,
report per-(j,m) counts, union-bound sum and exact union measure in 1+9Z_3."""
import sys
from collections import Counter
from fractions import Fraction as F


def ball(j: int, a: int, ap: int, cr: int, U: int, V: int) -> tuple[int, int] | None:
    """Ball of b-values covered: b = V + 3^(a-2) t where c = cr + 2^j t; require c = 1 mod 9, b = 1 mod 9."""
    assert a == ap + 4 and U == 9 * V - 1
    t1 = ((1 - cr) * pow(2, -j, 9)) % 9
    mod = 3 ** a
    beta = (V + 3 ** (a - 2) * t1) % mod
    if beta % 9 != 1:
        return None
    return beta, a


def union_measure(balls: list[tuple[int, int]]) -> F:
    """Haar measure (relative to 1+9Z_3) of a union of balls beta + 3^m Z_3."""
    balls = sorted(set(balls), key=lambda x: x[1])
    kept: dict[int, set[int]] = {}
    tot = F(0)
    for beta, m in balls:
        if any(beta % 3 ** k in s for k, s in kept.items() if k <= m):
            continue
        kept.setdefault(m, set()).add(beta)
        tot += F(9, 3 ** m)
    return tot


def main() -> None:
    cnt: Counter = Counter()
    use: Counter = Counter()
    bl = []
    for line in open(sys.argv[1]):
        j, a, ap, cr, U, V = map(int, line.split())
        cnt[(j, a)] += 1
        b = ball(j, a, ap, cr, U, V)
        if b:
            use[(j, a)] += 1
            bl.append(b)
    s = sum(F(9, 3 ** m) * c for (j, m), c in use.items())
    for k in sorted(cnt):
        print(k, cnt[k], use[k])
    print("cells", sum(cnt.values()), "usable", len(bl), "unionbound", float(s), "union", float(union_measure(bl)))


if __name__ == "__main__":
    main()

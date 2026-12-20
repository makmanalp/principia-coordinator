"""Anton's fixed-pair target transcribed to the 3x+d world (here used for d = -1).

T_d(x) = x/2 (x even), (3x+d)/2 (x odd); f(x) = [T_d-orbit of x reaches 1].  In 3x-1, 1 is a fixed
point and other cycles exist ({5,7,10}, {17,...}).  Column r at depth k: n -> 2^k n + r; normalization
(3^t, T_d^k(r)).  For every pair r < r' with distinct normalizations and octave [X, 2X): n10 = #{n :
f(P n) = 1, f(Q n) = 0}, n01 the reverse; print min over pairs of min(n10, n01)/X.
Written independently of work/p196 (same statement, new code).
"""

from __future__ import annotations

import sys

memo: dict[int, bool] = {}


def make_t(d: int):
    def t(x: int) -> int:
        return x // 2 if x % 2 == 0 else (3 * x + d) // 2
    return t


def reaches1(x: int, t) -> bool:
    path: list[int] = []
    seen: set[int] = set()
    y = x
    while y not in memo:
        if y == 1:
            memo[1] = True
            break
        if y in seen:
            memo[y] = False
            break
        seen.add(y)
        path.append(y)
        y = t(y)
    v = memo[y]
    for z in path:
        memo[z] = v
    return v


def main() -> None:
    d, kmax = int(sys.argv[1]), int(sys.argv[2])
    jlist = [int(x) for x in sys.argv[3:]]
    t = make_t(d)
    for k in range(1, kmax + 1):
        norms: dict[int, tuple[int, int]] = {}
        for r in range(2**k):
            tt, b = 0, r
            for _ in range(k):
                tt += b % 2
                b = t(b)
            norms[r] = (3**tt, b)
        for j in jlist:
            X = 2**j
            lab = {r: [reaches1(2**k * n + r, t) for n in range(X, 2 * X)] for r in range(2**k)}
            dens = sum(sum(v) for v in lab.values()) / (X * 2**k)
            npairs = oneway = 0
            best: tuple[float, tuple[int, int, int, int] | None] = (2.0, None)
            for r in range(2**k):
                for r2 in range(r + 1, 2**k):
                    if norms[r] == norms[r2]:
                        continue
                    npairs += 1
                    a, b = lab[r], lab[r2]
                    n10 = sum(1 for u, v in zip(a, b) if u and not v)
                    n01 = sum(1 for u, v in zip(a, b) if v and not u)
                    oneway += n10 == 0 or n01 == 0
                    if min(n10, n01) / X < best[0]:
                        best = (min(n10, n01) / X, (r, r2, n10, n01))
            print(f"d={d} k={k} X=2^{j}: density(f=1)={dens:.4f} pairs={npairs} one-way={oneway} "
                  f"min share={best[0]:.4f} at (r,r',n10,n01)={best[1]}", flush=True)


if __name__ == "__main__":
    main()

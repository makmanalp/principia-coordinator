"""3x+5 column pairs: both orientation counts of f = [T5-orbit reaches 1] on dyadic octaves.

Independent of work/p194 (written from the statement).  T5(x) = x/2 (x even), (3x+5)/2 (x odd).
Column r at depth k: n -> 2^k n + r; its 3x+5 normalization is (3^t, T5^k(r)), t = #odd steps.
For each k <= KMAX and octave [X, 2X), X = 2^j, j in JLIST, and every pair r < r' with distinct
normalizations: n10 = #{n : f(2^k n + r) = 1, f(2^k n + r') = 0}, n01 the reverse.
Prints, per (k, X): #pairs, #pairs with n10 = 0 or n01 = 0, and min over pairs of min(n10, n01) / X.
"""

from __future__ import annotations

import sys

CYC1 = {1, 2, 4}
memo: dict[int, bool] = {}


def t5(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 5) // 2


def reaches1(x: int) -> bool:
    path: list[int] = []
    seen: set[int] = set()
    y = x
    while y not in memo:
        if y in CYC1:
            memo[y] = True
            break
        if y in seen:  # closed a cycle other than {1,2,4}
            memo[y] = False
            break
        seen.add(y)
        path.append(y)
        y = t5(y)
    v = memo[y]
    for z in path:
        memo[z] = v
    return v


def norm5(k: int, r: int) -> tuple[int, int]:
    t, b = 0, r
    for _ in range(k):
        if b % 2:
            t += 1
        b = t5(b)
    return 3**t, b


def main() -> None:
    kmax = int(sys.argv[1])
    jlist = [int(x) for x in sys.argv[2:]]
    for k in range(1, kmax + 1):
        cols = list(range(2**k))
        norms = {r: norm5(k, r) for r in cols}
        for j in jlist:
            X = 2**j
            lab = {r: [reaches1(2**k * n + r) for n in range(X, 2 * X)] for r in cols}
            npairs = oneway = 0
            best = (2.0, None)
            for i, r in enumerate(cols):
                for r2 in cols[i + 1 :]:
                    if norms[r] == norms[r2]:
                        continue
                    npairs += 1
                    a, b = lab[r], lab[r2]
                    n10 = sum(1 for u, v in zip(a, b) if u and not v)
                    n01 = sum(1 for u, v in zip(a, b) if v and not u)
                    if n10 == 0 or n01 == 0:
                        oneway += 1
                    sh = min(n10, n01) / X
                    if sh < best[0]:
                        best = (sh, (r, r2, n10, n01))
            print(f"k={k} X=2^{j}: pairs={npairs} one-way={oneway} min share={best[0]:.4f} at (r,r',n10,n01)={best[1]}", flush=True)


if __name__ == "__main__":
    main()

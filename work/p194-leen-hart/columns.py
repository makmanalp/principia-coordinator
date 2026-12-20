"""Count distinct Lean-normalized forms of binary columns 2^k n + r (r < 2^k).

Independent of anton/Codex code. Normalization follows AffineCriterionBase.AffineForm.norm
literally: while the slope a is even, stepEven: b even -> (a/2, b/2), else (3(a/2), (3b+d)/2)
(d = 1 for Collatz; d = 5 for the 3x+5 control world). All intercepts here are >= 0, so
Lean's Int division agrees with Python floor division.

Usage: python3 -I columns.py KMAX [d]
"""

import math
import sys


def lean_norm(a: int, b: int, d: int = 1) -> tuple[int, int]:
    """Literal transcription of AffineForm.norm (recursion unrolled)."""
    while a % 2 == 0:
        if b % 2 == 0:
            a, b = a // 2, b // 2
        else:
            a, b = 3 * (a // 2), (3 * b + d) // 2
    return a, b


def step(x: int, d: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


def forms_incremental(kmax: int, d: int) -> list[list[tuple[int, int]]]:
    """Per depth k, list over r of (t, y) with y = T^k(r), t = #odd steps; built by
    T^k(r + 2^k) = T^k(r) + 3^t (both columns share the first k parities)."""
    out: list[list[tuple[int, int]]] = [[(0, 0)]]  # depth 0: r = 0, form n
    cur = [(0, 0)]
    for _k in range(1, kmax + 1):
        nxt: list[tuple[int, int]] = []
        for eps in (0, 1):
            for t, y in cur:
                yy = y + eps * 3**t
                if yy % 2 == 0:
                    nxt.append((t, yy // 2))
                else:
                    nxt.append((t + 1, (3 * yy + d) // 2))
        cur = nxt
        out.append(cur)
    return out


def main() -> None:
    kmax = int(sys.argv[1])
    d = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    allk = forms_incremental(kmax, d)
    # cross-check incremental order/content against literal Lean norm for small k
    for k in range(0, min(kmax, 12) + 1):
        lit = [lean_norm(2**k, r, d) for r in range(2**k)]
        inc = [(3**t, y) for t, y in allk[k]]
        assert lit == inc, f"mismatch at k={k}"
    print(f"# world 3x+{d}; literal Lean norm == incremental for k<=min(KMAX,12)")
    print("k  N_k  N_k/N_{k-1}  N_k^(1/k)  R_k(mod-3^t residues)  U_k=sum_t min(C(k,t),#y<2*3^t)  collisions")
    prev = None
    for k in range(1, kmax + 1):
        fs = allk[k]
        n_k = len(set(fs))
        # residue lower bound: distinct (t, y mod 3^t)
        r_k = len({(t, y % 3**t) for t, y in fs})
        # max intercept check: y < 2*3^t (paper bound, d=1); record max ratio
        u_k = sum(min(math.comb(k, t), 2 * 3**t) for t in range(k + 1))
        ratio = "" if prev is None else f"{n_k / prev:.4f}"
        print(f"{k:2d} {n_k:9d} {ratio:>7s} {n_k ** (1 / k):.4f} {r_k:9d} {u_k:9d} {2**k - n_k:9d}")
        prev = n_k
    k = kmax
    bad = [(t, y) for t, y in allk[k] if y >= (2 * 3**t if d == 1 else d * 2 * 3**t)]
    print(f"# depth {k}: intercepts violating y < 2*3^t (d=1) : {len(bad)}")
    by_t: dict[int, set[int]] = {}
    for t, y in allk[k]:
        by_t.setdefault(t, set()).add(y)
    print(f"# depth {k} per t: t C(k,t) distinct_y 2*3^(t-1)")
    for t in sorted(by_t):
        print(f"#  {t:2d} {math.comb(k, t):8d} {len(by_t[t]):8d} {2 * 3 ** max(t - 1, 0):10d}")


if __name__ == "__main__":
    main()

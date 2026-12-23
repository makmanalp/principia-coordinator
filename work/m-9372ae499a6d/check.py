"""Independent finite check for n-a7c37eea63 (Pandoro376, referee of m-9372ae499a6d).

Written from the note's statement, not from any code of the author.  Stdlib only.
Worlds 3x+c (odd c, 3 not dividing c), cycles of the odd map x -> (3x+c)/2^v.

For every cycle found (odd starts below XMAX) and every class of shifts satisfying the
note's condition (2) (integer offsets a_t, osc_t (A_{i+t} - a_t) <= 1 for every i), check
  S1  f_ti in {1,2}, b_i >= 1, 2^b y' = 3y + c f, y_t <= 2 y_u at every date,
      and all y <= 4m at the date of the minimum;
  S2  shifts in a class distinct mod q (sigma = s/q); witnesses when it fails;
  S3  Sidon (all nonzero ordered differences distinct) at every date; witnesses;
      word through clock L determines y mod 2^L; class bound N <= 8(L+2) 3^(5L/24);
  S4  matrix step: columns of D equal mod 2^p (Z = D, b = 0, G = E = 0) form classes with (2);
      J <= 2^(p r), r = rank_Q D;
  S5  corollary: d | K, eta = 2 - max osc of w on residue classes mod d, partition of size
      d*ceil(2/eta) satisfies (2).
Broken inputs: (B1) three-level classes (osc <= 2): Sidon failures expected;
               (B2) mutated ratio y_t <= 1.5 y_u: failure expected.
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction
from itertools import combinations

XMAX = 3000
STEPS = 2000


def odd_step(x: int, c: int) -> tuple[int, int]:
    y = 3 * x + c
    e = 0
    while y % 2 == 0:
        y //= 2
        e += 1
    return y, e


def cycles(c: int, xmax: int = XMAX) -> list[list[int]]:
    seen: set[int] = set()
    out: list[list[int]] = []
    for x0 in range(1, xmax, 2):
        if x0 % 3 == 0 and c % 3 != 0:
            pass
        x = x0
        path: list[int] = []
        pos: dict[int, int] = {}
        for _ in range(STEPS):
            if x in seen or x <= 0:
                break
            if x in pos:
                cyc = path[pos[x] :]
                out.append(cyc)
                seen.update(cyc)
                break
            pos[x] = len(path)
            path.append(x)
            x, _ = odd_step(x, c)
            if x > 10**15:
                break
        seen.update(path)
    return out


class Cycle:
    def __init__(self, xs: list[int], c: int) -> None:
        self.c = c
        self.K = len(xs)
        self.x = xs
        self.e = []
        for i, xi in enumerate(xs):
            y, e = odd_step(xi, c)
            assert y == xs[(i + 1) % self.K]
            self.e.append(e)
        self.S = sum(self.e)
        self.A = [0]
        for i in range(self.K):
            self.A.append(self.A[-1] + self.e[i])
        g = math.gcd(self.S, self.K)
        self.q = self.K // g
        self.m = min(xs)
        self.L = (8 * self.m).bit_length()  # floor(log2(8m)) + 1

    def Aat(self, j: int) -> int:
        k, r = divmod(j, self.K)
        return self.A[r] + k * self.S

    def xat(self, j: int) -> int:
        return self.x[j % self.K]


def class_ok(cy: Cycle, cls: list[tuple[int, int]], width: int) -> bool:
    for i in range(cy.K):
        v = [cy.Aat(i + t) - a for t, a in cls]
        if max(v) - min(v) > width:
            return False
    return True


def greedy_classes(cy: Cycle, width: int) -> list[list[tuple[int, int]]]:
    classes: list[list[tuple[int, int]]] = []
    for t in range(cy.K):
        placed = False
        for cls in classes:
            t0, a0 = cls[0]
            diffs = [cy.Aat(i + t) - cy.Aat(i + t0) + a0 for i in range(cy.K)]
            lo, hi = max(diffs) - width, min(diffs) + width
            for a in range(lo, hi + 1):
                if class_ok(cy, cls + [(t, a)], width):
                    cls.append((t, a))
                    placed = True
                    break
            if placed:
                break
        if not placed:
            classes.append([(t, 0)])
    return classes


def class_data(cy: Cycle, cls: list[tuple[int, int]]):
    K = cy.K
    B = [min(cy.Aat(i + t) - a for t, a in cls) for i in range(K + 1)]
    f = {t: [2 ** (cy.Aat(i + t) - a - B[i]) for i in range(K + 1)] for t, a in cls}
    y = {t: [f[t][i] * cy.xat(i + t) for i in range(K + 1)] for t, _ in cls}
    b = [B[i + 1] - B[i] for i in range(K)]
    return B, b, f, y


def sidon_fail(vals: list[int]) -> tuple[int, int, int, int] | None:
    seen: dict[int, tuple[int, int]] = {}
    for i, j in combinations(range(len(vals)), 2):
        for u, v in ((i, j), (j, i)):
            dlt = vals[u] - vals[v]
            if dlt in seen:
                return (*seen[dlt], u, v)
            seen[dlt] = (u, v)
    return None


def word_determines(cy: Cycle, cls, b, f, y, i0: int) -> bool:
    """Forcing word read from i0 through first crossing of clock L gives y mod 2^L."""
    L = cy.L
    M = 1 << L
    for t, _ in cls:
        beta, j, rhs = 0, 0, 0
        # 2^{beta_j} y_{i0+j} = 3^j y_{i0} + sum_k 3^{j-1-k} 2^{beta_k} c f_{i0+k}
        while beta < L:
            rhs = 3 * rhs + pow(2, beta) * cy.c * f[t][(i0 + j) % cy.K]
            beta += b[(i0 + j) % cy.K]
            j += 1
        y0 = (-rhs * pow(pow(3, j, M), -1, M)) % M
        if y0 != y[t][i0] % M:
            return False
    return True


def rank_q(rows: list[list[int]]) -> int:
    Mx = [[Fraction(v) for v in r] for r in rows]
    r = 0
    ncol = len(Mx[0])
    for col in range(ncol):
        piv = next((k for k in range(r, len(Mx)) if Mx[k][col] != 0), None)
        if piv is None:
            continue
        Mx[r], Mx[piv] = Mx[piv], Mx[r]
        for k in range(len(Mx)):
            if k != r and Mx[k][col] != 0:
                fac = Mx[k][col] / Mx[r][col]
                Mx[k] = [a - fac * bb for a, bb in zip(Mx[k], Mx[r])]
        r += 1
    return r


def bound(L: int) -> float:
    return 8 * (L + 2) * 3 ** (5 * L / 24)


def check_cycle(
    cy: Cycle, stats: dict[str, int], wit: list[str], verbose: bool
) -> None:
    K, c = cy.K, cy.c
    for width, tag in ((1, "two"), (2, "three")):
        classes = greedy_classes(cy, width)
        for cls in classes:
            assert class_ok(cy, cls, width)
            N = len(cls)
            B, b, f, y = class_data(cy, cls)
            ts = [t for t, _ in cls]
            if tag == "two":
                stats["classes"] += 1
                stats["maxN"] = max(stats["maxN"], N)
                assert all(v in (1, 2) for t in ts for v in f[t][:K])
                assert all(bi >= 1 for bi in b)
                for t in ts:
                    for i in range(K):
                        assert 2 ** b[i] * y[t][i + 1] == 3 * y[t][i] + c * f[t][i]
                for i in range(K):
                    col = [y[t][i] for t in ts]
                    assert max(col) <= 2 * min(col)
                    if max(col) * 2 > 3 * min(col):
                        stats["ratio15_fail"] += 1  # (B2) mutated constant 1.5
                # date of the minimum
                imin = cy.x.index(cy.m)
                i0 = (imin - ts[0]) % K
                assert all(y[t][i0] <= 4 * cy.m for t in ts)
                assert word_determines(cy, cls, b, f, y, i0)
                # S2 distinct mod q
                res = [t % cy.q for t in ts]
                if len(set(res)) < N:
                    stats["modq_fail"] += 1
                    if len(wit) < 40:
                        wit.append(
                            f"S2 c={c} K={K} S={cy.S} q={cy.q} m={cy.m} class={cls}"
                        )
                # S3 Sidon at every date
                for i in range(K):
                    sf = sidon_fail([y[t][i] for t in ts])
                    if sf:
                        stats["sidon_fail"] += 1
                        if len(wit) < 40:
                            wit.append(
                                f"S3 c={c} K={K} m={cy.m} date={i} class={cls} pairs={sf}"
                            )
                        break
                if N > bound(cy.L):
                    stats["bound_fail"] += 1
                    wit.append(f"BOUND c={c} K={K} N={N} L={cy.L}")
            else:
                if N >= 3:
                    stats["three_classes"] += 1
                    for i in range(K):
                        if sidon_fail([y[t][i] for t in ts]):
                            stats["three_sidon_fail"] += 1
                            if stats["three_sidon_fail"] <= 3:
                                wit.append(
                                    f"B1 three-level c={c} K={K} m={cy.m} date={i} class={cls}"
                                )
                            break
    # S4 matrix step with Z = D
    sig = Fraction(cy.S, K)
    D = [
        [cy.Aat(i + t) - cy.Aat(i) - math.floor(t * sig) for t in range(K)]
        for i in range(K)
    ]
    osc = max(max(r) - min(r) for r in D)
    p = max(1, math.ceil(math.log2(2 + osc)))
    cols: dict[tuple[int, ...], list[int]] = {}
    for t in range(K):
        cols.setdefault(tuple(D[i][t] % 2**p for i in range(K)), []).append(t)
    for ts in cols.values():
        cls = [(t, math.floor(t * sig)) for t in ts]
        assert class_ok(cy, cls, 1), "S4 failed"
    J = len(cols)
    if K <= 60:
        r = rank_q(D)
        assert J <= 2 ** (p * r)
    stats["S4"] += 1
    # S5 corollary
    w = [Fraction(cy.A[i]) - i * sig for i in range(K)]
    for d in range(1, K + 1):
        if K % d:
            continue
        mo = max(max(w[j::d]) - min(w[j::d]) for j in range(d))
        eta = 2 - mo
        if eta <= 0:
            continue
        eta = min(eta, Fraction(1))
        nb = math.ceil(2 / eta)
        groups: dict[tuple[int, int], list[tuple[int, int]]] = {}
        for t in range(K):
            fr = t * sig - math.floor(t * sig)
            groups.setdefault((t % d, math.floor(fr / (eta / 2))), []).append(
                (t, math.floor(t * sig))
            )
        assert len(groups) <= d * nb
        for cls in groups.values():
            assert class_ok(cy, cls, 1), f"S5 failed c={c} K={K} d={d}"
        stats["S5"] += 1


def main() -> None:
    worlds = [-1, 5, -5, 7, 11, 13, 29, 35, 37, 233, -139, 269] + list(
        range(41, 400, 2)
    )
    worlds = [c for c in dict.fromkeys(worlds) if c % 3]
    stats = dict(
        cycles=0,
        classes=0,
        maxN=0,
        modq_fail=0,
        sidon_fail=0,
        bound_fail=0,
        ratio15_fail=0,
        three_classes=0,
        three_sidon_fail=0,
        S4=0,
        S5=0,
        gcdgt1=0,
    )
    wit: list[str] = []
    for c in worlds:
        for xs in cycles(c):
            if len(xs) < 1:
                continue
            cy = Cycle(xs, c)
            if math.gcd(cy.x[0], c) != 1:
                continue  # scaled copy of a smaller world's cycle
            stats["cycles"] += 1
            if cy.q < cy.K:
                stats["gcdgt1"] += 1
            check_cycle(cy, stats, wit, False)
    print(stats)
    for wl in wit[:25]:
        print(wl)
    sys.stdout.flush()


if __name__ == "__main__":
    main()

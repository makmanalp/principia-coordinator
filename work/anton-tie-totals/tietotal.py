"""anton's signed tie total B(h) (n-1fef9d821e, Lean HLPhaseFlux.total) in the finite root-tree model.

Written from the Lean definitions (Collatz/Ledger/HLPhaseClock.lean, HLPhaseChain.lean, HLPhaseFlux.lean):
  Good x      : first Syracuse exponent > 1 along x, Sx, S^2x, ... equals 2  (HLRestartRaise.Good)
  H x         = e-2 (e even);  e-1 (e odd, Good(Sx));  e (e odd, not Good(Sx)),   e = nu2(3x+1)
  C x 0       = H x;   C x (k+1) = e(x) + C (Sx) k
  incoming    : X_0 = n_0;  X_{i+1} = S X_i if d_i = 1, else n_{i+1}
  Z_i         = X_i if d_i = 1; else the odd parent (2^p X_{i+1} - 1)/3 (p = 1 if X_{i+1} = 2 mod 3, else 2)
                raised d_i - p times by HLPhaseFlux.twice (Good x -> 2x+1; x = 4y+1 -> 4 twice(y) + 1;
                x = 2y+1 with y Good -> 4y+1)
  delta i k   = C(Z_i, k) - C(X_i, k);   total i k = sum_{j<k} delta (i+j) (k-j);   B(h) = total 0 h.

Data: the minimum rows of ../replay-anton-minphase/out_*.json (q = 3 root trees; q = 5, 7 controls).  The row's
choice n_{i+1} among tied minima is a free parameter; rules: "sticky" (n_{i+1} = S X_i whenever that is a
minimum, else the smallest minimizer) and "small" (always the smallest minimizer).  For q = 5, 7 the Q/D clock
correction does not exist, so H = 0 and delta j (k) is replaced by the raw price difference
s(S^k X_j) - s(S^{k-1} X_{j+1}) (the q = 3 'raw' variant is reported too, for comparison).

Price along an orbit: s(Sy) = s(y) + d_b - e(y) at offset b (score transport); s = 0 at a minimum.
Computed, stdlib, exact integers; nothing here is Lean-checked.  Finite trees are illustrations only: their
extrema are not evidence for a bound (svenullrich n-3398c59837: tie phenomena drift with the tree size B).

Usage: python3 -I tietotal.py ../replay-anton-minphase/out_*.json > OUT.txt
"""

from __future__ import annotations

import json
import math
import sys
from collections.abc import Callable
from dataclasses import dataclass
from functools import cache

# ----------------------------------------------------------------------------- arithmetic


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def syr(q: int, x: int) -> tuple[int, int]:
    y = q * x + 1
    e = v2(y)
    return y >> e, e


@cache
def good(x: int) -> bool:
    """HLRestartRaise.Good: the first Syracuse exponent > 1 is exactly 2 (q = 3)."""
    for _ in range(100000):
        y, e = syr(3, x)
        if e > 1:
            return e == 2
        x = y
    raise RuntimeError("no exponent > 1")


@cache
def H(x: int) -> int:
    y, e = syr(3, x)
    if e % 2 == 0:
        return e - 2
    return e - 1 if good(y) else e


def H_broken(x: int) -> int:
    """Negative control: drop the Good test (H = e - 1 for odd e)."""
    _, e = syr(3, x)
    return e - 2 if e % 2 == 0 else e - 1


def C(x: int, k: int, h: Callable[[int], int] = H) -> int:
    """Lean HLPhaseClock.C, iteratively."""
    tot = 0
    for _ in range(k):
        x, e = syr(3, x)
        tot += e
    return tot + h(x)


def twice(x: int) -> int:
    """HLPhaseFlux.twice: an odd y at the same phase and twice the price with C y k = C x k + 1."""
    if good(x):
        return 2 * x + 1
    if x % 4 == 1:  # x = 4y+1, y odd (exponent >= 3)
        return 4 * twice((x - 1) // 4) + 1
    y = (x - 1) // 2  # exponent 1, not Good: x = 2y+1 with y Good
    assert y % 2 == 1 and good(y), x
    return 4 * y + 1


def raise_(x: int, t: int) -> int:
    for _ in range(t):
        x = twice(x)
    return x


# ----------------------------------------------------------------------------- rows


@dataclass
class Row:
    name: str
    q: int
    root: int | None  # q = 3 root model: the root N; controls: None
    offs: list[int]  # consecutive certified offsets b_0 < ... < b_L (phases 0..L)
    best: dict[int, int]  # offset -> exponent c of the least unit score
    mins: dict[int, list[int]]  # offset -> unit minimizers

    def d(self, i: int) -> int:
        b = self.offs[i]
        return self.best[b] - self.best[b + 1]


def load(path: str) -> Row:
    with open(path) as f:
        r = json.load(f)
    q = r["q"]
    best = {int(b): int(c) for b, c in r["best"].items()}
    mins = {int(b): sorted(int(m) for m in v) for b, v in r["mins"].items()}
    edge = r["edge"] if r["root_only"] else max(best)
    bs = sorted(b for b in best if b <= edge)
    runs: list[list[int]] = [[bs[0]]]
    for b in bs[1:]:
        if b == runs[-1][-1] + 1:
            runs[-1].append(b)
        else:
            runs.append([b])
    run = runs[-1] if r["root_only"] else max(runs, key=len)
    kind = f"root {r['ref']}" if r["root_only"] else f"orbit of {r['ref']}"
    return Row(
        f"q={q} {kind}, B={r['B']:.0e}",
        q,
        r["ref"] if r["root_only"] else None,
        run,
        best,
        mins,
    )


def tsteps_to_root(N: int, x: int) -> tuple[int, int]:
    """(halvings t, odd steps k) of x before its first hit of N."""
    t = k = 0
    while x != N:
        if x & 1:
            x = 3 * x + 1
            k += 1
        else:
            x >>= 1
            t += 1
    return t, k


# ----------------------------------------------------------------------------- chain


def chain(row: Row, i0: int, rule: str) -> list[int]:
    """X_{i0}, X_{i0+1}, ..., X_L (unit minima)."""
    X = [row.mins[row.offs[i0]][0]]
    for i in range(i0, len(row.offs) - 1):
        y, _ = syr(row.q, X[-1])
        nxt = row.mins[row.offs[i + 1]]
        if row.q == 3 and row.d(i) == 1:
            assert y in nxt, ("d=1 successor not a minimum", row.name, i)
            X.append(y)
        elif rule == "sticky" and y in nxt:
            X.append(y)
        else:
            X.append(nxt[0])
    return X


def make_Z(row: Row, i0: int, X: list[int]) -> list[int]:
    Z = []
    for j in range(len(X) - 1):
        d = row.d(i0 + j)
        if d == 1:
            Z.append(X[j])
            continue
        y = X[j + 1]
        p = 1 if y % 3 == 2 else 2
        assert y % 3 != 0 and p <= d
        P = ((y << p) - 1) // 3
        assert 3 * P + 1 == y << p and P % 2 == 1
        Z.append(raise_(P, d - p))
    return Z


@dataclass
class Stats:
    B: list[int]  # B(h), h = 0..L-i0
    nonzero: list[int]  # number of nonzero terms
    live: list[int]  # number of unmerged pairs (S^k X_j != S^k Z_j), q = 3 only
    absum: list[int]  # sum |terms|
    distinct: list[int]  # distinct particles S^{h-j} X_j, j <= h
    price: list[int]  # s_h, price of S^h X_0
    restarts: int  # phases j with X_{j+1} != S X_j


def run_chain(row: Row, i0: int, rule: str, raw: bool, checks: bool) -> Stats:
    q = row.q
    X = chain(row, i0, rule)
    L = len(X) - 1
    traj: list[list[int]] = []
    price: list[list[int]] = []
    for j in range(L + 1):
        pts, ss = [X[j]], [0]
        for k in range(L - j):
            y, e = syr(q, pts[-1])
            ss.append(ss[-1] + row.d(i0 + j + k) - e)
            pts.append(y)
        assert min(ss) >= 0, ("negative price", row.name, i0, j)
        traj.append(pts)
        price.append(ss)
    use_lean = q == 3 and not raw
    Z = make_Z(row, i0, X) if q == 3 else []
    ztraj: list[list[int]] = []
    for j in range(len(Z)):
        pts = [Z[j]]
        for _ in range(L - j):
            pts.append(syr(3, pts[-1])[0])
        ztraj.append(pts)

    def phi(j: int, k: int) -> int:  # Phi(S^k X_j) = s - H
        return price[j][k] - (H(traj[j][k]) if use_lean else 0)

    def term(j: int, k: int) -> int:  # delta_j(k), k >= 1
        if use_lean:
            return C(Z[j], k) - C(X[j], k)
        return phi(j, k) - phi(j + 1, k - 1)

    if checks and use_lean:
        N = row.root
        for j in range(L):
            i = i0 + j
            if N is not None:  # Z_j is an odd point of score U_i
                t, kk = tsteps_to_root(N, Z[j])
                assert kk == -row.offs[i] and t == row.best[row.offs[i]], (
                    "Z score",
                    i,
                    Z[j],
                )
            for k in range(0, L - j):  # Chain.pass
                assert C(Z[j], k + 1) == row.d(i) + C(X[j + 1], k), ("pass", i, k)
            for k in range(1, L - j + 1):  # telescoping form of each term; Chain.merged
                assert C(Z[j], k) - C(X[j], k) == phi(j, k) - phi(j + 1, k - 1), (
                    "phi",
                    i,
                    k,
                )
                if ztraj[j][k] == traj[j][k]:
                    assert C(Z[j], k) == C(X[j], k)
    st = Stats(
        [], [], [], [], [], [], sum(1 for j in range(L) if X[j + 1] != syr(q, X[j])[0])
    )
    for h in range(L + 1):
        terms = [term(j, h - j) for j in range(h)]
        B = sum(terms)
        st.B.append(B)
        st.nonzero.append(sum(1 for t in terms if t))
        st.absum.append(sum(abs(t) for t in terms))
        st.distinct.append(len({traj[j][h - j] for j in range(h + 1)}))
        st.live.append(
            sum(
                1
                for j in range(min(h, len(ztraj)))
                if ztraj[j][h - j] != traj[j][h - j]
            )
        )
        st.price.append(price[0][h])
        if checks:
            if use_lean:  # Chain.identity / Chain.price
                assert B == price[0][h] - H(traj[0][h]) + H(X[h]), ("identity", h)
            else:
                assert B == price[0][h], ("raw identity", h)
            if use_lean and i0 + h + 2 <= len(row.offs) - 1:  # Chain.gap
                e1 = syr(3, traj[0][h + 1])[1]
                assert e1 + H(X[h]) <= B + row.d(i0 + h) + row.d(i0 + h + 1), ("gap", h)
    return st


def longest_run(vals: list[int], M: int) -> int:
    best = cur = 0
    for v in vals:
        cur = cur + 1 if v > M else 0
        best = max(best, cur)
    return best


# ----------------------------------------------------------------------------- controls of the checker


def lean_unit_checks() -> None:
    """HLPhaseClock.Cquad / Cdouble on odd x < 4000, k <= 12; a broken H must fail them."""
    n = 0
    for x in range(1, 4000, 2):
        for k in range(13):
            assert C(4 * x + 1, k) == C(x, k) + 2
            if good(x):
                assert C(2 * x + 1, k) == C(x, k) + 1
            n += 1
    bad = next(
        x
        for x in range(1, 4000, 2)
        if good(x) and C(2 * x + 1, 0, H_broken) != C(x, 0, H_broken) + 1
    )
    print(
        f"[check] Cquad/Cdouble hold on {n} (x,k) pairs; broken H (no Good test) fails Cdouble at x={bad}:"
        f" H'(2x+1)={H_broken(2 * bad + 1)}, H'(x)={H_broken(bad)}"
    )


# ----------------------------------------------------------------------------- report


def report(row: Row) -> None:
    L = len(row.offs) - 1
    dh: dict[int, int] = {}
    for i in range(L):
        dh[row.d(i)] = dh.get(row.d(i), 0) + 1
    print(
        f"\n## {row.name}: phases 0..{L} (offsets {row.offs[0]}..{row.offs[-1]}), d {dict(sorted(dh.items()))}"
    )
    variants = [("sticky", False), ("small", False)] + (
        [("sticky", True)] if row.q == 3 else []
    )
    for rule, raw in variants:
        label = f"rule={rule}" + (" raw(H=0)" if raw or row.q != 3 else " Lean H")
        st = run_chain(row, 0, rule, raw, checks=True)
        Bs = st.B
        hmax = max(range(len(Bs)), key=lambda h: Bs[h])
        tot_abs = sum(st.absum)
        tot_net = sum(abs(b) for b in Bs)
        print(f"- {label}, start phase 0 ({st.restarts} restarts X_(j+1) != S X_j):")
        print(
            f"  B: max {max(Bs)} at h={hmax}, min {min(Bs)}, mean {sum(Bs) / len(Bs):.2f};"
            f" price s_h max {max(st.price)}"
        )
        print(
            f"  nonzero terms: max {max(st.nonzero)}, mean {sum(st.nonzero) / len(Bs):.2f};"
            f" unmerged pairs (q=3): max {max(st.live)}, mean {sum(st.live) / len(Bs):.2f};"
            f" distinct particles: max {max(st.distinct)}"
        )
        print(
            f"  cancellation: sum_h sum|terms| = {tot_abs}, sum_h |B| = {tot_net}"
            f" (ratio {tot_abs / max(tot_net, 1):.2f}); max_h sum|terms| = {max(st.absum)}"
        )
        print(
            "  longest run of consecutive h with B > M: "
            + ", ".join(f"M={M}:{longest_run(Bs, M)}" for M in (0, 1, 2, 3, 4, 6, 8))
        )
        print(
            "  B(h) profile: " + "".join(str(min(b, 9)) if b >= 0 else "-" for b in Bs)
        )
        allB: list[int] = []
        allabs: list[int] = []
        allnz: list[int] = []
        runs = {M: 0 for M in (2, 4, 6)}
        for i0 in range(L):
            s2 = run_chain(row, i0, rule, raw, checks=False)
            allB += s2.B
            allabs += s2.absum
            allnz += s2.nonzero
            for M in runs:
                runs[M] = max(runs[M], longest_run(s2.B, M))
        hist: dict[int, int] = {}
        for b in allB:
            hist[b] = hist.get(b, 0) + 1
        print(
            f"  all start phases: {len(allB)} (start, h) values; B max {max(allB)}, min {min(allB)};"
            f" max nonzero terms {max(allnz)}; max sum|terms| {max(allabs)}"
        )
        print(f"    B histogram {dict(sorted(hist.items()))}")
        print(
            "    longest run with B > M over all starts: "
            + ", ".join(f"M={M}:{v}" for M, v in runs.items())
        )


def ratio_check(row: Row) -> None:
    """Defect reading: 2^{s_h} = (y_h + D(y_h)) / (n_h + D(n_h)), so s_h = log2(y_h / n_h) + O(F_h / n_h)."""
    X = chain(row, 0, "sticky")
    y = X[0]
    devs: list[tuple[float, int, int]] = []
    s = 0
    for h in range(len(X)):
        if h:
            y, e = syr(row.q, y)
            s += row.d(h - 1) - e
        devs.append((abs(s - math.log2(y / X[h])), h, X[h]))
    big = [dv for dv in devs if dv[2] > 10**4]
    worst = max(big) if big else (0.0, -1, 0)
    print(
        f"  defect reading |s_h - log2(S^h X_0 / X_h)|: max {max(devs)[0]:.3f} over all h;"
        f" max {worst[0]:.3f} over h with X_h > 1e4 (worst at h={worst[1]}, X_h={worst[2]})"
    )


def main(paths: list[str]) -> None:
    sys.setrecursionlimit(10000)
    lean_unit_checks()
    for p in paths:
        row = load(p)
        report(row)
        ratio_check(row)


if __name__ == "__main__":
    main(sys.argv[1:])

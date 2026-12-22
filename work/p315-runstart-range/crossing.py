"""Prompt 13 first test: run-start floor vs. m-cycle upper bounds, same variables.

Stdlib only (Decimal, 200 digits). Pandoro315.

Quantities, for a hypothetical positive cycle of T (shortcut map):
  S steps, K odd steps, m odd runs, Lam = S ln2 - K ln3 > 0, xmin >= X0.
  (R)  landed RunStartBound.min_mul_log_gap_lt_runs:  xmin * Lam < m.
  (U1) Simons-de Weger upper bound as quoted by Hercher 2023 (proof of Thm 23):
       K < 1.4784 * m * delta^m, delta = log2 3   [cited; scope in m not re-verified].
  (U2) own all-m bound (paper, see NOTE): K < (delta^m - 1)/(delta - 1) * log2(xmin)
       + m*2^-60, with xmin + 1 <= 162 S^15 (landed DeRhinStretch.cycle_min_site_bound_bridge,
       valid for K < qBr').
g(m) := least K for which some S has 0 < Lam(S,K) < m/X0 (the least K that (R) allows).
"""

from decimal import Decimal, getcontext
import math
import sys

getcontext().prec = 200
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
DELTA = LN3 / LN2


def cf(x: Decimal, n: int) -> list[int]:
    out = []
    for _ in range(n):
        a = int(x)
        out.append(a)
        x = x - a
        if x == 0:
            break
        x = 1 / x
    return out


def upper_records(nterms: int = 70) -> list[tuple[int, int, Decimal]]:
    """All intermediate fractions S/K > delta, filtered to records of min gap as K grows."""
    a = cf(DELTA, nterms)
    p = [1, a[0]]  # p_{-2}... use standard recursion with seeds
    q = [0, 1]
    pp, qq = [a[0]], [1]
    pm1, qm1 = 1, 0
    p0, q0 = a[0], 1
    convs = [(pm1, qm1), (p0, q0)]
    for k in range(1, len(a)):
        convs.append((a[k] * convs[-1][0] + convs[-2][0], a[k] * convs[-1][1] + convs[-2][1]))
    del p, q, pp, qq
    cands = []
    for n in range(1, len(convs) - 1):
        (pa, qa), (pb, qb) = convs[n - 1], convs[n]
        an1 = a[n] if n < len(a) else 1  # convs[n+1] = a[n]*convs[n] + convs[n-1]
        for j in range(0, an1 + 1):
            S, K = pa + j * pb, qa + j * qb
            if K > 0 and Decimal(S) > K * DELTA:
                cands.append((K, S))
    cands = sorted(set(cands))
    recs = []
    best = None
    for K, S in cands:
        lam = S * LN2 - K * LN3
        if best is None or lam < best:
            best = lam
            recs.append((S, K, lam))
    return recs


def brute_check(recs, kmax: int = 200000) -> None:
    """Exhaustive check of the record list for K <= kmax (exact via Decimal)."""
    best = None
    got = []
    for K in range(1, kmax + 1):
        S = int(K * DELTA) + 1
        lam = S * LN2 - K * LN3
        if best is None or lam < best:
            best = lam
            got.append((S, K))
    want = [(S, K) for S, K, _ in recs if K <= kmax]
    assert got == want, (got[:10], want[:10])


def g_of(recs, thr: Decimal):
    for S, K, lam in recs:
        if lam < thr:
            return S, K, lam
    return None


def F_sdw(m: int) -> float:
    return 1.4784 * m * float(DELTA) ** m


def F_own_excludes(m: int, K: int) -> bool:
    """True if (U2) forbids an m-cycle with K odd steps, for every admissible S.
    S < 2K (b1_lt-type, Lam < 1), so log2 xmin <= log2(162*(2K)^15)."""
    d = float(DELTA)
    l2x = math.log2(162) + 15 * math.log2(2 * K)
    if m * math.log(d) > 700:
        return False
    return K >= (d**m - 1) / (d - 1) * l2x + m * 2.0**-60


def main() -> None:
    recs = upper_records()
    brute_check(recs)
    print(f"records: {len(recs)}, largest K = {recs[-1][1]:.3e}  (brute-checked to K<=2e5)")
    for X0exp in (68, 71):
        X0 = Decimal(2) ** X0exp
        print(f"\n== X0 = 2^{X0exp}; (R): m > X0*Lam ==")
        mstar_sdw = mstar_own = 0
        for m in range(1, 200):
            S, K, lam = g_of(recs, Decimal(m) / X0)
            if K >= F_sdw(m):
                mstar_sdw = m
            if F_own_excludes(m, K):
                mstar_own = m
        print(f"largest m with g(m) >= SdW bound: {mstar_sdw}")
        print(f"largest m with g(m) beyond own all-m bound (U2): {mstar_own}")
        print("m, g(m)=least K allowed by (R), S, X0*Lam, SdW F(m), own excludes?")
        for m in [1, 2, 5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 150, 10**3, 10**6, 10**9, 10**12]:
            r = g_of(recs, Decimal(m) / X0)
            S, K, lam = r
            print(f"{m:>14} {K:>26} {S:>26} {float(X0*lam):10.4g} {F_sdw(m) if m < 3000 else float('inf'):10.3g} {F_own_excludes(m, K)}")
        # first record with X0*Lam < 1: from here on (R) is satisfied by m = 1
        for S, K, lam in recs:
            if X0 * lam < 1:
                print(f"first shape with X0*Lam < 1: S={S}, K={K}, X0*Lam={float(X0*lam):.4g}")
                break
        cnt = sum(1 for S, K, lam in recs if X0 * lam < 1)
        print(f"record shapes with X0*Lam<1 in list: {cnt} (list is finite only because the CF is truncated)")


if __name__ == "__main__":
    sys.exit(main())

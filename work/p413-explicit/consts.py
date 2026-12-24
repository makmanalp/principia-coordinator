"""Exponent bookkeeping and explicit onsets for n-a50467f83f (all logs binary).
Inequalities are checked exactly in log2 form (floats with wide margins noted)."""
from __future__ import annotations

from math import ceil, comb, factorial, floor, isqrt, log2, sqrt


def sec4_count_ok(d: int, L: int) -> bool:
    Q = isqrt(L)
    Q = Q if Q * Q == L else Q + 1
    s = d * (d + 1) // 2
    # number of tau-intervals of width Q/3 in [0, L]: at most floor(3L/Q) + 1
    lhs = s + 3 * d**3 * Q + d**3 * (1 + (3 * L) // Q)
    return lhs <= 12 * d**3 * sqrt(L)


def sec4_discard_ok(d: int, Q: int) -> bool:
    # pairs of distinct slopes k<k' in 0..d, each excluding < 2dQ/(k'-k)+1 integer times
    tot = sum(ceil(2 * d * Q / (kp - k)) + 1 for k in range(d + 1) for kp in range(k + 1, d + 1))
    return tot <= 3 * d**3 * Q


def sec3_ok(d: int) -> dict[str, bool]:
    s = d * (d + 1) // 2
    # in units of log2 R, with R >= 2 (worst case R = 2 makes constants count most)
    out = {}
    out["s! R^{ds} <= R^{2d^3}"] = log2(factorial(s)) + d * s <= 2 * d**3
    out["factor <= 2^{d^3}"] = 4 * log2(d + 1) + d * log2(2 * d) + 2 * d * log2(2 * d + 1) <= d**3
    out["(2d)!(d+1)^{2d} <= 2^{d^4}"] = log2(factorial(2 * d)) + 2 * d * log2(d + 1) <= d**4
    # contradiction at M0 = R^{10 d^4} (worst case; larger M0 only helps since 2(d+1) > d):
    # (M0/2R)^{2(d+1)} > R^{C(s,2)} (d+1)^2 R^{3d^3} M0^d, in log2 with R = 2^L, L >= 1
    for L in (1, 2, 10, 10**6):
        lm = 10 * d**4 * L
        lhs = 2 * (d + 1) * (lm - 1 - L)
        rhs = comb(s, 2) * L + 2 * log2(d + 1) + 3 * d**3 * L + d * lm
        out[f"sec3 contradiction L={L}"] = lhs > rhs
    out["resultant root bound 7d^4 < 10d^4 - margin"] = 7 * d**4 + 1 < 10 * d**4
    return out


def onset_rate(delta: float, target_E: float) -> float:
    """Least log2 K (searched over powers of 10, then bisected) with d = ceil(4/xi),
    L = floor(delta log K / (48 d^4)) >= 1, and E = 288 d^3/sqrt(L) <= target_E."""
    def E(lk: float) -> float:
        xi = lk ** (-1 / 12)
        d = max(5, ceil(4 / xi))
        L = floor(delta * lk / (48 * d**4))
        return float("inf") if L < 1 else 288 * d**3 / sqrt(L)
    lo, hi = 1.0, 1.0
    while E(hi) > target_E:
        hi *= 10
    lo = hi / 10
    for _ in range(200):
        mid = sqrt(lo * hi)
        if E(mid) <= target_E:
            hi = mid
        else:
            lo = mid
    return hi


def fixed_eps(eps: float) -> dict[str, float]:
    d = ceil(4 / eps)
    L = ceil((600 * d**3 / eps) ** 2)
    log2B = 12 * d**4 * L
    E = 288 * d**3 / sqrt(L)
    return {"d": d, "L": L, "E": E, "E<eps/2": E < eps / 2, "log2 B": log2B,
            "onset log2 K >= 4 log2 B": 4 * log2B, "L <= log2 K": L <= 4 * log2B}


def sec6(eps: float, frac: float) -> dict[str, float]:
    """Section 6 with d = 40, L = floor(eps log K/(300 d^4)): exceptional active ends
    <= (tau-length/L + 1) * 12 d^3 sqrt(L), tau-length <= (2 + 2*1.585 + o(1)) H.
    Least log2 K with exceptions <= frac * H."""
    d = 40
    c = 12 * d**3 * (2 + 2 * log2(3))  # count ~ c H / sqrt(L)
    # c / sqrt(eps lk / (300 d^4)) <= frac  <=>  lk >= 300 d^4 (c/frac)^2 / eps
    lk = 300 * d**4 * (c / frac) ** 2 / eps
    # side conditions: H_t >= K^{eps/9} > R = K^{eps/(300 d^4)}; M0 >= R^{10d^4} = K^{eps/30} <= K^{1.9}
    return {"c": c, "onset log2 K": lk, "R exponent": eps / (300 * d**4), "R^{10d^4} exponent": 10 * eps / 300}


if __name__ == "__main__":
    bad4 = [(d, L) for d in list(range(5, 60)) + [100, 400, 1000] for L in list(range(1, 3000)) + [10**4, 10**6, 10**9] if not sec4_count_ok(d, L)]
    print("sec4 total count <= 12 d^3 sqrt L failures:", bad4[:5], len(bad4))
    badq = [(d, Q) for d in range(5, 80) for Q in range(1, 200) if not sec4_discard_ok(d, Q)]
    print("sec4 discard <= 3 d^3 Q failures:", badq[:5], len(badq))
    for d in (5, 6, 10, 40, 100):
        r = sec3_ok(d)
        print(f"sec3 d={d}:", "all ok" if all(r.values()) else {k: v for k, v in r.items() if not v})
    print("rate exponent: d^3/sqrt(L) ~ (log K)^{3/12} / (log K)^{(1-4/12)/2} = (log K)^{-1/12}")
    for delta in (0.5, 0.1):
        for tE in (1.0, 0.25, 0.01):
            print(f"sec1 onset delta={delta} E<={tE}: log2 K >= {onset_rate(delta, tE):.3e}")
    for eps in (0.24, 0.1, 0.05, 0.01):
        print(f"sec5 fixed eps={eps}:", fixed_eps(eps))
    for eps in (0.5, 0.05):
        for frac in (0.01, 1.2e-4):
            print(f"sec6 eps={eps} exceptions<={frac}H:", sec6(eps, frac))

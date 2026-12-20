"""Sizes of the critical gap sequences and of the subfamily with no run of L gaps equal to 1.

critical: date_k <= floor(k*log2 3) for 1 <= k <= n (n = number of odd visits).
Spans(h, r, a, b) with 3^h < 2^a, 3^r < 2^b fails at the start of any run of h+r gaps equal to 1
(block sums h < a and r < b), so the Spans(h, r, ., .) family lies inside the 1^(h+r)-free family.

Exact counts by dynamic programming (big integers) and growth rates by the Legendre formula
  rate = min_{0<z<1} rho(z) * z^(-log2 3),  rho(z) = spectral radius of the gap-weighted transfer.
Run:  python3 -I census.py        (about 20 s)
"""
from __future__ import annotations

import json
import math
from pathlib import Path

MU = math.log2(3)


def caps(n: int) -> list[int]:
    return [(3**j).bit_length() - 1 for j in range(n + 2)]


def count_critical(n: int) -> list[int]:
    cap = caps(n)
    ways = {0: 1}
    out = [1]
    for k in range(n):
        lim = cap[k + 1]
        new = [0] * (lim + 1)
        acc = 0
        prev = [ways.get(d, 0) for d in range(lim + 1)]
        for d in range(1, lim + 1):
            acc += prev[d - 1]
            new[d] = acc
        ways = {d: c for d, c in enumerate(new) if c}
        out.append(sum(new))
    return out


def count_critical_no_ones_run(n: int, run: int) -> list[int]:
    """Critical sequences with no `run` consecutive gaps equal to 1."""
    cap = caps(n)
    # ways[t][d]: t = current trailing run of ones (0..run-1), d = date
    ways = [[1]] + [[0] for _ in range(run - 1)]
    out = [1]
    for k in range(n):
        lim = cap[k + 1]
        new = [[0] * (lim + 1) for _ in range(run)]
        tot = [0] * (lim + 1)
        for t in range(run):
            row = ways[t]
            for d, c in enumerate(row):
                if c and d <= lim:
                    tot[d] += c
                    if t + 1 < run and d + 1 <= lim:
                        new[t + 1][d + 1] += c
        acc = 0
        for d in range(2, lim + 1):  # gap >= 2 resets the run
            acc += tot[d - 2]
            new[0][d] = acc
        ways = new
        out.append(sum(sum(r) for r in new))
    return out


def rho_free(z: float) -> float:
    return z / (1 - z)


def rho_no_run(z: float, run: int) -> float:
    """1/t* with t* the least positive root of v(t) * R(t z) = 1, v = t z^2/(1-z), R(u) = (1-u^run)/(1-u)."""
    def f(t: float) -> float:
        u = t * z
        rr = run if abs(u - 1) < 1e-15 else (1 - u**run) / (1 - u)
        return t * z * z / (1 - z) * rr - 1

    lo, hi = 0.0, 1.0
    while f(hi) < 0:
        hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return 1 / hi


def legendre(rho, mu: float = MU) -> tuple[float, float]:
    lo, hi = 1e-6, 1 - 1e-6
    g = (math.sqrt(5) - 1) / 2
    fn = lambda z: math.log(rho(z)) - mu * math.log(z)  # noqa: E731
    c, d = hi - g * (hi - lo), lo + g * (hi - lo)
    for _ in range(200):
        if fn(c) < fn(d):
            hi = d
        else:
            lo = c
        c, d = hi - g * (hi - lo), lo + g * (hi - lo)
    z = (lo + hi) / 2
    return math.exp(fn(z)), z


def main() -> None:
    n = 400
    res: dict[str, object] = {}
    c = count_critical(n)
    full, zf = legendre(rho_free)
    theta = math.log(2) / math.log(3)
    hbin = -(theta * math.log2(theta) + (1 - theta) * math.log2(1 - theta))
    print(f"all critical: rate per odd visit {full:.6f} (= 2^{math.log2(full):.5f}); "
          f"per shortcut step 2^{math.log2(full)/MU:.5f}; H(log2/log3) = {hbin:.5f}")
    for m in (50, 100, 200, 400):
        print(f"  C({m}) = 2^{math.log2(c[m]):.3f}; C(m)^(1/m) = {2**(math.log2(c[m])/m):.4f}; "
              f"(C(m)/C(m/2))^(2/m) = {2**((math.log2(c[m]) - math.log2(c[m//2]))*2/m):.4f}")
    res["critical"] = {"rate": full, "C": {m: str(c[m]) for m in (10, 20, 50, 100, 200, 400)}}
    print("no run of L ones (contains every Spans(h,r,.,.) family with h + r = L):")
    print("   L   rate/visit   rate/full   bits lost per visit   exact (C_L(400)/C_L(200))^(1/200)")
    rows = []
    for run in (2, 3, 4, 5, 6, 8, 10, 12, 14, 16):
        rate, z = legendre(lambda zz, run=run: rho_no_run(zz, run))
        cl = count_critical_no_ones_run(n, run)
        emp = 2 ** ((math.log2(cl[400]) - math.log2(cl[200])) / 200)
        rows.append({"L": run, "rate": rate, "ratio": rate / full, "emp": emp, "C400": str(cl[400])})
        print(f"  {run:>2d}   {rate:.6f}    {rate/full:.6f}   {math.log2(full/rate):.6f}             {emp:.4f}")
    res["no_ones_run"] = rows
    Path(__file__).with_name("out").mkdir(exist_ok=True)
    Path(__file__).with_name("out").joinpath("census.json").write_text(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()

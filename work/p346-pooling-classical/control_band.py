"""3x+d control for the demand-band obstruction (Computed).

In world d (odd, 3 not | d, d>0), T_d(n) = n/2 or (3n+d)/2.  For a cycle with S shortcut steps, K odd
steps and least odd element m, Lambda = S ln2 - K ln3 = sum ln(1 + d/(3 x_i)) and the demand at the
cycle's own floor is D = 3 (m/d) Lambda.  D < 1 means the minimum alone pays the energy, so no
"many near-minimum values" constraint exists for that cycle.  We list cycles in both regimes, and
check the energy identity exactly via 2^S prod x_i = prod (3 x_i + d)."""
from __future__ import annotations

import math

LN2, LN3 = math.log(2), math.log(3)


def cycles(d: int, start_max: int, steps: int = 20000) -> dict[int, tuple[int, int, int]]:
    found: dict[int, tuple[int, int, int]] = {}
    for n0 in range(1, start_max, 2):
        if n0 % d == 0:
            continue
        x, seen = n0, {}
        for i in range(steps):
            if x in seen:
                break
            seen[x] = i
            x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
        else:
            continue
        # x is on the cycle
        cyc, y = [], x
        while True:
            cyc.append(y)
            y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
            if y == x:
                break
        odd = [v for v in cyc if v % 2]
        m = min(odd)
        if m not in found:
            S, K = len(cyc), len(odd)
            lhs = 2**S
            for v in odd:
                lhs *= v
            rhs = 1
            for v in odd:
                rhs *= 3 * v + d
            assert lhs == rhs
            found[m] = (S, K, m)
    return found


if __name__ == "__main__":
    tot = band = 0
    ex_band, ex_dem = [], []
    for d in range(1, 400, 2):
        if d % 3 == 0:
            continue
        for m, (S, K, _) in cycles(d, 4000).items():
            if math.gcd(m, d) != 1:
                continue
            lam = S * LN2 - K * LN3
            D = 3 * (m / d) * lam
            tot += 1
            if D < 1:
                band += 1
                if K >= 5:
                    ex_band.append((d, S, K, m, round(D, 4)))
            elif K >= 5:
                ex_dem.append((d, S, K, m, round(D, 3)))
    print(f"primitive cycles (gcd(m,d)=1), d<400: {tot}; single-minimum band D<1: {band}; demand regime D>=1: {tot-band}")
    print("band examples with K>=5 (d,S,K,m,D):", ex_band[:8])
    print("demand examples with K>=5, largest D:", sorted(ex_dem, key=lambda t: -t[4])[:5])

"""Pandoro342: 3x+d world controls for the part-17 window bound (n-f4b9ab7fe2).

For a small coprime shape (S, K) with Lambda > 0 and a world 3x+d, enumerate EVERY
integer cycle of that shape exactly (canonical rotation = t_i <= a_i, unique by
coprimality), then check each inequality of the argument in order:
  I1  (1): y/(dP) + dbar <= A and y/U 2^(th+h) <= x_i <= yU 2^(th+h)
  I2  box: every window with D_i < n/4 has h_0 <= I, h_n <= 2+R, all levels <= I+R
  I3  per cycle: sum_{D_i<n/4} W_i >= B
  I4  per class (cell, level list): sum of e^{-lam(y-X)} <= G(h_n)
  I5  final: N_d(X) <= T/B
Floats (double) for the per-cycle quantities; T from bound.T_bound (Decimal).
A mutant mode tightens the spacing (2*3^n -> 2*3^(n+k)) or drops the '1+' to show
the class check has teeth.

Run: python3 -I control.py S K d n eta tau Xfrac [Xfrac ...]
  Xfrac = X/(dP).
"""

from __future__ import annotations

import math
import sys
from collections import defaultdict
from decimal import Decimal, getcontext

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import bound  # noqa: E402


def words(S: int, K: int):
    a = [(i * S) // K for i in range(K + 1)]
    t = [0] * K

    def rec(i: int):
        if i == K:
            yield tuple(t)
            return
        lo = t[i - 1] + 1
        hi = min(a[i], S - (K - i))
        for v in range(lo, hi + 1):
            t[i] = v
            yield from rec(i + 1)

    yield from rec(1)


def main() -> None:
    S, K, d, n = (int(v) for v in sys.argv[1:5])
    eta, tau = float(sys.argv[5]), float(sys.argv[6])
    xfracs = [float(v) for v in sys.argv[7:]]
    assert math.gcd(S, K) == 1 and d % 2 == 1
    D = 2**S - 3**K
    assert D > 0
    Lam = S * math.log(2) - K * math.log(3)
    P = K / (3 * (1 - math.exp(-Lam))) * (1 + 1e-12)
    U = math.exp(Lam) * (1 + 1e-12)
    A = sum(2 ** (-k / K) for k in range(K)) / K * (1 + 1e-12)
    dP = d * P
    sig = S / K
    a = [(i * S) // K for i in range(2 * K + n + 2)]
    R, endcap, I = bound.box(S, K, n, Decimal(str(tau)))
    M = I + R
    cl = bound.cells(S, K, n)
    cell_lo = [float(c[0]) for c in cl]

    def cell_of(i: int) -> int:
        r = (i * S) % K  # theta_i = r/K exactly
        from fractions import Fraction

        th = Fraction(r, K)
        for k, (lo, hi) in enumerate(cl):
            if lo <= th < hi:
                return k
        raise AssertionError

    cyc = []  # (y, min, h list, x list)
    bad1 = 0
    for t in words(S, K):
        sig3 = sum(3 ** (K - 1 - j) * 2 ** t[j] for j in range(K))
        if (d * sig3) % D:
            continue
        y = d * sig3 // D
        x = [y]
        tt = list(t) + [S]
        for j in range(K - 1):
            num = 3 * x[j] + d
            g = tt[j + 1] - tt[j]
            assert num % (1 << g) == 0
            x.append(num >> g)
        assert (3 * x[-1] + d) == y << (S - tt[K - 1])
        h = [a[i] - t[i] for i in range(K)]
        th = [((i * S) % K) / K for i in range(K)]
        dbar = sum(2 ** -th[i] * (1 - 2.0 ** -h[i]) for i in range(K)) / K
        ok = y / dP + dbar <= A * (1 + 1e-12)
        for i in range(K):
            s = 2 ** (th[i] + h[i])
            ok &= y / U * s <= x[i] * (1 + 1e-12) and x[i] <= y * U * s * (1 + 1e-12)
        bad1 += not ok
        cyc.append((y, min(x), h, x))
    ncyc = len(cyc)
    print(f"shape ({S},{K}) d={d} D={D} D/d={D / d:.6g} cycles={ncyc} Lam={Lam:.6g} "
          f"P={P:.6g} A={A:.8f} n={n} eta={eta} tau={tau} box(R,end,I)=({R},{endcap},{I})")
    print(f"  I1 (1) violations: {bad1}")
    if ncyc:
        top = max(c[1] for c in cyc)
        print(f"  largest minimum: {top}  = {top / dP:.6f} dP ; largest y/(dP) = "
              f"{max(c[0] for c in cyc) / dP:.6f}")
    getcontext().prec = 30
    for xf in xfracs:
        X = xf * dP
        lam = eta * n / dP
        B = K * (math.exp(-eta * n * (A - X / dP)) - math.exp(-eta * n / 4))
        counted = [c for c in cyc if c[1] >= X]
        bad2 = bad3 = 0
        minr = float('inf')
        classes: dict = defaultdict(float)
        for y, _m, h, _x in counted:
            hh = h + h + h[: n + 1]
            th = [((i * S) % K) / K for i in range(len(hh))]
            dd = [2 ** -th[i] * (1 - 2.0 ** -hh[i]) for i in range(len(hh))]
            tot = 0.0
            for i in range(K):
                Di = sum(dd[i : i + n]) + tau * (hh[i] - hh[i + n])
                Wi = math.exp(-eta * (Di + n * (y - X) / dP))
                if Di < n / 4:
                    lev = hh[i : i + n + 1]
                    if not (lev[0] <= I and lev[-1] <= endcap and max(lev) <= M):
                        bad2 += 1
                    tot += Wi
                    classes[(cell_of(i), tuple(lev))] += math.exp(-lam * (y - X))
            if B > 0:
                minr = min(minr, tot / B)
            if tot < B * (1 - 1e-9):
                bad3 += 1
        # I4 per class, with mutants
        bad4 = {"true": 0, "spacing x27": 0, "drop 1+": 0}
        worst = (0.0, None)
        for (k, lev), wsum in classes.items():
            lo, hi = cl[k]
            ap = [math.floor(lo + j * bound.Fraction(S, K)) for j in range(n + 1)]
            un = float(hi) + n * sig - ap[n]
            vn = float(lo) + n * sig - ap[n]
            H, L = U * 2**un, 2**vn / U
            core = 2 ** lev[-1] * ((H - L) * X + H / lam)
            G = 1 + core / (2 * 3**n)
            bad4["true"] += wsum > G * (1 + 1e-9)
            bad4["spacing x27"] += wsum > (1 + core / (2 * 3 ** (n + 3))) * (1 + 1e-9)
            bad4["drop 1+"] += wsum > core / (2 * 3**n) * (1 + 1e-9)
            if wsum / G > worst[0]:
                worst = (wsum / G, (k, lev, wsum, G))
        T = float(bound.T_bound(S, K, n, Decimal(str(eta)), Decimal(str(tau)), Decimal(X),
                                Decimal(P), Decimal(U), 1))
        # T_bound uses dscale*P; we passed X absolute and P unscaled -> redo with dscale=d
        T = float(bound.T_bound(S, K, n, Decimal(str(eta)), Decimal(str(tau)), Decimal(X),
                                Decimal(P), Decimal(U), d))
        Nb = T / B if B > 0 else float("inf")
        print(f"  X={xf:.4f} dP: N_d(X)={len(counted)}  bound T/B={Nb:.4g} (T={T:.4g}, B={B:.4g})"
              f"  I5 {'PASS' if len(counted) <= Nb else 'FAIL'} | I2 bad={bad2} I3 bad={bad3} "
              f"I4 classes={len(classes)} viol={bad4} worst w/G={worst[0]:.3g} min I3 ratio={minr:.3g}")


if __name__ == "__main__":
    main()

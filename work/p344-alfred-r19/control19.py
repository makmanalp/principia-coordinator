"""Pandoro344: 3x+d world controls for the part-19 all-lengths count (n-590d5e847e).

Written from the note's statements. In world T_d (odd x -> (3x+d)/2^e, d>0 odd, 3 !| d)
every cycle with S/K >= rho = S0/K0 has m < P := d K0 / (3 lam0), lam0 = S0 ln2 - K0 ln3,
because Lambda = sum ln(1+d/(3x)) < K d/(3m) and Lambda/K >= lam0/K0. So enumerating every
odd start x < P (x is a cycle minimum iff its orbit returns to x without going below x)
finds ALL cycles of ALL lengths with S/K >= rho. Then, for stretch length n and (eta,tau,gam),
the note's chain is checked inequality by inequality, with the world's error
delta = n d / (3 X ln2) in place of 1e-15:

  I1 (2)     (1/K) sum m/x_i >= m/P                                  per cycle
  I2 Jensen  sum_{F>n gam} e^{eta F} >= K (e^{eta n xi} - e^{eta n gam}) per cycle
  I3 lists   h_j integers >= 0, h_t = 0, e_j = b_j + h_j - h_{j+1}, box h_0<=I, h_n<=Hn, h<=J
  I4 (3)     F <= 2^delta H + tau(Delta+delta) - n c (q-1)            per contributing stretch
  I5 class   endpoints of one list (across all cycles/lengths): distinct, one class mod 2*3^n,
             and sum e^{eta F} <= e^{eta(2^d H + tau(Delta+d) + nc(1-2^-d))} G(r_n)
  I6 total   sum_cycles K (e^{eta n xi}-e^{eta n gam}) <= T (box DP)

Mutants (must FAIL somewhere to show teeth):
  M1 spacing 2*3^(n+1) in I5;  M2 ratio reversed (cycles with S/K < rho checked against (2));
  M3 discount n*xi*(q-1) instead of n*c*(q-1) in (3);  M4 (2) with the global m replaced
  by the cycle's maximum (a different normaliser) -- sanity only.

Run: python3 -I control19.py S0 K0 n Xfrac d1 [d2 ...]   (Xfrac = X/P)
"""

from __future__ import annotations

import math
import sys
from collections import defaultdict

BETA = math.log(3) / math.log(2)
LN2 = math.log(2)
TOL = 1e-9


def cycles_below(d: int, P: float, cap_steps: int = 100000) -> list[list[int]]:
    """All positive cycles of T_d whose minimum (odd) is < P; each as its odd states from the min."""
    out = []
    x = 1
    while x < P:
        if x % 3 == 0 and d % 3 != 0 and False:
            pass
        y = x
        odds = []
        seen: set[int] = set()
        ok = False
        for _ in range(cap_steps):
            if y in seen:  # entered a cycle not through x, never below x
                break
            seen.add(y)
            odds.append(y)
            z = 3 * y + d
            while z % 2 == 0:
                z //= 2
            y = z
            if y < x:
                break
            if y == x:
                ok = True
                break
        if ok:
            out.append(odds)
        x += 2
    return out


def gaps(odds: list[int], d: int) -> list[int]:
    es = []
    K = len(odds)
    for i in range(K):
        z = 3 * odds[i] + d
        e = (z & -z).bit_length() - 1
        assert z >> e == odds[(i + 1) % K]
        es.append(e)
    return es


def dp_T(n: int, eta: float, tau: float, gam: float, X: float, c: float, delta: float,
         I: int, Hn: int, J: int, spacing: float) -> float:
    fl = {dd: math.floor(dd * BETA) for dd in range(-n - 1, n + 2)}
    T = 0.0
    for t in range(n + 1):
        th = [(j - t) * BETA - fl[j - t] for j in range(n + 1)]
        V = [math.exp(-eta * tau * (h + th[0])) if h <= I else 0.0 for h in range(J + 1)]
        for j in range(n):
            if j == t:
                V = [V[0]] + [0.0] * J
            W = [V[h] * math.exp(eta * 2 ** delta * 2.0 ** (-h - th[j])) for h in range(J + 1)]
            b = fl[j + 1 - t] - fl[j - t]
            suf = [0.0] * (J + 2)
            for h in range(J, -1, -1):
                suf[h] = suf[h + 1] + W[h]
            V = [suf[max(0, g - b + 1)] if max(0, g - b + 1) <= J else 0.0 for g in range(J + 1)]
        if t == n:
            V = [V[0]] + [0.0] * J
        for h in range(Hn + 1):
            r = h + th[n]
            G = 1.0 / -math.expm1(-eta * n * c * 2**-delta * spacing / (X * 2**r))
            T += V[h] * math.exp(eta * tau * (r + delta)) * G
    return T * math.exp(eta * n * c * (1 - 2**-delta))


def run(S0: int, K0: int, n: int, xfrac: float, d: int, params: list[tuple[float, float, float]],
        cyc_cache: dict) -> None:
    lam0 = S0 * LN2 - K0 * math.log(3)
    assert lam0 > 0
    P = d * K0 / (3 * lam0)
    X = xfrac * P
    xi = X / P
    if d not in cyc_cache:
        cyc_cache[d] = [(c, gaps(c, d)) for c in cycles_below(d, P)]
    allc = cyc_cache[d]
    rho = S0 / K0
    sel = [(c, e) for c, e in allc if sum(e) * K0 >= S0 * len(c) and min(c) >= X and len(c) > n]
    low = [(c, e) for c, e in allc if sum(e) * K0 < S0 * len(c) and len(c) > n]
    delta = n * d / (3 * X * LN2)
    Hn = math.ceil(n * (BETA - 1))
    kappa = (n * (BETA - 1) + delta) / n
    lens = sorted({(sum(e), len(c)) for c, e in sel})
    print(f"world d={d} rho={S0}/{K0} n={n} X/P={xfrac} P={P:.1f} cycles<P: {len(allc)}"
          f"  in (1): {len(sel)} with (S,K) in {lens[:8]}{'...' if len(lens) > 8 else ''}"
          f"  delta={delta:.4f}")
    # M2: reversed ratio direction must break (2) for some cycle
    m2 = sum(1 for c, e in low if sum(min(c) / x for x in c) / len(c) < min(c) / P - TOL)
    print(f"  M2 (ratio reversed) cycles with S/K<rho violating (2): {m2} of {len(low)}")
    if not sel:
        return
    for eta, tau, gam in params:
        c_ = gam - kappa * tau
        if not (xi > gam and c_ > 0):
            print(f"  params {eta,tau,gam}: skipped (xi<=gam or c<=0)")
            continue
        I = math.floor(n * (1 - gam) / tau + Hn + 1 + 2 * delta)
        J = I + Hn
        fails: dict[str, int] = defaultdict(int)
        classes: dict[tuple, list[tuple[int, float, float]]] = defaultdict(list)
        lhs_total = 0.0
        contrib_total = 0.0
        m3 = 0
        for cyc, es in sel:
            K = len(cyc)
            m = min(cyc)
            M = m / X
            if sum(m / x for x in cyc) / K < m / P - TOL:
                fails["I1"] += 1
            jen = 0.0
            for i in range(K):
                xs = [cyc[(i + j) % K] for j in range(n + 1)]
                ee = [es[(i + j) % K] for j in range(n)]
                F = sum(m / x for x in xs[:n]) + tau * math.log2(xs[n] / xs[0]) - n * xi * (M - 1)
                if F <= n * gam:
                    continue
                jen += math.exp(eta * F)
                a = min(xs)
                t = xs.index(a)
                s = [0]
                for e in ee:
                    s.append(s[-1] + e)
                h = [math.floor((j - t) * BETA) - (s[j] - s[t]) for j in range(n + 1)]
                r = [(j - t) * BETA - (s[j] - s[t]) for j in range(n + 1)]
                ok3 = (all(v >= 0 for v in h) and h[t] == 0 and h[0] <= I and h[n] <= Hn
                       and max(h) <= J
                       and all(ee[j] == (math.floor((j + 1 - t) * BETA) - math.floor((j - t) * BETA))
                               + h[j] - h[j + 1] for j in range(n)))
                if not ok3:
                    fails["I3"] += 1
                if any(abs(math.log2(xs[j] / a) - r[j]) > delta + TOL for j in range(n + 1)):
                    fails["delta"] += 1
                H = sum(2.0 ** -r[j] for j in range(n))
                Dl = r[n] - r[0]
                q = a / X
                rhs = 2**delta * H + tau * (Dl + delta) - n * c_ * (q - 1)
                if F > rhs + TOL:
                    fails["I4"] += 1
                if F > 2**delta * H + tau * (Dl + delta) - n * xi * (q - 1) + TOL:
                    m3 += 1
                classes[(t, tuple(h))].append((xs[n], F, r[n], H, Dl))
            need = K * (math.exp(eta * n * xi) - math.exp(eta * n * gam))
            if jen < need * (1 - 1e-12):
                fails["I2"] += 1
            lhs_total += need
            contrib_total += jen
        m1 = 0
        sp = 2 * 3**n
        multi = 0
        cls_bound_total = 0.0
        for key, occ in classes.items():
            ends = sorted(o[0] for o in occ)
            if len(set(ends)) != len(ends):
                fails["I5-distinct"] += 1
            if len({x % sp for x in ends}) != 1:
                fails["I5-class"] += 1
            if len(ends) > 1:
                multi += 1
                if min(b - a for a, b in zip(ends, ends[1:])) < 2 * 3 ** (n + 1):
                    m1 += 1
            _, _, rn, H, Dl = occ[0]
            G = 1.0 / -math.expm1(-eta * n * c_ * 2**-delta * sp / (X * 2**rn))
            bnd = math.exp(eta * (2**delta * H + tau * (Dl + delta) + n * c_ * (1 - 2**-delta))) * G
            cls_bound_total += bnd
            if sum(math.exp(eta * o[1]) for o in occ) > bnd * (1 + 1e-12):
                fails["I5-sum"] += 1
        T = dp_T(n, eta, tau, gam, X, c_, delta, I, Hn, J, sp)
        if not (lhs_total <= contrib_total * (1 + 1e-12) <= cls_bound_total * (1 + 1e-9) <= T * (1 + 1e-9)):
            fails["I6-chain"] += 1
        sumK = sum(len(cc) for cc, _ in sel)
        B1 = math.exp(eta * n * xi) - math.exp(eta * n * gam)
        print(f"  (eta,tau,gam)=({eta},{tau},{gam}) c={c_:.3f} I={I} J={J}: sumK={sumK} <= T/B1={T / B1:.4g}"
              f"  [ratio {sumK / (T / B1):.3g}]  lists={len(classes)} multi-occ lists={multi}"
              f"  fails={dict(fails) or 'none'}  M1 spacing*3 fails={m1}  M3 discount n*xi fails={m3}")


def main() -> None:
    S0, K0, n = (int(v) for v in sys.argv[1:4])
    xfrac = float(sys.argv[4])
    ds = [int(v) for v in sys.argv[5:]]
    params = [(e, t, g) for e in (1.0, 3.0) for t in (0.1, 0.3) for g in (0.15, 0.3, 0.45)]
    params = [p for p in params if p[2] < xfrac]
    cache: dict = {}
    for d in ds:
        run(S0, K0, n, xfrac, d, params, cache)


if __name__ == "__main__":
    main()

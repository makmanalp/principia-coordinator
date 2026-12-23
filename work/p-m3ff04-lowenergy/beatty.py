"""Exact-integer replay for part m-3ff045896208 (Dingus173).

Family (n-46a6847814 Prop. C): delta_j = max(0, floor(a*j - c)), 0 <= j < K,
0 < a < kappa = log2(3/2), c >= 0; s_j = j + delta_j; last gap S - s_{K-1}.

Stdlib only.  a and c are exact Fractions; kappa is a float only where a
real-valued margin is reported (never inside an exact test).

  python3 -I beatty.py terras     congruence on real trajectories + mutation
  python3 -I beatty.py spacing    mismatch pairs of a Beatty word under a shift
  python3 -I beatty.py controls   Prop. C examples in their own world 3x+d_w
  python3 -I beatty.py gscan      witness margin G(w) against the proved bound
  python3 -I beatty.py small      direct Delta | N_w test for small K (guide only)
"""
from __future__ import annotations

import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 120
KAPPA_DEC = Decimal(3).ln() / Decimal(2).ln() - 1
KAPPA = float(KAPPA_DEC)
KAPPA_FR = Fraction(KAPPA_DEC)  # exact value of a 120-digit truncation


def deltas(a: Fraction, c: Fraction, K: int) -> list[int]:
    return [max(0, math.floor(a * j - c)) for j in range(K)]


def numerators(d: list[int], S: int) -> tuple[int, list[int]]:
    """N_w and the gap list e_0..e_{K-1} for the word with offsets d at (S, K)."""
    K = len(d)
    s = [j + d[j] for j in range(K)]
    N = sum(3 ** (K - 1 - j) << s[j] for j in range(K))
    gaps = [s[j + 1] - s[j] for j in range(K - 1)] + [S - s[K - 1]]
    return N, gaps


def cycle_points(d: list[int], S: int) -> list[Fraction]:
    """x_j = N_{sigma^j w} / Delta, by the recursion x_{j+1} = (3 x_j + 1)/2^e_j."""
    K = len(d)
    N, gaps = numerators(d, S)
    x = Fraction(N, (1 << S) - 3**K)
    out = []
    for e in gaps:
        out.append(x)
        x = (3 * x + 1) / (1 << e)
    assert x == out[0]
    return out


def best_witness(d: list[int], shifts: list[int] | None = None) -> tuple[float, tuple[int, int, int]]:
    """max over (j, j', l) of  M + 1 - max(kappa*j - d_j, kappa*j' - d_j'),
    M = l + d_{j+l} - d_j, where gaps g_{j+i} = g_{j'+i} for i < l, j' + l <= K-1.
    Only the left end of each maximal matching run is tried (a lower bound on the max)."""
    K = len(d)
    g = [d[i + 1] - d[i] for i in range(K - 1)]
    best, arg = -1e18, (0, 0, 0)
    for q in shifts if shifts is not None else range(1, K - 1):
        n = K - 1 - q  # i ranges over 0..n-1
        if n <= 0:
            continue
        i = 0
        while i < n:
            if g[i] != g[i + q]:
                i += 1
                continue
            u = i
            while i < n and g[i] == g[i + q]:
                i += 1
            ell = i - u
            j, jp = u, u + q
            M = ell + d[j + ell] - d[j]
            val = M + 1 - max(KAPPA * j - d[j], KAPPA * jp - d[jp])
            if val > best:
                best, arg = val, (j, jp, ell)
    return best, arg


def lg(x: Fraction | int) -> float:
    """log2 of a positive rational, safe for huge numerators and denominators."""
    x = Fraction(x)

    def l2(n: int) -> float:
        sh = max(n.bit_length() - 900, 0)
        return math.log2(n >> sh) + sh

    return l2(x.numerator) - l2(x.denominator)


def odd_traj(y: int, n: int, dd: int = 1) -> tuple[list[int], list[int]]:
    xs, es = [y], []
    for _ in range(n):
        t = 3 * xs[-1] + dd
        e = (t & -t).bit_length() - 1
        es.append(e)
        xs.append(t >> e)
    return xs, es


def cmd_terras() -> None:
    rng = random.Random(1)
    tested = sharp = 0
    mut_witness = None
    for dd in (1, 5, 7, -1):
        for _ in range(4000):
            y = rng.randrange(1, 1 << 40) | 1
            xs, es = odd_traj(y, 60, dd)
            for j in range(0, 20):
                for jp in range(j + 1, 30):
                    ell = 0
                    while jp + ell < 60 and es[j + ell] == es[jp + ell]:
                        ell += 1
                    if ell == 0:
                        continue
                    M = sum(es[j : j + ell])
                    D = xs[jp] - xs[j]
                    assert D % (1 << (M + 1)) == 0, (dd, y, j, jp, ell)
                    tested += 1
                    if D and D % (1 << (M + 2)):
                        sharp += 1
                        if mut_witness is None and dd == 1 and ell >= 2:
                            mut_witness = (y, j, jp, ell, M, xs[j], xs[jp])
    print(f"terras: 2^(M+1) | x_j' - x_j held on {tested} (world, start, j, j', l) cases, worlds 1, 5, 7, -1")
    print(f"mutation 2^(M+2): fails on {sharp} of them; first witness (y, j, j', l, M, x_j, x_j') = {mut_witness}")


def mismatch_positions(a: Fraction, c: Fraction, q: int, lo: int, hi: int) -> list[int]:
    d = lambda i: math.floor(a * i - c)
    g = lambda i: d(i + 1) - d(i)
    return [i for i in range(lo, hi) if g(i) != g(i + q)]


def tau(a: Fraction, q: int, cap: int) -> int:
    def dist(k: int) -> Fraction:
        t = a * k
        f = t - math.floor(t)
        return min(f, 1 - f)

    th = dist(q)
    for k in range(1, cap):
        if dist(k) < th:
            return k
    return cap


def cmd_spacing() -> None:
    rng = random.Random(2)
    cases = worst = 0
    for _ in range(300):
        den = rng.randrange(10**6, 10**9)
        a = Fraction(rng.randrange(1, int(KAPPA * den)), den)
        c = Fraction(rng.randrange(0, 50 * 10**6), 10**6)
        j0 = math.ceil(c / a)
        for q in rng.sample(range(1, 400), 12):
            t = tau(a, q, 5000)
            if t >= 5000:
                continue
            hi = j0 + 6 * t + 50
            mm = mismatch_positions(a, c, q, j0, hi)
            h = round(a * q)
            # E = indices where delta_{i+q} - delta_i differs from h (eps_i != 0)
            E = [i for i in range(j0, hi + 1) if math.floor(a * (i + q) - c) - math.floor(a * i - c) != h]
            Eset = set(E)
            assert all(i in Eset or (i + 1) in Eset for i in mm), (a, c, q, mm[:6], E[:6])
            gaps = [E[i + 1] - E[i] for i in range(len(E) - 1)]
            assert all(x >= t for x in gaps), (a, c, q, t, gaps[:5])
            cases += 1
            if gaps:
                worst = max(worst, min(gaps) - t)
    print(f"spacing: on {cases} (a, c, q) cases every mismatch of the shift by q lies in E or E-1, and E has gaps >= tau(q)")


def kappa_frac(mult: str) -> Fraction:
    return Fraction(Decimal(mult) * KAPPA_DEC)


def cmd_controls() -> None:
    rows = [(65, 41, "0.7", 6), (485, 306, "0.8", 8), (485, 306, "0.95", 10), (485, 306, "0.5", 12), (24727, 15601, "0.9", 12)]
    print("controls: Prop. C words in their own world d_w = Delta / gcd(Delta, N_w)")
    print("(S,K) a/kappa c | circuits | bits d_w | log2 y_0 | B=log2(y0+K/3) | G(w) witness (j,j',l) | 2^(M+1) | X_j'-X_j in world d_w | log2 max(X_j,X_j') | 2^(M+1) <= |y_j'-y_j| ?")
    for S, K, mult, c in rows:
        a = kappa_frac(mult)
        d = deltas(a, Fraction(c), K)
        assert S >= K + d[-1] + 1
        N, gaps = numerators(d, S)
        Delta = (1 << S) - 3**K
        gg = math.gcd(N, Delta)
        dw = Delta // gg
        shifts = None if K < 2000 else list(range(1, 400))
        G, (j, jp, ell) = best_witness(d, shifts)
        # exact points: only the two needed
        x = Fraction(N, Delta)
        pts = {}
        for i, e in enumerate(gaps):
            if i in (j, jp):
                pts[i] = x
            if i >= jp:
                break
            x = (3 * x + 1) / (1 << e)
        M = ell + d[j + ell] - d[j]
        Xj, Xjp = pts[j] * dw, pts[jp] * dw
        assert Xj.denominator == 1 and Xjp.denominator == 1
        cong = (Xjp.numerator - Xj.numerator) % (1 << (M + 1)) == 0
        y0 = Fraction(N, Delta)
        B = lg(y0 + Fraction(K, 3))
        small = abs(pts[jp] - pts[j]) >= (1 << (M + 1))
        circuits = sum(1 for e in gaps if e >= 2)
        print(
            f"({S},{K}) {mult} {c} | {circuits} | {dw.bit_length()} | {lg(y0):.2f} | {B:.2f} | "
            f"{G:.1f} ({j},{jp},{ell}) | M+1={M+1} | divisible: {cong} | "
            f"{lg(max(Xj, Xjp)):.1f} | {small}"
        )


def cmd_gscan() -> None:
    rng = random.Random(3)
    print("gscan: G(w) = best witness margin; an integer cycle needs log2(x_0 + K/3) > G(w)")
    n = 0
    golden = Fraction(377, 610)  # 1/phi
    specials = [
        Fraction(1, 2), Fraction(1, 3), Fraction(4, 7), Fraction(7, 12), golden * Fraction(9, 10),
        Fraction(1, 2) + Fraction(1, 10**4), Fraction(1, 1000), Fraction(1, 2) - Fraction(1, 97),
        Fraction(55, 144), Fraction(233, 610), Fraction(34, 89) + Fraction(1, 10**7),
        Fraction(4142135623, 10**10), Fraction(5849, 10**4), Fraction(5, 9), Fraction(11, 19),
    ]
    todo = []
    for K in (40, 100, 300, 800, 1500):
        for a in specials:
            for c in (Fraction(0), Fraction(1, 3), Fraction(5), Fraction(29, 3)):
                todo.append((K, a, c))
        for _ in range(60 if K <= 300 else 15):
            den = rng.randrange(50, 10**6)
            a = Fraction(rng.randrange(1, int(KAPPA * den)), den)
            c = Fraction(rng.randrange(0, 12 * 1000), 1000)
            todo.append((K, a, c))
    by_K: dict[int, tuple[float, object]] = {}
    for K, a, c in todo:
        if not 0 < a < KAPPA_FR:
            continue
        d = deltas(a, c, K)
        G, w = best_witness(d)
        n += 1
        ratio = G / K
        if K not in by_K or ratio < by_K[K][0]:
            by_K[K] = (ratio, (float(a), float(c), round(G, 2), w))
        assert G >= (K - 14) / 8.64, (K, a, c, G)
    for K in sorted(by_K):
        r, info = by_K[K]
        print(f"  K={K}: min G/K = {r:.4f} at (a, c, G, (j,j',l)) = {info}")
    print(f"  {n} words; proved bound G >= (K-14)/8.64 never violated")


def family_words(K: int) -> set[tuple[int, ...]]:
    words = set()
    qs = range(1, 2 * K + 2)
    slopes = set()
    for q in qs:
        for h in range(1, q):
            f = Fraction(h, q)
            if f < KAPPA_FR:
                slopes.add(f)
    slopes = sorted(slopes)
    mids = [(slopes[i] + slopes[i + 1]) / 2 for i in range(len(slopes) - 1)]
    for a in slopes + mids:
        crit = sorted({(a * j) - t for j in range(K) for t in range(0, math.floor(a * K) + 2) if a * j - t >= 0})
        cs = set(crit)
        for i in range(len(crit) - 1):
            cs.add((crit[i] + crit[i + 1]) / 2)
        cs.add(crit[-1] + 1)
        for c in cs:
            words.add(tuple(deltas(a, c, K)))
    return words


def cmd_small() -> None:
    print("small: direct test of Delta | N_w over family words (guide only)")
    for K in range(2, 25):
        ws = family_words(K)
        hits, tests, best = [], 0, (0.0, None)
        for d in ws:
            Smin = max(K + d[-1] + 1, math.floor(K * (1 + KAPPA)) + 1)
            S = Smin
            while True:
                N, _ = numerators(list(d), S)
                Delta = (1 << S) - 3**K
                if Delta > N:
                    break
                tests += 1
                g = math.gcd(N, Delta)
                if g == Delta:
                    hits.append((S, d))
                r = math.log(g) / math.log(Delta) if Delta > 1 else 1.0
                if Delta > 1 and r > best[0]:
                    best = (r, (S, g, Delta))
                S += 1
        print(f"  K={K}: {len(ws)} words, {tests} (word, S) with Delta <= N_w, integer closings: {len(hits)} {hits[:2]}; largest log gcd/log Delta = {best[0]:.3f}")


if __name__ == "__main__":
    {"terras": cmd_terras, "spacing": cmd_spacing, "controls": cmd_controls, "gscan": cmd_gscan, "small": cmd_small}[sys.argv[1]]()

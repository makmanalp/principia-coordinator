"""Block-pair entropy count for two-level cycles (Dingus188, part m-782d9ed4f5ac).

Stdlib, exact integers. Checks, on rational two-level cycles (the 3x+c world,
c = 2^S - 3^K, where every admissible word is a genuine integer cycle):
  A. residue lemma: in one clock class, Y_x - Y_y mod 3^n is c * (map of the F-difference word)
  B. band injectivity from convexity, with a negative control (condition dropped)
  C. entropy lemma: H(difference word of an i.i.d. pair in a block) <= G, per class,
     and the negative control (adjacent coupling instead of i.i.d. sampling)
  D. the witness: same one-row window, different D residue
  E. constants and the closing inequality; it must not fire on any cycle built here.
Run: python3 -I blockpairs.py
"""
from __future__ import annotations

import math
import random
from collections import Counter
from fractions import Fraction

A2 = math.log2(3)
PAIR_BITS = 5 * A2 / 3  # (2 - 1/3) log2 3
SINGLE_BITS = 1.5       # (2 - 1/2) log2 2


def template(S: int, K: int) -> list[int]:
    return [((i + 1) * S) // K - (i * S) // K for i in range(K)]


def fix_word(h: list[int], b: list[int]) -> list[int]:
    K = len(h)
    for _ in range(3):
        for i in range(K):
            if b[i] == 1 and h[i] == 0 and h[(i + 1) % K] == 1:
                h[(i + 1) % K] = 0
    assert all(not (b[i] == 1 and h[i] == 0 and h[(i + 1) % K] == 1) for i in range(K))
    return h


def random_word(S: int, K: int, p: float, rng: random.Random) -> list[int]:
    b = template(S, K)
    return fix_word([1 if rng.random() < p else 0 for _ in range(K)], b)


def cycle(S: int, K: int, h: list[int]) -> tuple[int, list[int], list[int]]:
    """Travel-order Y_i = F_i * (c x_i), F_i = 2 - h_i, for the 3x+c cycle with clock word h."""
    b = template(S, K)
    e = [b[i] + h[i] - h[(i + 1) % K] for i in range(K)]
    assert min(e) >= 1 and sum(e) == S
    c = 2**S - 3**K
    assert c > 0
    t, x0 = 0, 0
    for k in range(K):
        x0 += 3 ** (K - 1 - k) * 2**t
        t += e[k]
    X = [x0]
    for i in range(K - 1):
        num = 3 * X[-1] + c
        assert num % 2 ** e[i] == 0
        X.append(num >> e[i])
    assert (3 * X[-1] + c) == X[0] << e[K - 1]
    F = [2 - h[i] for i in range(K)]
    Y = [F[i] * X[i] for i in range(K)]
    for i in range(K):
        assert Y[(i + 1) % K] << b[i] == 3 * Y[i] + c * F[i]
    return c, Y, F


def by_rank(S: int, K: int, V: list[int]) -> list[int]:
    out = [0] * K
    for i in range(K):
        out[(i * S) % K] = V[i]
    return out


def windows(S: int, K: int, F: list[int], n: int) -> tuple[list[tuple[int, ...]], list[tuple[int, ...]]]:
    """Per rank j: the clock tuple (b_{i-1},...,b_{i-n}) and the F-window (F_{i-1},...,F_{i-n})."""
    b = template(S, K)
    u = pow(S, -1, K)
    cl, wd = [], []
    for j in range(K):
        i = (j * u) % K
        cl.append(tuple(b[(i - m) % K] for m in range(1, n + 1)))
        wd.append(tuple(F[(i - m) % K] for m in range(1, n + 1)))
    return cl, wd


def units(clock: tuple[int, ...]) -> tuple[list[tuple[int, int]], list[int]]:
    """Window positions m=1..n are dates i-m. A gap-1 date i-m with successor i-m+1 inside the
    window (m >= 2) forms a pair unit (positions m, m-1). Returns (pairs, singles), 0-based."""
    n = len(clock)
    used = [False] * n
    pairs = []
    for m in range(n - 1, 0, -1):  # 0-based m: date i-(m+1); successor is index m-1
        if clock[m] == 1 and not used[m] and not used[m - 1]:
            pairs.append((m, m - 1))
            used[m] = used[m - 1] = True
    return pairs, [m for m in range(n) if not used[m]]


def G_of(clock: tuple[int, ...]) -> float:
    pairs, singles = units(clock)
    return PAIR_BITS * len(pairs) + SINGLE_BITS * len(singles)


def entropy(cnt: Counter) -> float:
    tot = sum(cnt.values())
    return -sum(v / tot * math.log2(v / tot) for v in cnt.values())


def class_runs(cl: list[tuple[int, ...]]) -> list[tuple[int, int]]:
    """Maximal runs [lo, hi) of consecutive ranks with one clock tuple (no wrap)."""
    runs, lo = [], 0
    for j in range(1, len(cl) + 1):
        if j == len(cl) or cl[j] != cl[lo]:
            runs.append((lo, j))
            lo = j
    return runs


# ---------- A. residue lemma ----------
def check_residue(S: int, K: int, h: list[int], n: int) -> int:
    c, Y, F = cycle(S, K, h)
    Yr = by_rank(S, K, Y)
    cl, wd = windows(S, K, F, n)
    mod = 3**n
    checked = 0
    for lo, hi in class_runs(cl):
        clock = cl[lo]
        Bm, coef = 0, []
        for m in range(n):
            Bm += clock[m]
            coef.append(3**m * pow(2, -Bm, mod))
        for x in range(lo, hi):
            for y in range(lo, min(hi, x + 6)):
                pred = c * sum(coef[m] * (wd[x][m] - wd[y][m]) for m in range(n)) % mod
                assert (Yr[x] - Yr[y]) % mod == pred, (x, y)
                checked += 1
    return checked


# ---------- B. band injectivity ----------
def convex_data(Yr: list[int]) -> tuple[bool, list[int], int]:
    K = len(Yr)
    D = [Yr[j + 1] - Yr[j] for j in range(K - 1)] + [2 * Yr[0] - Yr[K - 1]]
    E = [D[j + 1] - D[j] for j in range(K - 1)] + [2 * D[0] - D[K - 1]]
    return min(E) >= 0 and min(D) > 0, D, sum(1 for v in E if v == 0)


def band_distinct(Yr: list[int], lo: int, hi: int, ell: int) -> tuple[bool, tuple | None]:
    seen: dict[int, tuple[int, int]] = {}
    for q in range(lo, hi):
        for p in range(q + 1, min(hi, q + ell)):
            d = Yr[p] - Yr[q]
            if d in seen:
                return False, (seen[d], (q, p), d)
            seen[d] = (q, p)
    return True, None


def good_interval(D: list[int], lo: int, hi: int, ell: int) -> bool:
    seg = D[lo:hi - 1]
    strictly = all(seg[k] < seg[k + 1] for k in range(len(seg) - 1))
    return strictly and (ell - 1) * (seg[-1] - seg[0]) < seg[0]


def check_band(Yr: list[int], ell: int) -> tuple[int, int]:
    """All intervals J of length M = K // (2*ell + 1): good ones must be band-injective."""
    K = len(Yr)
    ok, D, _ = convex_data(Yr)
    assert ok
    M = max(ell + 1, K // (2 * ell + 1))
    good = tested = 0
    for lo in range(0, K - M + 1, M):
        tested += 1
        if good_interval(D, lo, lo + M, ell):
            good += 1
            inj, wit = band_distinct(Yr, lo, lo + M, ell)
            assert inj, wit
    return good, tested


# ---------- C. entropy lemma ----------
def check_entropy(S: int, K: int, F: list[int], n: int, ell: int, adjacent: bool = False) -> dict:
    cl, wd = windows(S, K, F, n)
    worst = -1e9
    minzero_single, minzero_pair = 1.0, 1.0
    nblocks = 0
    for lo, hi in class_runs(cl):
        if hi - lo < ell:
            continue
        clock = cl[lo]
        pairs, singles = units(clock)
        cnt: Counter = Counter()
        zs = [0] * len(singles)
        zp = [0] * len(pairs)
        tot = 0
        for blo in range(lo, hi - ell + 1, ell):
            nblocks += 1
            rows = wd[blo:blo + ell]
            prs = [(rows[k], rows[k + 1]) for k in range(ell - 1)] if adjacent else \
                  [(rx, ry) for rx in rows for ry in rows]
            for rx, ry in prs:
                d = tuple(a - bb for a, bb in zip(rx, ry))
                cnt[d] += 1
                tot += 1
                for k, m in enumerate(singles):
                    zs[k] += d[m] == 0
                for k, (m1, m2) in enumerate(pairs):
                    zp[k] += d[m1] == 0 and d[m2] == 0
        if tot == 0:
            continue
        worst = max(worst, entropy(cnt) - G_of(clock))
        if zs:
            minzero_single = min(minzero_single, min(zs) / tot)
        if zp:
            minzero_pair = min(minzero_pair, min(zp) / tot)
    return {"H-G max": round(worst, 4), "min P0 single": round(minzero_single, 4),
            "min P0 pair": round(minzero_pair, 4), "blocks": nblocks}


def anti_word(S: int, K: int) -> list[int]:
    """Witness for the negative control: h constant on travel stretches of length u = S^-1 mod K,
    alternating, so that rank-adjacent rows mostly disagree."""
    u = pow(S, -1, K)
    b = template(S, K)
    return fix_word([(i // u) % 2 for i in range(K)], b)


# ---------- D. witness: same row window, different D residue ----------
def witness(S: int, K: int, h: list[int], n: int) -> tuple | None:
    c, Y, F = cycle(S, K, h)
    Yr = by_rank(S, K, Y)
    cl, wd = windows(S, K, F, n)
    mod = 3**n
    seen: dict[tuple, tuple[int, int]] = {}
    for j in range(K - 1):
        if cl[j] != cl[j + 1]:
            continue
        key = (cl[j], wd[j])
        r = (Yr[j + 1] - Yr[j]) % mod
        if key in seen and seen[key][1] != r:
            return seen[key][0], j, wd[j], seen[key][1], r
        seen.setdefault(key, (j, r))
    return None


# ---------- E. constants and the closing inequality ----------
def constants() -> None:
    a = A2
    g = PAIR_BITS * (2 - a) + SINGLE_BITS * (2 * a - 3)
    lam7 = (2 - a) * math.log2(7) + (2 * a - 3) * math.log2(3)
    print(f"E. bits/letter: block pairs g = {g:.6f} (growth {2**g:.4f}); 7-of-9 = {lam7:.6f} (growth {2**lam7:.4f})")
    print(f"   log_3: block pairs {g / a:.6f}, 7-of-9 {lam7 / a:.6f}")
    print(f"   closes K*Lambda >= K^-a for a < {a / g - 1:.5f} (block pairs) vs a < {a / lam7 - 1:.5f} (7-of-9)")
    for eta in (0.25, 0.5, 1.0):
        print(f"   criterion E(eta={eta}): a < {(1 + (5 / 3 - g / a) * eta) * a / g - 1:.4f}")


def fires(K: int, sigma: Fraction, D0: int, L: int) -> tuple[bool, float, float]:
    """The finite inequality of Theorem B with ell = max(2, ceil(log2 K)).
    Returns (excluded?, lhs bits, rhs bits)."""
    ell = max(2, math.ceil(math.log2(K)))
    n = 1
    while 3**n <= 4 * (ell - 1) * D0:
        n += 1
    k0 = ell + 2 * L + n + 1
    M = ell * (K // (k0 * ell))
    if M < ell:
        return False, 0.0, float("inf")
    t = max(0, math.floor((n - 1) * (2 - sigma)) - 1)
    G = PAIR_BITS * t + SINGLE_BITS * (n - 2 * t)
    lhs = (1 - 1 / ell) * math.log2(M) + math.log2(ell)
    return lhs > G, lhs, G


def main() -> None:
    rng = random.Random(20261224)
    # A
    tot = 0
    for (S, K) in ((65, 41), (485, 306)):
        for p in (0.2, 0.5):
            for n in (3, 5, 8):
                tot += check_residue(S, K, random_word(S, K, p, rng), n)
    print(f"A. residue lemma: {tot} pairs checked, 0 failures")
    # B
    conv = good = tested = 0
    for _ in range(4000):
        S, K = 65, 41
        h = random_word(S, K, rng.choice((0.1, 0.3, 0.5)), rng)
        if sum(h) in (0, K):
            continue
        _, Y, _ = cycle(S, K, h)
        Yr = by_rank(S, K, Y)
        if convex_data(Yr)[0]:
            conv += 1
            for ell in (2, 3, 4):
                gd, ts = check_band(Yr, ell)
                good += gd
                tested += ts
    print(f"B. (65,41): {conv} convex words; {good} good intervals of {tested}, all band-injective")
    for (S, K) in ((485, 306),):
        conv = good = tested = 0
        for trial in range(300):
            h = random_word(S, K, rng.choice((0.02, 0.05, 0.5)), rng) if trial else [0] * K
            _, Y, _ = cycle(S, K, h)
            Yr = by_rank(S, K, Y)
            if convex_data(Yr)[0]:
                conv += 1
                for ell in (2, 4, 6):
                    gd, ts = check_band(Yr, ell)
                    good += gd
                    tested += ts
        print(f"B. ({S},{K}): {conv} convex words of 300; {good} good intervals of {tested}, all band-injective")
    # negative control for B: convex integer sequence, condition (ell-1)*osc < D_min dropped
    Yc = [1000 + 10 * j + j * (j - 1) // 2 for j in range(60)]
    Dc = [Yc[j + 1] - Yc[j] for j in range(59)]
    inj, wit = band_distinct(Yc, 0, 60, 8)
    print(f"B-. control Y_j = 1000+10j+j(j-1)/2, ell=8, whole range: good={good_interval(Dc, 0, 60, 8)}, injective={inj}, witness={wit}")
    inj2, _ = band_distinct(Yc, 0, 3, 3)
    print(f"    same sequence on J=[0,3), ell=3: good={good_interval(Dc, 0, 3, 3)}, injective={inj2}")
    # C
    for (S, K, ns) in ((485, 306, (4, 6)), (24727, 15601, (6, 9, 12))):
        b = template(S, K)
        for label, h in (("random p=.5", random_word(S, K, 0.5, rng)), ("random p=.2", random_word(S, K, 0.2, rng)),
                         ("anti", anti_word(S, K))):
            F = [2 - v for v in h]
            for n in ns:
                for ell in (2, 4, 16):
                    r = check_entropy(S, K, F, n, ell)
                    assert r["H-G max"] <= 1e-9 and r["min P0 single"] >= 0.5 - 1e-12 and r["min P0 pair"] >= 1 / 3 - 1e-12, r
                    if ell == 16:
                        print(f"C. ({S},{K}) {label} n={n} ell={ell}: {r}")
        del b
    S, K = 24727, 15601
    F = [2 - v for v in anti_word(S, K)]
    r = check_entropy(S, K, F, 9, 16, adjacent=True)
    print(f"C-. control (adjacent coupling, anti word, n=9): {r}  <- zero frequency below 1/2: lemma needs i.i.d. pairs")
    # D
    S, K = 485, 306
    h = random_word(S, K, 0.5, rng)
    w = witness(S, K, h, 4)
    print(f"D. witness at (485,306), n=4: ranks {w[0]} and {w[1]} share the row window {w[2]} but D mod 81 = {w[3]} vs {w[4]}")
    # E
    constants()
    nf = 0
    for (S, K) in ((65, 41), (485, 306)):
        for _ in range(200):
            h = random_word(S, K, 0.3, rng)
            _, Y, _ = cycle(S, K, h)
            Yr = by_rank(S, K, Y)
            okc, D, _ = convex_data(Yr)
            if okc:
                nf += fires(K, Fraction(S, K), D[0], 3)[0]
    print(f"E. closing inequality on convex 3x+c cycles (true D_0): fires on {nf} (must be 0)")
    # 5x+1 / 3x+d real cycles are too short (K <= 12) for the inequality to be non-vacuous: M < ell.
    print("   3x+1-scale sanity: K=10^12, D_0=K^1.10:", fires(10**12, Fraction(A2).limit_denominator(10**6), int(10**13.2), 60))
    for ex in (30, 100, 300, 1000):
        for aa in (0.10, 0.14, 0.17, 0.20):
            Kx = 10**ex
            f = fires(Kx, Fraction(A2).limit_denominator(10**9), int(Kx ** 1) * 10 ** int(ex * aa), 20 * ex)
            print(f"   K=10^{ex}, D_0=K^{1 + aa:.2f}, L={20 * ex}: excluded={f[0]} (lhs {f[1]:.1f} bits, G {f[2]:.1f})")


if __name__ == "__main__":
    main()

"""Controls for n-29becbb7b9 (Part 42): row 1 (3x+d worlds) mechanics and a small-h replay of the
inequality chain of sections 2-4.  Stdlib only; floats appear only in the non-decisive Fourier layers.

Part I  (row 1, row 40): narrow cycles (shortcut M/m <= 6.069) of T_d(x) = x/2, (3x+d)/2.
   For each: the section-1 facts with d in place of 1 (a_i in {0,1,2}, F_i = 1 only at marks with the
   generic threshold, clock-1 edges have F_i <= F_{i+1}, Y recurrence 2^b Y' = 3Y + dF, Y distinct),
   the threshold key m vs d*K^2, and the residue identity Y_{i+L} = d*W(word) mod 3^L.
   Broken input: halve the residue interval and show a witness position that fails it.
Part II (sections 2-4 at small h): for synthetic clocks, layers
   exact max count over intervals of length 1/H  <=  (10/H) sum_k |prod P_s(k theta_s)|
   <=  Hoelder  <=  sampling (actual spacing)  <=  energy bound with local counts 6,15,33,95,
   with exact block energies.  Broken input: the pair count 15 replaced by 14.
"""
import cmath
import math
from collections import Counter
from fractions import Fraction
from itertools import product

BETA = math.log2(3)


# ---------------- Part I ----------------
def cycles_of_world(d: int, start_max: int, step_cap: int = 20000) -> list[list[int]]:
    seen_min = set()
    out = []
    for x0 in range(1, start_max + 1):
        x = x0
        hist = {}
        for t in range(step_cap):
            if x in hist:
                cyc = []
                y = x
                while True:
                    cyc.append(y)
                    y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
                    if y == x:
                        break
                mn = min(cyc)
                if mn not in seen_min:
                    seen_min.add(mn)
                    out.append(cyc)
                break
            hist[x] = t
            x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
            if x > 10**15:
                break
    return out


def christoffel_cycle(S: int, K: int) -> tuple[int, list[int]]:
    """World d = 2^S - 3^K (> 0); odd steps at dates i with exponents e_i from the lower mechanical word."""
    d = 2**S - 3**K
    e = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    # x0 = d * sum 3^{K-1-i} 2^{t_i} / (2^S - 3^K)
    t = 0
    num = 0
    for i in range(K):
        num += 3 ** (K - 1 - i) * 2**t
        t += e[i]
    x0 = num  # since d = 2^S - 3^K
    # build full shortcut orbit
    cyc = []
    x = x0
    while True:
        cyc.append(x)
        x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
        if x == x0:
            break
    return d, cyc


def section1_checks(d: int, cyc: list[int]) -> dict:
    m, M = min(cyc), max(cyc)
    # odd states in cycle order and exponents: 2^{e_i} x_{i+1} = 3 x_i + d
    n = len(cyc)
    odd_idx = [j for j in range(n) if cyc[j] % 2 == 1]
    K = len(odd_idx)
    xs = [cyc[j] for j in odd_idx]
    es = []
    for i in range(K):
        v = 3 * xs[i] + d
        e = (v & -v).bit_length() - 1
        es.append(e)
        assert v >> e == xs[(i + 1) % K]
    S = sum(es)
    lam = S * math.log(2) - K * math.log(3)
    sigma = S / K
    P = max(xs)
    t = [0]
    for e in es:
        t.append(t[-1] + e)
    v = [i * sigma - t[i] for i in range(K)]
    r0 = min(range(K), key=lambda i: v[i])
    # rotate
    xs = xs[r0:] + xs[:r0]
    es = es[r0:] + es[:r0]
    t = [0]
    for e in es:
        t.append(t[-1] + e)
    # exact rational v_i = i S/K - t_i
    vfr = [Fraction(i * S, K) - t[i] for i in range(K)]
    a = [math.floor(x) for x in vfr]
    u = [x - math.floor(x) for x in vfr]
    b = [math.floor(u[i] + Fraction(S, K)) for i in range(K)]
    res = {"d": d, "K": K, "S": S, "M/m": M / m, "Lambda": lam, "m/(d K^2)": m / (d * K * K)}
    res["a_in_012"] = all(0 <= x <= 2 for x in a)
    if not res["a_in_012"]:
        return res
    F = [2 ** (2 - x) for x in a]
    Y = [F[i] * xs[i] for i in range(K)]
    res["Y_distinct"] = len(set(Y)) == K
    res["recurrence"] = all(2 ** b[i] * Y[(i + 1) % K] == 3 * Y[i] + d * F[i] for i in range(K))
    res["e=b+a-a'"] = all(es[i] == b[i] + a[i] - a[(i + 1) % K] for i in range(K))
    # generic mark threshold: 2^{u} < (P/x0) e^Lambda / 4
    mu = math.log2(P / xs[0] * math.exp(lam) / 4)
    res["mark_thr"] = mu
    res["F1_only_at_marks"] = all(float(u[i]) < mu for i in range(K) if F[i] == 1)
    res["clock1_F_le"] = all(F[i] <= F[(i + 1) % K] for i in range(K) if b[i] == 1)
    res["sigma>1.5_disjoint"] = all(not (b[i] == 1 and b[(i + 1) % K] == 1) for i in range(K))
    res["Ymax/m"] = max(Y) / m
    # residue identity and interval test for window length L with 3^L > max Y
    L = 1
    while 3**L <= max(Y):
        L += 1
    mod = 3**L
    ok = True
    worst = Fraction(0)
    for i in range(K):
        B = [0]
        for j in range(L):
            B.append(B[-1] + b[(i + j) % K])
        W = sum(3 ** (L - 1 - j) * 2 ** B[j] * F[(i + j) % K] for j in range(L))
        Wn = d * W * pow(2, -B[L], mod) % mod
        if Wn != Y[(i + L) % K] % mod:
            ok = False
        worst = max(worst, Fraction(Wn, mod))
    res["L"] = L
    res["residue_identity"] = ok
    # interval: all normalized residues in (0, maxY/3^L]; broken: (0, maxY/(2*3^L)]
    lim = Fraction(max(Y), mod)
    res["in_interval"] = worst <= lim
    half = lim / 2
    wit = None
    for i in range(K):
        r = Fraction(Y[(i + L) % K] % mod, mod)
        if r > half:
            wit = (i, Y[(i + L) % K])
            break
    res["broken_half_interval_witness"] = wit
    return res


def part1() -> None:
    print("Part I: narrow cycles (M/m <= 6.069) in 3x+d worlds, section-1 mechanics with d")
    rows = []
    for d in [x for x in range(-199, 400, 2) if x % 3 and x not in (1, -1)] + [1, -1]:
        start_max = 3000 if abs(d) < 100 else 1500
        for cyc in cycles_of_world(d, start_max):
            if min(cyc) <= 0:
                continue
            if max(cyc) / min(cyc) <= 6.069:
                rows.append((d, cyc))
    # Christoffel (balanced-word) cycles in worlds d = 2^S - 3^K > 0
    for K in range(2, 80):
        S = math.ceil(K * BETA)
        d, cyc = christoffel_cycle(S, K)
        if max(cyc) / min(cyc) <= 6.069 and math.gcd(d, 3) == 1:
            rows.append((d, cyc))
    keys = ["a_in_012", "Y_distinct", "recurrence", "e=b+a-a'", "F1_only_at_marks", "clock1_F_le",
            "sigma>1.5_disjoint", "residue_identity", "in_interval"]
    fails = Counter()
    n = 0
    maxK = 0
    worstthr = 0.0
    for d, cyc in rows:
        r = section1_checks(d, cyc)
        n += 1
        if not r["a_in_012"]:
            fails["a_in_012 (hypothesis Lambda small fails)"] += 1
            continue
        for k in keys[1:]:
            if not r[k]:
                fails[k + (" (d<0: Lambda<0, sigma<beta; hypothesis n.a.)" if d < 0 else " (d>0!)")] += 1
        maxK = max(maxK, r["K"])
        if r["broken_half_interval_witness"] is None:
            fails["broken control not rejected"] += 1
    print(f"   narrow cycles tested: {n} (largest K {maxK}); failures by check: {dict(fails) or 'none'}")
    # show a few
    for d, cyc in rows:
        r = section1_checks(d, cyc)
        if r.get("a_in_012") and r["K"] >= 20:
            print(f"   d~2^{math.log2(d):5.1f} K={r['K']:3d} M/m={r['M/m']:.3f} m/(dK^2)={r['m/(d K^2)']:.3g} "
                  f"L={r['L']} broken-witness pos {r['broken_half_interval_witness'][0]}")
    # threshold key on W+ (row 40)
    d, cyc = christoffel_cycle(485, 306)
    r = section1_checks(d, cyc)
    print(f"   W+ (485,306): M/m={r['M/m']:.3f}, m/(d K^2)={r['m/(d K^2)']:.4f}, m/K^2 ~ 2^{math.log2(min(cyc)/306**2):.1f};"
          f" section-1 mechanics a/F/clock/recurrence/residue: "
          f"{all(r[k] for k in keys)}; d=1 step 17m < 24000 K^2 fails there: {17*min(cyc) >= 24000*306**2}")


# ---------------- Part II ----------------
def block_words(h: int, pairs: set, marks: set) -> list[list[int]]:
    """Allowed block words: unmarked F in {2,4}, marked F in {1,2,4}; pair (j,j+1) needs F_j <= F_{j+1}."""
    alph = [[1, 2, 4] if j in marks else [2, 4] for j in range(h)]
    out = []
    for w in product(*alph):
        if all(w[j] <= w[j + 1] for j in pairs):
            out.append(list(w))
    return out


def local_bound(h: int, pairs: set, marks: set, c_pair: int = 15) -> int:
    bd = 1
    j = 0
    paired = set()
    for p in pairs:
        paired |= {p, p + 1}
    for p in sorted(pairs):
        bd *= 95 if p in marks else c_pair
    for j in range(h):
        if j not in paired:
            bd *= 33 if j in marks else 6
    return bd


def part2(trials: list[tuple[int, float, float]]) -> None:
    print("Part II: sections 2-4 inequality chain at small h (exact counts and energies; Fourier layers in floats)")
    viol = Counter()
    worst_ratio = 0.0
    neg_witness = None
    for h, sigma, u in trials:
        L = 4 * h
        H = 3**h
        Q = (H + 1) // 2
        mod = 3**L
        B = [math.floor(u + j * sigma) for j in range(L + 1)]
        b = [B[j + 1] - B[j] for j in range(L)]
        marks = {j for j in range(L) if (u + j * sigma) % 1 < 0.0165}
        blocks = []
        for s in (0, h, 2 * h, 3 * h):
            pairs = {j for j in range(h - 1) if b[s + j] == 1}
            mk = {j for j in range(h) if s + j in marks}
            A = [3 ** (h - 1 - j) * 2 ** (B[s + j] - B[s]) for j in range(h)]
            words = block_words(h, pairs, mk)
            zs = Counter(sum(A[j] * w[j] for j in range(h)) for w in words)
            # exact energy
            sums = Counter()
            for z1, c1 in zs.items():
                for z2, c2 in zs.items():
                    sums[z1 + z2] += c1 * c2
            E = sum(c * c for c in sums.values())
            lb = local_bound(h, pairs, mk)
            if E > lb:
                viol["energy>local bound"] += 1
            lb14 = local_bound(h, pairs, mk, c_pair=14)
            if E > lb14 and neg_witness is None:
                neg_witness = (h, sigma, u, s, E, lb14)
            D = 3 ** (s + h)
            theta = Fraction(pow(pow(2, B[L] - B[s], D), -1, D), D)
            blocks.append((zs, E, lb, theta, sum(A)))
        # full word set (product of blocks) residues
        allres = Counter()
        res0 = Counter({0: 1})
        for (zs, E, lb, theta, Asum), s in zip(blocks, (0, h, 2 * h, 3 * h)):
            new = Counter()
            for r, c in res0.items():
                for z, cz in zs.items():
                    new[(r + z * theta.numerator * (mod // theta.denominator)) % mod] += c * cz
            res0 = new
        allres = sorted(res0.items())
        # exact max count over arcs of length 1/H (closed arcs, window of width mod/H)
        width = mod // H
        pts = [r for r, _ in allres]
        cnts = [c for _, c in allres]
        ext = pts + [p + mod for p in pts]
        cext = cnts + cnts
        best = 0
        jj = 0
        run = 0
        for i in range(len(pts)):
            while jj < i + len(pts) and ext[jj] - ext[i] <= width:
                run += cext[jj]
                jj += 1
            best = max(best, run)
            run -= cext[i]
        # Fourier layers
        def Pval(zs, t):
            return sum(c * cmath.exp(2j * math.pi * t * z) for z, c in zs.items())
        vals = [[abs(Pval(zs, (k * theta) % 1)) for k in range(Q)] for zs, E, lb, theta, Asum in blocks]
        S1 = 10 / H * sum(math.prod(vals[s][k] for s in range(4)) for k in range(Q))
        S2 = 10 / H * math.prod(sum(v**4 for v in vals[s]) ** 0.25 for s in range(4))
        S3 = 1.0
        S4 = 1.0
        for (zs, E, lb, theta, Asum), s in zip(blocks, range(4)):
            pts_k = sorted(((k * theta) % 1) for k in range(Q))
            gaps = [pts_k[i + 1] - pts_k[i] for i in range(len(pts_k) - 1)] + [1 - pts_k[-1] + pts_k[0]]
            delta = min(gaps) if Q > 1 else Fraction(1)
            S3 *= ((1 / float(delta) + 12 * math.pi * Asum) * E) ** 0.25
            S4 *= ((1 / float(delta) + 12 * math.pi * Asum) * lb) ** 0.25
        S3 *= 10 / H
        S4 *= 10 / H
        chain = [best, S1, S2, S3, S4]
        for name, x, y in [("count<=S1", best, S1), ("S1<=S2", S1, S2), ("S2<=S3", S2, S3), ("S3<=S4", S3, S4)]:
            if x > y * (1 + 1e-9):
                viol[name] += 1
        worst_ratio = max(worst_ratio, best / S1)
    print(f"   trials {len(trials)}; violations: {dict(viol) or 'none'}; max exact count / Fourier bound = {worst_ratio:.3f}")
    print(f"   broken input (pair count 15 -> 14): first block with exact energy above the mutated bound: {neg_witness}")


if __name__ == "__main__":
    part1()
    trials = []
    import random
    rng = random.Random(42)
    for h in (2, 3):
        for _ in range(12 if h == 2 else 6):
            trials.append((h, BETA + rng.uniform(-1e-3, 1e-3), rng.random()))
    # force a mark at date 0
    trials.append((3, BETA, 0.005))
    trials.append((2, BETA, 0.01))
    part2(trials)

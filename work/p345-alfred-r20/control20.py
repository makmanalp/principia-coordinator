"""Pandoro345: 3x+d controls for part 20 (n-524e66e087), CONTROLS rows 1 and 40.

(A) Section 2 bound on REAL cycles: in world T_d a cycle has 2^S = prod(3 + d/x_i), so
    sum X/x_i > 3 X Lambda / d (Lambda = S ln2 - K ln3), rho = (3 + d/X)/2, band [X, 64X].
    The note's inequality E_l > (3XLambda/d - K A_l)/(1 - A_l) must hold for every cycle with
    min >= X (we take X = its min). Mutants: M1 drops the -K A_l term; M2 uses 4 X Lambda.
(B) Sections 3-4 replica in world d around a real cycle stretch: pins and r-bounds taken from
    the stretch, class method for starts (prefix class mod 2^(s_P+1), tail classes mod
    2^(T+1)), gap-guaranteed hits per prefix, W multiplicity bound with residues mod 3^n.
    Brute force over every odd x0 in the window: the class-method start set must equal the
    simulated set, the real stretch must be in it, every prefix must have >= k hits, and
    every x_M value must have multiplicity <= W. Mutants: M3 classes computed with d=1;
    M4 W with residues mod 3^(n-1)... and M5 W with min in place of max.
Run: python3 -I control20.py
"""
from __future__ import annotations

import math
from fractions import Fraction as F


def stepd(x: int, d: int) -> tuple[int, int]:
    z = 3 * x + d
    e = (z & -z).bit_length() - 1
    return z >> e, e


def cycles(d: int, xmax: int, cap: int = 5000) -> list[list[int]]:
    out = []
    for x in range(1, xmax, 2):
        if math.gcd(x, d) != 1:
            continue
        y, odds = x, []
        for _ in range(cap):
            odds.append(y)
            y = stepd(y, d)[0]
            if y < x:
                break
            if y == x:
                out.append(odds)
                break
    return out


def balanced_cycle(S: int, K: int) -> tuple[int, list[int]]:
    d = 2**S - 3**K
    e = [-((-(i + 1) * S) // K) + ((-i * S) // K) for i in range(K)]
    s, acc = [], 0
    for v in e:
        s.append(acc)
        acc += v
    x0 = sum(3 ** (K - 1 - i) * 2 ** s[i] for i in range(K))
    cyc, x = [], x0
    for _ in range(K):
        cyc.append(x)
        x = stepd(x, d)[0]
    assert x == x0
    k = cyc.index(min(cyc))
    return d, cyc[k:] + cyc[:k]


def partA(d: int, cyc: list[int], tag: str) -> tuple[bool, bool, bool]:
    K = len(cyc)
    es = [stepd(x, d)[1] for x in cyc]
    S = sum(es)
    lam = S * math.log(2) - K * math.log(3)
    X = min(cyc)
    rho = (3 + d / X) / 2
    ok = m1 = m2 = True
    worst = None
    for l in range(1, min(K, 8) + 1):
        A = sum(rho**j for j in range(l)) / (64 * l)
        if A >= 1:
            continue
        E = sum(all(X <= cyc[(i + j) % K] <= 64 * X for j in range(l)) for i in range(K))
        b = (3 * X * lam / d - K * A) / (1 - A)
        b1 = (3 * X * lam / d) / (1 - A)
        b2 = (4 * X * lam / d - K * A) / (1 - A)
        if E != K:  # with no high state E=K is trivially fine
            ok &= E > b - 1e-9
        else:
            ok &= True
        m1 &= E > b1 - 1e-9
        m2 &= E > b2 - 1e-9
        if worst is None or E - b < worst[0]:
            worst = (E - b, l, E, b)
    print(f"  {tag}: K={K} S={S} max/min={max(cyc)/X:.3g} note bound ok={ok}; tightest slack E-b={worst[0]:.3f} (l={worst[1]}, E={worst[2]}); M1 ok={m1} M2 ok={m2}")
    return ok, m1, m2


# ---------------- part B: replica engine ----------------

def allowed_set(j: int, pins: dict[int, int], lo: F, hi: F, exempt: set[int], smax: int) -> list[int]:
    if j in pins:
        return [pins[j]]
    if j in exempt:
        return list(range(smax + 1))
    return [s for s in range(smax + 1) if lo <= F(3**j, 2**s) <= hi]


def tuples(a: int, b: int, sa: int, AL: dict[int, list[int]]) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def rec(j: int, acc: list[int]) -> None:
        if j > b:
            out.append(tuple(acc))
            return
        for s in AL[j]:
            if s > acc[-1]:
                acc.append(s)
                rec(j + 1, acc)
                acc.pop()

    rec(a + 1, [sa])
    return out


def wbound(AL: dict[int, list[int]], cuts: list[int], d: int, dec: int = 0, use_min: bool = False) -> dict[int, int]:
    W = {AL[0][0]: 1}
    for a, b in zip(cuts, cuts[1:]):
        n = b - a
        M = 3 ** max(n - dec, 0)
        table: dict[tuple[int, int], int] = {}
        for sa, wa in W.items():
            for tp in tuples(a, b, sa, AL):
                c = sum(3 ** (b - 1 - (a + i)) * 2 ** (tp[i] - sa) for i in range(n))
                R = (d * c * pow(2, -(tp[-1] - sa), M)) % M if M > 1 else 0
                table[(tp[-1], R)] = table.get((tp[-1], R), 0) + wa
        nw: dict[int, int] = {}
        for (u, _), v in table.items():
            nw[u] = (min if use_min else max)(nw.get(u, v), v) if u in nw else v
        W = nw
    return W


def partB(d: int, cyc: list[int], start: int, N: int, P: int, cuts: list[int], tag: str, span: int, widen: int = 2) -> None:
    K = len(cyc)
    st = [cyc[(start + j) % K] for j in range(N + 1)]
    ss = [0]
    for j in range(N):
        ss.append(ss[-1] + stepd(st[j], d)[1])
    Mpos = cuts[-1]
    rs = [F(3**j, 2 ** ss[j]) for j in range(N + 1)]
    lo = min(rs[j] for j in range(N + 1) if j != Mpos) / widen
    hi = max(rs[j] for j in range(N + 1) if j != Mpos) * widen
    pins = {0: 0, P: ss[P], Mpos: ss[Mpos], N: ss[N]}
    AL = {j: allowed_set(j, pins, lo, hi, {Mpos}, ss[N]) for j in range(N + 1)}
    sP, sN = ss[P], ss[N]
    T = sN - sP
    # prefixes
    prefs = tuples(0, P, 0, AL)
    prefs = [p for p in prefs if p[-1] == sP]
    tails = [t for t in tuples(P, N, sP, AL) if t[-1] == sN]
    x0 = st[0]
    Mp = 2 ** (sP + 1)
    lo_x = (x0 // Mp - span // 2) * Mp
    hi_x = lo_x + span * Mp
    L = span

    def classes(dd: int) -> set[int]:
        out = set()
        mod = 2 ** (T + 1)
        for tl in tails:
            C = sum(3 ** (N - 1 - j) * 2 ** (tl[j - P] - sP) for j in range(P, N))
            out.add(((2**T - dd * C) * pow(3 ** (N - P), -1, mod)) % mod)
        return out

    cl = classes(d)
    cl_m3 = classes(1)
    mod = 2 ** (T + 1)
    # guaranteed hits per prefix from circular gaps of t-set
    M_T = 2**T
    i3 = pow(3**P, -1, M_T)
    pts = sorted(((c - 1) // 2 * i3) % M_T for c in cl)
    n = len(pts)

    def gk(k: int) -> int:
        return max((pts[(i + k) % n] - pts[i]) % M_T for i in range(n)) if n else M_T + 1

    kmin = 0
    while kmin < n and gk(kmin + 1) <= L:
        kmin += 1
    # class-method starts and per-prefix hits
    meth: set[int] = set()
    meth3: set[int] = set()
    minhit = None
    for p in prefs:
        Cp = sum(3 ** (P - 1 - j) * 2 ** p[j] for j in range(P))
        u = ((2**sP - d * Cp) * pow(3**P, -1, Mp)) % Mp
        h = 0
        for t in range(span):
            xs = lo_x + u + Mp * t
            x35 = (3**P * xs + d * Cp) >> sP
            if x35 % mod in cl:
                meth.add(xs)
                h += 1
            if x35 % mod in cl_m3:
                meth3.add(xs)
        minhit = h if minhit is None else min(minhit, h)
    # brute force
    brute: set[int] = set()
    mins: dict[int, int] = {}
    for xs in range(lo_x + 1, hi_x, 2):
        x, s, good = xs, 0, True
        traj = [xs]
        for j in range(N):
            x, e = stepd(x, d)
            s += e
            if s not in AL[j + 1] or (s <= 0):
                good = False
                break
            traj.append(x)
        if good:
            brute.add(xs)
            mins[traj[Mpos]] = mins.get(traj[Mpos], 0) + 1
    W = wbound(AL, cuts, d)[ss[Mpos]]
    W4 = wbound(AL, cuts, d, dec=1)[ss[Mpos]]
    W5 = wbound(AL, cuts, d, use_min=True)[ss[Mpos]]
    mult = max(mins.values()) if mins else 0
    print(f"  {tag}: N={N} P={P} cuts={cuts} prefixes={len(prefs)} tails={len(tails)} window={span} t-values")
    print(f"    class method == brute force: {meth == brute} (|starts|={len(brute)}); real stretch start inside: {x0 in brute}")
    print(f"    guaranteed hits/prefix k={kmin}; observed min hits={minhit}; k <= observed: {kmin <= (minhit or 0)}")
    print(f"    W bound={W}; max true multiplicity of x_M={mult}; W >= mult: {W >= mult}; distinct x_M={len(mins)} >= ceil(k*prefixes/W)={-(-kmin * len(prefs) // W)}: {len(mins) >= -(-kmin * len(prefs) // W)}")
    print(f"    M3 (classes with d=1): equals brute={meth3 == brute}, real start found={x0 in meth3}")
    print(f"    M4 (residues mod 3^(n-1)) W={W4} [weaker, must stay >= mult: {W4 >= mult}]; M5 (min for max) W={W5} >= mult: {W5 >= mult}")


def main() -> None:
    print("== (A) section-2 E_l bound on real cycles")
    res = []
    for d in (5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 233, 269):
        for c in cycles(d, 20000):
            if len(c) >= 2:
                res.append(partA(d, c, f"3x+{d} min={c[0]}"))
    for S0, K0 in ((65, 41), (485, 306)):
        D, c = balanced_cycle(S0, K0)
        res.append(partA(D, c, f"W(2^{S0}-3^{K0})"))
    print(f"  cycles: {len(res)}; note bound holds on all: {all(r[0] for r in res)}; M1 fails somewhere: {not all(r[1] for r in res)}; M2 fails somewhere: {not all(r[2] for r in res)}")
    print("== (B) sections 3-4 replica around real cycle stretches")
    D, c = balanced_cycle(65, 41)
    partB(D, c, 3, 20, 8, [0, 4, 8, 16], "W(2^65-3^41) stretch from 3", 64)
    for d, mn, N, P, cuts, span, wd in ((5, 187, 12, 3, [0, 3, 6, 9], 4096, 4),
                                        (5, 347, 12, 3, [0, 3, 6, 9], 4096, 4),
                                        (13, 131, 12, 3, [0, 3, 6, 9], 4096, 4),
                                        (5, 187, 14, 4, [0, 2, 4, 8, 11], 2048, 8)):
        cs = [cc for cc in cycles(d, mn + 2) if cc[0] == mn]
        cc = cs[0]
        partB(d, cc, 1, N, P, cuts, f"3x+{d} cycle min {mn} (K={len(cc)}) stretch from 1, widen {wd}", span, wd)

if __name__ == "__main__":
    main()

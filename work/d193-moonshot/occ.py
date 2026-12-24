"""Angle 2: entropy occupancy bound.  Stdlib only; python3 -I.

Map T(n) = n/2 | (m n + d)/2.  For an orbit x_0, x_1, ... with x_0..x_K distinct and < 2^L:
  Delta_k = log2 x_{k+L} - log2 x_k,  good(k) iff Delta_k >= -delta*L.
  (i)   sum_{k<=K} Delta_k = sum_{K<k<=K+L} h_k - sum_{k<L} h_k            (telescoping)
  (ii)  Delta_k <= U := L*log2(m/2) + cmax,   cmax >= log2 corr_k,  corr_k = prod_{odd x_i in window}(1 + d/(m x_i))
  (iii) G := #good >= (delta*L*(K+1) - sum_{k<L} h_k) / (U + delta*L)        (for a cycle: G >= delta*L*A/(U+delta*L))
  (iv)  good(k) => ones in the L-window j_k >= jmin := ceil((L*(1-delta) - cmax)/log2 m)
  (v)   the good x_k are distinct residues mod 2^L, so G <= sum_{j>=jmin} C(L, j)
Checks: C0 exhaustive residue count; C1 (i)-(v) on real orbits/cycles; C2 the explicit bound; C3 census.
Negative control: drop the corr term (cmax := 0) and (iv) must fail on some cycle with small elements.
"""
from __future__ import annotations

import math
import random
import sys


def step(n: int, m: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (m * n + d) // 2


def c0() -> None:
    for m, d in ((3, 1), (3, 5), (5, 1), (3, -1)):
        ok = True
        for L in range(1, 17):
            cnt = [0] * (L + 1)
            for a in range(1, 2**L + 1):  # one representative per residue (positive)
                x, j = a + (2**L if d < 0 else 0), 0
                for _ in range(L):
                    j += x & 1
                    x = step(x, m, d)
                cnt[j] += 1
            ok &= cnt == [math.comb(L, j) for j in range(L + 1)]
        print(f"C0 {m}x{d:+d}: #residues mod 2^L with j odd steps = C(L,j) for all L<=16: {ok}")


def analyse(orb: list[int], K: int, m: int, d: int, cyclic: bool, delta: float, drop_corr: bool = False):
    """orb has at least K+L+1 entries (or is a cycle, used cyclically). Returns dict of checked quantities."""
    L = max(orb[: K + 1]).bit_length()
    if cyclic:
        A = len(orb)
        ext = orb * ((L + K) // A + 2)
    else:
        ext = orb
    h = [math.log2(v) for v in ext[: K + L + 1]]
    lm = math.log2(m)
    # exact corr per window, and the uniform cmax from distinct odd values
    G = 0
    viol_iv = 0
    good_res = set()
    cmax_seen = 0.0
    ones_prefix = [0]
    lc_prefix = [0.0]
    for v in ext[: K + L + 1]:
        ones_prefix.append(ones_prefix[-1] + (v & 1))
        lc_prefix.append(lc_prefix[-1] + (math.log2(1 + d / (m * v)) if v & 1 else 0.0))
    for k in range(K + 1):
        cmax_seen = max(cmax_seen, lc_prefix[k + L] - lc_prefix[k])
    cmax = 0.0 if drop_corr else cmax_seen
    U = L * (lm - 1) + cmax
    jmin = math.ceil((L * (1 - delta) - cmax) / lm - 1e-9)
    sumD = 0.0
    for k in range(K + 1):
        Dk = h[k + L] - h[k]
        sumD += Dk
        assert Dk <= L * (lm - 1) + cmax_seen + 1e-6
        if Dk >= -delta * L:
            G += 1
            good_res.add(ext[k] % 2**L)
            if ones_prefix[k + L] - ones_prefix[k] < jmin:
                viol_iv += 1
    tele = sum(h[K + 1: K + L + 1]) - sum(h[:L])
    lower = (delta * L * (K + 1) + (0 if cyclic and K + 1 == len(orb) else -sum(h[:L]))) / (U + delta * L)
    tail = sum(math.comb(L, j) for j in range(max(jmin, 0), L + 1))
    return dict(L=L, K=K, G=G, lower=lower, tail=tail, jmin=jmin, cmax=cmax_seen, viol_iv=viol_iv,
                tele_err=abs(tele - sumD), inj=len(good_res) == G)


def c1() -> None:
    random.seed(193)
    bad = 0
    n_or = 0
    # (a) 3x+1 transients from large random starts, K = steps while the points stay distinct and > 4
    for bits in (60, 200, 600):
        for _ in range(20):
            x = random.getrandbits(bits) | 1 | (1 << (bits - 1))
            orb = [x]
            while orb[-1] > 4:
                orb.append(step(orb[-1], 3, 1))
            K = len(orb) - 1
            L = max(orb).bit_length()
            for _ in range(L + 5):
                orb.append(step(orb[-1], 3, 1))
            for delta in (0.02, 0.1, 0.2):
                r = analyse(orb, K, 3, 1, False, delta)
                n_or += 1
                bad += not (r["G"] >= r["lower"] - 1e-6 and r["G"] <= r["tail"] and r["viol_iv"] == 0
                            and r["tele_err"] < 1e-6 * (K + 1) and r["inj"])
    print(f"C1a 3x+1 transients (60 starts x 3 deltas): {n_or} analyses, {bad} violations of (i)-(v)")
    # (b) 5x+1 orbit prefixes (escaping candidates) and (c) cycles in worlds
    bad = n_or = 0
    for x0 in (7, 9, 11, 21, 33, 37, 51, 73):
        orb = [x0]
        for _ in range(6000):
            orb.append(step(orb[-1], 5, 1))
        if len(set(orb)) != len(orb):
            continue
        for K in (500, 2000):
            L = max(orb[: K + 1]).bit_length()
            if K + L + 1 > len(orb):
                continue
            r = analyse(orb, K, 5, 1, False, 0.1)
            n_or += 1
            bad += not (r["G"] >= r["lower"] - 1e-6 and r["G"] <= r["tail"] and r["viol_iv"] == 0 and r["inj"])
    print(f"C1b 5x+1 orbit prefixes: {n_or} analyses, {bad} violations")


def cycles_of(m: int, d: int, start_max: int) -> list[list[int]]:
    out, seen = {}, set()
    for s in range(1, start_max + 1):
        path, local, n = [], {}, s
        while n not in seen and n not in local and n < 10**12:
            local[n] = len(path)
            path.append(n)
            n = step(n, m, d)
        if n in local:
            cyc = path[local[n]:]
            out[min(cyc)] = cyc
        seen.update(path)
    return list(out.values())


def c3(dmax: int) -> None:
    bad = n_c = neg_hits = 0
    top = []
    for d in range(1, dmax + 1, 2):
        if d % 3 == 0:
            continue
        for cyc in cycles_of(3, d, 12 * d + 100):
            A, M = len(cyc), max(cyc)
            n_c += 1
            if A > 1:
                top.append((math.log(A) / math.log(M), d, A, M, min(cyc)))
            for delta in (0.05, 0.2):
                r = analyse(cyc, A - 1, 3, d, True, delta)
                bad += not (r["G"] >= r["lower"] - 1e-6 and r["G"] <= r["tail"] and r["viol_iv"] == 0 and r["inj"])
            rn = analyse(cyc, A - 1, 3, d, True, 0.05, drop_corr=True)
            neg_hits += rn["viol_iv"] > 0
    top.sort(reverse=True)
    print(f"C3 3x+d cycles, d <= {dmax}: {n_c} cycles, {bad} violations of (iii)-(v); "
          f"negative control (corr dropped) breaks (iv) on {neg_hits} cycles")
    print("   slowest cycles, log A / log M (trivial bound 1; theorem: <= 0.94996 + o(1)):")
    for e, d, A, M, mn in top[:8]:
        print(f"     d={d:5d} A={A:5d} min={mn} max={M}  logA/logM={e:.4f}")


def c2() -> None:
    """Explicit bound: N(2^L) <= (U/(delta L) + 1) * Tail(L, jmin) + L/delta, d = 1, m = 3."""
    lm = math.log2(3)
    print("C2 explicit bound for 3x+1 (any orbit of distinct integers): log2(bound)/L, best delta")
    for L in (64, 100, 200, 500, 1000, 5000, 20000):
        cL = sum(math.log2(1 + 1 / (3 * (2 * i - 1))) for i in range(1, L + 1))
        best = (9.9, 0.0)
        for t in range(1, 400):
            delta = t / 2000
            U = L * (lm - 1) + cL
            jmin = math.ceil((L * (1 - delta) - cL) / lm)
            if jmin <= L / 2:
                continue
            # log2 of the binomial tail via lgamma (dominant term times at most L)
            lt = max((math.lgamma(L + 1) - math.lgamma(j + 1) - math.lgamma(L - j + 1)) / math.log(2)
                     for j in range(jmin, min(L, jmin + 3) + 1))
            lt += math.log2(L)
            val = (lt + math.log2(U / (delta * L) + 1) + 1) / L
            best = min(best, (val, delta))
        print(f"   L={L:6d}  c_L={cL:5.2f} bits  exponent <= {best[0]:.4f} at delta={best[1]:.4f}")
    print(f"   limit exponent H(theta_c) = {-(0.6309297535714574*math.log2(0.6309297535714574) + (1-0.6309297535714574)*math.log2(1-0.6309297535714574)):.5f}")


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "c0"):
        c0()
    if which in ("all", "c1"):
        c1()
    if which in ("all", "c2"):
        c2()
    if which in ("all", "c3"):
        c3(int(sys.argv[2]) if len(sys.argv) > 2 else 1200)

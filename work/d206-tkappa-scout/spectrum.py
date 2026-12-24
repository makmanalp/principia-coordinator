"""Fourier picture of the two Collatz cylinder sets behind T_kappa (Dingus206, own counter).

A_k  = odd residues r mod 2^k whose determined exponent prefix (all j with s_j <= k-1) is confined:
       delta_i = i*log2(3) - s_i has range < 2 (the factor-4 band, in log2, ignoring the +1's).
B_l  = residues z mod 3^l that are the endpoint of a confined exponent word of length l:
       z_{i+1} = (3 z_i + 1) * 2^{-e_i}  (mod 3^l), z_0 = 0.
An integer z in the band, at the middle of a confined orbit of about 2*log_3 X steps, has
z mod 2^k in A_k and z mod 3^l in B_l.

For f(n) = 1_A(n mod 2^k) 1_B(n mod 3^l) on Z/M, M = 2^k 3^l:
    fhat(c) = Ahat(c*u mod 2^k) * Bhat(c*v mod 3^l),  u = 3^-l mod 2^k, v = 2^-k mod 3^l,
and for the triangle weight Delta on [X, 2X] (centre n0 = 3X/2, half-width H = X/2):
    sum_n f(n) Delta(n) = (1/M) sum_c fhat(c) e(c n0/M) K_H(c),  K_H(c) = (sin(pi c H/M)/sin(pi c/M))^2 / H.
We print: the exact weighted count, the c = 0 term (the independence heuristic), the signed sum over
0 < |c| <= C (check), and the same sum with absolute values (what any method that bounds the two
transforms separately can at best deliver), against sqrt(|A||B|) (the trivial one-sided scale).

Run: uv run --with numpy python spectrum.py 16 10 [Cmult]
"""

from __future__ import annotations

import math
import sys

import numpy as np

SIG = math.log2(3.0)


WIN: float | None = None  # None: any window of width 2; else delta in (WIN, WIN + 2) throughout


def _ok(lo: float, hi: float) -> bool:
    if WIN is None:
        return hi - lo < 2.0
    return lo > WIN and hi < WIN + 2.0


def gen_a(k: int) -> np.ndarray:
    """Odd r < 2^k with confined determined prefix (vectorised)."""
    r = np.arange(1, 1 << k, 2, dtype=np.int64)
    y = r.copy()
    s = np.zeros(r.shape, dtype=np.int64)
    dmin = np.zeros(r.shape)
    dmax = np.zeros(r.shape)
    active = np.ones(r.shape, dtype=bool)
    j = 0
    while active.any():
        t = 3 * y + 1
        low = t & (-t)
        e = np.rint(np.log2(low.astype(np.float64))).astype(np.int64)
        ok = active & (s + e <= k - 1)
        j += 1
        s = np.where(ok, s + e, s)
        y = np.where(ok, t >> e, y)
        d = j * SIG - s
        dmin = np.where(ok, np.minimum(dmin, d), dmin)
        dmax = np.where(ok, np.maximum(dmax, d), dmax)
        active = ok
    if WIN is None:
        return r[(dmax - dmin) < 2.0]
    return r[(dmin > WIN) & (dmax < WIN + 2.0)]


def gen_b(ell: int) -> np.ndarray:
    """Residues mod 3^ell reached by confined words of length ell (iterative DFS)."""
    mod = 3**ell
    inv2 = pow(2, -1, mod)
    out: set[int] = set()
    stack: list[tuple[int, int, float, float, int]] = [(0, 0, 0.0, 0.0, 0)]
    while stack:
        i, s, lo, hi, z = stack.pop()
        if i == ell:
            out.add(z)
            continue
        zz = (3 * z + 1) % mod
        e = 0
        while True:
            e += 1
            zz = zz * inv2 % mod
            d = (i + 1) * SIG - (s + e)
            nlo, nhi = min(lo, d), max(hi, d)
            if not _ok(nlo, nhi):
                if d < lo or (WIN is not None and d <= WIN):  # going further down only widens the range
                    break
                continue
            stack.append((i + 1, s + e, nlo, nhi, zz))
    return np.array(sorted(out), dtype=np.int64)


def flat_stats(ind_fft: np.ndarray, size: int, n: int, prim_step: int) -> dict[str, float]:
    """Flatness of |hat|: all nonzero frequencies, and primitive ones (index not divisible by prim_step)."""
    mag = np.abs(ind_fft)
    idx = np.arange(n)
    prim = (idx % prim_step) != 0
    m = mag[prim]
    rms = math.sqrt(float(np.mean(m**2)))
    return {
        "rms/sqrt|S|": rms / math.sqrt(size),
        "L1/rms": float(np.mean(m)) / rms,  # Rayleigh: 0.886
        "L4^4/rms^4": float(np.mean(m**4)) / rms**4,  # Rayleigh: 2
        "max/sqrt|S|": float(m.max()) / math.sqrt(size),
        "max/|S|": float(m.max()) / size,
    }


def main() -> None:
    k, ell = int(sys.argv[1]), int(sys.argv[2])
    cmult = float(sys.argv[3]) if len(sys.argv) > 3 else 8.0
    global WIN
    if len(sys.argv) > 4 and sys.argv[4] != "any":
        WIN = float(sys.argv[4])
    n2, n3 = 1 << k, 3**ell
    big_m = n2 * n3
    a_set, b_set = gen_a(k), gen_b(ell)
    na, nb = len(a_set), len(b_set)
    x = n2  # band [X, 2X]
    h = x // 2
    n0 = x + h
    # exact weighted count
    b_ind = np.zeros(n3, dtype=np.int8)
    b_ind[b_set] = 1
    cand = a_set + n2
    cand = cand[(cand >= x) & (cand <= 2 * x)]
    hit = cand[b_ind[cand % n3] == 1]
    tot_n = len(hit)
    tot_w = float(np.sum(1.0 - np.abs(hit - n0) / h))
    main_term = na * nb * h / big_m
    # transforms
    a_ind = np.zeros(n2)
    a_ind[a_set] = 1.0
    ahat = np.fft.fft(a_ind)
    del a_ind
    bhat = np.fft.fft(b_ind.astype(np.float64))
    u = pow(n3, -1, n2)
    v = pow(n2, -1, n3)
    cmax = int(cmult * x)
    sg = 0.0 + 0.0j
    ab = 0.0
    kern_tot = 0.0
    chunk = 4_000_000
    for sign in (1, -1):
        for lo in range(1, cmax + 1, chunk):
            c = np.arange(lo, min(lo + chunk, cmax + 1), dtype=np.int64) * sign
            ia = (c * u) % n2
            ib = (c * v) % n3
            th = np.pi * c.astype(np.float64) / big_m
            kern = (np.sin(th * h) / np.sin(th)) ** 2 / h
            # fhat(c) = sum f(n) e(-cn/M): numpy fft uses e(-...), index c*u
            val = ahat[ia] * bhat[ib]
            ph = np.exp(2j * np.pi * ((c * n0) % big_m).astype(np.float64) / big_m)
            sg += np.sum(val * ph * kern)
            ab += float(np.sum(np.abs(val) * kern))
            kern_tot += float(np.sum(kern))
    sg /= big_m
    ab /= big_m
    lx = math.log(x)
    triv = math.sqrt(na * nb)
    print(f"k={k} l={ell} X=2^{k} |A|={na} |B|={nb} dimA={math.log(na) / math.log(n2):.4f} dimB={math.log(nb) / math.log(n3):.4f}")
    print(f"  hits in [X,2X]: {tot_n}   weighted count {tot_w:.3f}   c=0 term {main_term:.3f}")
    print(f"  signed sum 0<|c|<={cmult}X: {sg.real:.3f} (+{sg.imag:.1e}i)   so c=0 + signed = {main_term + sg.real:.3f}")
    print(f"  absolute sum: {ab:.2f}   sqrt(|A||B|) = {triv:.2f}   ratio {ab / triv:.3f}   kernel mass used {kern_tot / big_m:.3f}")
    print(f"  exponents (log / log X): abs {math.log(ab) / lx:.4f}  trivial {math.log(triv) / lx:.4f}  c=0 term {math.log(max(main_term, 1e-9)) / lx:.4f}")
    print("  A flatness:", {kk: round(vv, 4) for kk, vv in flat_stats(ahat, na, n2, 2).items()})
    print("  B flatness:", {kk: round(vv, 4) for kk, vv in flat_stats(bhat, nb, n3, 3).items()})


if __name__ == "__main__":
    main()

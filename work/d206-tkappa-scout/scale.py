"""Scaling of the Fourier norms of A_k and B_l, and the peak scan (Dingus206). Fixed window (-1, 1).

L1 exponent tau: mean|hat| over primitive frequencies = sqrt(|S|) * size^(-tau) * const.
Peak scan: |Bhat(2^v)| / |B| for v = round(l*log2 3) - q, and |Ahat(3^i)| / |A| for i = round(k/log2 3) - q.
Run: uv run --with numpy python scale.py
"""
from __future__ import annotations

import math

import numpy as np

import spectrum as sp

sp.WIN = -1.0


def stats(members: np.ndarray, n: int, p: int) -> tuple[float, float, float, np.ndarray]:
    ind = np.zeros(n)
    ind[members] = 1.0
    h = np.abs(np.fft.rfft(ind))
    idx = np.arange(len(h))
    m = h[(idx % p) != 0]
    rms = math.sqrt(float(np.mean(m**2)))
    return float(np.mean(m)) / rms, float(np.mean(m**4)) / rms**4, float(m.max()) / len(members), h


def at(h: np.ndarray, n: int, f: int) -> float:
    f %= n
    if f > n // 2:
        f = n - f
    return float(h[f])


print("set size |S| dim L1/rms L4/rms^4 maxprim/|S| | peaks q=0..7")
rows_a, rows_b = [], []
for k in range(12, 27, 2):
    a = sp.gen_a(k)
    n = 1 << k
    l1, l4, mx, h = stats(a, n, 2)
    i0 = round(k / sp.SIG)
    pk = [at(h, n, 3 ** (i0 - q)) / len(a) for q in range(-1, 6)]
    rows_a.append((n, len(a), l1, l4))
    print(f"A k={k} {len(a)} {math.log(len(a)) / math.log(n):.4f} {l1:.4f} {l4:.2f} {mx:.3f} | 3^(i0+1..i0-5), i0={i0}: " + " ".join(f"{v:.3f}" for v in pk))
    del h
for ell in range(8, 17):
    b = sp.gen_b(ell)
    n = 3**ell
    l1, l4, mx, h = stats(b, n, 3)
    v0 = round(ell * sp.SIG)
    pk = [at(h, n, pow(2, v0 - q, n)) / len(b) for q in range(-1, 8)]
    rows_b.append((n, len(b), l1, l4))
    print(f"B l={ell} {len(b)} {math.log(len(b)) / math.log(n):.4f} {l1:.4f} {l4:.2f} {mx:.3f} | 2^(v0+1..v0-7), v0={v0}: " + " ".join(f"{v:.3f}" for v in pk))
    del h
for name, rows in (("A", rows_a), ("B", rows_b)):
    (n1, s1, a1, b1), (n2, s2, a2, b2) = rows[1], rows[-1]
    ln = math.log(n2 / n1)
    print(f"{name}: slopes between second and last row: |S| {math.log(s2 / s1) / ln:.4f}  L1/rms {math.log(a2 / a1) / ln:.4f}  L4 {math.log(b2 / b1) / ln:.4f}")

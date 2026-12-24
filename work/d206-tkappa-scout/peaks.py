"""Where are the large Fourier coefficients of A_k and B_l? (Dingus206)"""
from __future__ import annotations
import math, sys
import numpy as np
import spectrum as sp

def dlog(val: int, base: int, mod: int, lim: int) -> int | None:
    x = 1
    for t in range(lim):
        if x == val: return t
        x = x * base % mod
    return None

def main() -> None:
    k, ell = int(sys.argv[1]), int(sys.argv[2])
    sp.WIN = -1.0
    n2, n3 = 1 << k, 3**ell
    a, b = sp.gen_a(k), sp.gen_b(ell)
    ind = np.zeros(n3); ind[b] = 1
    bh = np.abs(np.fft.fft(ind)); idx = np.arange(n3)
    bh[idx % 3 == 0] = 0
    top = np.argsort(bh)[::-1][:12]
    print("B top primitive freqs (b, |hat|/|B|, signed b, v: b=+-2^v mod 3^l):")
    for t in top:
        t = int(t); sgn = t if t < n3 // 2 else t - n3
        v = dlog(t, 2, n3, 2 * 3 ** (ell - 1)) if ell <= 12 else None
        print(f"  {t} {bh[t]/len(b):.3f} {sgn} v={v}")
    for thr in (0.3, 0.1, 0.03):
        print(f"  #primitive b with |hat| > {thr}|B|: {int(np.sum(bh > thr*len(b)))} (|B|={len(b)}, 3^l={n3})")
    ind = np.zeros(n2); ind[a] = 1
    ah = np.abs(np.fft.fft(ind)); idx = np.arange(n2)
    ah[idx % 2 == 0] = 0
    top = np.argsort(ah)[::-1][:12]
    print("A top odd freqs (a, |hat|/|A|, signed a):")
    for t in top:
        t = int(t); sgn = t if t < n2 // 2 else t - n2
        print(f"  {t} {ah[t]/len(a):.3f} {sgn}  a*3^j mod 2^k small? ", [min((t*pow(3,j,n2))%n2, n2-(t*pow(3,j,n2))%n2) for j in range(0, 4)])
    for thr in (0.3, 0.1, 0.03):
        print(f"  #odd a with |hat| > {thr}|A|: {int(np.sum(ah > thr*len(a)))} (|A|={len(a)}, 2^k={n2})")
main()

"""Broken-input controls for anton's index formula: formula always computed from the TRUE path-27 data."""
from __future__ import annotations

import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from index import formula, index_E, path_data  # noqa: E402

for K in [2, 3, 4, 5, 6]:
    a, As = path_data(27, 1, K)
    V, Np, g = formula(a, As)
    VN = V * Np
    tests = {
        "true": dict(),
        "drop 0 from A": dict(with0=False),
        "Z_1 r += 1": dict(perturb=(0, 1)),
        "Z_1 r += 1/2": dict(perturb=(0, Fraction(1, 2))),
        "Z_1 r += 7/3": dict(perturb=(0, Fraction(7, 3))),
        "Z_1 t += 1 (off ray)": dict(tperturb=(0, 1)),
        "Z_K t += 1/3": dict(tperturb=(K - 1, Fraction(1, 3))),
        "centres A_1+1 (rho_1 doubled)": dict(AZ=[As[0] + 1] + As[1:]),
        "centres a_K+2 (B unchanged)": dict(aZ=a[:-1] + [a[-1] + 2]),
        "B_K: a_K+2 (centres unchanged)": None,
    }
    print(f"K={K} VN={VN} g={g}")
    for name, kw in tests.items():
        for d in [K, K + 2]:
            if kw is None:
                idx = index_E(a[:-1] + [a[-1] + 2], As, d, aZ=a)
            else:
                idx = index_E(a, As, d, **kw)
            if idx is None:
                print(f"   {name:32s} d={d}: rank-deficient")
                continue
            ok_inf = idx == VN
            chain = idx % VN == 0 and (g * VN) % idx == 0
            print(f"   {name:32s} d={d}: idx/VN={Fraction(idx, VN)}  {'E_inf-formula ' + str(ok_inf) if d == K + 2 else 'chain ' + str(chain)}")

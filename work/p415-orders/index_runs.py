"""Drivers for index.py: path 27 (K<=12), 3x+c cycles (two readings), g>1 cases, broken inputs."""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p414-lap"))
from cycles import find_cycles  # noqa: E402
from index import formula, index_E, path_data, report  # noqa: E402

mode = sys.argv[1]
if mode == "path":
    for K in range(2, 13):
        a, As = path_data(27, 1, K)
        report("path27", a, As, [K, K + 2])
    for x0 in [7, 9, 31, 63, 703]:  # other 3x+1 paths; keep e_0 free (formula uses only a_i, A_i)
        for K in [2, 3, 5, 8]:
            a, As = path_data(x0, 1, K)
            if len(set(a)) == K:
                report(f"path{x0}", a, As, [K, K + 2])
elif mode == "cycles":
    seen = 0
    for c in [-1, -5, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 65, 71, 73, 77, 91, 97, 101, 115, 125, 137, 151]:
        for cc, (xs, es) in find_cycles(c, 3000, 9):
            K = len(xs)
            if es[0] != 1 or K < 2:
                continue
            # dates 1..K of the cycle from its minimum (x_K = x_0)
            xx, ee = xs * 2, es * 2
            As = [sum(ee[:i]) for i in range(1, K + 1)]
            a_abs = [(xx[i] + c) // 2 for i in range(1, K + 1)]  # reading (i): B_i=(a_i,1)
            V, Np, g = formula(a_abs, As)
            i1 = index_E(a_abs, As, K)
            i2 = index_E(a_abs, As, K + 2)
            # reading (ii), literal 3x+c geometry: B_i = ((x_i+c)/2, c), Z_i = rho_i B_i
            j1 = index_E(a_abs, As, K, tB=c)
            j2 = index_E(a_abs, As, K + 2, tB=c)
            ok = (i2 == V * Np) and i1 is not None and i1 % (V * Np) == 0 and (g * V * Np) % i1 == 0
            print(f"c={c} K={K} xmin={xs[0]} g={g} | (i) E_K/VN={i1/(V*Np) if i1 else None} E_K+2/VN={i2/(V*Np) if i2 else None} chainOK={ok}"
                  f" | (ii) tB=c: E_K/VN={j1/(V*Np) if j1 else None} E_K+2/VN={j2/(V*Np) if j2 else None}", flush=True)
            seen += 1
    print("cycles tested:", seen)
elif mode == "gbig":
    # synthetic data with g > 1: a_i in an arithmetic progression of step s, arbitrary A_i increasing
    import random
    random.seed(1)
    for trial in range(12):
        K = random.choice([2, 3, 4, 5])
        s = random.choice([2, 3, 4, 6, 9, 10])
        a = random.sample(range(1, 30), K)
        a = [1 + s * x for x in a]
        As = sorted(random.sample(range(1, 2 * K + 4), K))
        report(f"gbig s={s}", a, As, [K, K + 1, K + 3])
elif mode == "broken":
    for K in [3, 4, 5, 6]:
        a, As = path_data(27, 1, K)
        report("BROKEN drop0", a, As, [K, K + 2], with0=False)
        report("BROKEN perturb Z_1 by (1,0)", a, As, [K, K + 2], perturb=(0, 1))
        a2 = a[:]
        a2[-1] += 2
        report("BROKEN a_K+2 (centres follow), formula with true a", a2, As, [K + 2])
        As2 = As[:]
        As2[0] += 1
        report("BROKEN A_1+1 in centres only", a, As2, [K + 2])

"""Input (3) of walsh.md at h = 1, 2, 4 for the label 'visits 20': <F_j - rho, (F_j - rho) o R^h>_mu / P.

R^h: u -> 3^h u normalised into [1, 2); F_j(u) = f(floor(2^j u)); mu = du/(u ln 2).  Predicted limit
2 Phi(-d^(3/2) |h| / (2 sqrt j)), d = 2 - log2 3.  Exhaustive over integers in [2^j, 2^(j+1)) with weight 1/x.
"""

from __future__ import annotations

import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c4_walsh import labels  # noqa: E402

js = [int(k) for k in sys.argv[1:]] or [12, 16, 20]
lab = labels(20, 2 << max(js))
d = 2 - math.log2(3)
for j in js:
    X = 1 << j
    sw = sum(1 / x for x in range(X, 2 * X))
    rho = sum(lab[x] / x for x in range(X, 2 * X)) / sw
    P = rho * (1 - rho)
    row = []
    for h in (1, 2, 4):
        s = 0.0
        for x in range(X, 2 * X):
            y = 3**h * x
            while y >= 2 * X:
                y >>= 1
            s += (lab[x] - rho) * (lab[y] - rho) / x
        pred = 2 * 0.5 * math.erfc(d**1.5 * h / (2 * math.sqrt(j)) / math.sqrt(2))
        row.append(f"h={h}: {s / sw / P:.3f} (pred {pred:.3f})")
    print(f"  j={j}: rho={rho:.4f}  " + "  ".join(row), flush=True)

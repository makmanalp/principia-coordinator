"""Trend of law (1) quantities for u = 20 at larger K (same code as c4_walsh.py)."""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c4_walsh import labels, measure  # noqa: E402

Ks = [int(k) for k in sys.argv[1:]]
lab = labels(20, 2 << max(Ks))
for K in Ks:
    rho, rED, rEqD, n = measure(lab, K)
    print(f"  u= 20 K={K:2d}: rho={rho:.4f}  E D / P = {rED:.4f}   n E[qD] / (P/pi) = {rEqD:.4f}   (n = {n:.1f})", flush=True)

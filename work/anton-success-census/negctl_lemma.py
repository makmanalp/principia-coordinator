"""Negative control for lemma.py: restrict the input alphabet to the single atom 1 (drop 011).

The chart (A, B) = (1, -1) i.e. Y = X - 1 maps input 1^n to output 0^n... survivors must persist.
Run: python3 -I negctl_lemma.py [depth=12]"""

from __future__ import annotations

import importlib.util
import sys

spec = importlib.util.spec_from_file_location("lemma", __file__.replace("negctl_lemma.py", "lemma.py"))
assert spec and spec.loader
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)
depth = int(sys.argv[1]) if len(sys.argv) > 1 else 12
rows = [(a, b) for a in (1, 3) for b in range(8) if not any(L.success(L.output_bits(a, b, "1" * k, k), 64) for k in (1, 2, 3))]
for n in range(4, depth + 1):
    h = 1 << (n - 1)
    rows = [(a2, b2) for a, b in rows for a2 in (a, a + h) for b2 in (b, b + h) if not L.success(L.output_bits(a2, b2, "1" * n, n), 64)]
    print(n, len(rows), flush=True)

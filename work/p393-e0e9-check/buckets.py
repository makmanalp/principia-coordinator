"""Bucket max E/N and Delta/N by cycle length (imports replay.py)."""

from __future__ import annotations

from fractions import Fraction

import sys
sys.path.insert(0, "<repo>/work/p393-e0e9-check")
from replay import Stats, analyse, bits_of, find_cycles

res: dict[tuple[int, int], Stats] = {}
specs = [(3, c) for c in range(-401, 402, 2) if c % 3] + [(5, c) for c in (1, 3, -1, -3, 7, 9)]
edges = [20, 40, 60, 100, 150, 250]
for a, c in specs:
    for cyc in find_cycles(a, c, 3000 if a == 3 else 300, 10**15):
        n = len(cyc)
        if n < 20 or sum(bits_of(cyc)) == 0:
            continue
        bk = max(e for e in edges if e <= n)
        st = res.setdefault((a, bk), Stats())
        st.count = getattr(st, "count", 0) + 1  # type: ignore[attr-defined]
        analyse(bits_of(cyc), [Fraction(y, c) for y in cyc], a, st, f"{a}x{c:+d} min={cyc[0]}", top=3)
for (a, bk), st in sorted(res.items()):
    print(f"a={a} N>={bk:3d} cycles={st.count:4d} classes={st.classes:7d} "  # type: ignore[attr-defined]
          f"maxE/N={st.maxE:+.4f} {st.maxE_at[:2]} maxDelta/N={st.maxDelta:+.4f} {st.maxDelta_at}")

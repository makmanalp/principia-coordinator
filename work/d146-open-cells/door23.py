"""d146: in 3x+5, which classes contain c*3^b - 5 (b <= B)? Tests point-equidistribution at the 3-adic point -5.
Run: python3 work/d146-open-cells/door23.py   (about 1 min)"""
from __future__ import annotations

import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "work/cx-catalogue/replay"))
from cells import classify  # noqa: E402
from worlds import build_world  # noqa: E402

w = build_world(5, 2**15)
tot = Counter(w.cls.values())
print("share", {m: round(c / sum(tot.values()), 3) for m, c in sorted(tot.items())})
print("class 23 by n mod 5", sorted(Counter(n % 5 for n, c in w.cls.items() if c == 23).items()))
for c, B in ((1, 400), (7, 150), (11, 150), (13, 150), (17, 150)):
    hits = Counter(classify(c * 3**b - 5, w) for b in range(2, B + 1))
    print(f"c={c} b<=({B})", {m: hits[m] for m in sorted(tot)})

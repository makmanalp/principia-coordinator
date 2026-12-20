"""log2(y_t / n_t) per phase for Jack's models: y_t = the inherited visitor Z (actual orbit), n_t = least unit found
in the inverse tree of the phase-n roots with price cap Hcap (an upper bound on the true phase minimum; equal to it
at certified phases).  Usage: python3 -I ratio.py <model 1|2> <Hcap> <step>"""

from __future__ import annotations

import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from models import model1, model2  # noqa: E402
from trace import carried  # noqa: E402


def main() -> None:
    mid, H, step = (int(a) for a in sys.argv[1:4])
    m = model1() if mid == 1 else model2()
    n = len(m.word)
    car = carried(m)
    level = {m.X[n]: 0}
    for (s, v), (_, _, h) in car.items():
        if s == n and h <= H:
            level[v] = h
    rows = []
    for t in range(n - 1, -1, -1):
        d = m.d[t]
        nxt: dict[int, int] = {}
        for y, p in level.items():
            if y % 3:
                e = 1 if y % 3 == 2 else 2
                while p + e - d <= H:
                    nxt[((y << e) - 1) // 3] = p + e - d
                    e += 2
        nmin = min([x for x in nxt if x % 3] + [m.X[t]])
        nxt.setdefault(m.X[t], 0)
        rows.append((t, m.hZ[t], math.log2(m.Z[t] / m.X[t]), math.log2(m.Z[t] / nmin), nxt[nmin]))
        level = nxt
    rows.reverse()
    print(f"{m.name} Hcap={H}: t, h_t(Z), log2(Z_t/X_t), log2(Z_t/n_t), price of n_t")
    for r in rows[::step] + [rows[-1]]:
        print(f"  {r[0]:3d} {r[1]:3d} {r[2]:7.2f} {r[3]:7.2f} {r[4]:3d}")


if __name__ == "__main__":
    main()

"""Scan: every witness (y, a, k, minimal extra word) for x_i = 1 + 3^i/2^s in B_L, over a generous box.

Box: odd sources 3 <= y <= YMAX, multipliers a <= AMAX (3 ∤ a), extra depth j <= JMAX.  The box is larger than anton's
band at L = AMAX in both y and j, so the band claim can be tested on the data (see analyse.py).

usage: python3 scan.py IMIN IMAX YMAX AMAX JMAX OUT.jsonl [P] [NPROC]
"""

from __future__ import annotations

import json
import sys
from multiprocessing import Pool

from band import odd_steps, trials_at


def one_i(args: tuple[int, int, int, int, int]) -> list[dict[str, object]]:
    i, ymax, amax, jmax, p = args
    rows: list[dict[str, object]] = []
    ys = range(3, ymax + 1, 2) if p > 0 else [y for y in range(-ymax, ymax + 1) if y % 2]
    for y in ys:
        V0, _ = odd_steps(y, i)
        if p > 0 and V0 <= 4:
            continue
        for h in trials_at(i, y, amax, jmax, p=p):
            rows.append(
                {
                    "i": i,
                    "y": h.y,
                    "a": h.a,
                    "k": h.k,
                    "V0": h.V0,
                    "B": h.B,
                    "j": h.w.j,
                    "word": list(h.w.word),
                    "z": list(h.w.z),
                }
            )
    return rows


def main() -> None:
    imin, imax, ymax, amax, jmax = (int(t) for t in sys.argv[1:6])
    out = sys.argv[6]
    p = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    nproc = int(sys.argv[8]) if len(sys.argv) > 8 else 2
    tasks = [(i, ymax, amax, jmax, p) for i in range(imin, imax + 1)]
    with Pool(nproc) as pool, open(out, "w") as f:
        for i, rows in zip(range(imin, imax + 1), pool.imap(one_i, tasks)):
            for r in rows:
                f.write(json.dumps(r) + "\n")
            f.write(json.dumps({"i": i, "done": True, "hits": len(rows)}) + "\n")
            f.flush()
            print(i, len(rows), flush=True)


if __name__ == "__main__":
    main()

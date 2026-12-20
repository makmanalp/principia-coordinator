"""Census driver for n-df8e4fdec7. Usage:
  python3 -I census.py --x 1 3 7 9 27 31 --xrange 1 401 --i 0 1 2 3 5 8 12 --rextra 12 --out out/census.tsv
For every (x, i) and every r in [B+1, 3B+2*SMAX+2+rextra], all competitors and all their legal
words are enumerated exactly (comp.competitors), each word dissected as in the note.
"""

from __future__ import annotations

import argparse
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction

from comp import candidates, ceil_log2, competitors, converse_witness, m_and_price, reduced_list  # noqa: E402

SMAX = 3
LIMIT = 100000


def run_cell(x: int, i: int, rextra: int, d: int) -> dict[str, object]:
    m, p = m_and_price(x, i, d)
    cands = [c for c in candidates(x, i, d) if c.mok]
    cand_y = {(c.y, c.D) for c in cands}
    red = {(y, D) for (y, D, j) in reduced_list(x, i, d)} if d == 1 else set()
    B = ceil_log2(2 * max(Fraction(1), p))
    row: dict[str, object] = {"x": x, "i": i, "m": m, "P": float(p)}
    viol_y = -1  # max r with a competitor not in the note's list
    nonper = -1  # max r with a word whose n is not on a negative cycle
    rs = {s: -1 for s in range(SMAX + 1)}  # max r with a word t-r <= s and n != -1
    red_bad: list[str] = []
    cls: dict[str, int] = {}
    parity_bad = 0
    capped = 0
    found_last: set[tuple[int, int]] = set()
    rmax = 0
    for r in range(B + 1, 3 * B + 2 * SMAX + 3 + rextra):
        _, B_, cs = competitors(x, i, r, d, limit=LIMIT)
        assert B_ == B
        rmax = r
        found = set()
        low_s: dict[int, set[tuple[int, int]]] = {s: set() for s in range(SMAX + 1)}
        for c in cs:
            found.add((c.y, c.D))
            if c.words >= LIMIT:
                capped += 1
            if (c.y, c.D) not in cand_y:
                viol_y = max(viol_y, r)
            for q in c.diss:
                if not q.parity_ok:
                    parity_bad += 1
                key = "nonper" if q.rep is None or q.rep * d > 0 else f"cyc{q.rep}"
                cls[key] = cls.get(key, 0) + 1
                if q.rep is None or q.rep * d > 0:
                    nonper = max(nonper, r)
                for s in range(SMAX + 1):
                    if q.t - r <= s:
                        low_s[s].add((c.y, c.D))
                        if q.n != -d:
                            rs[s] = max(rs[s], r)
        for s in range(SMAX + 1):
            if d == 1 and r >= 3 * B + 2 * s + 2 and not low_s[s] <= red:
                red_bad.append(f"r{r}s{s}:{sorted(low_s[s] - red)}")
        found_last = found
    row.update({"B": B, "rmax": rmax, "ncand": len(cands), "nred": len(red)})
    row["viol_y"] = viol_y
    row["nonper"] = nonper
    for s in range(SMAX + 1):
        row[f"r_s{s}"] = rs[s]
        row[f"thr_s{s}"] = 3 * B + 2 * s + 2
    row["red_bad"] = ";".join(red_bad) or "-"
    row["parity_bad"] = parity_bad
    row["capped"] = capped
    row["cls"] = ",".join(f"{k}:{v}" for k, v in sorted(cls.items())) or "-"
    # converse: candidates not yet seen at rmax -> explicit witness, first r <= 4000 with legal and price ok
    miss = []
    for c in cands:
        if (c.y, c.D) in found_last:
            continue
        first = None
        rr = rmax + 1
        while rr <= 4000:
            res = converse_witness(c, x, i, rr, d)
            if res is not None and res[0] and res[2] >= 0:
                first = rr
                break
            rr += 1 if rr < 200 else 7
        miss.append(f"{c.y}/D{c.D}/n{c.n}:first_r={first}")
    row["conv_late"] = ";".join(miss) or "-"
    row["ylist"] = ",".join(f"{c.y}/D{c.D}/j{c.j}/n{c.n}" for c in cands) or "-"
    return row


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--x", type=int, nargs="*", default=[])
    ap.add_argument("--xrange", type=int, nargs=2, default=None)
    ap.add_argument("--i", type=int, nargs="+", default=[0, 1, 2, 3, 5, 8])
    ap.add_argument("--rextra", type=int, default=10)
    ap.add_argument("--d", type=int, default=1)
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    xs = list(a.x)
    if a.xrange:
        xs += [x for x in range(a.xrange[0], a.xrange[1] + 1, 2) if x not in xs]
    keys: list[str] | None = None
    fh = open(a.out, "w") if a.out else sys.stdout
    t0 = time.time()
    for x in xs:
        for i in a.i:
            row = run_cell(x, i, a.rextra, a.d)
            if keys is None:
                keys = list(row)
                print("\t".join(keys), file=fh)
            print("\t".join(str(row[k]) for k in keys), file=fh, flush=True)
    print(f"# done {len(xs)} x, {len(a.i)} i, {time.time() - t0:.0f}s", file=fh)


if __name__ == "__main__":
    main()

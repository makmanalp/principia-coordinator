"""Stdlib reference for ld.py: one loop over every Hankel cell (n, j), no shortcuts.

Written from the statement in research/layers.md (sections 1, 2, 4), not from ld.py:
for each cell and each depth t with M_t(n + j) = 1 (M_0 = 1) compare x = n + j with
x_t = n + j_t. Prints the same JSON rows as ld.py (same field names), so
`diff <(python3 ld_ref.py 13 3x+1 3X) <(... ld.py run --kmin 13 --kmax 13 --cap 3X)`
must be empty. Cost: about 2^(2k-5) (d+1) cell visits; use k <= 15.
"""

from __future__ import annotations

import json
import sys

WORLDS: dict[str, tuple[int, int, int]] = {
    "3x+1": (3, 1, 0),
    "3x-1": (3, -1, 0),
    "3x+5": (3, 5, 0),
    "3x+1p5": (3, 1, 5),
    "5x+1": (5, 1, 0),
}


def main() -> None:
    k, world, cap_name = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    q, add, plant = WORLDS[world]
    big, n = 1 << k, 1 << (k - 5)
    cap = {"3X": 3 * big, "kX": k * big, "64X": 64 * big}[cap_name]

    def step(x: int) -> int:
        return (q * x + add) // 2 if x & 1 else x // 2

    solved: dict[int, int] = {1: 1}
    if plant:
        solved[plant] = 2

    def end(x: int) -> int:
        path: list[int] = []
        seen: set[int] = set()
        while x <= cap and x not in solved and x not in seen:
            seen.add(x)
            path.append(x)
            x = step(x)
        code = 0 if x > cap else solved.get(x, 2)
        for y in path:
            solved[y] = code
        return code

    ws = [32] + [
        min(64 << (t * (t + 1) - 1).bit_length(), 256 << ((k - t - 13) // 2))
        for t in range(1, k - 12)
    ]
    last: list[tuple[int, int]] = []
    first: list[int] = []
    code: list[int] = []
    klass: list[str] = []
    for x in range(big, 2 * big + n - 1):
        y, odd, ph = x, 0, 0
        for i in range(1, k + 1):
            odd += y & 1
            y = step(y)
            if not ph and y > cap:
                ph = i
        last.append((y, odd))
        first.append(ph)
        code.append(end(y))
        off = 0
        if code[-1] == 0:
            while y <= cap:
                y = step(y)
                off += 1
            klass.append(
                "A" if off == 0 else "B" if off <= k else "C" if off <= 5 * k else "D"
            )
        else:
            klass.append("")
    names = ["pairs", "fail", "same_value_unbalanced"]
    lab_names = ["f1", "f2", "f12", "all1", "all2", "bad_merged"]
    acc = [{nm: 0 for nm in names} for _ in ws]
    lab = [{b: {nm: 0 for nm in lab_names} for b in ("stay", "cyc")} for _ in ws]
    cls = [{z: {"all1": 0, "f1": 0, "f2": 0, "dis": 0} for z in "ABCD"} for _ in ws]
    for row in range(big, 2 * big):
        for j in range(n):
            i1 = row + j - big
            for t, w in enumerate(ws):
                if t and first[i1] != t:
                    continue
                i2 = row + (j - ((j >> t) % w << t)) - big
                fail = last[i1] != last[i2]
                a = acc[t]
                a["pairs"] += 1
                a["fail"] += fail
                a["same_value_unbalanced"] += fail and last[i1][0] == last[i2][0]
                for b, want in (("stay", 0), ("cyc", 2)):
                    u1, u2 = code[i1] == want, code[i2] == want
                    d = lab[t][b]
                    d["all1"] += u1
                    d["all2"] += u2
                    d["f1"] += fail and u1
                    d["f2"] += fail and u2
                    d["f12"] += fail and u1 and u2
                    d["bad_merged"] += (not fail) and u1 != u2
                z1, z2 = klass[i1], klass[i2]
                if z1:
                    e = cls[t][z1]
                    e["all1"] += 1
                    e["f1"] += fail
                    e["dis"] += fail and not z2
                if z2:
                    e = cls[t][z2]
                    e["f2"] += fail
                    e["dis"] += fail and not z1
    for t, w in enumerate(ws):
        out: dict[str, object] = {
            "world": world,
            "k": k,
            "cap": cap_name,
            "t": t,
            "w": w,
            "XN": big * n,
        }
        out.update(acc[t])
        for b in ("stay", "cyc"):
            d = lab[t][b]
            for nm in lab_names:
                out[f"{b}_{nm}"] = d[nm]
            out[f"{b}_dis"] = d["f1"] + d["f2"] - 2 * d["f12"]
        for z in "ABCD":
            for nm, val in cls[t][z].items():
                out[f"stay{z}_{nm}"] = val
        print(json.dumps(out))


if __name__ == "__main__":
    main()

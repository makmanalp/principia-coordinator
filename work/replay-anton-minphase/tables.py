"""Tables for anton / matthewhart / svenullrich from the minphase.py outputs (stdlib; nothing Lean-checked).

For each sample: the d=3 cases with neighbours, motif 1^r 2 3, actual ray vs phase pair; ties and merge
indices; counts of Sven's eight patterns in the d-sequence. Offsets b increase in the orbit direction
(b = -(odd steps to the root) in the q=3 tree models).

Usage: python3 -I tables.py out1.json [out2.json ...] > TABLES.md
"""
from __future__ import annotations

import json
import sys


def T(q: int, x: int) -> int:
    return (q * x + 1) >> 1 if x & 1 else x >> 1


def syr(q: int, x: int) -> tuple[int, int]:
    y = q * x + 1
    e = (y & -y).bit_length() - 1
    return y >> e, e


def ray(q: int, x: int, n: int) -> list[int]:
    es = []
    for _ in range(n):
        x, e = syr(q, x)
        es.append(e)
    return es


def merge(q: int, u: int, v: int, cap: int = 100000) -> tuple[int, int, int] | None:
    ou = ov = 0
    for j in range(cap):
        if u == v:
            return j, ou, ov
        ou += u & 1
        ov += v & 1
        u, v = T(q, u), T(q, v)
    return None


PATTERNS = ["22", "23", "32", "33", "312", "313", "3112", "3113"]


def sample(path: str) -> None:
    r = json.load(open(path))
    q, edge = r["q"], r["edge"]
    best = {int(k): v for k, v in r["best"].items()}
    mins = {int(k): v for k, v in r["mins"].items()}
    d = {b: best[b] - best[b + 1] for b in best if b + 1 in best and b <= edge}
    name = f"q={q} {'root' if r['root_only'] else 'orbit of'} {r['ref']}, B={r['B']:.0e}"
    bs = sorted(d)
    print(f"\n## {name}\n")
    print(f"certified transitions {len(d)} (offsets {bs[0]}..{bs[-1]}), d histogram {r['d_hist']}")
    # longest consecutive run for pattern search
    seqs: list[list[int]] = []
    cur: list[int] = []
    for b in bs:
        if cur and b != cur[-1] + 1:
            seqs.append(cur)
            cur = []
        cur.append(b)
    seqs.append(cur)
    print("\n### d = 3 cases\n")
    print("| b | d(b-1),d(b),d(b+1) | n(b-1),n(b),n(b+1),n(b+2) mod 9 | motif before | 1^r 2 3? r | x=(8y+1)/3? "
          "| actual e of x, S(x) | phase pair | x, y |")
    print("|---|---|---|---|---|---|---|---|---|")
    buckets = {"r<6": 0, "6-9": 0, ">=10": 0, "no 2 before": 0}
    for b in bs:
        if d[b] != 3:
            continue
        xs, ys = mins[b], mins[b + 1]
        md = lambda c: "/".join(str(m % 9) for m in mins[c]) if c in mins else "-"
        # motif: walk back from b-1
        if d.get(b - 1) == 2:
            rr = 0
            while d.get(b - 2 - rr) == 1:
                rr += 1
            stop = d.get(b - 2 - rr)
            motif = f"{stop if stop is not None else '|'} 1^{rr} 2 3"
            m123 = f"yes r={rr}" + ("" if stop is not None else "+ (run hits sample end)")
            buckets["r<6" if rr < 6 else "6-9" if rr < 10 else ">=10"] += 1
        else:
            motif = f"{d.get(b - 2, '-')} {d.get(b - 1, '-')} 3"
            m123 = "no"
            buckets["no 2 before"] += 1
        eq = ",".join("yes" if 3 * x == 8 * y + 1 else "no" for x in xs for y in ys)
        acts = ";".join("".join(map(str, ray(q, x, 2))) for x in xs)
        phase = f"{d[b]}{d.get(b + 1, '-')}"
        print(f"| {b} | {d.get(b - 1, '-')},{d[b]},{d.get(b + 1, '-')} | {md(b - 1)},{md(b)},{md(b + 1)},{md(b + 2)} "
              f"| {motif} | {m123} | {eq} | {acts} | {phase} | {xs[:3]}, {ys[:2]} |")
    print(f"\nbuckets: {buckets}")
    print("\n### ties (two or more odd unit minima at one offset, same price)\n")
    print("| b | price exp c | minima | mod 9 | merge step j, odd counts (u,v) |")
    print("|---|---|---|---|---|")
    ties = 0
    firstj = None
    for b in sorted(mins):
        if b > edge:
            continue
        ms = [m for m in mins[b] if m & 1]
        if len(ms) < 2:
            continue
        ties += 1
        mj = []
        for k in range(1, len(ms)):
            g = merge(q, ms[0], ms[k])
            mj.append(g)
            if g and (firstj is None or g[0] < firstj[0]):
                firstj = (g[0], b, ms[0], ms[k], g[1], g[2])
        print(f"| {b} | {best[b]} | {ms} | {[m % 9 for m in ms]} | {mj} |")
    print(f"\n{ties} tied offsets; earliest merge over all ties: j={firstj[0] if firstj else '-'} "
          f"(b={firstj[1] if firstj else '-'}, {firstj[2:4] if firstj else ''}, odd counts {firstj[4:] if firstj else ''})")
    print("\n### Sven's patterns in the d-sequence (contiguous, orbit direction)\n")
    print("| pattern | count | last start offset b |")
    print("|---|---|---|")
    for p in PATTERNS:
        cnt, last = 0, None
        for s in seqs:
            ds = "".join(str(d[b]) if d[b] < 10 else "X" for b in s)
            for i in range(len(ds) - len(p) + 1):
                if ds[i : i + len(p)] == p:
                    cnt += 1
                    last = s[i]
        print(f"| {p} | {cnt} | {last} |")


def main() -> None:
    for p in sys.argv[1:]:
        sample(p)


if __name__ == "__main__":
    main()

"""Exact-score ties by residue mod q (anton n-c5ed12340f): all odd points at the minimum unit score.

Classes of pairs at one phase: (1,1), (2,2), (1,2), (unit,0), (0,0) for q=3; for q=5,7 the classes are
(same unit residue), (different unit residues), (unit,0), (0,0) mod q.  Merge step j: first j with
T^j u = T^j v, and the odd counts of both at j.  Depth = -b = odd steps to the root (q=3 tree models).
Computed, stdlib; nothing Lean-checked.  Usage: python3 -I tie3.py out*.json >> TABLES.md
"""
from __future__ import annotations

import json
import sys


def T(q: int, x: int) -> int:
    return (q * x + 1) >> 1 if x & 1 else x >> 1


def merge(q: int, u: int, v: int, cap: int = 200000) -> tuple[int, int, int]:
    ou = ov = 0
    for j in range(cap):
        if u == v:
            return j, ou, ov
        ou += u & 1
        ov += v & 1
        u, v = T(q, u), T(q, v)
    raise ValueError("no merge")


def hit(q: int, n: int, orb: set[int], cap: int = 200000) -> int:
    for j in range(cap):
        if n in orb:
            return j
        n = T(q, n)
    return -1


def cls(q: int, u: int, v: int) -> str:
    a, b = sorted((u % q, v % q))
    if a == 0 and b == 0:
        return "(0,0)"
    if a == 0:
        return "(unit,0)"
    if q == 3:
        return f"({a},{b})"
    return "same unit res" if a == b else "diff unit res"


for path in sys.argv[1:]:
    r = json.load(open(path))
    q, edge = r["q"], r["edge"]
    name = f"q={q} {'root' if r['root_only'] else 'orbit of'} {r['ref']}, B={r['B']:.0e}"
    if r["root_only"]:
        orb = {r["ref"]}
    else:
        orb, x = set(), r["ref"]
        while x < 10**22:
            orb.add(x)
            x = T(q, x)
    offs = sorted(int(b) for b in r["allpts"] if int(b) <= edge)
    stats: dict[str, dict] = {}
    difftie_offsets = []
    for b in offs:
        pts = r["allpts"][str(b)]
        mins = [m for m in r["mins"][str(b)] if m & 1]
        if any(p % q != mins[0] % q for p in pts):
            difftie_offsets.append(b)
        for i in range(len(pts)):
            for k in range(i + 1, len(pts)):
                u, v = pts[i], pts[k]
                c = cls(q, u, v)
                j, ou, ov = merge(q, u, v)
                h = min(hit(q, u, orb), hit(q, v, orb))
                s = stats.setdefault(c, {"pairs": 0, "offsets": set(), "same_clock": 0, "js": [], "near": 0})
                s["pairs"] += 1
                s["offsets"].add(b)
                s["same_clock"] += ou == ov
                s["js"].append(j)
                s["near"] += (h - j) <= 6
    print(f"\n### exact-score ties by residue (anton n-c5ed12340f): {name}\n")
    print(f"phases {len(offs)} (offsets {offs[0]}..{offs[-1]}); phases with a different-residue tie "
          f"(some odd point at score U_i, unit or not, with residue != n_i mod {q}): {len(difftie_offsets)}; "
          f"deepest/first 5: {difftie_offsets[:5]}; latest 5: {difftie_offsets[-5:]}\n")
    print("| class | pairs | phases | offset range | deep phases (b<=-100) | merge j min/med/max | identical odd counts | merge within 6 steps of root/orbit |")
    print("|---|---|---|---|---|---|---|---|")
    for c in sorted(stats):
        s = stats[c]
        o = sorted(s["offsets"])
        js = sorted(s["js"])
        print(f"| {c} | {s['pairs']} | {len(o)} | {o[0]}..{o[-1]} | {sum(1 for x in o if x <= -100)} "
              f"| {js[0]}/{js[len(js) // 2]}/{js[-1]} | {s['same_clock']}/{s['pairs']} | {s['near']} |")

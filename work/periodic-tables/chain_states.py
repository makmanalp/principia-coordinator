#!/usr/bin/env python3
"""Relation-chain states (Delta, g) of n-d9af3d2599: exact occupation by depth (fair coins on the parity of u).
Prints the states carrying the most time-summed mass over depths 1..K before absorption at (0,0), with the names
the project already uses, and the mass on named states. Stdlib, exact rationals as integers over 2^K."""
import sys
from collections import defaultdict
K = int(sys.argv[1]) if len(sys.argv) > 1 else 24
NAMES = {(0, 1): 'Pair', (1, 2): 'odd source x~3x+2', (2, -1): 'even source x~9x-1', (2, 2): 'After / crest link 9y+2',
         (3, -5): 'Far', (0, 0): 'merged', (1, 1): 'gate to merged (u, 3u+1)', (3, 2): 'target 27w+2 (catalogue G3)'}
def step(D, g, u_odd):
    if g % 2 == 0:
        return (D, g // 2) if not u_odd else (D, (3 * g + 1 - 3 ** D) // 2)
    if not u_odd: return (D + 1, (3 * g + 1) // 2)
    return (D - 1, (g - 3 ** (D - 1)) // 2) if D >= 1 else (1, (1 - 3 * g) // 2)
dist = {(0, 1): 1 << K}; occ = defaultdict(int); seen = set()
for k in range(1, K + 1):
    nd = defaultdict(int)
    for (D, g), w in dist.items():
        if (D, g) == (0, 0): nd[(0, 0)] += w; continue
        for b in (0, 1): nd[step(D, g, b)] += w // 2
    dist = nd
    for s, w in dist.items():
        if s != (0, 0): occ[s] += w
        seen.add(s)
tot = sum(occ.values()); named = sum(w for s, w in occ.items() if s in NAMES)
print(f"K={K} states visited {len(seen)}; merged mass at depth K {dist[(0,0)] / (1 << K):.6f}")
print(f"time-summed open mass on named states: {named / tot:.4f}")
box = [(D, g) for D in range(0, 5) for g in range(-8, 9)]
vis = [s for s in box if s in seen]
print(f"box Delta 0..4 x g -8..8: {len(box)} cells, visited {len(vis)}, named {sum(1 for s in box if s in NAMES)}")
print("Delta\tg\tshare_of_open_time\tname")
for s, w in sorted(occ.items(), key=lambda x: -x[1])[:24]:
    print(f"{s[0]}\t{s[1]}\t{w / tot:.4f}\t{NAMES.get(s, '')}")
print("grid (visited = share in permille, . = never visited to depth K, * = named):")
print("D\\g " + " ".join(f"{g:>4d}" for g in range(-8, 9)))
for D in range(0, 5):
    print(f"{D:>3d} " + " ".join((f"{round(1000 * occ[(D, g)] / tot):>3d}" + ('*' if (D, g) in NAMES else ' ')) if (D, g) in seen else '   .' for g in range(-8, 9)))

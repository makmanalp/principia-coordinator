#!/usr/bin/env python3
"""Every chain state (Delta, g) with 3 !| g is an offset pair seen along the T-orbit of an integer c:
T^n(2^n x) = x, T^n(2^n x + c) = 3^Delta x + g when T^n(c) = g after Delta odd steps.
Assign each state visited by the chain from Pair (depth K) its least |c| (n <= N) and sum the open-time mass."""
import sys
from collections import defaultdict
from chainrel import T
K = int(sys.argv[1]) if len(sys.argv) > 1 else 24
CMAX, N = 4001, 60
def step(D, g, u_odd):
    if g % 2 == 0: return (D, g // 2) if not u_odd else (D, (3 * g + 1 - 3 ** D) // 2)
    if not u_odd: return (D + 1, (3 * g + 1) // 2)
    return (D - 1, (g - 3 ** (D - 1)) // 2) if D >= 1 else (1, (1 - 3 * g) // 2)
dist = {(0, 1): 1 << K}; occ = defaultdict(int)
for k in range(1, K + 1):
    nd = defaultdict(int)
    for (D, g), w in dist.items():
        if (D, g) == (0, 0): nd[(0, 0)] += w; continue
        for b in (0, 1): nd[step(D, g, b)] += w // 2
    dist = nd
    for s, w in dist.items():
        if s != (0, 0): occ[s] += w
tot = sum(occ.values())
print(f"merged mass at depth {K}: {dist[(0, 0)] / (1 << K):.6f}")
best = {}
for a in range(1, CMAX + 1):
    for c in (a, -a):
        x, D = c, 0
        for n in range(N + 1):
            key = (D, x)
            if key in occ and key not in best: best[key] = (c, n)
            if x % 2: D += 1
            x = T(x)
print(f"K={K}: {len(occ)} open states; on a thread of |c| <= {CMAX}: {len(best)}")
by = defaultdict(int)
for s, w in occ.items():
    if s in best: by[best[s][0]] += w
    elif s[0] == 0: by['Delta=0, other'] += w
    else: by['unassigned'] += w
cum = 0
print("offset c\tshare of open time\tcumulative\tcycle its orbit enters")
def cyc(c):
    seen = []
    while c not in seen: seen.append(c); c = T(c)
    return min(seen[seen.index(c):], key=abs)
for c, w in sorted(by.items(), key=lambda t: -t[1])[:16]:
    cum += w
    print(f"{c}\t{w / tot:.4f}\t{cum / tot:.4f}\t{cyc(c) if isinstance(c, int) else ''}")
neg = sum(w for (D, g), w in occ.items() if g < 0 and D >= 1) / tot
bycyc = defaultdict(int)
for s, w in occ.items():
    if s in best: bycyc[cyc(best[s][0])] += w
print("open time with g<0, Delta>=1:", round(neg, 4))
print("open time by the cycle of the thread:", {k: round(v / tot, 4) for k, v in sorted(bycyc.items())})
print("states of the three threads: ", {c: [k for k, v in best.items() if v[0] == c][:10] for c in (-1, -3, -5, 1, 3)})
# exact version: the cycle depends only on g (all c on a thread share g's forward orbit)
memo = {}
def cyc_of(g):
    path = []
    x = g
    while x not in memo and abs(x) > 200: path.append(x); x = T(x)
    if x not in memo:
        memo[x] = cyc(x)
    r = memo[x]
    for p in path: memo[p] = r
    return r
tab = defaultdict(int); tabD0 = defaultdict(int)
for (D, g), w in occ.items():
    (tab if D >= 1 else tabD0)[cyc_of(g)] += w
print("EXACT open time by the cycle g's own orbit enters, Delta>=1:", {k: round(v / tot, 4) for k, v in sorted(tab.items())})
print("EXACT same, Delta=0 states:", {k: round(v / tot, 4) for k, v in sorted(tabD0.items())})

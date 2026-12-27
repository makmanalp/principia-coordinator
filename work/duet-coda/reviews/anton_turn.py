"""Replay of Anton de6fd161 (own code). Shortcut map, chronological bits: 1: 2x'=3x+1, 0: 2x'=x.
After word w (len l, j ones): 2^l x' = 3^j x + c(w)."""
from itertools import combinations, product
def offset(w):
    P, Q, c = 1, 1, 0          # Q x' = P x + c
    for b in w:
        if b == '1': P, Q, c = 3 * P, 2 * Q, 3 * c + Q
        else: Q = 2 * Q
    return P, Q, c
words = []
for ones in combinations(range(8), 5):
    w = ''.join('1' if i in ones else '0' for i in range(8)); words.append(w)
print("words:", len(words))
off = {w: offset(w)[2] for w in words}
assert all(offset(w)[:2] == (243, 256) for w in words)
print("A=10110110:", off['10110110'], " B=00011111:", off['00011111'], " D=11101001:", off['11101001'])
turns = []
for u in words:
    for v in words:
        d = off[v] - off[u]
        if d <= 0: continue
        for a in range(1, d // 243 + 1):
            if (d - 243 * a) % 256 == 0 and d - 243 * a > 0:
                turns.append((u, v, a, (d - 243 * a) // 256))
print("all ordered pairs with c(v)-c(u)=243a+256b, a,b>0:", turns)
# template
rows = ["ABD", "BDA", "DDA", "DBA", "BAB"]
W = {'A': '10110110', 'B': '00011111', 'D': '11101001'}
h = len(rows); N = {}
for r in range(1, h):
    N[r] = set()
    for col in range(3):
        for i in range(h):
            u, v = W[rows[i][col]], W[rows[(i + r) % h][col]]
            for (uu, vv, a, b) in turns:
                if uu == u and vv == v: N[r].add((col + 1, (i + r) % h + 1, a))
print("neighbourhoods:", {r: sorted(N[r]) for r in N}, "sizes", [len(N[r]) for r in sorted(N)])
alltr = set().union(*N.values()); print("distinct triples:", len(alltr))
def C(wts):
    Wt = sum(wts.values()); s = sum(max(wts[r] for r in N if e in N[r]) for e in alltr); return s, Wt
for wts in ({1:1,2:1,3:1,4:1}, {1:1,2:7,3:7,4:1}, {1:1,2:3,3:3,4:1}):
    s, Wt = C(wts); print("weights", wts, "->", s, "/", Wt)
# broader family claims
diffs = sorted({off[v] - off[u] for u in words for v in words})
print("256 mod 243 =", 256 % 243, " 13 in difference set:", 13 in diffs, " -13:", -13 in diffs)
print("max offset:", max(off.values()), " (256-243)M <= 1688 -> M <=", 1688 // 13)

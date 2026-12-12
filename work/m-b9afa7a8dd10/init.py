# Own code: builds the depth-0 vertex list (normalised affine forms, component ids) for cover.c
import sys, json
B0, B1 = 27023769890578, 21134460321792
t, m, cols = json.load(open(sys.argv[1])); assert (t, m) == (0, 1)
def norm(a, s):
    assert a > 0 and s > 0
    while s % 2 == 0:
        if a % 2: a, s = 3*a+1, 3*s
        a //= 2; s //= 2
    k = 0
    while s % 3 == 0: s //= 3; k += 1
    assert s == 1
    return (a, k)
ids = {}; par = []
def vid(v):
    if v not in ids: ids[v] = len(par); par.append(len(par))
    return ids[v]
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
r0 = vid(norm(B0, B1)); r1 = vid(norm(9*B0-1, 9*B1))
for i, j, d, tag in zip(*cols):
    s = 2**i * 3**j; a = d + (s*B0)//B1
    x = find(vid(norm(a, s))); y = find(vid(norm(9*a-1, 9*s)))
    if x != y: par[x] = y
comp = {}
def cid(r):
    if r not in comp: comp[r] = len(comp)
    return comp[r]
lo, hi = cid(find(r0)), cid(find(r1))
rows = [(a, k, cid(find(c))) for (a, k), c in ids.items()]
print(len(rows), len(comp), lo, hi)
for a, k, c in rows: print('%x %d %d' % (a, k, c))

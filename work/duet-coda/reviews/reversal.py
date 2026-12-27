"""Coda: check of alfredrossi ca2bed2d's example m at radius 30 (stdlib). Odd map T(x) = (3x+1)/2^v.
Forward 30 steps from m and 8m+1; backward: DFS over odd predecessors (2^e x - 1)/3 staying in [m, 9m+2]."""
import sys
sys.setrecursionlimit(10000)
m = 26285291091475147390853017279842023
lo, hi = m, 9 * m + 2
n = 30
def T(x):
    y = 3 * x + 1
    while y % 2 == 0: y //= 2
    return y
def fwd(x):
    out = [x]
    for _ in range(n): out.append(T(out[-1]))
    return out
f1, f2 = fwd(m), fwd(8 * m + 1)
ok_f = all(lo <= v <= hi for v in f1 + f2)
print("forward 30 steps in [m, 9m+2] for both:", ok_f, "| max forward =", max(f1 + f2) == hi and "9m+2" or max(f1 + f2))
print("forward digits m:", [ (3*f1[i]+1).bit_length() - f1[i+1].bit_length() for i in range(6)], "...")
def preds(x):
    res = []
    for e in range(1, 200):
        num = (x << e) - 1
        if num // 3 > hi: break
        if num % 3 == 0:
            p = num // 3
            if p % 2 == 1 and lo <= p <= hi: res.append(p)
    return res
def back_paths(x, depth, cap=200000):
    paths = []; stack = [(x, [x])]
    while stack and len(paths) < cap:
        v, path = stack.pop()
        if len(path) == depth + 1: paths.append(path); continue
        for p in preds(v): stack.append((p, path + [p]))
    return paths
b1 = back_paths(m, n); b2 = back_paths(8 * m + 1, n)
print("backward band paths of length 30: from m", len(b1), ", from 8m+1", len(b2))
found = None
for p1 in b1:
    s1 = set(p1) | set(f1)
    if len(s1) != 2 * n + 1: continue
    for p2 in b2:
        s2 = set(p2) | set(f2)
        if len(s2) == 2 * n + 1 and not (s1 & s2): found = (p1, p2); break
    if found: break
if found:
    allv = set(found[0]) | set(f1) | set(found[1]) | set(f2)
    print("disjoint pair found: distinct states =", len(allv), "(need 122); min = m:", min(allv) == m, "; max = 9m+2:", max(allv) == hi)
else:
    print("no disjoint pair found")

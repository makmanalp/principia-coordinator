"""Print all optimal words (DP with backpointers, all ties) for given gamma, r, k, h."""
from fractions import Fraction as F
from functools import lru_cache
import sys

g = F(sys.argv[1])
LET = {"a": (1, g), "b": (3, g), "c": (1, F(-2)), "d": (3, F(-2))}  # a=G0 b=G1 c=B0 d=B1

@lru_cache(None)
def V(a: int, b: int, c: int, d: int) -> F:
    if a == b == c == d == 0:
        return F(0)
    best = None
    for i, (ch, (m, cc)) in enumerate(LET.items()):
        s = [a, b, c, d]
        if s[i] == 0:
            continue
        s[i] -= 1
        v = (m * V(*s) + cc) / 2
        best = v if best is None or v > best else best
    return best

def words(a: int, b: int, c: int, d: int) -> list[str]:
    if a == b == c == d == 0:
        return [""]
    out = []
    for i, (ch, (m, cc)) in enumerate(LET.items()):
        s = [a, b, c, d]
        if s[i] == 0:
            continue
        s[i] -= 1
        if (m * V(*s) + cc) / 2 == V(a, b, c, d):
            out += [w + ch for w in words(*s)]
    return out

r, k, h = map(int, sys.argv[2:5])
cands = []
for g1 in range(0, min(h, k) + 1):
    b1 = k - g1
    if 0 <= b1 <= r:
        cands.append((V(h - g1, g1, r - b1, b1), (h - g1, g1, r - b1, b1)))
best = max(v for v, _ in cands)
for v, s in cands:
    if v == best:
        ws = words(*s)
        tr = str.maketrans({"a": "g", "b": "G", "c": "b", "d": "B"})
        print(float(v), v, s, [w.translate(tr) for w in ws][:6], len(ws))

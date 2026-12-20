"""Pandoro215: from-chat probe of anton msg 8197171e (certificate pending). Own code."""
from fractions import Fraction as Fr
import sys
sys.path.insert(0, ".")
from replay import upd, word, run_set, closure, A, NAMED  # noqa: E402

S = 28780489241
src = (Fr(S) * Fr(3) ** -16, Fr(-1))
p = word(src, "1" + "0" * 10)
q = word(src, "1" * 11)
print("src --10^10-->", p, "0-fixed:", upd(p, 0) == p)
print("src --1^11-->", q, "1-fixed:", upd(q, 1) == q)
for nm, c in (("P*", p), ("Q*", q)):
    NAMED[c] = nm
for z in (21, 12, 11, 10):
    alw = {(1, False): A({1}, 12), (1, True): A(set(), 12), (0, False): A({1}, z), (0, True): A(set(), z)}
    res = []
    for c, sym in ((p, 0), (q, 1)):
        r = run_set(c, sym, A(set(), 0))
        ok, seen = closure({(cc, 1 - sym, False) for cc in r}, alw)
        res.append((ok, sorted({NAMED.get(x, "?") for x in seen}), all(x[0] > 0 for x in seen)))
    print(f"ones 1|>=12, zeros 1|>={z}:", res)
for n in (17, 18, 19, 25):
    D = 2 * n - 16
    print(n, "Y<m:", S * 2**D + 4 < 2 * 8**n, " 28Y<27m:", 28 * S * 2**D < 54 * 8**n)
S2 = 26351893475
for h in range(-20, 0, 2):
    c = (Fr(S2) * Fr(3) ** h, Fr(-1))
    a, b = word(c, "1" * 11), word(c, "1" + "0" * 10)
    if upd(a, 1) == a:
        print("S2 h", h, "1^11 -> 1-fixed", a, "| 10^10 -> 0-fixed?", upd(b, 0) == b)

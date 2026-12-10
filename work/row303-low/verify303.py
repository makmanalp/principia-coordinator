"""Independent replay of tree303 certificates, exact for ALL m (form arithmetic, no treelib, no sampling of links):
a form x0 + 2^k 3^e m has root (T^k x0, e + #odd steps); two forms with equal roots have a common forced
continuation for every m.  Checks per class n = r + 54*2^V m: physical row (B = 91 mod 144, 3B-1 = 2^a n, n odd),
each helper alpha + 2^s 3^b m: b >= 2, bottom row for all m (alpha = 244, 82 mod 288 with s >= 5, or 91 mod 144
with s >= 4), strictly below B for all m >= 0 (alpha < B0 and 2^s 3^b <= 9*2^A), and the chain
root(B) = arm(h1), other arm(h1) = arm(h2), ..., other arm(hk) = root(9B-1).  Also a numeric sample of the same.
usage: verify303.py cert.json ..."""
import sys, json
from fractions import Fraction
def T(x): return (3*x+1)//2 if x % 2 else x//2
def root(x0, k, e):
    for _ in range(k):
        if x0 % 2: e += 1
        x0 = T(x0)
    return (x0, e)
for f in sys.argv[1:]:
    d = json.load(open(f)); a = d["a"]; share = Fraction(0); nh = 0; fails = 0; links = 0
    for c in d["closed"]:
        r, V, ch = c["r"], c["V"], c["chain"]; share += Fraction(1, 2**V); nh += len(ch)
        A = a + 1 + V
        ok = (r % 2 == 1) and ((1 << a)*r - 272) % 432 == 0
        B0 = (1 + (1 << a)*r)//3
        ok &= (3*B0 == 1 + (1 << a)*r) and B0 % 144 == 91
        cur = root(B0, A, 2); tgt = root(9*B0 - 1, A, 4)
        for (al, s, b) in ch:
            adm = b >= 2 and 0 < al < B0 and (1 << s) * 3**b <= 9 * (1 << A) and \
                  ((al % 288 in (244, 82) and s >= 5) or (al % 144 == 91 and s >= 4))
            lo = root(al, s, b); up = root(9*al - 1, s, b + 2)
            if cur == lo: cur = up
            elif cur == up: cur = lo
            else: adm = False
            links += 1; ok &= adm
        ok &= (cur == tgt)
        # numeric sample (orbits really meet, helper really below B and in a bottom row)
        for m in (0, 1, 2, 5, 10**6+7, 3**30+1):
            n = r + 54 * 2**V * m; B = (1 + 2**a * n)//3
            ok &= (B - 91) % 144 == 0 and 272 + 432*((B-91)//144) == 2**a * n
            for (al, s, b) in ch:
                h = al + 2**s * 3**b * m
                ok &= 0 < h < B and (h % 288 in (244, 82) or h % 144 == 91)
        fails += (not ok)
    print(f"a={a} classes={len(d['closed'])} helpers={nh} share={share} (= {float(share):.6f}) links={links} failed_classes={fails} open_next={len(d['open_next'])}")

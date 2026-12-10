"""Independent replay of tree314 certificates (direct T iteration, no treelib): verify314.py cert.json ..."""
import sys, json
from fractions import Fraction
def T(x): return (3*x+1)//2 if x % 2 else x//2
def it(x, k):
    for _ in range(k): x = T(x)
    return x
for f in sys.argv[1:]:
    d = json.load(open(f)); a = d["a"]; share = Fraction(0); nh = 0; fails = 0; checks = 0
    for c in d["closed"]:
        r, V, ch = c["r"], c["V"], c["chain"]; share += Fraction(1, 2**V); nh += len(ch)
        for m in list(range(8)) + [10**6+7, 3**30+1, 2**70+12345]:
            n = r + 162 * 2**V * m
            z, rem = divmod(2**a * n - 46, 162); assert rem == 0 and n % 2 == 1
            B = 82 + 288*z; assert 9*B - 1 == 1 + 2**(a+4)*n
            # src314: P(B) <-> P(1 + 2^a n) by 4 ordinary steps
            assert it(B, 4) == 1 + 2**a * n
            K = a + 5 + V + 80            # common long horizon: compare orbit values far out
            cur = 1 + 2**a * n; tgt = 9*B - 1
            for (al, s, b) in ch:
                h = al + 2**s * 3**b * m
                ok = 0 < h < B and h % 9 == 1 and b >= 2 and ((al % 288 in (244, 82) and s >= 5) or (al % 144 == 91 and s >= 4)) and (h % 288 in (244, 82) or h % 144 == 91)
                lo, up = h, 9*h - 1
                # two numbers are linked if their orbits meet: compare by merging within the forced prefix
                def meet(x, y, sx, sy):
                    return it(x, sx) == it(y, sy)
                sc = a + 1 + V if cur == 1 + 2**a * n else None
                cs = cur_steps if 'cur_steps' in dir() and sc is None else sc
                if meet(cur, lo, cs, s): cur, cur_steps = up, s
                elif meet(cur, up, cs, s): cur, cur_steps = lo, s
                else: ok = False
                checks += 1; fails += (not ok)
            cs = (a + 1 + V) if cur == 1 + 2**a * n else cur_steps
            if it(cur, cs) != it(tgt, a + 5 + V): fails += 1
    print(f"a={a} classes={len(d['closed'])} helpers={nh} share={float(share):.4f} checks={checks} fails={fails}")

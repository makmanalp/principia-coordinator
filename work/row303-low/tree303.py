"""usage: tree303.py a VMAX CAP out.json   (dyadic tree, classes n = r + 54*2^V m)"""
import sys, os, json, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import lib303 as Lb
a = int(sys.argv[1]); VMAX = int(sys.argv[2]); cap = int(sys.argv[3]); outp = sys.argv[4]
level = [Lb.r0_of(a)]; closed = []; t0 = time.time(); share = F(0); hist = []
for V in range(VMAX+1):
    nxt = []; nc = 0; dead = 0
    for r in level:
        ch, n = Lb.close(a, r, V, cap)
        if ch is not None:
            closed.append({"r": r, "V": V, "chain": ch}); nc += 1; share += F(1, 2**V)
        else:
            dead += (n < 0)
            nxt += [r, r + 54*(1 << V)]
    hist.append((V, len(level), nc, len(level)-nc, dead))
    level = nxt
    if not level: break
json.dump({"a": a, "closed": closed, "open_next": level, "V_next": V+1}, open(outp, "w"))
print(f"a={a} share_closed={float(share):.4f} classes_closed={len(closed)} open@V={hist[-1][0]}: {hist[-1][3]} (exhausted {hist[-1][4]}) open-by-depth={[h[3] for h in hist]} maxchain={max([len(c['chain']) for c in closed] or [0])} t={time.time()-t0:.0f}s", flush=True)

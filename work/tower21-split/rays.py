import sys
sys.path.insert(0, '../audit-R3')
from decode import load
from split import setup, T
from fractions import Fraction
from collections import Counter
rays = load(sys.argv[1])
def droptime(n, lim=100000):
    x = n
    for j in range(lim):
        if 0 < x < n: return j
        x = T(x)
    return None
def v2(x): return (x & -x).bit_length() - 1
for h in [int(a) for a in sys.argv[2:]]:
    c = setup(h); cnt = Counter(); info = {}
    for n in range(200):
        w = c['w0'] + c['step'] * n; B = c['Bof'](w)
        for i, (sb, ss, pb, ps) in enumerate(rays):
            if B >= pb and (B - pb) % ps == 0:
                src = sb + ss * ((B - pb) // ps)
                cnt[i] += 1
                dt = droptime(src)
                info.setdefault(i, []).append((n, src.bit_length(), dt))
    print("cell", h)
    for i, m in sorted(cnt.items()):
        sb, ss, pb, ps = rays[i]
        d = ps // 144
        ex = info[i][:4]
        print("  ray %5d: members %3d/200  src=%d+%d t  par=%d+144*%d t (d=2^%d*%d)  src/par=%s | (n, size, droptime): %s  margin min %d" % (
            i, m, sb, ss, pb, d, v2(d), d >> v2(d), Fraction(ss, ps), ex, min(s - dt for _, s, dt in info[i])))

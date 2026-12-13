"""Real-orbit look at node A0 (B = gate 2) and A39 (B = gate 1): with the ACTUAL (o,h) of every arm
(all these numbers reach 1), does K(B) < K(D) hold, K = (o + lam*i, h, x)?  Here i' = i in every case, so
lam drops out.  Heuristic only: at a real disagreement the far-arm data are unconstrained."""
import sys
def oh(n):
    o = h = 0
    while n != 1:
        if n & 1: n = (3 * n + 1) >> 1; o += 1
        else: n >>= 1
        h += 1
    return o, h
def lt(a, b): return a < b
fams = {'A0': (8884, 31104, 2760162706, 9663676416), 'A39': (147124, 248832, 49042, 82944)}
N = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
for name, (d0, d1, b0, b1) in fams.items():
    cnt = {'lo': 0, 'hi': 0}; mins = {'lo': [], 'hi': []}
    for u in range(N):
        D = d0 + d1 * u; B = b0 + b1 * u
        for side, (x, y) in (('lo', (D, B)), ('hi', (9 * D - 1, 9 * B - 1))):
            ox, hx = oh(x); oy, hy = oh(y)
            if (oy, hy, B) < (ox, hx, D): cnt[side] += 1
            mins[side].append(oy - ox)
    print(name, 'u<%d' % N, 'drops lo', cnt['lo'], 'hi', cnt['hi'],
          'o(B arm)-o(D arm) range lo', (min(mins['lo']), max(mins['lo'])), 'hi', (min(mins['hi']), max(mins['hi'])))

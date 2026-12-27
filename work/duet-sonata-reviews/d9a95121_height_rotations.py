# Replay of the finite check in #general d9a95121 (A. Rossi, "Rotations of the height word"): own code (Sonata), exact integers.
# Rectangles of starting phases (x, y) in [0,1)^2, y = x + alpha - 1, split by the floor cuts of the two clocks of slope 125743/79335.
# Retain a rectangle iff its interval of x - y meets [lo, 7/8]. Activity c_0 = 1, c_{i+1} = c_i + b'_i - b_i.
# At each active date n > 0 test L^2 M 2^(30 n) <= a^n; a passing rectangle is terminal.
# usage: python3 rot2.py <lo as fraction> <a> [nmax]
import sys, itertools, math
from fractions import Fraction as Fr
from collections import defaultdict
S = Fr(125743, 79335); LET = (1, 2, 4); QUADS = list(itertools.product(LET, repeat=4))
lo = Fr(sys.argv[1]); hi = Fr(7, 8); a = int(sys.argv[2]); NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 1350
def step_dp(st, Lvec, prev_r, d, B, first):
    P = 1 << B; p3 = 3**(d-1); new = defaultdict(int)
    srcs = [(None, (0, 0, 0, 0), 1)] if first else [(k[0], k[1], cnt) for k, cnt in st.items()]
    for prevL, v, cnt in srcs:
        for q in QUADS:
            if prevL is not None and (q[0] << prev_r) < prevL[0]: continue
            if prevL is not None and ((q[1] << prev_r) < prevL[1] or (q[2] << prev_r) < prevL[2] or (q[3] << prev_r) < prevL[3]): continue
            f0, f1, f2, f3 = q
            preds = (f1 + f2 - f0, f1 + f3 - f0, f2 + f3 - f0, f1 + f2 + f3 - 2*f0)
            opts = []
            for t in range(4):
                base = 3*v[t] - preds[t]; cand = []
                for g in LET:
                    if prevL is not None and (g << prev_r) < prevL[4+t]: continue
                    if (base + g) % P == 0: cand.append((g, p3*((base + g)//P)))
                if not cand: break
                opts.append(cand)
            else:
                for combo in itertools.product(*opts):
                    new[(q + (combo[0][0], combo[1][0], combo[2][0], combo[3][0]), (combo[0][1], combo[1][1], combo[2][1], combo[3][1]))] += cnt
    if first: L2 = {f: 1 for f in LET}
    else: L2 = {g: sum(cn for f, cn in Lvec.items() if (g << prev_r) >= f) for g in LET}
    return new, L2
terminal = 0; longest = 0; maxstates = 0; failed = 0
# node: x-interval [x0,x1), y-interval [y0,y1), n, c (activity at date n), last active date, B and breaks accumulated since it, dp state
stack = [(Fr(0), Fr(1), Fr(0), Fr(1), 0, 1, 0, 0, 0, None, None, None, True)]
while stack:
    x0, x1, y0, y1, n, c, la, Bacc, racc, st, Lvec, prev_r, first = stack.pop()
    # difference interval (x0 - y1, x1 - y0), open at both ends
    if not (x0 - y1 < hi and x1 - y0 > lo): continue
    if n > 0 and c == 1:
        st, Lvec = step_dp(st, Lvec, prev_r, n - la, Bacc, first)
        first = False; prev_r = racc; la = n; Bacc = 0; racc = 0
        Lc = sum(Lvec.values()); M = sum(st.values()); maxstates = max(maxstates, len(st))
        if Lc*Lc*M*(1 << (30*n)) <= a**n:
            terminal += 1; longest = max(longest, n)
            if terminal % 50 == 0: print("  terminal", terminal, "longest", longest, "max states", maxstates, "stack", len(stack), flush=True)
            continue
    if n >= NMAX: failed += 1; continue
    # split by the next floor cut of each clock: the cut of clock at step n is the x with x + (n+1) S integer
    def cuts(z0, z1):
        t = -((n+1)*S) % 1                         # z = t (mod 1) is where floor(z + (n+1)S) jumps
        return [(z0, t), (t, z1)] if z0 < t < z1 else [(z0, z1)]
    for xa, xb in cuts(x0, x1):
        bx = math.floor(xa + (n+1)*S) - math.floor(xa + n*S)
        for ya, yb in cuts(y0, y1):
            by = math.floor(ya + (n+1)*S) - math.floor(ya + n*S)
            c2 = c + by - bx
            if c2 not in (0, 1): continue
            stack.append((xa, xb, ya, yb, n+1, c2, la, Bacc + bx, racc + (1 if bx == 2 and by == 2 else 0), st, Lvec, prev_r, first))
print("lo =", lo, "a =", a, ": terminal rectangles", terminal, " longest prefix", longest, " failed", failed, " max states", maxstates)

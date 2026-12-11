#!/usr/bin/env python3
"""Stopped-affine callback game (n-89a5c4d46a) with BACKWARD TREES instead of a centre menu.
usage: game_b.py row h D K capM
Caller B = Ba+Bb*k (whole height h of row 224/303/314).  Node = stopped terminal form (odd slope).
From a terminal X take every form c in the backward tree of X (moves E: n->2n, O: n->(2n-1)/3, depth<=D).
Edge X -- term(9c-1) if c is a k-uniform open Bottom parent priced below B at cap capM;
edge X -- term(c') if c = 9c'-1 with c' such a parent.  Goal: term(B) connected to term(9B-1), <=K helpers per side.
Reuses level/cls/caller from work/think-acddea96310f/game.py.  Exact integers; every chain replayed on k<300."""
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "think-acddea96310f"))
from game import level, cls, cls1, caller, T
PAID = {'224': 18, '303': 18, '314': 17}      # heights >= these are paid under W' of n-89a5c4d46a
def term(a, b):
    s = 0
    while b % 2 == 0:
        if a % 2 == 0: a //= 2; b //= 2
        else: a = (3 * a + 1) // 2; b = 3 * b // 2
        s += 1
    return (a, b), s
def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def backtree(a, b, D, bmax):
    """backward tree of the form a+b*k; prune when even using every remaining O move the slope stays above bmax"""
    out = []; stack = [(a, b, 0, v3(b) - 2)]
    while stack:
        a, b, d, o = stack.pop()          # o = O moves still possible while keeping 9 | slope
        if b <= bmax: out.append((a, b))
        if d == D: continue
        r = min(o, D - d - 1)
        if 2 * b * 2 ** r <= bmax * 3 ** r and ((2 * a) % 3):
            stack.append((2 * a, 2 * b, d + 1, o))
        if o > 0 and a % 3 == 2:
            a3 = (2 * a - 1) // 3
            r = min(o - 1, D - d - 1)
            if a3 % 2 == 1 and a3 > 1 and a3 % 3 and 2 * b // 3 * 2 ** r <= bmax * 3 ** r: stack.append((a3, 2 * b // 3, d + 1, o - 1))
    return out
def legal(a, b, row, h, Ba, Bb, capM):
    """is c=a+b*k a k-uniform open Bottom parent, strictly priced below B for every k>=0 ?"""
    if b % 144 or a <= 0: return False
    if not (a % 288 == 244 or a % 144 == 91 or a % 288 == 82): return False
    c = cls(a, b)
    if len(c) != 1 or c[0][0] == 'NOTBOTTOM': return False
    r, hh = c[0]
    if hh >= PAID[r] or (r == row and hh >= h): return False
    lv = max(level(a + b * k) for k in range(96))
    return lv * b <= capM * Bb and lv * a < capM * Ba
def run(row, h, D, K, capM, tcap=600):
    nu, Mod, Ba, Bb, g = caller(row, h)
    X, _ = term(Ba, Bb); Y, _ = term(9 * Ba - 1, 9 * Bb)
    bmax = 9 * capM * Bb // 81
    t0 = time.time()
    def nbrs(Z):
        res = []
        for (a, b) in backtree(Z[0], Z[1], D, bmax):
            if legal(a, b, row, h, Ba, Bb, capM): res.append((term(9 * a - 1, 9 * b)[0], (a, b)))
            if a % 9 == 8 and b % 9 == 0:
                a2, b2 = (a + 1) // 9, b // 9
                if legal(a2, b2, row, h, Ba, Bb, capM): res.append((term(a2, b2)[0], (a2, b2)))
        return res
    par = [{X: None}, {Y: None}]; fr = [[X], [Y]]
    if X == Y: return [], 0
    nodes = 0
    for depth in range(2 * K):
        side = depth % 2; nx = []
        for Z in fr[side]:
            if time.time() - t0 > tcap: return None, nodes
            for (Z2, c) in nbrs(Z):
                nodes += 1
                if Z2 in par[side]: continue
                par[side][Z2] = (Z, c); nx.append(Z2)
                if Z2 in par[1 - side]:
                    path = []; u = Z2
                    while par[0][u]: path.append(par[0][u][1]); u = par[0][u][0]
                    path = path[::-1]; u = Z2
                    while par[1][u]: path.append(par[1][u][1]); u = par[1][u][0]
                    return path, nodes
        fr[side] = nx
    return None, nodes
def replay(row, h, path, capM, N=300):
    nu, Mod, Ba, Bb, g = caller(row, h)
    assert cls(Ba, Bb) == [(row, h)]
    def chk(a, b):
        (ta, tb), s = term(a, b)
        for k in range(N):
            x = a + b * k
            for _ in range(s): x = T(x)
            assert x == ta + tb * k
        return (ta, tb), s
    comp = {}
    def find(x):
        comp.setdefault(x, x)
        while comp[x] != x: x = comp[x]
        return x
    lines = []; worst = 0
    for (a, b) in path:
        lo, sl = chk(a, b); up, su = chk(9 * a - 1, 9 * b)
        comp[find(lo)] = find(up)
        cl = cls(a, b); assert len(cl) == 1 and cl[0][0] != 'NOTBOTTOM'
        assert cl[0][1] < PAID[cl[0][0]] and not (cl[0][0] == row and cl[0][1] >= h)
        for k in range(N):
            c = a + b * k; B = Ba + Bb * k
            assert c % 9 == 1 and cls1(c) == cl[0] and level(c) * c < capM * B
            worst = max(worst, level(c) * c / B)
        lines.append(f"   c={a}+{b}k class={cl[0]} sup c/B={b/Bb:.3f}: T^{sl}(c)={lo[0]}+{lo[1]}k ; T^{su}(9c-1)={up[0]}+{up[1]}k")
    X, sx = chk(Ba, Bb); Y, sy = chk(9 * Ba - 1, 9 * Bb)
    assert find(X) == find(Y), "chain does not connect"
    head = f"row {row} height {h}: CLOSED with {len(path)} helpers at cap {capM}; n={nu}+{Mod}k, B={Ba}+{Bb}k; T^{sx}(B)={X[0]}+{X[1]}k, T^{sy}(9B-1)={Y[0]}+{Y[1]}k; max level*c/B={worst:.0f}"
    return head, lines
if __name__ == "__main__":
    row = sys.argv[1]; h0, h1, D, K = map(int, sys.argv[2:6]); capM = int(sys.argv[6]) if len(sys.argv) > 6 else 1 << 21
    tcap = float(sys.argv[7]) if len(sys.argv) > 7 else 600
    if len(sys.argv) > 8: PAID.update(zip(('224', '303', '314'), map(int, sys.argv[8].split(','))))
    print("paid thresholds (helpers must lie strictly below):", PAID, flush=True)
    for h in range(h0, h1 - 1, -1):
        t0 = time.time()
        path, nodes = run(row, h, D, K, capM, tcap)
        if path is None: print(f"row {row} height {h}: OPEN (D={D}, K={K} per side, cap {capM}, {nodes} edges, {time.time()-t0:.0f}s)", flush=True); continue
        head, lines = replay(row, h, path, capM)
        print(head + f" [{nodes} edges, {time.time()-t0:.0f}s]"); print("\n".join(lines), flush=True)

#!/usr/bin/env python3
"""Dyadic tree search for row 224 at exact height J (method of erichou's worker wlow, n-5117fe9187),
written without src224 so that it runs at any J >= 3.
Class: n = r + 18*2^V m.  B = 20 + 2^(J+2) n = B0 + S m,  S = 2^A * 9,  A = J+3+V.
Root of a form alpha + 2^a 3^b m: (T^a alpha, oddcount + b).
Helper: alpha + 2^a 3^b m, b>=2, one bottom row for all m, alpha < B0, 2^a 3^b <= S.
usage: tree.py J VMAX [NODECAP] [out.json]"""
import sys, json, time
sys.setrecursionlimit(10000)

def run(x, a):
    o = 0
    for _ in range(a):
        if x & 1: x = (3*x+1) >> 1; o += 1
        else: x >>= 1
    return x, o

def bottom(al, a):
    if a >= 5 and al % 288 in (244, 82): return True
    if a >= 4 and al % 144 == 91: return True
    return False

def helpers(rho, c, B0, A):
    """all admissible helpers with one arm at root (rho,c): yields (alpha,a,b,side,otherroot)"""
    S = (1 << A) * 9
    out = []
    lim = 9*B0
    stack = [(rho, 0, 0)]
    while stack:
        y, a, o = stack.pop()
        if a >= 4:
            # lower arm attached
            b = c - o
            if b >= 2 and y < B0 and (1 << a) * 3**b <= S and bottom(y, a):
                r2, o2 = run(9*y-1, a)
                out.append((y, a, b, 0, (r2, o2 + b + 2)))
            b = c - o - 2
            if b >= 2 and y % 9 == 8:
                al = (y+1)//9
                if al < B0 and (1 << a) * 3**b <= S and bottom(al, a):
                    r2, o2 = run(al, a)
                    out.append((al, a, b, 1, (r2, o2 + b)))
        if a >= A: continue
        rem = min(A - a - 1, c - 2 - o)
        # even predecessor
        y2 = 2*y
        if rem < 0: rem = 0
        if y2 * 2**rem <= lim * 3**rem:
            stack.append((y2, a+1, o))
        # odd predecessor
        if o < c - 2 and y % 3 == 2:
            y3 = (2*y-1)//3
            if y3 & 1:
                rem2 = min(A - a - 1, c - 3 - o)
                if rem2 < 0: rem2 = 0
                if y3 * 2**rem2 <= lim * 3**rem2:
                    stack.append((y3, a+1, o+1))
    return out

def close(J, r, V, cap, info=False):
    A = J + 3 + V
    B0 = 20 + (1 << (J+2)) * r
    assert B0 % 288 == 244
    L = run(B0, A); L = (L[0], L[1] + 2)
    U = run(9*B0-1, A); U = (U[0], U[1] + 4)
    if L == U: return ([], 0, '') if info else ([], 0)
    if info:
        res = close(J, r, V, cap)
        hl = helpers(L[0], L[1], B0, A); hu = helpers(U[0], U[1], B0, A)
        return res[0], res[1], 'L%s c=%d nh=%d | U c=%d nh=%d | room=%.1f' % ('', L[1], len(hl), U[1], len(hu), 9*2.0**A/3.0**L[1])
    par = {L: None, U: None}; side = {L: 0, U: 1}
    fr = [[L], [U]]
    n = 0
    while fr[0] or fr[1]:
        s = 0 if (fr[0] and (not fr[1] or len(fr[0]) <= len(fr[1]))) else 1
        nxt = []
        for root in fr[s]:
            n += 1
            if n > cap: return None, n
            for (al, a, b, sd, other) in helpers(root[0], root[1], B0, A):
                if other in par:
                    if side[other] != s:
                        # join
                        def path(x):
                            p = []
                            while par[x] is not None:
                                x, h = par[x]; p.append(h)
                            return p
                        p1 = path(root); p2 = path(other)
                        ch = (p1[::-1] + [(al, a, b)] + p2) if s == 0 else (p2[::-1] + [(al, a, b)] + p1)
                        return ch, n
                    continue
                par[other] = (root, (al, a, b)); side[other] = s
                nxt.append(other)
        fr[s] = nxt
    return None, -n   # component exhausted

def main():
    J = int(sys.argv[1]); VMAX = int(sys.argv[2])
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 400
    outp = sys.argv[4] if len(sys.argv) > 4 else None
    r0 = [r for r in range(1, 18, 2) if (pow(2, J, 9) * r) % 9 == 2][0]
    closed = []; openl = []
    level = [r0]
    t0 = time.time()
    for V in range(0, VMAX+1):
        nxt = []; nc = 0; exh = 0
        for r in level:
            ch, n = close(J, r, V, cap)
            if ch is not None:
                closed.append({"r": r, "V": V, "chain": ch}); nc += 1
            else:
                if n < 0: exh += 1
                nxt.append(r); nxt.append(r + 18 * (1 << V))
        print(f"J={J} V={V} classes={len(level)} closed={nc} open={len(level)-nc} (exhausted {exh}) total_closed={len(closed)} t={time.time()-t0:.0f}s", flush=True)
        if V == VMAX: openl = [r for r in level if not any(c["r"] == r and c["V"] == V for c in closed)]
        level = nxt
        if not level: break
        if outp:
            json.dump({"J": J, "closed": closed, "open_next": level, "V_next": V+1}, open(outp, "w"))
    print("DONE" if not level else f"OPEN {len(level)//2} classes at V={VMAX}")
if __name__ == '__main__': main()

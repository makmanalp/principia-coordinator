import sys
sys.path.insert(0,'.')
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def val(f, X):
    c, delta, d = f
    num = 3**c * X
    return num * 2**delta - d if delta >= 0 else num // 2**(-delta) - d
def orbit(x, n):
    o = {}
    for i in range(n + 1):
        o.setdefault(x, i); x = T(x)
    return o
def meet(x, y, n):
    ox, oy = orbit(x, n), orbit(y, n)
    best = None
    for v, i in ox.items():
        if v in oy:
            if best is None or i + oy[v] < best[0] + best[1]: best = (i, oy[v], v)
    return best
names = {}
def show(pairs, need9):
    for (na, fa, ua), (nb, fb, ub) in pairs:
        res = set()
        for N in (70, 81, 200, 812):
            for m in (1, 2, 5, 7, 11, 64, 1001, 3**30 + 4):
                X = 2**N * m
                if need9 is not None and X % 9 != need9: continue
                a = val(fa, X); b = val(fb, X)
                a = 9 * a - 1 if ua else a; b = 9 * b - 1 if ub else b
                r = meet(a, b, 66)
                res.add(None if r is None else (r[0], r[1]))
                if r:
                    # express meeting value as 3^p 2^q X - r form
                    pass
        print("  T^i(%s%s) = T^j(%s%s): (i,j) in %s" % ("9*" if ua else "", na + ("-1" if ua else ""), "9*" if ub else "", nb + ("-1" if ub else ""), sorted(res, key=str)))
B = ("B", (0, 0, 12)); H1 = ("H1", (2, 0, 44)); H2 = ("H2", (0, 3, 76))
C3 = ("C3", (4, -2, 206)); C2 = ("C2", (9, -9, 53)); C1 = ("C1", (2, 2, 53))
G = ("G", (2, -1, 53)); A1 = ("A1", (2, -3, 44)); A2 = ("A2", (4, -6, 44)); A3 = ("A3", (10, -12, 44))
lo = lambda h: (h[0], h[1], False); up = lambda h: (h[0], h[1], True)
print("B <= H1, H2  (X = 4 mod 9)")
show([(lo(H1), lo(B)), (up(H1), lo(H2)), (up(H2), up(B))], 4)
print("C3 <= A2, A1, G (all X)")
show([(lo(C3), lo(A2)), (up(A2), up(A1)), (lo(A1), lo(G)), (up(G), up(C3))], None)
print("C2 <= A3, H1, C1 (all X)")
show([(lo(C2), lo(A3)), (up(A3), up(H1)), (lo(H1), lo(C1)), (up(C1), up(C2))], None)

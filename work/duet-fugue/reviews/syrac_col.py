"""Columns h_k(y) of the Syracuse law (Tao model) for plus at y=1,5,17,7 and for the mirror (offsets negated: h'_k(y) = h_k(-y mod 3^k)). Floats, own script."""
import sys
def law(n):
    M = 3 ** n; o = 2 * 3 ** (n - 1)
    pa = [(r, 2.0 ** (o - r) / (2.0 ** o - 1)) for r in range(1, o + 1)]
    inv2 = pow(2, -1, M)
    powinv = {r: pow(inv2, r, M) for r, _ in pa}
    dist = {0: 1.0}
    for k in range(1, n + 1):
        new = {}
        for s, p in dist.items():
            base = (3 * s + 1) % M
            for r, q in pa:
                v = base * powinv[r] % M
                new[v] = new.get(v, 0.0) + p * q
        dist = new
    return dist, M
for n in range(1, int(sys.argv[1]) + 1):
    d, M = law(n)
    h = lambda y: M * d.get(y % M, 0.0)
    print(f'k={n}: plus h(1)={h(1):.4f} h(5)={h(5):.4f} h(17)={h(17):.4f} h(7)={h(7):.4f} | mirror h(-1)={h(-1):.4f} h(-5)={h(-5):.4f} h(-17)={h(-17):.4f} h(-7)={h(-7):.4f}', flush=True)

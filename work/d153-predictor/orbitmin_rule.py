"""Orbit-minimum (terminal) rule for the predictor harness. Dingus153, 20 Dec 2026.

g(x) = table(first-drop chain of x), where D(x) is the first orbit point below x and the table on
[1, V) is brute force (the "verified range"). No oracle call. Params: v (V = 2^v, default 10),
c (per-link deadline: a link y must drop within c*bitlen(y) steps, else unresolved = 0; c = 0: none).
"""
NAME = "orbitmin"


def _small_label(x0: int, T, cap: int = 10**6) -> int:
    seen = set()
    x = x0
    for _ in range(cap):
        if x == 1:
            return 1
        if x in seen:
            return 0
        seen.add(x)
        x = T(x)
    return 0


def table(ctx) -> bytearray:
    N = ctx.N
    d = ctx.d
    v = int(ctx.params.get("v", 10))
    c = float(ctx.params.get("c", 0))
    V = min(1 << v, N)
    g = bytearray(N)
    for x in range(1, V):
        g[x] = _small_label(x, ctx.T)
    for x in range(V, N):
        lim = int(c * x.bit_length()) if c > 0 else 100000
        y = x
        ok = 0
        for _ in range(lim):
            y = (y >> 1) if not (y & 1) else ((3 * y + d) >> 1)
            if y < x:
                ok = g[y]
                break
        g[x] = ok
    return g

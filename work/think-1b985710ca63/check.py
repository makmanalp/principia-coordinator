#!/usr/bin/env python3 -I
"""Exact replay for think-1b985710ca63 (stdlib, exact integers).

1. Affine replay of the four fixed-clock contacts of Row314Ray40ThreeGates.chain
   (valid for every t): caller.lower@30 = h1.lower@41, h1.upper@41 = h2.lower@54,
   h2.upper@54 = h3.lower@56, h3.upper@56 = caller.upper@30.
2. Residues mod 576 and mod 9 of caller and helpers.
3. Toy model of the off-basin component lemma: on a finite window, build the graph
   G_B (shortcut edges + comparison edges y ~ 9y-1 for y%9==1 with price(y) < B) with a
   union-find and check: whenever b ~ 9b-1 and b is not basin-covered, no vertex of the
   component of b is <= N.  (Sanity check of the lemma's logic, not evidence for anything.)
"""
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def endpoint(c, s, k):
    """T^k on the form c + s*t, requires 2^k | s; returns (const, slope)."""
    assert s % (1 << k) == 0
    for _ in range(k):
        if c % 2 == 0: c, s = c // 2, s // 2
        else: c, s = (3 * c + 1) // 2, 3 * s // 2
        # s stays an integer multiple of the remaining power of two
    return c, s

def upper(c, s): return 9 * c - 1, 9 * s

caller = (27023769890578, 21134460321792)
h1 = (18448226911970002, 14427791579676672)
h2 = (5597328698624379826, 4377498837804122112)
h3 = (201503833150477668274, 157589958160948396032)

contacts = [
    ("caller.lower@30 = h1.lower@41", endpoint(*caller, 30), endpoint(*h1, 41)),
    ("h1.upper@41 = h2.lower@54", endpoint(*upper(*h1), 41), endpoint(*h2, 54)),
    ("h2.upper@54 = h3.lower@56", endpoint(*upper(*h2), 54), endpoint(*h3, 56)),
    ("h3.upper@56 = caller.upper@30", endpoint(*upper(*h3), 56), endpoint(*upper(*caller), 30)),
]
ok = True
for name, a, b in contacts:
    print(name, a == b, a)
    ok &= (a == b)
for name, f in (("caller", caller), ("h1", h1), ("h2", h2), ("h3", h3)):
    print(name, "const%576 =", f[0] % 576, "slope%576 =", f[1] % 576,
          "const%9 =", f[0] % 9, "slope%9 =", f[1] % 9, "ratio to caller slope =", f[1] / caller[1])

# --- toy model of the component lemma -------------------------------------
def toy(limit, price, budget, N):
    parent = {}
    def find(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    def union(x, y): parent[find(x)] = find(y)
    for n in range(1, limit):
        union(n, T(n))
        if n % 9 == 1 and price(n) < budget: union(n, 9 * n - 1)
    low = {}
    for x in list(parent):
        r = find(x); low[r] = min(low.get(r, x), x)
    bad = joined = 0
    for b in range(82, limit // 9, 576):
        rb, ru = find(b), find(9 * b - 1)
        covered = low[rb] <= N and low[ru] <= N
        if rb == ru and not covered:
            joined += 1
            if low[rb] <= N: bad += 1
    return joined, bad
# the map T has other cycles only on non-positive integers; on a positive window everything
# reaches 1, so with N >= 1 "joined and not covered" must be empty; with N = 0 (empty basin,
# the analogue of previous b < intervalCost) joined callers exist and the lemma is vacuous.
for N in (1, 0):
    j, bad = toy(200000, lambda y: 7 * y, 10**6, N)
    print("toy N=%d: joined-and-uncovered callers %d, of which with a vertex <= N: %d" % (N, j, bad))
    ok &= (bad == 0)
print("ALL OK" if ok else "FAILED")

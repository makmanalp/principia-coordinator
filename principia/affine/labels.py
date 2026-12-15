"""Labels and the helper component graph.

Every helper f = X + Y t contributes two *labels* (vertices): the normal forms T(f) and T(9f - 1), joined by an edge
(the helper).  The buyer contributes T(B) and T(9B - 1), which must lie in different components at depth 0.
Components are numbered: 0 = component of T(B) (label 0), 1 = component of T(9B - 1) (its first label), the rest in
order; labels sorted by (component, not-an-arm, k, const), so components are contiguous.  This is the input of the
forest engine.  Own code (Cannoli4), ported from work/sieve2k-pool/lib.py (Dingus33).
"""
from __future__ import annotations

from .forms import T


class Labels:
    def __init__(self, L, ncomp, index, edges):
        self.L = L              # list of (const, k, comp)
        self.ncomp = ncomp
        self.index = index      # (const, k) -> label index
        self.edges = edges      # list of (label u, label v, (X, Y)) helper edges
        self.R1 = next(i for i, x in enumerate(L) if x[2] == 1)

    def __len__(self):
        return len(self.L)

    def write(self, path):
        """forest input: 'NV NC' then 'a k c' per label."""
        with open(path, "w", newline="\n") as f:
            f.write("%d %d\n" % (len(self.L), self.ncomp))
            f.writelines("%d %d %d\n" % x for x in self.L)

    def adjacency(self):
        adj = {}
        for u, v, h in self.edges:
            adj.setdefault(u, []).append((v, h))
            adj.setdefault(v, []).append((u, h))
        return adj


def build(A, S, helpers):
    """helpers: iterable of (X, Y).  Returns Labels, or None when the arms are already joined at depth 0."""
    r0, r1 = T(A, S), T(9 * A - 1, 9 * S)
    par = {r0: r0, r1: r1}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    pairs = []
    for X, Y in helpers:
        a, b = T(X, Y), T(9 * X - 1, 9 * Y)
        pairs.append((a, b, (X, Y)))
        par.setdefault(a, a)
        par.setdefault(b, b)
        ra, rb = find(a), find(b)
        if ra != rb:
            par[ra] = rb
    if find(r0) == find(r1):
        return None
    comp = {find(r0): 0, find(r1): 1}
    for x in par:
        r = find(x)
        if r not in comp:
            comp[r] = len(comp)
    rest = sorted((comp[find(x)], x != r0 and x != r1, x[1], x[0]) for x in par)
    L = [(a, k, c) for c, _, k, a in rest]
    index = {(a, k): i for i, (a, k, c) in enumerate(L)}
    assert L[0][:2] == r0
    lab = Labels(L, len(comp), index, [(index[a], index[b], h) for a, b, h in pairs])
    assert L[lab.R1][:2] == r1
    return lab


def read_labels(path):
    """(L, ncomp) from a label file."""
    with open(path) as f:
        nv, nc = map(int, f.readline().split())
        L = [tuple(map(int, f.readline().split())) for _ in range(nv)]
    return L, nc

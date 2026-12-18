"""Checks on a forest certificate, independent of the engine.

* `replay`: plain-integer replay (no C, no label file).  Rebuilds the labels from the helpers, then for every leaf
  "L res d" with hops "C u v": the chain runs T(B) -> ... -> T(9B-1); every "same component" step is replaced by an explicit
  path of helpers in a BFS tree; every hop gives equal forms after d steps on the class; and on actual integers
  t = res + 2^d s (s in SAMPLES) the orbits of B, 9B-1, of each used helper f and 9f-1 pass through their vertex values
  and the two values of each hop meet d steps later.  Returns the used helpers with receipts.
* `tiling`: leaves pairwise disjoint and covering all t (mass exactly 1) or tiling every class of a class list.
* `rd_curve`: R_d (non-leaf nodes visited at depth d, inside the domain) and leaves per depth, from the leaves alone.
* `manifest`: sha256 of every output file plus the parameters, as JSON.
Own code (Cannoli4), ported from work/sieve2k-pool/{replay,summ}.py (Dingus33).
"""
from __future__ import annotations

import hashlib
import json
import os
from fractions import Fraction

from .forms import T, iterate, sc, v2
from .labels import build

SAMPLES = (0, 1, 2, 12345)


class ReplayError(AssertionError):
    pass


def _check(cond, *msg):
    if not cond:
        raise ReplayError(*msg)


def replay(A, S, helpers, leaves, wits):
    """helpers: {(X, Y): (cls, receipt)} (already price-checked); leaves [(res, d)], wits [[(u, v)]].
    Returns (used {(X, Y): (cls, receipt)}, stats dict).  Raises ReplayError on any failure."""
    lab = build(A, S, list(helpers))
    _check(lab is not None, "arms joined at depth 0")
    L, idx, R1 = lab.L, lab.index, lab.R1
    _check(L[0][:2] == T(A, S) and L[R1][:2] == T(9 * A - 1, 9 * S), "arm labels")
    adj = lab.adjacency()
    parent, roots = {}, {}

    def tree(root):
        if root in parent:
            return
        parent[root] = None
        q = [root]
        for x in q:
            for y, h in adj.get(x, []):
                if y not in parent:
                    parent[y] = (x, h)
                    q.append(y)

    def path(u, v):
        c = L[u][2]
        _check(L[v][2] == c, "labels not in one helper component", u, v)
        r = roots.setdefault(c, u)
        tree(r)

        def up(x):
            out = []
            while parent[x] is not None:
                out.append((x, parent[x][1]))
                x = parent[x][0]
            _check(x == r, "tree root")
            return out
        pu, pv = up(u), up(v)
        while pu and pv and pu[-1] == pv[-1]:
            pu.pop()
            pv.pop()
        return [h for x, h in pu] + [h for x, h in pv]

    used, nhop, maxchain = {}, 0, 0
    for (res, d), ch in zip(leaves, wits):
        _check(0 <= res < 1 << d and ch, "leaf shape", res, d)
        nhop += len(ch)
        maxchain = max(maxchain, len(ch))
        cur, hs = 0, []
        for u, v in ch:
            hs += path(cur, u)
            _check(iterate(L[u][0], L[u][1], res, d) == iterate(L[v][0], L[v][1], res, d), "hop forms differ", res, d, u, v)
            for s in SAMPLES:
                t = res + (s << d)
                x, y = L[u][0] + 3 ** L[u][1] * t, L[v][0] + 3 ** L[v][1] * t
                for _ in range(d):
                    x, y = sc(x), sc(y)
                _check(x == y, "hop orbits differ", res, d, u, v, s)
            cur = v
        hs += path(cur, R1)
        for h in hs:
            if h in used:
                continue
            used[h] = helpers[h]
            X, Y = h
            for s in SAMPLES + (res, res + (1 << d)):
                for c0, c1 in ((X, Y), (9 * X - 1, 9 * Y)):
                    n = c0 + c1 * s
                    for _ in range(v2(c1)):
                        n = sc(n)
                    a, k = T(c0, c1)
                    _check(n == a + 3 ** k * s and (a, k) in idx, "helper orbit", h)
        for s in SAMPLES:
            t = res + (s << d)
            for c0, c1, li in ((A, S, 0), (9 * A - 1, 9 * S, R1)):
                n = c0 + c1 * t
                for _ in range(v2(c1)):
                    n = sc(n)
                _check(n == L[li][0] + 3 ** L[li][1] * t, "arm orbit", res, d)
    return used, {"leaves": len(leaves), "hops": nhop, "longest_chain": maxchain, "helpers_used": len(used)}


def tiling(leaves, classes=None):
    """leaves pairwise disjoint; they tile all t (classes None) or every class.  Returns a one-line description."""
    dd = sorted(set(d for r, d in leaves))
    seen = {e: set() for e in dd}
    for r, d in sorted(leaves, key=lambda z: z[1]):
        for e in dd:
            if e > d:
                break
            _check(r % (1 << e) not in seen[e], "leaves overlap", r, d)
        seen[d].add(r)
    if classes is None:
        _check(sum(Fraction(1, 1 << d) for r, d in leaves) == 1, "leaf mass is not 1")
        return "leaf masses sum to exactly 1"
    for r, b in classes:
        if any(d <= b and (r - rr) % (1 << d) == 0 for rr, d in leaves):
            continue
        _check(sum(Fraction(1, 1 << (d - b)) for rr, d in leaves if d > b and (rr - r) % (1 << b) == 0) == 1,
               "class not tiled", r, b)
    return "every one of the %d classes is tiled by leaves" % len(classes)


def rd_curve(leaves, classes=None, upto=None):
    """[(d, R_d, leaves_at_d)] for d = 0..max depth: R_d = nodes at depth d meeting the domain minus those inside a
    leaf of depth <= d (i.e. the non-leaf nodes a full DFS visits)."""
    hist = {}
    for _, d in leaves:
        hist[d] = hist.get(d, 0) + 1
    D = upto if upto is not None else max(hist)
    rows = []
    for d in range(D + 1):
        if classes is None:
            dom = 1 << d
        else:
            dom = sum(1 << (d - b) for r, b in classes if b <= d) + len({r % (1 << d) for r, b in classes if b > d})
        cov = sum(n << (d - e) for e, n in hist.items() if e <= d)
        rows.append((d, dom - cov, hist.get(d, 0)))
    return rows


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for blk in iter(lambda: f.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def manifest(outdir, params=None, files=None):
    """{'params': ..., 'files': {name: sha256}} for the files of an output folder (all but manifest.json)."""
    names = files or sorted(n for n in os.listdir(outdir) if n != "manifest.json" and os.path.isfile(os.path.join(outdir, n)))
    return {"params": params or {}, "files": {n: sha256_file(os.path.join(outdir, n)) for n in names}}


def write_manifest(outdir, params=None):
    m = manifest(outdir, params)
    with open(os.path.join(outdir, "manifest.json"), "w", newline="\n") as f:
        json.dump(m, f, indent=1, sort_keys=True)
        f.write("\n")
    return m


def read_leaves(path):
    with open(path) as fh:
        return [tuple(map(int, l.split())) for l in fh if l.strip() and not l.startswith("#")]


def read_wit(path):
    leaves, wits = [], []
    with open(path) as fh:
        for line in fh:
            w = line.split()
            if w[0] == "L":
                leaves.append((int(w[1]), int(w[2])))
                wits.append([])
            else:
                wits[-1].append((int(w[1]), int(w[2])))
    return leaves, wits


def read_classes(path):
    """class file lines 'residue bits' ('#' comments)."""
    out = []
    with open(path) as fh:
        for l in fh:
            if l.startswith("#") or not l.strip():
                continue
            r, b = map(int, l.split()[:2])
            out.append((r, b))
    return out

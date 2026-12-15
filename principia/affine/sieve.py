"""Sieved forests: grow the forest only inside a hull, tile the rest of Z_2 with off leaves.

A *hull* is a finite union of 2-adic cylinders t = r mod 2^b that is ASSUMED to contain the live set (for example the
t whose gate is Shield).  The forest is grown only inside hull cylinders; a node disjoint from the hull is an *off
leaf* and is never descended.  Chain leaves plus off leaves tile Z_2: checked with an exact Kraft sum (integer
scaling: sum of 2^(D-d) = 2^D) and a no-overlap (prefix-free) check, and no off leaf meets a hull cylinder (residue
check).  What the package then proves: every t in the hull lies in a chain leaf.  That this covers the live set is the
hull-soundness premise, recorded in the manifest as "hull soundness: assumed, source: ...", never checked here.

Hull sources (config `[hull]`): `file = "hull.txt"` ('residue bits' lines) or a residue predicate
`predicate = "residues"` (built in: `bits`, `keep = [...]`) or `"module:attr"` called as pred(r, bits, **params) for
every r < 2^bits.  `source = "..."` says where the soundness claim comes from.

Idea from DreamingOfClouds, collatz-ray40-witness (k20-sieved, sieve/: hull superset, off-hull pruning, Kraft check),
read as specification only; own code (Cannoli5).
"""
from __future__ import annotations

import importlib
from fractions import Fraction

from .checks import _check

MAX_PRED_BITS = 24


def normalize(hull):
    """canonical form of a union of cylinders: dedupe, merge sibling pairs into their parent, drop cylinders inside
    another one.  The result is pairwise disjoint (prefix-free), sorted by (depth, residue), and the same set of t."""
    by = {}
    for r, b in hull:
        by.setdefault(b, set()).add(r % (1 << b))
    for b in range(max(by, default=0), 0, -1):          # merge siblings bottom-up
        rs, half = by.get(b, set()), 1 << (b - 1)
        for r in sorted(rs):
            if r < half and r + half in rs:
                rs.discard(r)
                rs.discard(r + half)
                by.setdefault(b - 1, set()).add(r)
    out, have = [], {}
    for b in sorted(by):
        for r in sorted(by[b]):
            if any(r % (1 << e) in have[e] for e in have):
                continue
            have.setdefault(b, set()).add(r)
            out.append((r, b))
    return out


def off_leaves(hull):
    """the off leaves for a normalized hull: maximal cylinders disjoint from it (siblings off the hull's prefix trie)."""
    if not hull:
        return [(0, 0)]
    pre = set()
    for r, b in hull:
        for e in range(b):
            pre.add((r % (1 << e), e))
    full = set(hull)
    out = []
    for r, e in pre:
        for bit in (0, 1):
            c = (r | (bit << e), e + 1)
            if c not in pre and c not in full:
                out.append(c)
    return sorted(out, key=lambda x: (x[1], x[0]))


def domain(hull):
    """the hull as a class list (normalized), e.g. for checks.rd_curve."""
    return normalize(hull)


def clip(leaves, wits, hull):
    """forest leaves grown inside the hull, clipped to it: a leaf shallower than a hull cylinder it meets is replaced by
    that cylinder (same chain; equal forms stay equal deeper).  Returns (leaves, wits) in input order."""
    deep = {}
    for r, b in hull:
        deep.setdefault(b, []).append(r)
    out_l, out_w = [], []
    for (r, d), ch in zip(leaves, wits if wits is not None else [None] * len(leaves)):
        inside = any((r - h) % (1 << b) == 0 for b, hs in deep.items() if b <= d for h in hs)
        pieces = [] if inside else sorted((h, b) for b, hs in deep.items() if b > d for h in hs
                                          if (h - r) % (1 << d) == 0)
        for leaf in pieces or [(r, d)]:
            out_l.append(leaf)
            out_w.append(ch)
    return out_l, out_w


def meets(a, b):
    (r, d), (s, e) = a, b
    return (r - s) % (1 << min(d, e)) == 0


def kraft(leaves):
    """exact Kraft sum of cylinders (r, d) as a Fraction, by integer scaling."""
    if not leaves:
        return Fraction(0)
    D = max(d for r, d in leaves)
    return Fraction(sum(1 << (D - d) for r, d in leaves), 1 << D)


def prefix_free(leaves):
    """no cylinder contains or equals another: raises ReplayError naming an overlapping pair."""
    by = {}
    for r, d in leaves:
        by.setdefault(d, set())
        _check(r not in by[d], "cylinders overlap (duplicate)", r, d)
        by[d].add(r)
    depths = sorted(by)
    for r, d in leaves:
        for e in depths:
            if e >= d:
                break
            _check(r % (1 << e) not in by[e], "cylinders overlap", (r, d), (r % (1 << e), e))


def off_disjoint(off, hull):
    """no off leaf meets a hull cylinder (residue check through prefix sets)."""
    hb = {}
    for h, b in hull:
        hb.setdefault(b, set()).add(h)
    below = {}                                   # depth d -> {h mod 2^d : hull cylinders deeper than d}
    for r, d in off:
        for b, hs in hb.items():
            if b <= d:
                _check(r % (1 << b) not in hs, "off leaf inside a hull cylinder", (r, d))
        if d not in below:
            below[d] = {h % (1 << d) for b, hs in hb.items() if b > d for h in hs}
        _check(r not in below[d], "off leaf meets a hull cylinder", (r, d))


def off_disjoint_brute(off, hull):
    """independent quadratic version of off_disjoint (tests, small packages)."""
    for o in off:
        for h in hull:
            _check(not meets(o, h), "off leaf meets a hull cylinder", o, h)


def check_sieved(chain, off, hull):
    """chain + off leaves tile Z_2 (prefix-free, Kraft sum exactly 1), no off leaf meets the hull, and the hull is
    covered by chain leaves.  Returns a one-line description."""
    _check(hull, "empty hull")
    off_disjoint(off, hull)
    if len(off) * len(hull) <= 4_000_000:
        off_disjoint_brute(off, hull)
    allc = list(chain) + list(off)
    prefix_free(allc)
    k = kraft(allc)
    _check(k == 1, "Kraft sum of chain + off leaves is %s, not 1" % k)
    return "chain %d + off %d leaves tile Z_2 (Kraft sum exactly 1, prefix-free); no off leaf meets the %d hull " \
           "cylinders (hull mass %s)" % (len(chain), len(off), len(hull), kraft(normalize(hull)))


# ---------------------------------------------------------------- hull sources

def pred_residues(r, bits, keep=(), **_):
    return r % (1 << bits) in set(keep)


PREDICATES = {"residues": pred_residues}


def from_predicate(pred, bits, params=None):
    if not 0 <= bits <= MAX_PRED_BITS:
        raise ValueError("predicate hull: bits must be in 0..%d" % MAX_PRED_BITS)
    params = params or {}
    if isinstance(pred, str):
        if pred in PREDICATES:
            pred = PREDICATES[pred]
        elif ":" in pred:
            mod, attr = pred.split(":", 1)
            pred = getattr(importlib.import_module(mod), attr)
        else:
            raise KeyError("unknown hull predicate %r (known: %s, or module:attr)" % (pred, ", ".join(PREDICATES)))
    return [(r, bits) for r in range(1 << bits) if pred(r, bits, **params)]


def load(spec, path=lambda p: p):
    """(normalized hull, meta) from a config's [hull] table.  meta goes into the manifest."""
    from .checks import read_classes
    spec = dict(spec)
    src = spec.pop("source", "") or "unstated"
    if "file" in spec:
        hull = read_classes(path(spec.pop("file")))
        how = "file"
    elif "predicate" in spec:
        pred = spec.pop("predicate")
        bits = int(spec.pop("bits"))
        hull = from_predicate(pred, bits, spec)
        how = "predicate %s, bits %d, params %s" % (pred, bits, spec)
    else:
        raise ValueError("[hull] needs 'file' or 'predicate'")
    for r, b in hull:
        if b < 0 or not 0 <= r < 1 << b:
            raise ValueError("hull row %d %d is not a residue mod 2^%d" % (r, b, b))
    hull = normalize(hull)
    meta = {"soundness": "assumed", "source": src, "built_from": how,
            "statement": "hull soundness: assumed, source: %s" % src,
            "cylinders": len(hull), "mass": str(kraft(hull))}
    return hull, meta


def write_pairs(path, rows, header=""):
    with open(path, "w", newline="\n") as f:
        if header:
            f.write("# %s\n" % header)
        f.writelines("%d %d\n" % x for x in rows)

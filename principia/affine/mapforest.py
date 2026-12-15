"""Forests of residue classes for any periodically linear map (`[map]` + `[grammar]` configs).

A node is a class n = r mod M (n = r + M t, t >= 0).  Along the class a step is *forced* while its branch is the same
for every t (maps.forced_orbit); a node is a leaf when a closing rule holds, else it is split by a prime p | m into
p classes mod M p.  Closing grammars (the same shape as work/control-divergent/ctl.py, Dingus47):

  desc   one form: some forced image T^i(n) = X + Y t has slope Y < M                       (stopping-time tree)
  merge  pair (n, n+1): forced images coincide as forms, T^i(n) = T^j(n+1)
  relay  merge, or images U = T^i(n), V = T^j(n+1) of equal slope Y with 1 <= |U-V| <= C and Y*Fd < Fn*M

Config:
    name = "c35"
    [map]       preset = "3x+d" ; d = 5            (see maps.py)
    [grammar]   name = "relay" ; levels = 12 ; C = 8 ; F = "1/1" ; node_cap = 3000000

Output folder: leaves.tsv (r, M, type, i, j, X, Y, diff), open.tsv (r M), runaway.tsv, rd.tsv, manifest.json
(params carry kind = "mapforest", the explicit map, the grammar and the result).  `verify` is the independent check:
exact integer replay of every leaf identity at integer points (negative t included) and by symbolic forced orbits,
the closing condition, and exact tiling (leaves + open + runaway cylinders tile Z with total measure 1).
Own code (Sorbet47); the leaf file format equals ctl.py's, so leaves sha256 can be compared directly.
"""
from __future__ import annotations

import os
from fractions import Fraction
from math import gcd

from . import checks, maps

GRAMMARS = ("desc", "merge", "relay")
HEADER = "r\tM\ttype\ti\tj\tX\tY\tdiff\n"


def parse_F(s):
    try:
        n, d = (int(x) for x in str(s).split("/"))
    except ValueError:
        raise maps.MapError("grammar: F must look like '1/1'")
    if n < 1 or d < 1:
        raise maps.MapError("grammar: F must be positive")
    return n, d


def test_node(mp, grammar, r, M, Fn, Fd, C):
    """-> (status LEAF|RUN|OPEN, info, orbits)."""
    o1, run1 = maps.forced_orbit(mp, r, M)
    if grammar == "desc":
        for i in range(1, len(o1)):
            if o1[i][1] < M:
                return "LEAF", ("desc", i, 0, o1[i][0], o1[i][1], 0), (o1,)
        return ("RUN" if run1 else "OPEN"), None, (o1,)
    o2, run2 = maps.forced_orbit(mp, r + 1, M)
    pos = {}
    for j, f in enumerate(o2):
        pos.setdefault(f, j)
    for i, f in enumerate(o1):
        if f in pos:
            return "LEAF", ("merge", i, pos[f], f[0], f[1], 0), (o1, o2)
    if grammar == "relay":
        byslope = {}
        for j, (X, Y) in enumerate(o2):
            byslope.setdefault(Y, []).append((X, j))
        best = None
        for i, (X, Y) in enumerate(o1):
            if Y * Fd >= Fn * M or Y not in byslope:
                continue
            for X2, j in byslope[Y]:
                d = X2 - X
                if 1 <= abs(d) <= C and (i, j) != (0, 0):
                    key = (Y, abs(d), i + j)
                    if best is None or key < best[0]:
                        best = (key, ("relay", i, j, X, Y, d))
        if best:
            return "LEAF", best[1], (o1, o2)
    return ("RUN" if (run1 or run2) else "OPEN"), None, (o1, o2)


def split_prime(mp, orbits):
    """least prime needed by the arm with the shorter forced orbit (ties: first arm)."""
    for orb in sorted(orbits, key=len):
        X, Y = orb[-1]
        g = gcd(Y, mp.m)
        for p in mp.primes:
            if (mp.m // g) % p == 0:
                return p
    raise AssertionError("no split prime")


def grow(mp, grammar, levels, Fn=1, Fd=1, C=1, node_cap=3_000_000, log=None):
    """breadth first.  -> leaves {(r, M): info}, opens [(r, M)], runs [(r, M)], rows [(depth, nodes, leaves)]."""
    frontier = [(0, 1)]
    leaves, runs, rows = {}, [], []
    nodes = 0
    for lev in range(levels + 1):
        nxt = []
        nl = 0
        for (r, M) in frontier:
            nodes += 1
            st, info, orbs = test_node(mp, grammar, r, M, Fn, Fd, C)
            if st == "LEAF":
                leaves[(r, M)] = info
                nl += 1
            elif st == "RUN":
                runs.append((r, M))
            else:
                p = split_prime(mp, orbs)
                if lev < levels:
                    nxt.extend((r + M * k, M * p) for k in range(p))
                else:
                    nxt.append((r, M))
        rows.append((lev, len(frontier), nl))
        if log:
            log("depth %2d  nodes %8d  new leaves %7d" % (lev, len(frontier), nl))
        if lev == levels or not nxt:
            frontier = nxt
            break
        if nodes + len(nxt) > node_cap:
            if log:
                log("node cap reached, stopping at depth %d" % lev)
            frontier = nxt
            break
        frontier = nxt
    return leaves, frontier, runs, rows


def leaves_text(leaves):
    out = [HEADER]
    for (r, M) in sorted(leaves, key=lambda k: (k[1], k[0])):
        out.append("%d\t%d\t%s\t%d\t%d\t%d\t%d\t%d\n" % ((r, M) + leaves[(r, M)]))
    return "".join(out)


def pairs_text(xs, head):
    return head + "".join("%d %d\n" % x for x in sorted(xs, key=lambda k: (k[1], k[0])))


def omega(M, primes):
    k = 0
    for p in primes:
        while M % p == 0:
            M //= p
            k += 1
    return k


def run_rows(rows):
    return [(d, n, l, n - l) for d, n, l in rows]


def write_rd(path, rows):
    with open(path, "w", newline="\n") as f:
        f.write("# depth\tnodes\tleaves\tR_d (non-leaf nodes)\n")
        f.writelines("%d\t%d\t%d\t%d\n" % r for r in run_rows(rows))


# ---------------------------------------------------------------- config
def load_config(d):
    """d: parsed config dict -> (name, Map, grammar dict normalised)."""
    g = dict(d.get("grammar") or {})
    name = g.get("name", "desc")
    if name not in GRAMMARS:
        raise maps.MapError("grammar: name must be one of %s" % ", ".join(GRAMMARS))
    g = {"name": name, "levels": int(g.get("levels", 12)), "F": str(g.get("F", "1/1")), "C": int(g.get("C", 1)),
         "node_cap": int(g.get("node_cap", 3_000_000))}
    parse_F(g["F"])
    if g["levels"] < 0 or g["C"] < 1:
        raise maps.MapError("grammar: levels >= 0, C >= 1")
    mp = maps.from_config(d.get("map"))
    return str(d.get("name", "map")), mp, g


def run(d, outdir, log=print):
    name, mp, g = load_config(d)
    Fn, Fd = parse_F(g["F"])
    log("map %s (modulus %d), grammar %s, levels %d" % (mp.name, mp.m, g["name"], g["levels"]))
    leaves, opens, runs, rows = grow(mp, g["name"], g["levels"], Fn, Fd, g["C"], g["node_cap"], log)
    os.makedirs(outdir, exist_ok=True)
    P = lambda n: os.path.join(outdir, n)                                   # noqa: E731
    with open(P("leaves.tsv"), "w", newline="\n") as f:
        f.write(leaves_text(leaves))
    with open(P("open.tsv"), "w", newline="\n") as f:
        f.write(pairs_text(opens, "# open cylinders: r M\n"))
    with open(P("runaway.tsv"), "w", newline="\n") as f:
        f.write(pairs_text(runs, "# runaway cylinders (forced for ever, no digit consumed): r M\n"))
    write_rd(P("rd.tsv"), rows)
    summary = {"leaves": len(leaves), "open": len(opens), "runaway": len(runs),
               "leaves_sha256": checks.sha256_file(P("leaves.tsv"))}
    summary["verify"] = verify_files(outdir, mp, g, log)
    checks.write_manifest(outdir, {"kind": "mapforest", "name": name, "map": mp.spec(), "grammar": g, "result": summary})
    log("leaves %d, open %d, runaway %d; sha256 %s" % (len(leaves), len(opens), len(runs), summary["leaves_sha256"]))
    return summary


# ---------------------------------------------------------------- verification
class VerifyError(AssertionError):
    def __init__(self, stage, msg):
        super().__init__("[%s] %s" % (stage, msg))
        self.stage = stage


def _fail(stage, cond, msg):
    if not cond:
        raise VerifyError(stage, msg)


def _read(path):
    with open(path, "rb") as f:
        raw = f.read()
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        raise VerifyError("parse", "non-ASCII bytes in %s" % os.path.basename(path))
    _fail("parse", "\r" not in text and (not text or text.endswith("\n")), "%s: bad line endings" % os.path.basename(path))
    return text.split("\n")[:-1]


def _num(tok, where):
    import re
    _fail("parse", re.fullmatch(r"(0|-?[1-9][0-9]*)", tok) is not None, "not a plain integer %r (%s)" % (tok[:30], where))
    return int(tok)


def parse_leaves(path):
    ls = _read(path)
    _fail("parse", ls and ls[0] == HEADER.rstrip("\n"), "leaves.tsv header")
    out = {}
    for n, l in enumerate(ls[1:], 2):
        w = l.split("\t")
        _fail("parse", len(w) == 8 and w[2] in GRAMMARS[1:] + ("desc",), "leaves.tsv:%d: bad line" % n)
        r, M, i, j, X, Y, d = (_num(w[k], "leaves.tsv:%d" % n) for k in (0, 1, 3, 4, 5, 6, 7))
        _fail("parse", M >= 1 and 0 <= r < M and i >= 0 and j >= 0 and Y >= 0, "leaves.tsv:%d: out of range" % n)
        _fail("parse", (r, M) not in out, "leaves.tsv:%d: duplicate cylinder" % n)
        out[(r, M)] = (w[2], i, j, X, Y, d)
    return out


def parse_cyl(path):
    out = []
    for n, l in enumerate(_read(path), 1):
        if not l or l.startswith("#"):
            continue
        w = l.split(" ")
        _fail("parse", len(w) == 2, "%s:%d: want 'r M'" % (os.path.basename(path), n))
        r, M = _num(w[0], path), _num(w[1], path)
        _fail("parse", M >= 1 and 0 <= r < M, "%s:%d: out of range" % (os.path.basename(path), n))
        out.append((r, M))
    return out


SAMPLE_T = (0, 1, 2, 3, 12345, -1, -2, -7, 10 ** 12 + 7)


def iterate(mp, x, k):
    for _ in range(k):
        x = mp.step(x)
    return x


def check_leaf(mp, g, r, M, rec, Fn, Fd):
    typ, i, j, X, Y, d = rec
    allowed = {"desc": ("desc",), "merge": ("merge",), "relay": ("merge", "relay")}[g["name"]]
    _fail("leaf", typ in allowed,
          "leaf %d mod %d: type %s not allowed by grammar %s" % (r, M, typ, g["name"]))
    o1, _ = maps.forced_orbit(mp, r, M)
    _fail("leaf", i < len(o1) and o1[i] == (X, Y), "leaf %d mod %d: forced image %d is not %d + %d t" % (r, M, i, X, Y))
    if typ == "desc":
        _fail("leaf", i >= 1 and j == 0 and d == 0 and Y < M, "leaf %d mod %d: desc condition" % (r, M))
    else:
        o2, _ = maps.forced_orbit(mp, r + 1, M)
        _fail("leaf", j < len(o2) and o2[j] == (X + d, Y), "leaf %d mod %d: forced image of n+1 differs" % (r, M))
        if typ == "merge":
            _fail("leaf", d == 0, "leaf %d mod %d: merge needs diff 0" % (r, M))
        else:
            _fail("leaf", 1 <= abs(d) <= g["C"] and Y * Fd < Fn * M and (i, j) != (0, 0),
                  "leaf %d mod %d: relay condition (C = %d, F = %s)" % (r, M, g["C"], g["F"]))
    for t in SAMPLE_T:                       # exact integers, no forcedness assumed
        n = r + M * t
        _fail("replay", iterate(mp, n, i) == X + Y * t, "leaf %d mod %d: T^%d(n) != X + Y t at t = %d" % (r, M, i, t))
        if typ != "desc":
            _fail("replay", iterate(mp, n + 1, j) == X + d + Y * t, "leaf %d mod %d: T^%d(n+1) at t = %d" % (r, M, j, t))


def tile(mp, cyls):
    """cyls tile Z exactly: recursive split by primes of m, exact measures.  Returns the total measure (Fraction 1)."""
    def rec(group, r, M):
        if not group:
            raise VerifyError("tiling", "class %d mod %d is not covered" % (r, M))
        for (rr, MM) in group:
            if MM == M:
                _fail("tiling", len(group) == 1, "cylinders overlap in class %d mod %d" % (r, M))
                return
        for p in mp.primes:
            if all(MM % (M * p) == 0 for _, MM in group):
                sub = {}
                for c in group:
                    sub.setdefault(c[0] % (M * p), []).append(c)
                for k in range(p):
                    q = r + M * k
                    rec(sub.get(q, []), q, M * p)
                return
        raise VerifyError("tiling", "cylinders in class %d mod %d cannot be split by a prime of the modulus" % (r, M))
    import sys
    old = sys.getrecursionlimit()
    sys.setrecursionlimit(max(old, 10000))
    try:
        rec(list(cyls), 0, 1)
    finally:
        sys.setrecursionlimit(old)
    return sum(Fraction(1, M) for _, M in cyls)


def verify_files(d, mp, g, log=None):
    """check the files of folder d against map mp and grammar g.  Raises VerifyError(stage, msg)."""
    Fn, Fd = parse_F(g["F"])
    P = lambda n: os.path.join(d, n)                                       # noqa: E731
    leaves = parse_leaves(P("leaves.tsv"))
    opens, runs = parse_cyl(P("open.tsv")), parse_cyl(P("runaway.tsv"))
    for (r, M), rec in leaves.items():
        check_leaf(mp, g, r, M, rec, Fn, Fd)
    allc = list(leaves) + opens + runs
    meas = tile(mp, allc)
    _fail("tiling", meas == 1, "total measure %s is not 1" % meas)
    # rd.tsv: leaves per depth (prime factors of M) must match the leaves, and nodes - leaves = R_d
    rd = []
    for l in _read(P("rd.tsv")):
        if l and not l.startswith("#"):
            w = l.split("\t")
            _fail("rd", len(w) == 4, "rd.tsv: bad line")
            rd.append(tuple(_num(x, "rd.tsv") for x in w))
    hist = {}
    for (r, M) in leaves:
        k = omega(M, mp.primes)
        hist[k] = hist.get(k, 0) + 1
    _fail("rd", all(dd == k and nn - ll == R and hist.get(dd, 0) == ll for k, (dd, nn, ll, R) in enumerate(rd)) and
          sum(hist.values()) == sum(x[2] for x in rd), "rd.tsv does not match the leaves")
    st = {"leaves": len(leaves), "open": len(opens), "runaway": len(runs), "tiling": "exact measure 1"}
    if log:
        log("VERIFY OK: %s" % st)
    return st


def check_package(d, log=None):
    """check-export for a mapforest package folder; raises ExportError-compatible VerifyError."""
    from . import export
    try:
        m = export.read_manifest(d)
    except export.ExportError as e:
        raise VerifyError(e.stage, str(e))
    params, files = m["params"], m["files"]
    _fail("manifest", params.get("kind") == "mapforest", "not a mapforest package")
    try:
        mp = maps.from_spec(params.get("map"))
    except maps.MapError as e:
        raise VerifyError("map", str(e))
    g = params.get("grammar")
    _fail("manifest", isinstance(g, dict) and set(g) == {"name", "levels", "F", "C", "node_cap"} and g["name"] in GRAMMARS,
          "bad grammar in manifest")
    _fail("manifest", type(g["levels"]) is int and type(g["C"]) is int and g["C"] >= 1, "bad grammar numbers")
    parse_F(g["F"])
    for n in ("leaves.tsv", "open.tsv", "runaway.tsv", "rd.tsv"):
        _fail("sha", n in files, "required file %s not listed in the manifest" % n)
    for n, h in sorted(files.items()):
        p = os.path.join(d, n)
        _fail("sha", os.path.isfile(p) and not os.path.islink(p), "listed file %s missing (or a link)" % n)
        _fail("sha", checks.sha256_file(p) == h, "sha256 mismatch for %s" % n)
    st = verify_files(d, mp, g, log)
    res = params.get("result") or {}
    _fail("result", res.get("leaves") == st["leaves"] and res.get("open") == st["open"] and
          res.get("runaway") == st["runaway"] and res.get("leaves_sha256") == files["leaves.tsv"],
          "manifest result disagrees with the files")
    return st

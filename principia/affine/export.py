"""Strict, data-only verifier for a forest package (ours or someone else's): `./p affine check-export DIR`.

Nothing in the package is executed or imported.  Steps, each with its own stage name in the error:

  manifest  manifest.json parses with integers only (no floats, NaN); file names are plain names
  sha       every listed file exists and matches its sha256; the required files are listed
  parse     every data file parses strictly: decimal integers only (no '+', '0x', '1.0', leading zeros), exact
            field counts; leaves.txt equals the leaf lines of wit.txt
  price     every pool row passes the price plug-in for the package's buyer (built-in plug-ins only, unless
            allowed), its class is in the catalogue and its receipt equals the catalogue receipt; no duplicates
  labels    labels.txt equals the labels rebuilt from the pool
  result    the manifest's result agrees with the files (closed: open = 0, leaf count, leaves sha)
  replay    checks.replay: every hop, helper orbit and arm orbit on integers; used.tsv equals the used helpers
  tiling    leaves disjoint and tiling Z_2 (or every class); sieved packages: chain + off leaves tile Z_2 with an
            exact Kraft sum, and no off leaf meets a hull cylinder (residue check)
  rd        rd.tsv (if present) equals the R_d curve recomputed from the leaves

The negative controls in tests/test_affine_controls.py mutate a verified package and require each stage to fire.
Idea from DreamingOfClouds, collatz-ray40-witness (negative-control harness and foreign-export validator), read as
specification only; own code (Cannoli5).
"""
from __future__ import annotations

import json
import os
import re

from . import checks, labels, pools

INT = re.compile(r"(0|-?[1-9][0-9]*)\Z")
REQUIRED = ("pool.tsv", "labels.txt", "leaves.txt", "wit.txt", "used.tsv")


class ExportError(AssertionError):
    def __init__(self, stage, msg):
        super().__init__("[%s] %s" % (stage, msg))
        self.stage = stage


def _int(tok, where):
    if not INT.match(tok):
        raise ExportError("parse", "not a plain decimal integer: %r (%s)" % (tok[:40], where))
    return int(tok)


def _lines(path):
    with open(path, "rb") as f:
        raw = f.read()
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        raise ExportError("parse", "non-ASCII bytes in %s" % os.path.basename(path))
    if "\r" in text:
        raise ExportError("parse", "carriage return in %s" % os.path.basename(path))
    return text.split("\n")


def parse_pairs(path, nonneg=True):
    """'a b' lines (a leaf file, a class file, an off file): exactly two integers per line, '#' comments allowed."""
    out = []
    name = os.path.basename(path)
    for i, l in enumerate(_lines(path), 1):
        if not l or l.startswith("#"):
            continue
        w = l.split(" ")
        if len(w) != 2:
            raise ExportError("parse", "%s:%d: want 2 fields, got %r" % (name, i, l[:60]))
        a, b = (_int(x, "%s:%d" % (name, i)) for x in w)
        if nonneg and (a < 0 or b < 0 or b > 4096 or a >= 1 << b):
            raise ExportError("parse", "%s:%d: bad residue/depth %r" % (name, i, l[:60]))
        out.append((a, b))
    return out


def parse_wit(path):
    leaves, wits = [], []
    for i, l in enumerate(_lines(path), 1):
        if not l:
            continue
        w = l.split(" ")
        if len(w) != 3 or w[0] not in ("L", "C"):
            raise ExportError("parse", "wit.txt:%d: bad line %r" % (i, l[:60]))
        a, b = (_int(x, "wit.txt:%d" % i) for x in w[1:])
        if a < 0 or b < 0:
            raise ExportError("parse", "wit.txt:%d: negative" % i)
        if w[0] == "L":
            if b > 4096 or a >= 1 << b:
                raise ExportError("parse", "wit.txt:%d: residue out of range" % i)
            leaves.append((a, b))
            wits.append([])
        else:
            if not wits:
                raise ExportError("parse", "wit.txt:%d: hop before the first leaf" % i)
            wits[-1].append((a, b))
    return leaves, wits


def parse_pool(path):
    rows = []
    name = os.path.basename(path)
    for i, l in enumerate(_lines(path), 1):
        if not l or l.startswith("#"):
            continue
        w = l.split("\t")
        if len(w) != 6 or not w[5] or w[5].strip() != w[5]:
            raise ExportError("parse", "%s:%d: want 5 integers and a receipt" % (name, i))
        X, Y, x, y, st = (_int(t, "%s:%d" % (name, i)) for t in w[:5])
        if X <= 0 or Y <= 0 or y <= 0:
            raise ExportError("parse", "%s:%d: non-positive form or class" % (name, i))
        rows.append((X, Y, (x, y, st), w[5]))
    return rows


def parse_labels(path):
    ls = [l for l in _lines(path) if l]
    if not ls:
        raise ExportError("parse", "labels.txt empty")
    head = ls[0].split(" ")
    if len(head) != 2:
        raise ExportError("parse", "labels.txt header")
    nv, nc = (_int(x, "labels.txt:1") for x in head)
    if len(ls) != nv + 1:
        raise ExportError("parse", "labels.txt: %d labels announced, %d present" % (nv, len(ls) - 1))
    L = []
    for i, l in enumerate(ls[1:], 2):
        w = l.split(" ")
        if len(w) != 3:
            raise ExportError("parse", "labels.txt:%d" % i)
        L.append(tuple(_int(x, "labels.txt:%d" % i) for x in w))
    return L, nc


def _no_float(s):
    raise ExportError("manifest", "non-integer number %r in manifest.json" % s)


def read_manifest(d):
    p = os.path.join(d, "manifest.json")
    if not os.path.isfile(p):
        raise ExportError("manifest", "no manifest.json")
    try:
        with open(p) as f:
            m = json.load(f, parse_float=_no_float, parse_constant=_no_float)
    except ValueError as e:
        raise ExportError("manifest", "manifest.json: %s" % e)
    if not isinstance(m, dict) or not isinstance(m.get("files"), dict) or not isinstance(m.get("params"), dict):
        raise ExportError("manifest", "manifest.json needs 'files' and 'params'")
    for n, h in m["files"].items():
        if not isinstance(n, str) or n != os.path.basename(n) or n in ("", ".", "..") or n.startswith("."):
            raise ExportError("manifest", "file name %r is not a plain name" % (n,))
        if not isinstance(h, str) or not re.fullmatch(r"[0-9a-f]{64}", h):
            raise ExportError("manifest", "bad sha256 for %s" % n)
    return m


def _want_int(params, key):
    v = params.get(key)
    if type(v) is not int or v <= 0:
        raise ExportError("manifest", "params.%s must be a positive integer" % key)
    return v


def check_export(d, catalogue=None, classes_file=None, allow_plugins=False, A=None, S=None, log=None, hull_file=None):
    """verify package folder d.  A, S: the buyer the caller expects (must match the manifest); hull_file: the hull the
    caller trusts (a sieved package's hull.txt must equal it after normalizing).  Returns a stats dict;
    raises ExportError(stage, msg) on the first failure."""
    log = log or (lambda *a: None)
    m = read_manifest(d)
    params, files = m["params"], m["files"]
    if params.get("kind") == "mapforest":
        from . import mapforest
        try:
            return mapforest.check_package(d, log)
        except mapforest.VerifyError as e:
            raise ExportError(e.stage, str(e).split("] ", 1)[1])
    if "map" in params:
        from . import maps
        try:
            ok = maps.from_spec(params["map"]).is_collatz()
        except maps.MapError as e:
            raise ExportError("map", str(e))
        if not ok:
            raise ExportError("map", "ray packages are 3x+1-only; this package declares another map")
    pA, pS = _want_int(params, "A"), _want_int(params, "S")
    if (A is not None and A != pA) or (S is not None and S != pS):
        raise ExportError("manifest", "package buyer %d + %d t is not the expected %s + %s t" % (pA, pS, A, S))
    hull_meta = params.get("hull")
    need = list(REQUIRED) + (["hull.txt", "off.txt"] if hull_meta else [])
    if params.get("classes") and not classes_file:
        need.append("classes.txt")
    for n in need:
        if n not in files:
            raise ExportError("sha", "required file %s not listed in the manifest" % n)
    for n, h in sorted(files.items()):
        p = os.path.join(d, n)
        if not os.path.isfile(p) or os.path.islink(p):
            raise ExportError("sha", "listed file %s missing (or a link)" % n)
        if checks.sha256_file(p) != h:
            raise ExportError("sha", "sha256 mismatch for %s" % n)
    log("sha256: %d files match the manifest" % len(files))

    P = lambda n: os.path.join(d, n)                                   # noqa: E731
    leaves = parse_pairs(P("leaves.txt"))
    wl, wits = parse_wit(P("wit.txt"))
    if wl != leaves:
        raise ExportError("parse", "leaves.txt and wit.txt list different leaves")
    if any(not ch for ch in wits):
        raise ExportError("parse", "a leaf without hops")
    pool = parse_pool(P("pool.tsv"))
    used_rows = parse_pool(P("used.tsv"))
    Lfile, ncfile = parse_labels(P("labels.txt"))
    classes = None
    if params.get("classes"):
        classes = parse_pairs(classes_file or P("classes.txt"))
    hull = off = None
    if hull_meta:
        if classes is not None:
            raise ExportError("manifest", "a package has either classes or a hull, not both")
        from . import sieve
        if not isinstance(hull_meta, dict) or hull_meta.get("soundness") != "assumed" \
                or hull_meta.get("sha256") != files["hull.txt"]:
            raise ExportError("manifest", "params.hull must say soundness 'assumed' and carry hull.txt's sha256")
        hull = parse_pairs(P("hull.txt"))
        off = parse_pairs(P("off.txt"))
        if hull != sieve.normalize(hull):
            raise ExportError("parse", "hull.txt is not normalized (sorted, prefix-free)")
        if hull_file is not None and hull != sieve.normalize(parse_pairs(hull_file)):
            raise ExportError("manifest", "hull.txt differs from the expected hull %s" % hull_file)
    elif hull_file is not None:
        raise ExportError("manifest", "an expected hull was given but the package is not sieved")

    spec = params.get("price") or {}
    name = spec.get("name") if isinstance(spec, dict) else spec
    if not isinstance(name, str) or (name not in pools.PRICES and not allow_plugins):
        raise ExportError("price", "price plug-in %r is not built in (pass --allow-plugin to import it)" % (name,))
    try:
        price = pools.get_price(spec)
    except Exception as e:                                            # bad parameters for a built-in price
        raise ExportError("price", "price %r: %s" % (spec, e))
    cat = pools.load_catalogue(catalogue)
    for X, Y, cls, rec in pool + used_rows:
        if cls not in cat:
            raise ExportError("price", "class %r not in the catalogue" % (cls,))
        if cat[cls] != rec:
            raise ExportError("price", "receipt for class %r differs from the catalogue" % (cls,))
    maxbits = (params.get("pool") or {}).get("maxbits")
    if maxbits is not None and type(maxbits) is not int:
        raise ExportError("manifest", "params.pool.maxbits must be an integer")
    keep, why = pools.filter_pool(pA, pS, pool, price, cat, maxbits)
    if why:
        raise ExportError("price", "pool rows fail the price for %d + %d t: %s" % (pA, pS, why))
    log("price: %d pool rows pass %s, receipts match the catalogue" % (len(keep), price.describe()))

    lab = labels.build(pA, pS, [(X, Y) for X, Y, _c, _r in keep])
    if lab is None:
        raise ExportError("labels", "arms joined at depth 0")
    if (lab.L, lab.ncomp) != (Lfile, ncfile):
        raise ExportError("labels", "labels.txt differs from the labels rebuilt from pool.tsv")

    res = params.get("result") or {}
    if res.get("open") != 0 or os.path.exists(P("open.txt")):
        raise ExportError("result", "the package is not closed (open nodes)")
    if res.get("leaves") != len(leaves) or res.get("leaves_sha256") != files["leaves.txt"]:
        raise ExportError("result", "manifest result disagrees with leaves.txt")

    helpers = {}
    for X, Y, cls, rec in keep:
        helpers.setdefault((X, Y), (cls, rec))
    nl = len(lab)
    for ch in wits:
        for u, v in ch:
            if u >= nl or v >= nl:
                raise ExportError("replay", "hop label out of range")
    try:
        used, st = checks.replay(pA, pS, helpers, leaves, wits)
    except checks.ReplayError as e:
        raise ExportError("replay", "replay failed: %s" % (e.args,))
    if sorted(used_rows) != sorted((X, Y, c, r) for (X, Y), (c, r) in used.items()):
        raise ExportError("replay", "used.tsv differs from the helpers on the chains")
    log("replay: %s" % st)

    try:
        if hull is not None:
            from . import sieve
            st["tiling"] = sieve.check_sieved(leaves, off, hull)
        else:
            st["tiling"] = checks.tiling(leaves, classes)
    except checks.ReplayError as e:
        raise ExportError("tiling", "%s" % (e.args,))
    log("tiling: %s" % st["tiling"])

    if "rd.tsv" in files:
        rows = []
        for l in _lines(P("rd.tsv")):
            if l and not l.startswith("#"):
                rows.append(tuple(_int(x, "rd.tsv") for x in l.split("\t")))
        dom = classes
        if hull is not None:
            from . import sieve
            dom = sieve.domain(hull)
        if rows != checks.rd_curve(leaves, dom):
            raise ExportError("rd", "rd.tsv differs from the R_d curve of the leaves")
    if hull_meta:
        st["hull_soundness"] = hull_meta.get("statement") or "hull soundness: assumed, source: %s" % hull_meta.get(
            "source", "unstated")
    return st

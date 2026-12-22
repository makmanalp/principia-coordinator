"""Candidate loaders and evaluators for `principia controls run` (formats: skills/principia-cli/controls-reference.md).

Verdict vocabulary (one cell of the cheap-tests matrix):
  breaks  the candidate's mechanics fail in the control (an identity does not replay, a merge never happens,
          a failed buyer has no descending failed call, a stated bound is violated): the control has teeth
  blind   the mechanics go through in the control although its conclusion is false there (different fates
          among the sampled instances): the argument cannot be complete as it stands
  sees    (density only) the stated bound holds and itself predicts failures in the control
  holds   mechanics go through and the control's conclusion held on every sampled instance
  n.a.    the control does not apply (e.g. --mode scaled on a world that is not 3x+D)

Modes: `scaled` evaluates world-1 constants in a 3x+D world along the conjugacy x -> D x (every affine constant
term times D, slopes unchanged; instances N = D c + s t over integers t, skipping t = 0 mod D, which is world 1
again); `literal` evaluates the same integers under the control's map.  `auto`: scaled for identity/chain on
3x+D worlds, literal otherwise.
"""
from __future__ import annotations
import io
import pathlib

import ast
import itertools
import json
import math
import operator
from math import gcd  # noqa: F401

from principia.affine import maps

from . import registry

# ---------------------------------------------------------------------------------------------- loaders


def _ints(row, n, what):
    try:
        return [int(x) for x in row[:n]]
    except ValueError:
        raise ValueError("%s: need %d integers, got %r" % (what, n, row))


def _meta(lines):
    """`# key=value key=value` comment lines -> dict of ints/strings."""
    meta = {}
    for ln in lines:
        if ln.startswith("#"):
            for tok in ln[1:].split():
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    meta[k] = int(v) if v.lstrip("-").isdigit() else v
    return meta


def load(path, kind, meta_override=None):
    """Read a candidate file of the given kind into a plain dict."""
    with open(path) as fh:
        is_json = fh.read(4096).lstrip().startswith("{")
    if is_json:
        with open(path) as fh:
            d = json.load(fh)
        d.setdefault("kind", kind)
        if d["kind"] != kind:
            raise ValueError("input says kind %r but --kind %s" % (d["kind"], kind))
        d.update(meta_override or {})
        if kind == "chain" and "tsv" in d:
            d = dict(load_chain_tsv(d["tsv"], d), **{k: v for k, v in d.items() if k != "tsv"})
        return d
    with open(path) as fh:                      # stage data from the comment lines (streamed)
        meta = _meta(ln for ln in fh if ln.startswith("#"))
    meta.update(meta_override or {})
    if kind == "identity":                      # rows are streamed from the file (identity_rows), never loaded
        cand = dict(meta, kind=kind, rows_file=path)
        for _ in identity_rows(cand):           # validate the rows now (one streaming pass)
            pass
        return cand
    if kind == "chain":
        return load_chain_tsv(path, meta)
    if kind == "pair":
        return dict(meta, kind=kind, leaves_file=path)
    raise ValueError("kind %s needs a JSON input" % kind)


def load_chain_tsv(path, meta):
    """Sheet/Chain call table (work/fee-halving/calls_stage*.tsv): leaf depth leaf_const hop backwards clock w
    helper_const ...  The stage data comes from `# clock=K modulus=M initial=I bound_bits=B` or --meta.
    Leaf slope = M 3^depth; helper slope = (M / 2^K) 3^w 2^k (the Lean decode)."""
    need = ("clock", "modulus", "initial")
    miss = [k for k in need if k not in meta]
    if miss:
        raise ValueError("chain TSV needs stage data %s (a '# clock=7 modulus=1152 initial=82 bound_bits=54' line "
                         "or --meta)" % ", ".join(miss))
    K, M = meta["clock"], meta["modulus"]
    if M % (1 << K):
        raise ValueError("modulus %d is not divisible by 2^clock" % M)
    leaves = {}
    for ln in io.StringIO(pathlib.Path(path).read_text()):
        f = ln.split("\t")
        if ln.startswith("#") or not f[0].strip().isdigit() or len(f) < 8:
            continue
        addr = f[0]
        depth, lc, hop, back, k, w, hc = (int(x) for x in f[1:8])
        lf = leaves.setdefault(addr, {"c": lc, "s": M * 3 ** depth, "clock": K, "hops": []})
        if hop != len(lf["hops"]):
            raise ValueError("leaf %s: hop %d out of order" % (addr, hop))
        lf["hops"].append({"c": hc, "s": (M >> K) * 3 ** w * (1 << k), "back": back, "k": k})
    return {"kind": "chain", "modulus": M, "initial": meta["initial"], "arm": meta.get("arm", [9, -1]),
            "bound_bits": meta.get("bound_bits"), "leaves": list(leaves.values())}


# ---------------------------------------------------------------------------------------------- helpers


def _mode(ctl, kind, mode):
    if mode == "auto":
        return "scaled" if kind in ("identity", "chain") and ctl.scalable else "literal"
    if mode == "scaled" and not ctl.scalable:
        return None
    return mode


def _term(slope: int, const: int) -> str:
    head = "n" if slope == 1 else "%dn" % slope
    return head + ("%+d" % const if const else "")


def _pair_text(arms: list) -> str:
    return "(%s)" % ", ".join(_term(a, b) for a, b in arms)


def shape_warning(ctl: registry.Control, arms: list) -> str | None:
    """A pair run literally in 3x+d (|d| > 1) whose offset a1 b2 - a2 b1 is not divisible by d was copied by shape:
    mod d every step multiplies the offset by a unit, so no residue class of n ever merges.  None if the pair is fine."""
    d = ctl.world.scale
    if d is None or abs(d) == 1:
        return None
    (a1, b1), (a2, b2) = arms
    offset = a1 * b2 - a2 * b1
    if offset % d == 0:
        return None
    right = ctl.facts.get("pair")
    if not right or [a for a, _ in right] != [a1, a2]:
        right = [[a1, d * b1], [a2, d * b2]]
    return ("WARNING: SHAPE-COPIED PAIR %s in 3x%+d NEVER MERGES (offset %d is not 0 mod %d and each step only "
            "multiplies it by a unit). Use the transported pair %s (constants times %d), or --mode scaled on the d=1 "
            "pair." % (_pair_text(arms), d, offset, abs(d), _pair_text(right), d))


def _arm(arm, x, D):
    return arm[0] * x + D * arm[1]


def _instances(c, s, D, samples):
    """t -> D c + s t: t = 0.. (literal, D = 1) or t = 0, +-1, +-2, ... (scaled), skipping t = 0 mod D when
    |D| > 1 (those points are D times world-1 points)."""
    if D == 1:
        for t in range(samples):
            yield t, c + s * t
        return
    t, got = 0, 0
    while got < samples:
        for u in ((t,) if t == 0 else (t, -t)):
            if abs(D) > 1 and u % D == 0:
                continue
            yield u, D * c + s * u
            got += 1
        t += 1


def _buyers(init, M, D):
    """positive N = D init + M m in increasing order (m = 0.. literal); scaled skips m = 0 mod D when |D| > 1."""
    m = 0 if D == 1 else -((D * init) // M) - 1
    while True:
        N = D * init + M * m
        if N > 0 and (abs(D) == 1 or m % D):
            yield N
        m += 1


def _target(ctl, lab, D):
    """the control's conclusion: every positive start shares the fate of 1."""
    return lab(ctl.world, 1)


# ---------------------------------------------------------------------------------------------- map/reduce frame
#
# Every evaluator is a map over one chunk of its work items plus a reduce over the chunk lines:
#   identity  items = candidate rows (streamed from a TSV)      chain    items = positions in the buyer sequence
#   pair      items = n = 1..samples                            density  items = n = 1..xmax
# map_cell(ctl, kind, cand, start, count, prior) -> one JSON-able line {control, kind, mode, start, count, done,
# counts, wit, ctx, na}; reduce_cell(lines) -> the cell result.  run() = all chunks in this process, then reduce.


def _line(ctl, kind, md, start, count, done, counts, wit=None, ctx=None, na=None):
    return {"control": ctl.id, "rows": ctl.rows, "kind": kind, "mode": md, "start": start, "count": count,
            "done": bool(done), "counts": counts, "wit": wit or {}, "ctx": ctx or {}, "na": na}


def _out(c0, verdict, mode, counts, witness=None, note=None):
    return {"control": c0["control"], "rows": c0["rows"], "verdict": verdict, "mode": mode, "counts": counts,
            "witness": witness, "note": note}


def _first(chunks, key):
    for ch in chunks:
        if ch["wit"].get(key):
            return ch["wit"][key]
    return None


def _sum(chunks, keys):
    return {k: sum(ch["counts"].get(k, 0) for ch in chunks) for k in keys}


def _noop():
    pass


def _stop(start, count):
    return None if count is None else start + count


# ---------------------------------------------------------------------------------------------- (a) identity


def identity_rows(cand):
    """the candidate's identity rows, streamed from `rows_file` (TSV, never held in memory) or from `rows`."""
    if "rows" in cand:
        yield from cand["rows"]
        return
    with open(cand["rows_file"]) as fh:
        for ln in fh:
            f = ln.split()
            if not f or ln.startswith("#") or not f[0].lstrip("-").isdigit():
                continue
            xc, xs, i, yc, ys, j = _ints(f, 6, "identity row")
            yield {"x": [xc, xs], "i": i, "y": [yc, ys], "j": j}


_ID_KEYS = ("rows", "symbolic", "instances", "mech_fail", "off_target")


def map_identity(ctl, cand, start=0, count=None, prior=None, tick=_noop, mode="auto", samples=200, label=None, **_):
    """rows: T^i(xc + xs t) = T^j(yc + ys t).  Symbolic check by forced orbits on a pure world, else sampled."""
    md = _mode(ctl, "identity", mode)
    if md is None:
        return _line(ctl, "identity", None, start, 0, True, {}, na="not a 3x+D world: no scaled transfer")
    w, lab = ctl.world, ctl.label(label)
    D = w.scale if md == "scaled" else 1
    tgt = _target(ctl, lab, D)
    st = dict.fromkeys(_ID_KEYS, 0)
    wit = {}
    for ri, r in enumerate(itertools.islice(identity_rows(cand), start, _stop(start, count)), start):
        st["rows"] += 1
        (xc, xs), (yc, ys), i, j = r["x"], r["y"], r["i"], r["j"]
        if w.pure:
            ox, _ = maps.forced_orbit(w.map, D * xc, xs, cap=i)
            oy, _ = maps.forced_orbit(w.map, D * yc, ys, cap=j)
            if len(ox) > i and len(oy) > j and ox[i] == oy[j]:
                st["symbolic"] += 1
        for t, x in _instances(xc, xs, D, samples):
            tick()
            y = D * yc + ys * t
            if not (ctl.admits(x) and ctl.admits(y)):
                continue
            st["instances"] += 1
            if w.iterate(x, i) != w.iterate(y, j):
                st["mech_fail"] += 1
                wit.setdefault("fail", "row %d t=%d: T^%d(%d) != T^%d(%d)" % (ri, t, i, x, j, y))
                continue
            if x > 0 and lab(w, x) != tgt:
                st["off_target"] += 1
                wit.setdefault("off", "row %d t=%d: x=%d has fate %r, not %r" % (ri, t, x, lab(w, x), tgt))
    return _line(ctl, "identity", md, start, st["rows"], count is None or st["rows"] < count, st, wit)


def reduce_identity(chunks):
    c0 = chunks[0]
    st = _sum(chunks, _ID_KEYS)
    if st["mech_fail"]:
        return _out(c0, "breaks", c0["mode"], st, _first(chunks, "fail"))
    return _out(c0, "blind" if st["off_target"] else "holds", c0["mode"], st, _first(chunks, "off"))


# ---------------------------------------------------------------------------------------------- (b) chain


def _leaf_index(leaves, D):
    """slope -> {(D c) mod slope: leaf}; a buyer N finds its leaf by N mod slope."""
    idx = {}
    for lf in leaves:
        idx.setdefault(lf["s"], {})[(D * lf["c"]) % lf["s"]] = lf
    return sorted(idx.items())


def replay_chain(w, lf, t, D, arm):
    """the chain identity at parameter t: T^K(v) = T^k1(entry_1), T^k1(exit_1) = T^k2(entry_2), ...,
    T^kn(exit_n) = T^K(arm v).  Returns (ok, calls, where)."""
    v = D * lf["c"] + lf["s"] * t
    x = w.iterate(v, lf["clock"])
    calls = []
    for h, hp in enumerate(lf["hops"]):
        d = D * hp["c"] + hp["s"] * t
        calls.append(d)
        a, b = (_arm(arm, d, D), d) if hp["back"] else (d, _arm(arm, d, D))
        if w.iterate(a, hp["k"]) != x:
            return False, calls, "hop %d entry" % h
        x = w.iterate(b, hp["k"])
    if x != w.iterate(_arm(arm, v, D), lf["clock"]):
        return False, calls, "final arm"
    return True, calls, None


_CH_KEYS = ("buyers", "unlocated", "mech_fail", "failed", "unsound", "no_descent", "neg_t")


def map_chain(ctl, cand, start=0, count=None, prior=None, tick=_noop, mode="auto", samples=2000, label=None, **_):
    """buyers v = initial mod modulus (positive; scaled: N = D initial + M m, m not 0 mod D), each located in its
    leaf; checks the chain identity, Q(v): fate(v) = fate(arm v), soundness (a failed buyer has a failed call)
    and descent (a failed call 0 < d < 2^bound_bits v).  A chunk = positions [start, start+count) of the buyer
    sequence; `prior` = the buyers/unlocated counts of the earlier chunks (the stopping rule is global)."""
    md = _mode(ctl, "chain", mode)
    if md is None:
        return _line(ctl, "chain", None, start, 0, True, {}, na="not a 3x+D world: no scaled transfer")
    w, lab = ctl.world, ctl.label(label)
    D = w.scale if md == "scaled" else 1
    arm, M, init = cand.get("arm", [9, -1]), cand["modulus"], cand["initial"]
    bb = cand.get("bound_bits")
    idx = _leaf_index(cand["leaves"], D)
    st = dict.fromkeys(_CH_KEYS, 0)
    pb, pu = (prior or {}).get("buyers", 0), (prior or {}).get("unlocated", 0)
    wit, done, pos = {}, False, 0
    for N in itertools.islice(_buyers(init, M, D), start, _stop(start, count)):
        if pb + st["buyers"] >= samples or pu + st["unlocated"] > 10 * samples:
            done = True
            break
        pos += 1
        tick()
        if not ctl.admits(N):
            continue
        lf = next((tab[N % s] for s, tab in idx if N % s in tab), None)
        if lf is None:
            st["unlocated"] += 1
            continue
        st["buyers"] += 1
        t = (N - D * lf["c"]) // lf["s"]
        st["neg_t"] += t < 0
        ok, calls, where = replay_chain(w, lf, t, D, arm)
        if not ok:
            st["mech_fail"] += 1
            wit.setdefault("mech", "buyer %d (t=%d): chain identity fails at %s" % (N, t, where))
            continue
        if lab(w, N) == lab(w, _arm(arm, N, D)):
            continue
        st["failed"] += 1
        wit.setdefault("failed", "least failed buyer %d (fates %r / %r)" % (N, lab(w, N), lab(w, _arm(arm, N, D))))
        bad = [d for d in calls if lab(w, d) != lab(w, _arm(arm, d, D))]
        if not bad:
            st["unsound"] += 1
            wit.setdefault("unsound", "buyer %d failed but no call failed (label not invariant on the chain?)" % N)
            continue
        good = [d for d in bad if d > 0 and (bb is None or d < (N << bb))]
        if not good:
            st["no_descent"] += 1
            wit.setdefault("descent", "buyer %d (t=%d): failed calls %s all <= 0%s" % (
                N, t, bad[:3], "" if bb is None else " or >= 2^%d N" % bb))
    return _line(ctl, "chain", md, start, pos, done, st, wit)


def reduce_chain(chunks):
    c0, md = chunks[0], chunks[0]["mode"]
    st = _sum(chunks, _CH_KEYS)
    wit = {k: _first(chunks, k) for k in ("mech", "failed", "unsound", "descent")}
    if st["mech_fail"]:
        return _out(c0, "breaks", md, st, wit["mech"])
    if st["no_descent"] or st["unsound"]:
        return _out(c0, "breaks", md, st, wit["descent"] or wit["unsound"], note=wit["failed"])
    return _out(c0, "blind" if st["failed"] else "holds", md, st, wit["failed"])


# ---------------------------------------------------------------------------------------------- (c) pair


def merge_share(w, c, s, o1, o2, k, tick=None):
    """share of residues r mod 2^k for which the arms o1 + c + s(r + 2^k u), o2 + ... merge symbolically
    (forced orbits equal at some step <= k) — only on a pure world."""
    if not w.pure:
        return None
    hit, R = 0, 1 << k
    for r in range(R):
        if tick:
            tick()
        X = c + s * r
        A, _ = maps.forced_orbit(w.map, o1 + X, s * R, cap=k)
        B, _ = maps.forced_orbit(w.map, o2 + X, s * R, cap=k)
        if any(a == b for a, b in zip(A, B)):
            hit += 1
    return hit / R


def replay_pair_leaves(w, path, a, o1=1):
    """lastline.c leaves (`MERGE|PAIR|CENTRE k d i j alpha beta [p= s= m'=mu+sg w]`) replayed under w at
    w = 0..3; the statement is about y = o1 + 3^a n, y + 1 with n = d + 2^k w.  Returns (leaves, bad, first)."""
    import re
    n_ok, bad, first = 0, 0, None
    for ln in io.StringIO(pathlib.Path(path).read_text()):
        f = ln.split()
        if not f or f[0] not in ("MERGE", "PAIR", "CENTRE"):
            continue
        ty, k, d, i, j, al, be = f[0], *(int(x) for x in f[1:7])
        for u in range(4):
            n = d + (u << k)
            if n == 0:
                continue
            y = o1 + 3 ** a * n
            U, V = w.iterate(y, k), w.iterate(y + 1, k)
            good = U == al + 3 ** (a + i) * u and V == be + 3 ** (a + j) * u
            if ty == "MERGE":
                good = good and U == V
            elif ty == "PAIR":
                p, s = int(f[7][2:]), int(f[8][2:])
                mu, sg = re.match(r"m'=(\d+)\+(\d+)w", f[9]).groups()
                mp = int(mu) + int(sg) * u
                Y = mp + 1 if s > 0 else mp + 2
                good = good and w.iterate(Y, p) == U and w.iterate(Y + s, p) == V
            elif u == 0:
                good = good and U in (1, 2) and V in (1, 2)
            if not good:
                bad += 1
                first = first or "%s w=%d" % (ln.strip(), u)
        n_ok += 1
    return n_ok, bad, first


def map_pair(ctl, cand, start=0, count=None, prior=None, tick=_noop, mode="auto", samples=2000, depth=10, label=None,
             **_):
    """Pair statement P(arm1(x)) <-> P(arm2(x)) on x = c + s n (n = 1..samples), arms affine [alpha, beta];
    default the last-line pair x = 3^a n, arms x+1, x+2.  Mechanics: symbolic merge share at depth k (and the
    leaves file, when given, replayed under the control); both are done by the first chunk (start = 0)."""
    arms = cand.get("arms", [[1, 1], [1, 2]])
    md = _mode(ctl, "pair", mode)
    if mode == "auto" and arms == ctl.facts.get("transport_pair"):
        md = "scaled"  # the d=1 pair, run as the control's own transported pair
    if md is None:
        return _line(ctl, "pair", None, start, 0, True, {}, na="not a 3x+D world: no scaled transfer")
    w, lab = ctl.world, ctl.label(label)
    D = w.scale if md == "scaled" else 1
    a = cand.get("a", 0)
    c, s = cand.get("class", [0, 3 ** a])
    (a1, b1), (a2, b2) = arms
    hi = samples if count is None else min(samples, start + count)
    st, wit, ctx = dict(instances=0, failed=0), {}, {}
    for n in range(start + 1, hi + 1):
        tick()
        x = D * c + s * n
        y1, y2 = a1 * x + D * b1, a2 * x + D * b2
        if not (ctl.admits(y1) and ctl.admits(y2)):
            continue
        st["instances"] += 1
        if lab(w, y1) != lab(w, y2):
            st["failed"] += 1
            wit.setdefault("first", "world %s, n=%d: arms %d and %d have different fates, %r vs %r"
                           % (ctl.id, n, y1, y2, lab(w, y1), lab(w, y2)))
    if start == 0:
        ctx["depth"] = depth
        if md == "literal" and "pair" in ctl.facts and (warn := shape_warning(ctl, arms)):
            ctx["warn"] = warn
        if a1 == a2 == 1:
            ctx["share"] = merge_share(w, D * c, s, D * b1, D * b2, depth, tick)
            ctx["has_share"] = True
        if cand.get("leaves_file"):
            ctx["leaves"] = replay_pair_leaves(w, cand["leaves_file"], a, cand.get("o1", 1))
    return _line(ctl, "pair", md, start, max(hi - start, 0), hi >= samples, st, wit, ctx)


def reduce_pair(chunks):
    c0, md = chunks[0], chunks[0]["mode"]
    ctx = c0["ctx"]
    st = _sum(chunks, ("instances", "failed"))
    first = _first(chunks, "first")
    if first and st["failed"]:  # say what 'failed' counts: arm pairs whose labels differ (not agreement with ray P)
        first = "failed = %d of %d arm pairs with different fates (not a test of agreement with ray P); first: %s" % (
            st["failed"], st["instances"], first)
    sh = ctx.get("share")
    if ctx.get("has_share"):
        st["merge_share_k%d" % ctx["depth"]] = None if sh is None else round(sh, 6)
    if ctx.get("leaves"):
        nl, bad, fl = ctx["leaves"]
        st.update(leaves=nl, leaf_checks_failed=bad)
    if ctx.get("warn"):
        return _out(c0, "breaks", md, st, ctx["warn"], note=first)
    if ctx.get("leaves"):
        if bad:
            return _out(c0, "breaks", md, st, fl, note=first)
    if sh == 0:
        return _out(c0, "breaks", md, st, "no merge at depth %d" % ctx["depth"], note=first)
    return _out(c0, "blind" if st["failed"] else "holds", md, st, first)


# ---------------------------------------------------------------------------------------------- (d) density

_OPS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul, ast.Div: operator.truediv,
        ast.Pow: operator.pow, ast.USub: operator.neg, ast.UAdd: operator.pos}
_FUN = {"log": math.log, "log2": math.log2, "log10": math.log10, "sqrt": math.sqrt, "exp": math.exp,
        "min": min, "max": max, "abs": abs}
_CONST = {"pi": math.pi, "e": math.e}


def formula(expr):
    """safe arithmetic in x: + - * / ** and log log2 log10 sqrt exp min max abs pi e."""
    tree = ast.parse(expr, mode="eval")

    def ev(n, x):
        if isinstance(n, ast.Expression):
            return ev(n.body, x)
        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)):
            return n.value
        if isinstance(n, ast.Name):
            if n.id == "x":
                return x
            if n.id in _CONST:
                return _CONST[n.id]
        if isinstance(n, ast.BinOp) and type(n.op) in _OPS:
            return _OPS[type(n.op)](ev(n.left, x), ev(n.right, x))
        if isinstance(n, ast.UnaryOp) and type(n.op) in _OPS:
            return _OPS[type(n.op)](ev(n.operand, x))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in _FUN and not n.keywords:
            return _FUN[n.func.id](*(ev(a, x) for a in n.args))
        hint = ""
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute):
            hint = " (write %s(x), not math.%s(x): functions have no module prefix)" % (n.func.attr, n.func.attr)
        raise ValueError("formula: unsupported %s in %r%s" % (ast.dump(n)[:40], expr, hint))

    ev(tree, 2.0)
    return lambda x: ev(tree, x)



def _density_ctx(cand, samples):
    q, op = cand.get("quantity", "fail"), cand.get("bound", "<=")
    if q not in ("fail", "reach") or op not in ("<=", ">="):
        raise ValueError("density: quantity fail|reach, bound <=|>=")
    formula(cand["f"])
    xmin, step = cand.get("xmin", 1 << 10), cand.get("step", 1)
    if step < 0 or samples < 1:
        raise ValueError("density: step >= 0 and samples >= 1")
    return dict(quantity=q, bound=op, f=cand["f"], odd=bool(cand.get("odd", False)),
                xs=[xmin << (i * step) for i in range(samples)])


def map_density(ctl, cand, start=0, count=None, prior=None, tick=_noop, samples=12, label=None, **_):
    """quantity(x) {<=,>=} f(x) at x = xmin * 2^(i*step), i < samples.  Quantities on 1 <= n <= x (odd only with
    "odd": true): fail = fate(n) != fate(1); reach = fate(n) == fate(1).  A chunk = n in (start, start+count];
    it reports its local counts at the checkpoints x_i it contains (marks); reduce adds the prefix sums."""
    w, lab = ctl.world, ctl.label(label)
    ctx = _density_ctx(cand, samples)
    xs, odd, q = ctx["xs"], ctx["odd"], ctx["quantity"]
    xmax = xs[-1]
    hi = xmax if count is None else min(xmax, start + count)
    tgt = lab(w, 1)
    pend = sorted((x, i) for i, x in enumerate(xs) if (start < x <= hi) or (start == 0 and x <= 0))
    marks, k, cnt, fails = [], 0, 0, 0
    while k < len(pend) and pend[k][0] <= start:
        marks.append([pend[k][1], 0])
        k += 1
    for n in range(start + 1, hi + 1):
        tick()
        if (not odd or n % 2) and ctl.admits(n):
            bad = lab(w, n) != tgt
            fails += bad
            cnt += bad if q == "fail" else not bad
        while k < len(pend) and pend[k][0] <= n:
            marks.append([pend[k][1], cnt])
            k += 1
    ctx["marks"] = marks
    return _line(ctl, "density", "literal", start, max(hi - start, 0), hi >= xmax, dict(cnt=cnt, fails=fails),
                 ctx=ctx)


def reduce_density(chunks):
    c0 = chunks[0]
    ctx = c0["ctx"]
    f, xs, q, op = formula(ctx["f"]), ctx["xs"], ctx["quantity"], ctx["bound"]
    at, base = {}, 0
    for ch in chunks:
        for i, c in ch["ctx"]["marks"]:
            at[i] = base + c
        base += ch["counts"]["cnt"]
    fails = sum(ch["counts"]["fails"] for ch in chunks)
    st = dict(samples=len(xs), xmax=xs[-1], violations=0, fail_at_xmax=0)
    first, table = None, []
    for i, x in enumerate(xs):
        cnt, v = at[i], f(x)
        table.append([x, cnt, round(v, 3)])
        if (cnt > v) if op == "<=" else (cnt < v):
            st["violations"] += 1
            first = first or "x=%d: %s=%d, f(x)=%.4g" % (x, q, cnt, v)
    st["fail_at_xmax"] = fails
    st["table"] = table
    if st["violations"]:
        return _out(c0, "breaks", "literal", st, first)
    if not fails:
        return _out(c0, "holds", "literal", st)
    sees = q == "fail" and op == ">=" and f(xs[-1]) > 0
    return _out(c0, "sees" if sees else "blind", "literal", st, "%d failures up to %d" % (fails, xs[-1]))


# ---------------------------------------------------------------------------------------------- driver

def input_items(kind, cand, samples=None):
    """Rough number of items one cell streams (the unit of --chunk): identity rows, chain/pair samples, density xmax."""
    if kind == "pair":
        return samples or 2000
    if kind == "chain":
        return samples or 2000
    if kind == "identity":
        return sum(1 for _ in identity_rows(cand))
    xs = _density_ctx(cand, samples or 12)["xs"]
    return xs[-1]


MAPPERS = {"identity": map_identity, "chain": map_chain, "pair": map_pair, "density": map_density}
REDUCERS = {"identity": reduce_identity, "chain": reduce_chain, "pair": reduce_pair, "density": reduce_density}
RUNNERS = MAPPERS


def map_cell(ctl, kind, cand, start=0, count=None, prior=None, tick=_noop, **kw):
    """one chunk of one (control, candidate) cell -> its JSON line."""
    if count is not None and count < 1:
        raise ValueError("--chunk must be >= 1")
    return MAPPERS[kind](ctl, cand, start=start, count=count, prior=prior, tick=tick or _noop, **kw)


def prior_of(chunks):
    return {k: sum(ch["counts"].get(k, 0) for ch in chunks) for k in ("buyers", "unlocated")}


def reduce_cell(chunks):
    """merge the chunk lines of one cell (any order) into the cell result."""
    if not chunks:
        raise ValueError("reduce: no chunk lines")
    chunks = sorted(chunks, key=lambda ch: ch["start"])
    c0 = chunks[0]
    if c0.get("na"):
        return _out(c0, "n.a.", None, {}, note=c0["na"])
    if c0["start"] != 0 or not chunks[-1]["done"]:
        raise ValueError("reduce %s: incomplete cell (chunks cover %d.. and the last is not done)"
                         % (c0["control"], c0["start"]))
    for a, b in zip(chunks, chunks[1:]):
        if a["start"] + a["count"] != b["start"]:
            raise ValueError("reduce %s: gap or overlap between chunks at %d" % (c0["control"], b["start"]))
    return REDUCERS[c0["kind"]](chunks)


def run(ctl, kind, cand, chunk=None, tick=None, **kw):
    """the whole cell in this process: chunks of `chunk` items in order (None = one chunk), then reduce."""
    lines, start = [], 0
    while True:
        ln = map_cell(ctl, kind, cand, start, chunk, prior_of(lines), tick, **kw)
        lines.append(ln)
        if ln["done"]:
            return reduce_cell(lines)
        start += ln["count"]

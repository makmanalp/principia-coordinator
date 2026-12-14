"""Candidate loaders and evaluators for `principia controls run` (formats: docs/CLI.md "Cheap-test controls").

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

import ast
import json
import math
import operator
from math import gcd

from principia.affine import maps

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
    text = open(path).read()
    if text.lstrip().startswith("{"):
        d = json.loads(text)
        d.setdefault("kind", kind)
        if d["kind"] != kind:
            raise ValueError("input says kind %r but --kind %s" % (d["kind"], kind))
        d.update(meta_override or {})
        if kind == "chain" and "tsv" in d:
            d = dict(load_chain_tsv(d["tsv"], d), **{k: v for k, v in d.items() if k != "tsv"})
        return d
    lines = text.splitlines()
    meta = dict(_meta(lines), **(meta_override or {}))
    if kind == "identity":
        rows = []
        for ln in lines:
            f = ln.split()
            if not f or ln.startswith("#") or not f[0].lstrip("-").isdigit():
                continue
            xc, xs, i, yc, ys, j = _ints(f, 6, "identity row")
            rows.append({"x": [xc, xs], "i": i, "y": [yc, ys], "j": j})
        return dict(meta, kind=kind, rows=rows)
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
    for ln in open(path):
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


def _arm(arm, x, D):
    return arm[0] * x + D * arm[1]


def _result(ctl, verdict, mode, counts, witness=None, note=None):
    return {"control": ctl.id, "rows": ctl.rows, "verdict": verdict, "mode": mode, "counts": counts,
            "witness": witness, "note": note}


def _na(ctl, why):
    return _result(ctl, "n.a.", None, {}, note=why)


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


# ---------------------------------------------------------------------------------------------- (a) identity


def run_identity(ctl, cand, mode="auto", samples=200, label=None, **_):
    """rows: T^i(xc + xs t) = T^j(yc + ys t).  Symbolic check by forced orbits on a pure world, else sampled."""
    md = _mode(ctl, "identity", mode)
    if md is None:
        return _na(ctl, "not a 3x+D world: no scaled transfer")
    w, lab = ctl.world, ctl.label(label)
    D = w.scale if md == "scaled" else 1
    tgt = _target(ctl, lab, D)
    st = dict(rows=len(cand["rows"]), symbolic=0, instances=0, mech_fail=0, off_target=0)
    first_fail = first_off = None
    for ri, r in enumerate(cand["rows"]):
        (xc, xs), (yc, ys), i, j = r["x"], r["y"], r["i"], r["j"]
        if w.pure:
            ox, _ = maps.forced_orbit(w.map, D * xc, xs, cap=i)
            oy, _ = maps.forced_orbit(w.map, D * yc, ys, cap=j)
            if len(ox) > i and len(oy) > j and ox[i] == oy[j]:
                st["symbolic"] += 1
        for t, x in _instances(xc, xs, D, samples):
            y = D * yc + ys * t
            st["instances"] += 1
            if w.iterate(x, i) != w.iterate(y, j):
                st["mech_fail"] += 1
                first_fail = first_fail or "row %d t=%d: T^%d(%d) != T^%d(%d)" % (ri, t, i, x, j, y)
                continue
            if x > 0 and lab(w, x) != tgt:
                st["off_target"] += 1
                first_off = first_off or "row %d t=%d: x=%d has fate %r, not %r" % (ri, t, x, lab(w, x), tgt)
    if st["mech_fail"]:
        return _result(ctl, "breaks", md, st, first_fail)
    return _result(ctl, "blind" if st["off_target"] else "holds", md, st, first_off)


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


def run_chain(ctl, cand, mode="auto", samples=2000, label=None, **_):
    """buyers v = initial mod modulus (positive; scaled: N = D initial + M m, m not 0 mod D), each located in its
    leaf; checks the chain identity, Q(v): fate(v) = fate(arm v), soundness (a failed buyer has a failed call)
    and descent (a failed call 0 < d < 2^bound_bits v)."""
    md = _mode(ctl, "chain", mode)
    if md is None:
        return _na(ctl, "not a 3x+D world: no scaled transfer")
    w, lab = ctl.world, ctl.label(label)
    D = w.scale if md == "scaled" else 1
    arm, M, init = cand.get("arm", [9, -1]), cand["modulus"], cand["initial"]
    bb = cand.get("bound_bits")
    idx = _leaf_index(cand["leaves"], D)
    st = dict(buyers=0, unlocated=0, mech_fail=0, failed=0, unsound=0, no_descent=0, neg_t=0)
    wit = {}
    for N in _buyers(init, M, D):
        if st["buyers"] >= samples or st["unlocated"] > 10 * samples:
            break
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
    if st["mech_fail"]:
        return _result(ctl, "breaks", md, st, wit["mech"])
    if st["no_descent"] or st["unsound"]:
        return _result(ctl, "breaks", md, st, wit.get("descent") or wit["unsound"], note=wit.get("failed"))
    return _result(ctl, "blind" if st["failed"] else "holds", md, st, wit.get("failed"))


# ---------------------------------------------------------------------------------------------- (c) pair


def merge_share(w, c, s, o1, o2, k):
    """share of residues r mod 2^k for which the arms o1 + c + s(r + 2^k u), o2 + ... merge symbolically
    (forced orbits equal at some step <= k) — only on a pure world."""
    if not w.pure:
        return None
    hit, R = 0, 1 << k
    for r in range(R):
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
    for ln in open(path):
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


def run_pair(ctl, cand, mode="auto", samples=2000, depth=10, label=None, **_):
    """Pair statement P(arm1(x)) <-> P(arm2(x)) on x = c + s n (n = 1..samples), arms affine [alpha, beta];
    default the last-line pair x = 3^a n, arms x+1, x+2.  Mechanics: symbolic merge share at depth k (and the
    leaves file, when given, replayed under the control)."""
    md = _mode(ctl, "pair", mode)
    if md is None:
        return _na(ctl, "not a 3x+D world: no scaled transfer")
    w, lab = ctl.world, ctl.label(label)
    D = w.scale if md == "scaled" else 1
    a = cand.get("a", 0)
    c, s = cand.get("class", [0, 3 ** a])
    (a1, b1), (a2, b2) = cand.get("arms", [[1, 1], [1, 2]])
    st = dict(instances=0, failed=0)
    first = None
    for n in range(1, samples + 1):
        x = D * c + s * n
        y1, y2 = a1 * x + D * b1, a2 * x + D * b2
        st["instances"] += 1
        if lab(w, y1) != lab(w, y2):
            st["failed"] += 1
            first = first or "n=%d: fate(%d)=%r, fate(%d)=%r" % (n, y1, lab(w, y1), y2, lab(w, y2))
    if a1 == a2 == 1:
        sh = merge_share(w, D * c, s, D * b1, D * b2, depth)
        st["merge_share_k%d" % depth] = None if sh is None else round(sh, 6)
    else:
        sh = None
    if cand.get("leaves_file"):
        nl, bad, fl = replay_pair_leaves(w, cand["leaves_file"], a, cand.get("o1", 1))
        st.update(leaves=nl, leaf_checks_failed=bad)
        if bad:
            return _result(ctl, "breaks", md, st, fl, note=first)
    if sh == 0:
        return _result(ctl, "breaks", md, st, "no merge at depth %d" % depth, note=first)
    return _result(ctl, "blind" if st["failed"] else "holds", md, st, first)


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
        raise ValueError("formula: unsupported %s in %r" % (ast.dump(n)[:40], expr))

    ev(tree, 2.0)
    return lambda x: ev(tree, x)


def run_density(ctl, cand, samples=12, label=None, **_):
    """quantity(x) {<=,>=} f(x) at x = xmin * 2^(i*step), i < samples.  Quantities on 1 <= n <= x (odd only with
    "odd": true): fail = fate(n) != fate(1); reach = fate(n) == fate(1)."""
    w, lab = ctl.world, ctl.label(label)
    q, op, f = cand.get("quantity", "fail"), cand.get("bound", "<="), formula(cand["f"])
    if q not in ("fail", "reach") or op not in ("<=", ">="):
        raise ValueError("density: quantity fail|reach, bound <=|>=")
    xmin, step = cand.get("xmin", 1 << 10), cand.get("step", 1)
    xs = [xmin << (i * step) for i in range(samples)]
    tgt = lab(w, 1)
    odd = cand.get("odd", False)
    st = dict(samples=len(xs), xmax=xs[-1], violations=0, fail_at_xmax=0)
    first, cnt, fails, n, table = None, 0, 0, 1, []
    for x in xs:
        while n <= x:
            if not odd or n % 2:
                bad = lab(w, n) != tgt
                fails += bad
                cnt += bad if q == "fail" else not bad
            n += 1
        v = f(x)
        table.append([x, cnt, round(v, 3)])
        if (cnt > v) if op == "<=" else (cnt < v):
            st["violations"] += 1
            first = first or "x=%d: %s=%d, f(x)=%.4g" % (x, q, cnt, v)
    st["fail_at_xmax"] = fails
    st["table"] = table
    if st["violations"]:
        return _result(ctl, "breaks", "literal", st, first)
    if not fails:
        return _result(ctl, "holds", "literal", st)
    sees = q == "fail" and op == ">=" and f(xs[-1]) > 0
    return _result(ctl, "sees" if sees else "blind", "literal", st, "%d failures up to %d" % (fails, xs[-1]))


RUNNERS = {"identity": run_identity, "chain": run_chain, "pair": run_pair, "density": run_density}


def run(ctl, kind, cand, **kw):
    return RUNNERS[kind](ctl, cand, **kw)

#!/usr/bin/env python3
"""Divergent-map control for closing forests (backlog #140).  Stdlib only.  Dingus47 (Fable 5.2) for @mali.

A generic p-adic affine forest for periodically linear maps T(n) = (a_j n + b_j)/c_j on n = j mod m,
with three closing grammars on a residue class n = r mod M (n = r + M t, t >= 0):

  desc   one form: some forced image T^i(n) = X_i + Y_i t has slope Y_i < M        (stopping-time tree)
  merge  pair (n, n+1): some forced images coincide as affine forms, T^i(n) = T^j(n+1)
  relay  merge, or forced images U = T^i(n), V = T^j(n+1) of equal slope Y with 1 <= |U - V| <= C and
         Y * Fden < Fnum * M: the pair is joined by the |U-V| adjacent helper pairs (U+k, U+k+1), each of
         slope ratio < F to the buyer.  F = 1 is the size rank (well founded).  F > 1 is an affine "price"
         inequality with no well-founded rank behind it: a deliberately unsound control.

A step is forced on a form X + Y t when the branch is the same for every residue of X + gcd(Y, m) Z mod m.
Nothing here is the project's catalogue or its Lean rank; it is the same grammar shape on maps where the answer
is known.  Exact integers throughout.

  ctl.py forest MAP GRAMMAR --levels L [--F a/b] [--C c] [--out DIR]
  ctl.py audit  MAP GRAMMAR --levels L [--F a/b] [--C c] [--N n] [--out DIR]
"""
import sys, os, json, hashlib, argparse
from math import gcd
from fractions import Fraction

# ---------------------------------------------------------------- maps
class Map:
    def __init__(self, name, m, br, div=None, note=""):
        self.name, self.m, self.br, self.div, self.note = name, m, br, div, note
        self.primes = [p for p in range(2, m + 1) if m % p == 0 and all(p % q for q in range(2, p))]
        # forced[(g, x mod g)] = branch or None, for g | m
        self.forced = {}
        for g in range(1, m + 1):
            if m % g: continue
            for x in range(g):
                s = {br[(x + g * k) % m] for k in range(m // g)}
                self.forced[(g, x)] = s.pop() if len(s) == 1 else None
    def step(self, n):
        """T on an integer or a Fraction whose denominator is prime to m."""
        if isinstance(n, int):
            a, b, c = self.br[n % self.m]
            q, rem = divmod(a * n + b, c)
            assert rem == 0
            return q
        res = (n.numerator * pow(n.denominator, -1, self.m)) % self.m
        a, b, c = self.br[res]
        return (a * n + b) / c

def collatz_like(q):
    return {0: (1, 0, 2), 1: (q, 1, 2)}

def planted(k):
    """3x+1 with a planted divergent class: T(n) = 2n when 3^k | n, the shortcut map otherwise."""
    Q = 3 ** k; m = 2 * Q; br = {}
    for r in range(m):
        br[r] = (2, 0, 1) if r % Q == 0 else ((1, 0, 2) if r % 2 == 0 else (3, 1, 2))
    return Map("plant%d" % k, m, br, div=lambda n, Q=Q: n != 0 and n % Q == 0,
               note="T(n)=2n if 3^%d | n, else 3x+1 shortcut" % k)

MAPS = {
    "c31": Map("c31", 2, collatz_like(3), note="3x+1 shortcut map"),
    "c51": Map("c51", 2, collatz_like(5), note="5x+1 shortcut map"),
    "ouro": Map("ouro", 10, {r: ((1, 0, 2) if r % 2 == 0 else (r, 1, 2)) for r in range(10)},
                note="Hughes' decimal last-digit map, shortcut form: odd n -> (d n + 1)/2, d = n mod 10"),
    "mat": Map("mat", 3, {0: (2, 0, 1), 1: (7, 2, 3), 2: (1, -2, 3)}, div=lambda n: n != 0 and n % 3 == 0,
               note="Matthews-type mod-3 map: 2x | (7x+2)/3 | (x-2)/3"),
    "plant1": planted(1), "plant2": planted(2),
}

# ---------------------------------------------------------------- forms
def forced_orbit(mp, X, Y, cap=300):
    out = [(X, Y)]
    m, forced = mp.m, mp.forced
    while len(out) <= cap:
        g = gcd(Y, m)
        br = forced[(g, X % g)]
        if br is None:
            return out, False
        a, b, c = br
        X, r1 = divmod(a * X + b, c); Y, r2 = divmod(a * Y, c)
        assert r1 == 0 and r2 == 0
        out.append((X, Y))
    return out, True          # runaway: forced for ever (no digit is consumed)

def split_prime(mp, orbits):
    """The prime to split by: the least one needed by the arm with the shorter forced orbit (ties: first arm),
    so that no arm waits for ever for a digit the other arm does not need."""
    for orb in sorted(orbits, key=len):
        X, Y = orb[-1]
        g = gcd(Y, mp.m)
        for p in mp.primes:
            if (mp.m // g) % p == 0:
                return p
    raise AssertionError("no split prime")

def test_node(mp, grammar, r, M, Fn, Fd, C):
    """-> (status, info, orbits).  status in LEAF / RUN / OPEN."""
    o1, run1 = forced_orbit(mp, r, M)
    if grammar == "desc":
        for i in range(1, len(o1)):
            if o1[i][1] < M:
                return "LEAF", ("desc", i, 0, o1[i][0], o1[i][1], 0), (o1,)
        return ("RUN" if run1 else "OPEN"), None, (o1,)
    o2, run2 = forced_orbit(mp, r + 1, M)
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
            if Y * Fd >= Fn * M or Y not in byslope: continue
            for X2, j in byslope[Y]:
                d = X2 - X
                if 1 <= abs(d) <= C and (i, j) != (0, 0):
                    key = (Y, abs(d), i + j)
                    if best is None or key < best[0]:
                        best = (key, ("relay", i, j, X, Y, d))
        if best:
            return "LEAF", best[1], (o1, o2)
    return ("RUN" if (run1 or run2) else "OPEN"), None, (o1, o2)

def grow(mp, grammar, levels, Fn=1, Fd=1, C=1, node_cap=3_000_000, log=None):
    """Breadth-first forest.  Returns leaves {(r, M): info}, open list, run list, per-level rows."""
    frontier = [(0, 1, Fraction(1))]
    leaves, runs, rows, tree = {}, [], [], {}
    closed = Fraction(0); runm = Fraction(0); nodes = 0
    for lev in range(levels + 1):
        nxt = []; nl = 0
        for (r, M, mu) in frontier:
            nodes += 1
            st, info, orbs = test_node(mp, grammar, r, M, Fn, Fd, C)
            if st == "LEAF":
                leaves[(r, M)] = info; closed += mu; nl += 1; tree[(r, M)] = 0
            elif st == "RUN":
                runs.append((r, M)); runm += mu; tree[(r, M)] = -1
            else:
                p = split_prime(mp, orbs)
                tree[(r, M)] = p
                if lev < levels:
                    for k in range(p):
                        nxt.append((r + M * k, M * p, mu / p))
                else:
                    nxt.append((r, M, mu))      # stays open at the last level
        openm = 1 - closed
        rows.append((lev, len(frontier), nl, len(nxt) if lev < levels else len(nxt), float(openm), float(runm), str(openm)))
        if log: log("level %2d  nodes %8d  new leaves %7d  open measure %.6f  (runaway part %.6f)" % (lev, len(frontier), nl, openm, runm))
        if lev == levels or not nxt:
            frontier = nxt; break
        if nodes + len(nxt) > node_cap:
            if log: log("node cap reached, stopping at level %d" % lev)
            frontier = nxt; break
        frontier = nxt
    return leaves, [(r, M) for (r, M, mu) in frontier], runs, rows, tree

def find_leaf(tree, n):
    r, M = 0, 1
    while True:
        v = tree.get((r, M))
        if v is None: return None, (r, M)        # below the explored depth: open
        if v == 0: return (r, M), None
        if v == -1: return None, (r, M)
        M2 = M * v; r, M = n % M2, M2

# ---------------------------------------------------------------- semantics
class Fate:
    def __init__(self, mp, esc_bits=200, max_steps=100000):
        self.mp, self.memo, self.esc, self.max = mp, {}, 1 << esc_bits, max_steps
    def __call__(self, n):
        mp, memo = self.mp, self.memo
        path = []; seen = {}
        x = n
        while True:
            if x in memo: lab = memo[x]; break
            if mp.div and isinstance(x, int) and mp.div(x): lab = "DIV"; break
            if x in seen:
                cyc = path[seen[x]:]; lab = "c%s" % min(cyc, key=lambda v: (abs(v), v)); break
            if abs(x) > self.esc or len(path) > self.max: lab = "ESC"; break
            seen[x] = len(path); path.append(x); x = mp.step(x)
        for y in path: memo[y] = lab
        return lab

def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()

def write_leaves(path, leaves):
    with open(path, "w") as f:
        f.write("r\tM\ttype\ti\tj\tX\tY\tdiff\n")
        for (r, M) in sorted(leaves, key=lambda k: (k[1], k[0])):
            f.write("%d\t%d\t%s\t%d\t%d\t%d\t%d\t%d\n" % ((r, M) + leaves[(r, M)]))

def iterate(mp, x, k):
    for _ in range(k): x = mp.step(x)
    return x

def audit(mp, grammar, leaves, tree, N, log, sound=True, world_den=(7, 11), per_leaf=3, leaf_cap=4000, chain_cap=400):
    fate = Fate(mp)
    # 1. replay every leaf identity at integer points, negative points and rational points of the class
    idn = fail = 0
    keys = sorted(leaves, key=lambda k: (k[1], k[0]))
    step = max(1, len(keys) // leaf_cap)
    for (r, M) in keys[::step]:
        typ, i, j, X, Y, d = leaves[(r, M)]
        pts = [t for t in range(per_leaf)] + [-t for t in range(1, per_leaf + 1)]
        for q in world_den:
            if gcd(q, mp.m) == 1: pts += [Fraction(s, q) for s in (1, 2, -3)]
        for t in pts:
            n = r + M * t
            if isinstance(n, Fraction) and n.denominator == 1: n = int(n)
            u = iterate(mp, n, i)
            ok = (u == X + Y * t)
            if typ != "desc":
                v = iterate(mp, n + 1, j)
                ok = ok and (v == X + d + Y * t)
            idn += 1; fail += (not ok)
    log("replay: %d leaf identities at integer, negative and rational points; failures %d" % (idn, fail))
    # 2. fates on 1..N
    stats = {}
    def bump(k, v=1): stats[k] = stats.get(k, 0) + v
    if grammar == "desc":
        for n in range(1, N + 1):
            lf, _ = find_leaf(tree, n)
            lab = fate(n)
            kind = "bad" if lab in ("DIV", "ESC") else "cyc"
            bump(("closed" if lf else "open", kind))
        tot = N
        log("desc fates, n = 1..%d: closed&cycle %d, closed&DIV/ESC %d, open&cycle %d, open&DIV/ESC %d" % (
            N, stats.get(("closed", "cyc"), 0), stats.get(("closed", "bad"), 0), stats.get(("open", "cyc"), 0), stats.get(("open", "bad"), 0)))
        return {"replay": [idn, fail], "desc": {"%s_%s" % k: v for k, v in stats.items()}}
    falses = []
    bad = ("DIV", "ESC")
    for n in range(1, N + 1):
        la, lb = fate(n), fate(n + 1)
        false = la != lb
        lf, _ = find_leaf(tree, n)
        where = "open" if lf is None else leaves[lf][0]
        bump((where, "false" if false else ("true_div" if la in bad else "true_cyc")))
        if false and lf is not None: falses.append(n)
    labs = {}
    for n in range(1, N + 1): labs[fate(n)] = labs.get(fate(n), 0) + 1
    log("labels on 1..%d: %s" % (N, ", ".join("%s: %d" % kv for kv in sorted(labs.items(), key=lambda kv: -kv[1])[:8])))
    for where in ("merge", "relay", "open"):
        log("pairs (n, n+1), n = 1..%d in %-5s classes: %7d true (both on one cycle), %7d true (both DIV/ESC), %7d false" % (
            N, where, stats.get((where, "true_cyc"), 0), stats.get((where, "true_div"), 0), stats.get((where, "false"), 0)))
    # 3. export chains of false buyers lying in closed leaves
    ends = {}; examples = {}; base_max = 0
    for n0 in falses:
        n = n0; seen = {n0}; chain = [n0]; end = None
        for _ in range(chain_cap):
            lf, _ = find_leaf(tree, n)
            if lf is None: end = "open class"; break
            typ, i, j, X, Y, d = leaves[lf]
            if typ == "merge": end = "FALSE MERGE"; break
            t = (n - lf[0]) // lf[1]
            U = X + Y * t; V = U + d
            lo, hi = min(U, V), max(U, V)
            badh = [h for h in range(lo, hi) if fate(h) != fate(h + 1)]
            if not badh: end = "NO FALSE HELPER"; break
            h = badh[0]
            if sound and h >= n:
                end = "base (t below the leaf threshold)"; base_max = max(base_max, n); break
            if h <= 0: end = "helper <= 0"; break
            if h in seen: end = "LOOP"; chain.append(h); break
            seen.add(h); chain.append(h); n = h
        else:
            end = "chain cap (%d hops), last/first = %.3g" % (chain_cap, chain[-1] / chain[0])
            end = "chain cap (%d hops)" % chain_cap
        if end == "open class":
            end = "open class, last helper %s first buyer" % ("below" if chain[-1] < n0 else "ABOVE")
        ends[end] = ends.get(end, 0) + 1
        if end not in examples or len(chain) < len(examples[end]): examples[end] = chain
    log("false buyers in closed leaves: %d; export chains end: %s" % (len(falses), json.dumps(ends, sort_keys=True)))
    if sound: log("largest base buyer met (helper not below buyer): %d" % base_max)
    for e, ch in sorted(examples.items()):
        log("  example [%s]: %s%s" % (e, " -> ".join(str(c) for c in ch[:14]), " ..." if len(ch) > 14 else ""))
    return {"replay": [idn, fail], "pairs": {"%s_%s" % k: v for k, v in stats.items()}, "chain_ends": ends,
            "labels": labs, "examples": {k: v[:40] for k, v in examples.items()}, "base_max": base_max}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["forest", "audit"])
    ap.add_argument("map"); ap.add_argument("grammar", choices=["desc", "merge", "relay"])
    ap.add_argument("--levels", type=int, default=12)
    ap.add_argument("--F", default="1/1"); ap.add_argument("--C", type=int, default=1)
    ap.add_argument("--N", type=int, default=20000)
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    mp = MAPS[a.map]
    Fn, Fd = (int(x) for x in a.F.split("/"))
    tag = "%s_%s_F%d-%d_C%d_L%d" % (a.map, a.grammar, Fn, Fd, a.C, a.levels)
    def log(s):
        print(s, flush=True)
    log("# %s: %s | grammar %s F=%s C=%d levels=%d" % (mp.name, mp.note, a.grammar, a.F, a.C, a.levels))
    leaves, opens, runs, rows, tree = grow(mp, a.grammar, a.levels, Fn, Fd, a.C, log=log)
    log("leaves %d, open nodes %d, runaway nodes %d, max leaf modulus %d" % (len(leaves), len(opens), len(runs), max([M for (_, M) in leaves] or [1])))
    res = {"map": mp.name, "grammar": a.grammar, "F": a.F, "C": a.C, "levels": a.levels,
           "rows": rows, "leaves": len(leaves), "open": len(opens), "runaway": len(runs)}
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        lp = os.path.join(a.out, tag + ".leaves.tsv"); write_leaves(lp, leaves)
        res["leaves_sha256"] = sha(lp)
        log("leaves file %s sha256 %s" % (lp, res["leaves_sha256"]))
    if a.cmd == "audit":
        res["audit"] = audit(mp, a.grammar, leaves, tree, a.N, log, sound=(Fn <= Fd))
    if a.out:
        with open(os.path.join(a.out, tag + ".json"), "w") as f: json.dump(res, f, indent=1, sort_keys=True, default=str)

if __name__ == "__main__":
    main()

"""Ternary forests: a 3-adic class forest on a line b = A + S n (row (2,1)), chains of priced helper links.

Setting (Dingus53, work/line-family; anton's PowerThread*).  With U(n) = T^K(9b - 1) = U0 + 3^u n the lower arm is
T^K(b) = 9 U + kappa (kappa = -16 on anton's line).  A *label* is 3^j U + c (j integer, c in Z[1/3]).  A *hop* is a
priced helper x: P(T^k x) <-> P(T^k(9x - 1)), a link between two labels, valid on one 3-adic class of n (the domain law).
A *leaf* is a class n = r mod 3^e plus a chain of hops joining the lower arm (2, kappa) with the upper arm (0, 0); the
leaves tile Z_3 exactly (Kraft sum 1, pairwise disjoint classes).

Everything is exact integers / Fractions.  A hop is stored as pure data (clock k, the residue xw = x mod 2^k, the lower
label, the catalogue class) and its offset map and domain are DERIVED:
    x = xw + 2^k z,  T^k x = 3^o z + aw,  T^k(9x-1) = 3^(o'+2) z + bw     (aw, bw by integer iteration of xw, 9 xw - 1)
    so (j, c) -> (j + d, 3^d (c - aw) + bw),  d = o' + 2 - o,  and z(n) = z0 + 3^sigma n,
    z0 = (3^j U0 + c - aw)/3^o,  sigma = j + u - o;  x is priced iff z(n) = zeta mod 3^B  (B = max(v3 y, 2)),
    i.e. on the class n = nh mod 3^e_dom, e_dom = max(0, B - sigma)   ("e = o - j + max(beta, 2)" of the paper).
Search: classes are split by DFS (3 children); a class closes when a bidirectional BFS over the hops valid on it joins
the two arms.  Hop pools come from data (`pool_from_leaves`) or from the bounded generator in `ternary_gen`.
"""
from __future__ import annotations

import json
import random  # noqa: F401
from fractions import Fraction as Fr
from math import gcd  # noqa: F401

from .pools import Shield, load_catalogue

CLS_ANY = (0, 1, 0)


def T(x):
    return (3 * x + 1) >> 1 if x & 1 else x >> 1


def fwd(x, k):
    """(T^k x, odd steps) for an integer x."""
    o = 0
    for _ in range(k):
        if x & 1:
            o += 1
        x = T(x)
    return x, o


def v3(n):
    k = 0
    while n % 3 == 0:
        n //= 3
        k += 1
    return k


def v2(n):
    return (n & -n).bit_length() - 1


def endpoint(form, k):
    """affine image of form (c, s) after k steps; needs 2^k | s.  Returns ((c', s'), odd)."""
    c, s = form
    if s % (1 << k):
        raise ValueError("slope not divisible by 2^clock")
    o = 0
    for _ in range(k):
        if c & 1:
            o += 1
            c, s = (3 * c + 1) >> 1, 3 * s >> 1
        else:
            c, s = c >> 1, s >> 1
    return (c, s), o


class Line:
    """b = A + S n with U(n) = T^K(9b-1) = U0 + 3^u n and T^K(b) = 9U + kappa."""

    def __init__(self, A, S, K=32):
        self.A, self.S, self.K = A, S, K
        (self.U0, su), _ = endpoint((9 * A - 1, 9 * S), K)
        (L0, sl), _ = endpoint((A, S), K)
        self.u = v3(su)
        if su != 3 ** self.u or sl != 9 * su:
            raise ValueError("not a ternary line: slopes %d, %d" % (su, sl))
        self.kappa = L0 - 9 * self.U0
        self.root = ((2, Fr(self.kappa)), (0, Fr(0)))      # the two arms to join

    def Uat(self, r):
        return self.U0 + 3 ** self.u * r

    def label_val(self, lab, r):
        """3^j U(r) + c as a Fraction."""
        return Fr(3) ** lab[0] * self.Uat(r) + lab[1]

    def params(self):
        return {"A": self.A, "S": self.S, "K": self.K}


def lab(j, c):
    return (int(j), Fr(c))


def lab_str(l):
    return "(%d,%s)" % (l[0], l[1])


class Hop:
    """pure data; derived fields filled by `derive`.  cls = (g, y, start) catalogue class or None (not re-priced).
    att = (r, e): a class on which the hop is attested (data); used as the domain of non-catalogue hops."""
    __slots__ = ("kind", "src", "k", "xw", "lo", "cls", "att", "up", "o", "dom", "aw", "bw", "d", "z0", "sig", "ow")

    def __init__(self, kind, src, k, xw, lo, cls, att=None):
        self.kind, self.src, self.k, self.xw, self.lo, self.cls, self.att = kind, src, k, xw, lo, cls, att
        self.up = self.dom = None

    def to_json(self):
        return {"kind": self.kind, "src": self.src, "k": self.k, "xw": str(self.xw), "j": self.lo[0], "c": str(self.lo[1]),
                "cls": list(self.cls) if self.cls else None, "att": list(self.att) if self.att else None}

    @staticmethod
    def from_json(d):
        return Hop(d["kind"], d["src"], d["k"], int(d["xw"]), lab(d["j"], Fr(d["c"])),
                   tuple(d["cls"]) if d["cls"] else None, tuple(d["att"]) if d["att"] else None)


def derive(line, h):
    """fill h.up (upper label), h.dom = (e_dom, nh) or None (empty domain)."""
    k, xw = h.k, h.xw
    aw, o = fwd(xw, k)
    bw, o2 = fwd(9 * xw - 1, k)
    h.aw, h.bw, h.o, h.ow = aw, bw, o, o2
    h.d = o2 + 2 - o
    j, c = h.lo
    h.up = (j + h.d, Fr(3) ** h.d * (c - aw) + bw)
    h.z0 = (Fr(3) ** j * line.U0 + c - aw) / 3 ** o
    h.sig = j + line.u - o
    h.dom = _domain(line, h)
    if h.cls is None or h.dom is None:
        pass
    if h.att is not None and h.cls is None and h.dom is not None:
        # non-catalogue hop: the data attests only one class; claim exactly that (conservative)
        r0, e0 = h.att
        e1, n1 = h.dom
        h.dom = (e0, r0 % 3 ** e0) if e0 >= e1 and (r0 - n1) % 3 ** e1 == 0 else None
    return h


def _domain(line, h):
    g, y, st = h.cls if h.cls else CLS_ANY
    a, b = v2(y), v3(y)
    if y != (1 << a) * 3 ** b:
        raise ValueError("catalogue modulus not 2^a 3^b: %d" % y)
    if h.k < max(a, 8) or h.xw % 256 != 2098 % 256 or (h.xw - g) % (1 << a):
        return None
    B = max(b, 2)
    # G mod 3^B: g mod 3^b and 1 mod 9 (2098 mod 2304)
    if b >= 2:
        if (g - 1) % 9:
            return None
        G = g % 3 ** b
    else:
        if b == 1 and (g - 1) % 3:
            return None
        G = 1
    zeta = (G - h.xw) * pow(1 << h.k, -1, 3 ** B) % 3 ** B
    kap = h.z0 - zeta
    sig = h.sig
    if B - sig <= 0:
        return (0, 0) if _v3fr(kap) >= B else None
    f = -kap / Fr(3) ** sig
    if f.denominator % 3 == 0:
        return None
    e = B - sig
    m = 3 ** e
    return (e, f.numerator * pow(f.denominator, -1, m) % m)


def _v3fr(q):
    if q == 0:
        return 10 ** 9
    return v3(q.numerator) - v3(q.denominator)


def valid_on(h, r, e):
    if h.dom is None:
        return False
    e1, n1 = h.dom
    return e >= e1 and (r - n1) % 3 ** e1 == 0


def hop_form(line, h, r, e):
    """the helper x as a form (X, Y) in t on the class n = r + 3^e t (r a residue), or raises if the class is outside the
    domain."""
    if not valid_on(h, r, e):
        raise ValueError("class outside the domain")
    z = h.z0 + Fr(3) ** h.sig * r
    if z.denominator != 1:
        raise ValueError("z not integral")
    ex = h.sig + e
    return h.xw + (int(z) << h.k), ((1 << h.k) * 3 ** ex if ex >= 0 else None)


_PRICE = Shield(E=30)


def priced(line, h, r, e, price=_PRICE):
    """'' or the reason the hop is not priced on the class n = r mod 3^e (catalogue classes only; others: 2304 + budget)."""
    X, Y = hop_form(line, h, r, e)
    if Y is None:
        return "slope"
    cls = h.cls if h.cls else CLS_ANY
    return price.fit(line.A + line.S * r, line.S * 3 ** e, X, Y, cls)


# ------------------------------------------------------------------------------------------------ chain search

def valid_hops(line, pool, r, e):
    return [h for h in pool if valid_on(h, r, e) and not priced(line, h, r, e)]


def find_chain(line, hops, maxdepth=14, node_cap=200000):
    """bidirectional BFS (smaller frontier first) over the label graph of `hops`; returns [(hop, forward)] from the lower
    arm to the upper arm (forward: the step goes lower label -> upper label of the hop), or None."""
    adj = {}
    for h in hops:
        adj.setdefault(h.lo, []).append((h, h.up, True))
        adj.setdefault(h.up, []).append((h, h.lo, False))
    s, t = line.root
    if s == t:
        return []
    pa, pb = {s: None}, {t: None}
    fa, fb = [s], [t]
    depth = 0
    while fa and fb and depth < maxdepth and len(pa) + len(pb) < node_cap:
        if len(fa) <= len(fb):
            fa, meet = _grow(adj, fa, pa, pb)
        else:
            fb, meet = _grow(adj, fb, pb, pa)
        depth += 1
        if meet is not None:
            left, x = [], meet
            while pa[x] is not None:
                h, fw, prev = pa[x]
                left.append((h, fw))
                x = prev
            left.reverse()
            right, x = [], meet
            while pb[x] is not None:
                h, fw, prev = pb[x]
                right.append((h, not fw))
                x = prev
            return left + right
    return None


def _grow(adj, frontier, mine, other):
    new = []
    for x in frontier:
        for h, y, fw in adj.get(x, ()):
            if y in mine:
                continue
            mine[y] = (h, fw, x)
            if y in other:
                return new, y
            new.append(y)
    return new, None


class Leaf:
    __slots__ = ("r", "e", "chain")

    def __init__(self, r, e, chain):
        self.r, self.e, self.chain = r, e, chain


def forest(line, pool, emax, maxdepth=14, log=None, root=(0, 0), node_budget=None):
    """DFS over 3-adic classes; returns (leaves, open_classes).  Hops are filtered by domain once per class."""
    for h in pool:
        if h.up is None:
            derive(line, h)
    leaves, opened, stack, nodes = [], [], [root], 0
    while stack:
        r, e = stack.pop()
        nodes += 1
        if node_budget and nodes > node_budget:
            opened.append((r, e))
            opened.extend(stack)
            break
        hs = valid_hops(line, pool, r, e)
        ch = find_chain(line, hs, maxdepth)
        if ch is not None:
            leaves.append(Leaf(r, e, ch))
            if log:
                log("leaf n = %d mod 3^%d, %d hops" % (r, e, len(ch)))
        elif e < emax:
            for dgt in (2, 1, 0):
                stack.append((r + dgt * 3 ** e, e + 1))
        else:
            opened.append((r, e))
    leaves.sort(key=lambda L: (L.e, L.r))
    return leaves, opened


# ------------------------------------------------------------------------------------------------ checks

def tiling(classes):
    """classes = [(r, e)]: exact Kraft sum and pairwise disjointness (prefix-free in the 3-adic digit tree)."""
    kraft = sum(Fr(1, 3 ** e) for r, e in classes)
    cs = sorted(classes, key=lambda c: c[1])
    for i, (r, e) in enumerate(cs):
        for r2, e2 in cs[:i]:
            if (r - r2) % 3 ** e2 == 0:
                return kraft, False
    return kraft, True


def replay_leaf(line, leaf, price=_PRICE):
    """independent integer replay of one leaf: every hop's helper form is rebuilt in t, iterated k steps as integer
    forms (both x and 9x-1), the end forms must equal the chain labels, consecutive hops must join, the chain must run
    from T^K(b) to T^K(9b-1), and the price must pass.  Returns '' or the first failure."""
    r, e = leaf.r, leaf.e
    Ab, Sb = line.A + line.S * r, line.S * 3 ** e
    (up, su), _ = endpoint((9 * Ab - 1, 9 * Sb), line.K)
    (lo, sl), _ = endpoint((Ab, Sb), line.K)

    def lform(l):
        j, c = l
        v = Fr(3) ** j * up + c
        return v, Fr(3) ** j * su

    cur = (Fr(lo), Fr(sl))
    for i, (h, fw) in enumerate(leaf.chain):
        if (h.dom is None) or not valid_on(h, r, e):
            return "hop %d: class outside the domain" % i
        X, Y = hop_form(line, h, r, e)
        if Y is None:
            return "hop %d: negative slope exponent" % i
        why = price.fit(Ab, Sb, X, Y, h.cls if h.cls else CLS_ANY)
        if why:
            return "hop %d: price (%s)" % (i, why)
        f1, _ = endpoint((X, Y), h.k)
        f2, _ = endpoint((9 * X - 1, 9 * Y), h.k)
        if (Fr(f1[0]), Fr(f1[1])) != lform(h.lo) or (Fr(f2[0]), Fr(f2[1])) != lform(h.up):
            return "hop %d: end forms differ from the labels" % i
        a, b = (f1, f2) if fw else (f2, f1)
        if (Fr(a[0]), Fr(a[1])) != cur:
            return "hop %d: does not continue the chain" % i
        cur = (Fr(b[0]), Fr(b[1]))
    if cur != (Fr(up), Fr(su)):
        return "chain does not end at the upper arm"
    # integer spot check: t = 0, 1, 2
    for t in (0, 1, 2):
        v = lo + sl * t
        w = up + su * t
        a, b = v, w
        for h, fw in leaf.chain:
            X, Y = hop_form(line, h, r, e)
            x = X + Y * t
            lx, _ = fwd(x, h.k)
            ly, _ = fwd(9 * x - 1, h.k)
            lo_l, up_l = (lx, ly)
            src, dst = (lo_l, up_l) if fw else (up_l, lo_l)
            if src != a:
                return "integer replay: hop does not continue at t=%d" % t
            a = dst
        if a != w:
            return "integer replay: chain misses the upper arm at t=%d" % t
    return ""


# ------------------------------------------------------------------------------------------------ pools from data

def _cat_index(path=None):
    idx = {}
    for (x, y, st), rec in load_catalogue(path).items():
        p = rec.split(":")
        if p[0] == "I":
            idx[(p[1], int(p[2]))] = (x, y, st)
    return idx


def _paired_ok():
    try:
        from .ternary_paired import load
        load()
        return True
    except OSError:
        return False


def cls_of_src(src):
    from .ternary_paired import cls_of_src as f
    return f(src)


def pool_from_leaves(line, leaves, catalogue=None, paired=True):
    """hops of anton's leaves (work/line-family/leaves119.json; offsets of `extract.py`), deduplicated by (k, xw, lower
    label, catalogue class).  Interior ('J') hops keep their catalogue class and get their derived domain; the others
    P hops get the refined class of ternary_paired (derived domain); F, D, V (priced by Floor disjuncts the catalogue does not hold) are kept with the attested leaf class as domain."""
    cat = _cat_index(catalogue)
    paired = paired and _paired_ok()
    out, seen = [], {}
    for lf in leaves:
        r0, m0 = lf["r"], lf["m"]
        e0 = v3(m0)
        for hd in lf["hops"]:
            k = hd["k"]
            X, Y = int(hd["form"][0]), int(hd["form"][1])
            xw = X % (1 << k)
            (a1, s1), _ = endpoint((X, Y), k)
            j = v3(s1) - line.u - e0
            c = Fr(a1) - Fr(3) ** j * line.Uat(r0)
            cls = None
            if hd["kind"] == "J":
                bk, i = hd["src"][:-1].split("[")
                bk = bk[:-4] if bk.endswith("Path") else bk
                cls = cat[(bk, int(i))]
            elif hd["kind"] == "P" and paired:
                cls = cls_of_src(hd["src"])
            key = (k, xw, j, c, cls, hd["kind"], None if cls else (r0 % 3 ** e0, e0))
            if key in seen:
                continue
            h = Hop(hd["kind"], hd["src"], k, xw, (j, c), cls, (r0 % 3 ** e0, e0))
            derive(line, h)
            seen[key] = h
            out.append(h)
    return out


def load_pool(path):
    return [Hop.from_json(d) for d in json.load(open(path))]


def save_pool(pool, path):
    json.dump([h.to_json() for h in pool], open(path, "w", newline="\n"))

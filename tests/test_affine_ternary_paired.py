"""Paired (P) hops: refined classes, anton's 229 P hops against the derived data, generator recall, negative controls."""
import json
import random
from fractions import Fraction
from pathlib import Path

import pytest

from principia.affine import ternary as TN, ternary_gen as TG, ternary_paired as TP
from principia.affine.pools import class_ok

ROOT = Path(__file__).resolve().parent.parent
LEAVES = ROOT / "work" / "line-family" / "leaves119.json"
A0, S0 = 3512105790603346, 2 ** 32 * 3 ** 13


def test_snapshot_and_refine():
    d = TP.load()
    assert len(d["paired"]) == 199 and len(d["comp"]) == 787
    f = (345682, 419904)                       # of729_600
    g = tuple(d["paired"]["of729_600"][2][0])
    ys = tuple(d["comp"]["of81_28"][0])
    g0, g1 = g
    c, y, st = TP.refine(f, g, ys)
    assert st == g0 and y % g1 == 0
    # every member x = g0 + g1 u of the class has f(u) = companion gate (mod s); a non-member does not
    for t in range(5):
        u = (c - g0) // g1 + (y // g1) * t
        assert (f[0] + f[1] * u - ys[0]) % ys[1] == 0
    u = (c - g0) // g1 + 1
    assert (f[0] + f[1] * u - ys[0]) % ys[1] != 0
    # unsolvable alignment: companion constant off by a unit of gcd(f1, s)
    assert TP.refine((1, 6), (1, 2), (0, 4)) is None
    assert TP.refine((1, 6), (1, 2), (3, 4)) is not None


@pytest.fixture(scope="module")
def anton():
    if not LEAVES.exists():
        pytest.skip("work/line-family/leaves119.json missing")
    line = TN.Line(A0, S0)
    with open(LEAVES) as fh:
        raw = json.load(fh)
    return line, raw, TN.pool_from_leaves(line, raw)


def _p_hops(line, raw):
    for lf in raw:
        r0, e0 = lf["r"], TN.v3(lf["m"])
        for hd in lf["hops"]:
            if hd["kind"] != "P":
                continue
            k, X, Y = hd["k"], int(hd["form"][0]), int(hd["form"][1])
            (a1, s1), _ = TN.endpoint((X, Y), k)
            j = TN.v3(s1) - line.u - e0
            c = Fraction(a1) - Fraction(3) ** j * line.Uat(r0)
            h = TN.Hop("P", hd["src"], k, X % (1 << k), (j, c), TN.cls_of_src(hd["src"]), (r0 % 3 ** e0, e0))
            TN.derive(line, h)
            yield hd, h, X, Y, r0 % 3 ** e0, e0


def test_all_229_p_hops_match_the_data(anton):
    line, raw, pool = anton
    n = 0
    for hd, h, X, Y, r, e in _p_hops(line, raw):
        n += 1
        lo = (hd["jout"], Fraction(hd["cout"])) if hd["back"] else (hd["jin"], Fraction(hd["cin"]))
        up = (hd["jin"], Fraction(hd["cin"])) if hd["back"] else (hd["jout"], Fraction(hd["cout"]))
        assert h.lo == lo and h.up == up                  # derived upper label = anton's
        assert class_ok(X, Y, h.cls)                      # the helper lies in its refined class
        assert h.dom is not None and TN.valid_on(h, r, e)  # attested leaf class inside the derived domain
        assert TN.priced(line, h, r, e) == ""
    assert n == 229


def test_negative_controls(anton):
    line, raw, pool = anton
    hd, h, X, Y, r, e = next(_p_hops(line, raw))
    g, y, st = h.cls
    # a helper off the class (shifted by one unit of the 2-adic part) or with a slope short of the modulus is not priced
    assert class_ok(X + y, Y, h.cls)                    # shifting by the modulus stays in the class
    assert not class_ok(X + 1, Y, h.cls)
    assert not class_ok(X, Y // 2, h.cls) or Y // 2 % y == 0
    # corrupted xw: the derived upper label (or the domain) changes
    h2 = TN.Hop("P", h.src, h.k, h.xw ^ (1 << 3), h.lo, h.cls, h.att)
    TN.derive(line, h2)
    assert h2.dom is None or h2.up != h.up
    # without the refined class the attested class stays the only claim (old behaviour)
    h3 = TN.Hop("P", h.src, h.k, h.xw, h.lo, None, h.att)
    TN.derive(line, h3)
    assert h3.dom is None or h3.dom == (h.att[1], h.att[0] % 3 ** h.att[1])
    # replay refuses a leaf whose P hop is moved off its domain
    leaf = next(L for L in TN.forest(line, pool, emax=9)[0] if any(x.kind == "P" for x, _ in L.chain))
    assert TN.replay_leaf(line, leaf) == ""
    assert TN.replay_leaf(line, TN.Leaf((leaf.r + 3 ** (leaf.e - 1)) % 3 ** leaf.e, leaf.e, leaf.chain)) != ""


def test_generator_recall_on_anton_p_hops(anton):
    line, raw, pool = anton
    P = [h for h in pool if h.kind == "P"]
    random.Random(5).shuffle(P)
    sample = P[:10]
    found = 0
    for h in sample:
        hit = False
        for up in (False, True):
            lab, o = (h.up, h.ow) if up else (h.lo, h.o)
            res = TG.gen_cell(line, lab, h.cls, h.k, o, maxnodes=3_000_000, upper=up, L=14, kind="P")
            for r in res:
                assert r.kind == "P" and r.dom is not None and (r.up == lab if up else r.lo == lab)
            hit = hit or any(r.xw == h.xw and r.lo == h.lo and r.cls == h.cls for r in res)
        found += hit
    assert found == len(sample)


def test_paired_scan_makes_p_hops_on_neighbour():
    nb = TN.Line(A0 + 2 ** 32 * 3 ** 10, S0)
    cl = TG.paired_classes(0, 26, nb.A << 30)
    assert cl
    hops = list(TG.scan_label(nb, (0, Fraction(0)), cl[:1], (74, 80), False, 9, 100000, engine="auto", kind="P"))
    assert hops and all(h.kind == "P" and h.dom is not None for h in hops)

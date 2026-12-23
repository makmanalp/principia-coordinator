"""Ternary forest: pool-from-data recovers anton's 119 leaves, the generator re-finds hops, negative controls."""
import json
import pathlib
import random
import threading
import warnings
from fractions import Fraction

import pytest

from principia.affine import ternary as TN, ternary_gen as TG

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAVES = ROOT / "work" / "line-family" / "leaves119.json"
A0, S0 = 3512105790603346, 2 ** 32 * 3 ** 13
pytestmark = pytest.mark.skipif(not LEAVES.exists(), reason="work/line-family/leaves119.json missing")


@pytest.fixture(scope="module")
def data():
    line = TN.Line(A0, S0)
    with open(LEAVES) as fh:
        raw = json.load(fh)
    pool = TN.pool_from_leaves(line, raw)
    return line, raw, pool


@pytest.fixture(scope="module")
def forest(data):
    line, raw, pool = data
    return TN.forest(line, pool, emax=9)


def test_line(data):
    line = data[0]
    assert (line.u, line.kappa) == (31, -16)


def test_hop_offsets_and_domains_match_data(data):
    line, raw, pool = data
    assert len(pool) == 503      # 580 distinct data hops; P hops with the same refined class merge (229 -> 152)
    for h in pool:      # derived domain contains the attested class
        r0, e0 = h.att
        e1, n1 = h.dom
        assert e0 >= e1 and (r0 - n1) % 3 ** e1 == 0


def test_forest_recovers_all_119_leaves(data, forest):
    line, raw, pool = data
    leaves, opened = forest
    assert not opened and len(leaves) == 119
    assert TN.tiling([(L.r, L.e) for L in leaves]) == (1, True)
    assert {(L.r, L.e) for L in leaves} == {(x["r"] % x["m"], TN.v3(x["m"])) for x in raw}


def test_replay_spot_check_and_all(data, forest):
    line = data[0]
    for L in forest[0]:
        assert TN.replay_leaf(line, L) == ""


def test_negative_controls(data, forest):
    line = data[0]
    leaves = [L for L in forest[0] if len(L.chain) >= 3 and all(h.kind == "J" for h, _ in L.chain)]
    L = leaves[0]
    # wrong class: shift r by one 3-adic digit below the domain
    bad = TN.Leaf((L.r + 3 ** (L.e - 1)) % 3 ** L.e, L.e, L.chain)
    assert TN.replay_leaf(line, bad) != ""
    # corrupted hop: flip a bit of the residue xw
    h, fw = L.chain[1]
    h2 = TN.Hop(h.kind, h.src, h.k, h.xw ^ (1 << 20), h.lo, h.cls, h.att)
    TN.derive(line, h2)
    assert TN.replay_leaf(line, TN.Leaf(L.r, L.e, [L.chain[0], (h2, fw)] + L.chain[2:])) != ""
    # wrong direction
    assert TN.replay_leaf(line, TN.Leaf(L.r, L.e, [(L.chain[0][0], not L.chain[0][1])] + L.chain[1:])) != ""
    # dropped hop
    assert TN.replay_leaf(line, TN.Leaf(L.r, L.e, L.chain[1:])) != ""
    # tiling: overlapping or missing classes are noticed
    assert TN.tiling([(0, 1), (0, 2)])[1] is False
    assert TN.tiling([(0, 1), (1, 1)])[0] != 1


def test_neighbour_line_transfers_no_leaf(data):
    line, raw, pool = data
    nb = TN.Line(A0 + 2 ** 32 * 3 ** 10, S0)
    for h in pool:
        TN.derive(nb, h)
    leaves, opened = TN.forest(nb, pool, emax=6)
    assert leaves == [] and len(opened) == 3 ** 6       # Dingus53's R2: the table alone closes nothing


def test_generator_refinds_hops(data):
    line, raw, pool = data
    J = [h for h in pool if h.kind == "J"]
    random.Random(7).shuffle(J)
    found = tried = 0
    for h in J[:6]:
        for up in (False, True):
            lab, o = (h.up, h.ow) if up else (h.lo, h.o)
            res = TG.gen_cell(line, lab, h.cls, h.k, o, maxnodes=300000, upper=up, L=14)
            tried += 1
            found += any(r.xw == h.xw and r.lo == h.lo for r in res)
            for r in res:               # every generated hop is exactly what derive says it is
                assert r.dom is not None and (r.up == lab if up else r.lo == lab)
    assert found >= tried - 2


ENGINE = "c" if TG.compile_core() else "python"  # the C core when it builds, else the Python reference


def _generated_pool(nb, cl, labels, rng, budget_s):
    pool = []
    for lab in labels:
        for up in (False, True):
            pool += list(TG.scan_label(nb, lab, cl, rng, up, 9, 100000, budget_s=budget_s, engine=ENGINE))
    return pool


def test_generated_pool_replays_on_a_neighbour():
    """Small version of the pipeline (generated pool -> forest -> replay), ~1 s: every leaf it closes replays clean."""
    nb = TN.Line(A0 + 2 ** 32 * 3 ** 10, S0)
    pool = _generated_pool(nb, TG.classes_of()[:1], ((2, Fraction(-16)), (0, Fraction(0))), (67, 68), 5)
    assert pool and all(h.dom is not None for h in pool)
    leaves, _ = TN.forest(nb, pool, emax=4)
    for L in leaves:
        assert TN.replay_leaf(nb, L) == ""


@pytest.mark.heavy
def test_generated_pool_closes_a_neighbour_leaf():
    """The full run (opt-in: -m heavy, ~1 min): the generated pool really closes leaves on the neighbour line."""
    nb = TN.Line(A0 + 2 ** 32 * 3 ** 10, S0)
    pool = _generated_pool(nb, TG.classes_of()[:12], ((2, Fraction(-16)), (0, Fraction(0))), (77, 79), 6)
    leaves, _ = TN.forest(nb, pool, emax=9)
    assert leaves
    for L in leaves:
        assert TN.replay_leaf(nb, L) == ""


# ---- C core (ternary_core.c) against the Python reference -------------------------------------------------------------
needs_cc = pytest.mark.skipif(TG.compile_core() is None, reason="no C compiler")


def _key(hs):
    return {(h.k, h.xw, h.lo, h.up, h.dom) for h in hs}


@needs_cc
def test_c_core_equals_python_on_recall_sample(data):
    line, raw, pool = data
    J = [h for h in pool if h.kind == "J"]
    random.Random(7).shuffle(J)
    eng = TG.make_engine("c")
    try:
        for h in J[:6]:
            for up in (False, True):
                lab, o = (h.up, h.ow) if up else (h.lo, h.o)
                a = TG.gen_cell(line, lab, h.cls, h.k, o, maxnodes=300000, upper=up, L=14)
                b = TG.gen_cell(line, lab, h.cls, h.k, o, maxnodes=300000, upper=up, L=14, engine=eng)
                assert _key(a) == _key(b)
                assert any(r.xw == h.xw and r.lo == h.lo for r in b) or not any(r.xw == h.xw for r in a)
    finally:
        eng.close()


@needs_cc
def test_c_core_equals_python_scan_both_orientations_and_procs():
    nb = TN.Line(A0 + 2 ** 32 * 3 ** 10, S0)
    cl = TG.classes_of()[:1]
    found = 0
    for lab in ((2, Fraction(-16)), (0, Fraction(0))):
        for up in (False, True):
            sp, sc, sp2 = {}, {}, {}
            a = list(TG.scan_label(nb, lab, cl, (67, 68), up, 9, 100000, stats=sp, engine="python"))
            b = list(TG.scan_label(nb, lab, cl, (67, 68), up, 9, 100000, stats=sc, engine="c"))
            c = list(TG.scan_label(nb, lab, cl, (67, 68), up, 9, 100000, stats=sp2, engine="c", procs=2))
            assert _key(a) == _key(b) == _key(c)
            found += len(a)
            assert sp["cells"] == sc["cells"] == sp2["cells"] and sp["done"] and sc["done"] and sp2["done"]
            assert sp["trunc"] == sc["trunc"]
    assert found  # the comparison is not between empty sets


@needs_cc
def test_c_core_truncation_and_out_of_range_fall_back():
    nb = TN.Line(A0 + 2 ** 32 * 3 ** 10, S0)
    cls = TG.classes_of()[0]
    eng = TG.make_engine("c")
    try:
        st1, st2 = {}, {}
        a = TG.gen_cell(nb, (2, Fraction(-16)), cls, 80, 20, maxnodes=500, stats=st1)
        b = TG.gen_cell(nb, (2, Fraction(-16)), cls, 80, 20, maxnodes=500, stats=st2, engine=eng)
        assert _key(a) == _key(b) and st1["truncated"] == st2["truncated"] is True
        # k beyond the core's 120-bit words: Python path answers (no engine call)
        assert TG.gen_cell(nb, (2, Fraction(-16)), cls, 130, 40, maxnodes=1000, engine=eng) is not None
    finally:
        eng.close()


def _procs_scan(engine, procs):
    """a small real window: both labels and orientations, two (class, k) tasks each, in this process or in a pool."""
    nb = TN.Line(A0 + 2 ** 32 * 3 ** 10, S0)
    hops, counts = [], []
    for lab in ((2, Fraction(-16)), (0, Fraction(0))):
        for up in (False, True):
            st = {}
            hops += [(h.k, h.xw, h.lo, h.up, h.dom) for h in TG.scan_label(
                nb, lab, TG.classes_of()[:1], (67, 68), up, 9, 100000, stats=st, engine=engine, procs=procs)]
            assert st["done"]
            counts.append((st["cells"], st["nodes"], st["cands"], st["trunc"]))
    return hops, counts


@pytest.mark.parametrize("engine", ["python", "auto"])
def test_scan_procs_two_gives_the_same_hops(engine):
    one = _procs_scan(engine, 1)
    assert one[0] and one == _procs_scan(engine, 2)


def test_scan_workers_do_not_fork_a_threaded_parent():
    """#396 follow-up: the pool used fork, which Python 3.12+ warns about in a multi-threaded process."""
    stop = threading.Event()
    thread = threading.Thread(target=stop.wait)
    thread.start()
    try:
        with warnings.catch_warnings(record=True) as seen:  # "error" would not fail: CPython swallows this one
            warnings.simplefilter("always")
            assert _procs_scan("python", 2)[0]
    finally:
        stop.set()
        thread.join()
    assert not [str(w.message) for w in seen if "fork()" in str(w.message)]

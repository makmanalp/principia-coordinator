"""principia.affine: unit tests (fast, Python engine) and heavy reproductions (-m heavy)."""
import json
import os
import pathlib
import shutil

import pytest

from principia.affine import checks, config, contacts, forest, labels, pools, ray
from principia.affine.forms import Form, T, iterate, normal, parity_word, sc, step_form

DATA = pathlib.Path(__file__).resolve().parent / "data"
RAYS = pathlib.Path(__file__).resolve().parent.parent / "principia" / "affine" / "rays"
C_A, C_S = 12795861003431698, 2 ** 29 * 3 ** 16
C_SHA = "f36ea2489cba3771c1f7bc8cb199548249c765f1cde5952d32f01e4c256f678b"


# ---------------------------------------------------------------- forms

def test_normal_clock_word_and_steps():
    n = normal(5, 8)                     # 5 + 8t: 5 -> 8 -> 4 -> 2 (+ slope 8 -> 12 -> 6 -> 3)
    assert (n.a, n.k, n.clock, n.word) == (2, 1, 3, 0b001)
    for t in range(20):                  # forced steps agree with the integer orbit
        x = 5 + 8 * t
        for _ in range(3):
            x = sc(x)
        assert x == 2 + 3 * t
    with pytest.raises(ValueError):
        normal(1, 10)


def test_iterate_matches_step_form_and_integers():
    a, k = 7, 2
    for res in range(32):
        A, s = a, 3 ** k
        for i in range(5):
            A, s = step_form(A, s, (res >> i) & 1)
        assert (A, s) == (lambda r: (r[0], 3 ** r[1]))(iterate(a, k, res, 5))
        for q in range(3):
            x = a + 3 ** k * (res + 32 * q)
            w = 0
            for i in range(5):
                w |= (x & 1) << i
                x = sc(x)
            assert x == A + s * q and w == parity_word(a, k, res, 5)


def test_form_helpers():
    f = Form(3, 4)
    assert f.partner() == Form(26, 36) and f.split(1) == Form(7, 8) and f.at(2) == 11


# ---------------------------------------------------------------- contacts

def test_anton_first_contact_counts():
    assert contacts.template_counts(10) == [1, 2, 8, 19, 60, 139, 420, 1048, 2961, 7764]
    tm = contacts.templates(5)
    assert (0, 1, 4) in tm[2] and (0, 1, 5) in tm[4]


def test_templates_complete_and_sound_small():
    D, bound = 6, 1 << 9
    tm = contacts.templates(D)
    for d in range(1, D + 1):            # every template is a first contact at exactly d
        for h, v, u in tm[d - 1]:
            for X in (u, u + (1 << d), u + 5 * (1 << d)):
                Y = 3 ** h * X + v
                if X != Y:
                    assert contacts.first_contact_depth(X, Y) == d, (h, v, u, X)
    for x in range(1, bound):            # every pair meeting first at d <= D is covered by a template
        for y in range(x + 1, bound):
            d = contacts.first_contact_depth(x, y, D)
            if d is None or d == 0:
                continue
            M = 1 << d
            ok = False
            for X, Y in ((x, y), (y, x)):
                for h in range(0, 12):
                    v = Y - 3 ** h * X
                    if (h > 0 or v > 0) and (h, v, X % M) in tm[d - 1]:
                        ok = True
            assert ok, (x, y, d)


def test_partners_meet_first_at_depth():
    tm = contacts.templates(6)
    a, k, d = 11, 2, 6
    n = 0
    for r, P, tpl, side in contacts.partners(a, k, d, tm[d - 1]):
        for q in range(2):
            R = r + (q << d)
            assert contacts.first_contact_depth(a + 3 ** k * R, P.at(R)) == d
        n += 1
    assert n >= len(tm[d - 1])


def test_first_meeting_arms():
    leaves, opened = contacts.first_meeting(Form(1, 2), Form(2, 4), 4)
    assert opened == [] and leaves == [(0, 0, 1, 2)]       # T(1 + 2t) = 2 + 3t = T^2(2 + 4t)
    B, B9 = contacts.arms(C_A, C_S)
    lv, op = contacts.first_meeting(B, B9, 6)
    assert len(lv) + len(op) <= 64


# ---------------------------------------------------------------- pools

def test_catalogue_snapshot():
    cat = pools.load_catalogue()
    assert len(cat) == 589
    kinds = {r[0] for r in cat.values()}
    assert kinds == {"I", "D"} and sum(r[0] == "D" for r in cat.values()) == 13


def test_price_registry_and_reasons():
    p = pools.get_price("shield")
    assert isinstance(p, pools.Shield) and p.E == 30
    assert pools.get_price({"name": "low2304", "E": 29}).E == 29
    assert isinstance(pools.get_price("principia.affine.pools:Unmarked"), pools.Unmarked)
    with pytest.raises(KeyError):
        pools.get_price("nope")
    cls = (2098, 2304, 0)
    assert p.fit(1, 1, 2097, 2304, cls) == "low"
    assert p.fit(1, 1, 1522 + 2304 * 0 + 576, 2304, cls) in ("low", "raised")
    assert p.fit(1, 1, 2098, 2304, cls) == "raised"            # gcd(Y, 9437184) = 2304 hits 6010930
    Y = 9437184
    assert p.fit(10 ** 9, 10 ** 9, 2098, 7 * Y, (0, 7, 0)) == "class"
    assert p.fit(1, 1, 2098, 256 * Y, cls) == "budget"
    assert p.fit(10 ** 9, 10 ** 9, 2098, Y, cls) == ""


def test_generate_subset_all_fit():
    cat = pools.load_catalogue()
    sub = dict([kv for kv in sorted(cat.items()) if pools._crt(kv[0][0], kv[0][1], 2098, 2304)][:4])
    price = pools.get_price("unmarked")
    rows = pools.generate(C_A, C_S, price, sub)
    assert rows
    for X, Y, cls, rec in rows:
        assert cls in sub and rec == sub[cls] and price.fit(C_A, C_S, X, Y, cls) == ""
    keep, why = pools.filter_pool(C_A, C_S, rows + rows[:3], price, sub)
    assert len(keep) == len(rows) and why == {"duplicate": 3}


# ---------------------------------------------------------------- labels, forest, checks on target c (used helpers)

@pytest.fixture(scope="module")
def cused():
    rows = pools.read_pool(DATA / "affine_c_used.tsv.gz")
    lab = labels.build(C_A, C_S, [(X, Y) for X, Y, _c, _r in rows])
    return rows, lab


def test_labels_components(cused):
    rows, lab = cused
    assert len(rows) == 817 and len(lab) == 1039 and lab.ncomp == 222
    assert lab.L[0][2] == 0 and lab.L[lab.R1][2] == 1 and lab.L[lab.R1][:2] == T(9 * C_A - 1, 9 * C_S)
    comps = [c for a, k, c in lab.L]
    assert comps == sorted(comps)


def test_py_forest_reproduces_c_and_replays(cused, tmp_path):
    rows, lab = cused
    r = forest.py_forest(lab.L, lab.ncomp, 24)
    (tmp_path / "l.txt").write_bytes(r.leaf_text().encode())
    assert checks.sha256_file(tmp_path / "l.txt") == C_SHA and not r.opened
    helpers = {(X, Y): (c, rec) for X, Y, c, rec in rows}
    used, st = checks.replay(C_A, C_S, helpers, r.leaves, r.wit)
    assert st["hops"] == 761 and len(used) == 817
    assert checks.tiling(r.leaves).startswith("leaf masses")
    rd = checks.rd_curve(r.leaves)
    assert [x[1] for x in rd] == [1, 2, 4, 8, 14, 21, 26, 27, 6, 0]
    assert [x[2] for x in rd] == [0, 0, 0, 0, 2, 7, 16, 25, 48, 12]
    bad = [list(w) for w in r.wit]
    u, v = bad[0][0]
    bad[0][0] = (u, (v + 1) % len(lab))
    with pytest.raises(checks.ReplayError):
        checks.replay(C_A, C_S, helpers, r.leaves, bad)


def test_cylinders_and_c_core_agree(cused, tmp_path):
    rows, lab = cused
    lp = tmp_path / "labels.txt"
    lab.write(lp)
    ref = forest.py_forest(lab.L, lab.ncomp, 24)
    for P, eng in ((2, "py"),) + (((0, "c"), (3, "c")) if shutil.which("cc") else ()):
        r = forest.run_forest(str(lp), 24, P=P, jobs=2, engine=eng)
        assert r.leaves == ref.leaves and r.wit == ref.wit, (P, eng)


def test_classes_restriction(cused):
    rows, lab = cused
    cls = [(3, 2), (5, 4)]
    r = forest.py_forest(lab.L, lab.ncomp, 24, cls)
    assert checks.tiling(r.leaves, cls).startswith("every one of the 2")
    full = forest.py_forest(lab.L, lab.ncomp, 24, witness=False)
    inside = [x for x in full.leaves if forest.in_domain(x[0], x[1], cls)]
    assert set(r.leaves) == set(inside)
    assert forest.cylinder_classes(0, 2, cls) == [] and forest.cylinder_classes(3, 2, cls) == [(3, 2)]
    assert forest.cylinder_classes(1, 2, cls) == [(5, 4)] and forest.cylinder_classes(7, 3, cls) == [(7, 3)]


def test_tiling_detects_overlap_and_gaps():
    with pytest.raises(checks.ReplayError):
        checks.tiling([(0, 1), (0, 2), (1, 1)])
    with pytest.raises(checks.ReplayError):
        checks.tiling([(0, 1)])


# ---------------------------------------------------------------- config, pipeline, cli

def test_config_parse(tmp_path):
    assert config.parse_int("2^30*3^11") == 2 ** 30 * 3 ** 11 == config.parse_int("2**30*3**11")
    (tmp_path / "r.json").write_text(json.dumps({"name": "x", "A": 5, "S": "2^3", "price": "any"}))
    c = config.load(tmp_path / "r.json")
    assert (c.A, c.S, c.price) == (5, 8, {"name": "any"})
    for r in ("line372-v1", "line372-v2", "k24a", "k24b", "k18c"):
        c = config.load(RAYS / (r + ".toml"))
        assert c.A > 0 and os.path.exists(c.path(c.classes)) if c.classes else c.A > 0


def test_pipeline_end_to_end(tmp_path):
    cfg = config.from_dict({"name": "cu", "A": C_A, "S": C_S, "limit": 24, "price": "unmarked",
                            "pool": {"source": str(DATA / "affine_c_used.tsv.gz")}, "forest": {"engine": "py"}})
    s = ray.run(cfg, str(tmp_path), log=lambda *a: None)
    assert s["leaves_sha256"] == C_SHA and s["replay"]["hops"] == 761
    m = json.loads((tmp_path / "manifest.json").read_text())
    assert m["files"]["leaves.txt"] == C_SHA and m["params"]["result"]["open"] == 0
    assert (tmp_path / "used.tsv").exists() and (tmp_path / "rd.tsv").exists()


def test_cli_contacts(capsys):
    from principia.affine import cli
    assert cli.main(["contacts", "--depth", "4"]) == 0
    assert capsys.readouterr().out.split() == ["1", "1", "2", "2", "3", "8", "4", "19"]


def test_lean_stub():
    from principia.affine import lean
    with pytest.raises(NotImplementedError):
        lean.export_shards()


# ---------------------------------------------------------------- slow reproductions (minutes each; GBs of RAM)

SHAS = {
    "k18c": C_SHA,
    "k24b": "d3913b1d27a1130fdb6cbf0b74d94320255ce408b18062ac204baad29140ae1d",
    "k24a": "1e105fa16e7b276cdcff16c47b506697f1d3e8f3d09d286a840860d1b72ce5e5",
    "line372-v1": "ef14bb16a04eea2f9a19cd4973bbb87cf110934c12ce6ef8f58936c8e019a540",
    "line372-v2": "463d0c9044c80c8c9b00e51640c716f770cb86ddc76b9767b1246645e69b2a4a",
}


@pytest.mark.heavy
@pytest.mark.parametrize("name", sorted(SHAS))
def test_reproduce_published_leaves(name, tmp_path):
    """Dingus33's a, b, c and DoC's (3,7,2) v1/v2 leaf files, through the package, with the replay."""
    pre = os.environ.get("AFFINE_RUNS")              # reuse finished run folders: AFFINE_RUNS=<dir with name/>
    if pre and os.path.exists(os.path.join(pre, name, "manifest.json")):
        m = json.load(open(os.path.join(pre, name, "manifest.json")))
        assert m["files"]["leaves.txt"] == SHAS[name] and "replay" in m["params"]["result"]
        return
    s = ray.run(config.load(RAYS / (name + ".toml")), str(tmp_path), log=lambda *a: None)
    assert s["leaves_sha256"] == SHAS[name] and s["open"] == 0 and "replay" in s

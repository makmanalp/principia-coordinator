"""Sieved forests (principia/affine/sieve.py): hull, off leaves, Kraft tiling, agreement with the full forest, and
negative controls on a sieved package.  Idea from DreamingOfClouds, collatz-ray40-witness, read as specification only."""
import json
import random
import shutil

import pytest

from principia.affine import checks, config, export, forest, labels, pools, ray, sieve
from principia.affine.checks import ReplayError

from test_affine_controls import C_A, C_S, cfg_dict, rejected, resign, rewrite_leaves

HULL = [(1, 3), (3, 3), (6, 3), (5, 4), (13, 5), (3, 4), (11, 4)]   # the last two lie inside (3, 3)


def test_normalize_and_off_leaves():
    h = sieve.normalize(HULL)
    assert h == [(1, 3), (3, 3), (6, 3), (5, 4), (13, 5)]
    off = sieve.off_leaves(h)
    assert off == [(0, 2), (2, 3), (7, 3), (29, 5)]
    assert sieve.kraft(h) + sieve.kraft(off) == 1
    sieve.prefix_free(h + off)
    assert sieve.off_leaves([]) == [(0, 0)] and sieve.off_leaves([(0, 0)]) == []


def test_normalize_keeps_the_set():
    rng = random.Random(3)
    assert sieve.normalize([(0, 2), (2, 2), (1, 2), (3, 2)]) == [(0, 0)]       # merges cascade to the root
    for _ in range(300):
        h = [(rng.randrange(1 << b), b) for b in (rng.randrange(0, 8) for _ in range(rng.randrange(0, 30)))]
        n = sieve.normalize(h)
        for t in range(256):
            assert any(sieve.meets((t, 8), x) for x in h) == any(sieve.meets((t, 8), x) for x in n)
        sieve.prefix_free(n)
        assert sieve.normalize(n) == n


def test_random_hulls_tile():
    rng = random.Random(7)
    for _ in range(200):
        h = sieve.normalize([(rng.randrange(1 << b), b) for b in (rng.randrange(0, 9) for _ in range(rng.randrange(1, 12)))])
        off = sieve.off_leaves(h)
        sieve.check_sieved(h, off, h)                  # the hull cylinders themselves as chain leaves
        sieve.off_disjoint_brute(off, h)


def test_check_sieved_rejects():
    h = sieve.normalize(HULL)
    off = sieve.off_leaves(h)
    with pytest.raises(ReplayError, match="Kraft"):
        sieve.check_sieved(h, off[1:], h)
    with pytest.raises(ReplayError, match="overlap"):
        sieve.check_sieved(h, off + [(0, 3)], h)
    with pytest.raises(ReplayError, match="hull"):
        sieve.check_sieved(h[1:], off + [h[0]], h)      # a hull cylinder passed off as an off leaf
    with pytest.raises(ReplayError):
        sieve.off_disjoint([(0, 2)], [(4, 3)])
    with pytest.raises(ReplayError):
        sieve.off_disjoint([(4, 3)], [(0, 2)])


def test_predicate_hull_and_config():
    hull, meta = sieve.load({"predicate": "residues", "bits": 4, "keep": [1, 9, 3, 5], "source": "x"})
    assert hull == [(1, 3), (3, 4), (5, 4)] and meta["statement"] == "hull soundness: assumed, source: x"
    assert meta["mass"] == "1/4"
    _, meta = sieve.load({"predicate": "test_affine_sieve:odd_pred", "bits": 2})
    assert meta["source"] == "unstated" and meta["cylinders"] == 1
    with pytest.raises(ValueError):
        sieve.load({"bits": 3})
    with pytest.raises(ValueError):
        config.from_dict(cfg_dict(classes="c.txt", hull={"predicate": "residues", "bits": 1, "keep": [1]})).load_hull()


def odd_pred(r, bits):
    return r % 2 == 1


def test_clip():
    leaves, wits = sieve.clip([(1, 1), (6, 3)], [["a"], ["b"]], [(1, 3), (3, 3), (6, 3)])
    assert leaves == [(1, 3), (3, 3), (6, 3)] and wits == [["a"], ["a"], ["b"]]


@pytest.fixture(scope="module")
def full_and_sieved(tmp_path_factory):
    d = tmp_path_factory.mktemp("sv")
    (d / "h.txt").write_text("".join("%d %d\n" % x for x in HULL))
    s = ray.run(config.from_dict(cfg_dict(hull={"file": str(d / "h.txt"), "source": "test"})), str(d / "p"),
                log=lambda *a: None)
    return d, s


def test_sieved_agrees_with_full_forest_on_the_hull(full_and_sieved):
    d, s = full_and_sieved
    assert s["open"] == 0 and "replay" in s and s["replay"]["tiling"].startswith("chain 55 + off 4")
    hull = sieve.normalize(HULL)
    rows = pools.read_pool(d / "p" / "pool.tsv")
    L = labels.build(C_A, C_S, [(X, Y) for X, Y, _c, _r in rows])
    full = forest.py_forest(L.L, L.ncomp, 24)
    want_l, want_w = sieve.clip(*zip(*[(x, w) for x, w in zip(full.leaves, full.wit)
                                       if any(sieve.meets(x, h) for h in hull)]), hull)
    got_l, got_w = checks.read_wit(d / "p" / "wit.txt")
    assert sorted(zip(got_l, got_w)) == sorted(zip(want_l, want_w))
    assert len(full.leaves) == 110 and len(got_l) == 55
    m = json.loads((d / "p" / "manifest.json").read_text())
    assert m["params"]["hull"]["statement"] == "hull soundness: assumed, source: test"
    assert m["params"]["hull"]["sha256"] == m["files"]["hull.txt"]


def test_sieved_c_engine_matches(full_and_sieved, tmp_path):
    if not shutil.which("cc"):
        pytest.skip("no C compiler")
    d, s = full_and_sieved
    s2 = ray.run(config.from_dict(cfg_dict(hull={"file": str(d / "h.txt"), "source": "test"},
                                           forest={"engine": "c", "P": 2, "jobs": 2})), str(tmp_path / "c"),
                 log=lambda *a: None)
    assert s2["leaves_sha256"] == s["leaves_sha256"]


# ---------------------------------------------------------------- negative controls on the sieved package

@pytest.fixture
def spkg(full_and_sieved, tmp_path):
    d, _ = full_and_sieved
    p = tmp_path / "p"
    shutil.copytree(d / "p", p)
    return p, d / "h.txt"


def test_sieved_package_passes(spkg):
    p, h = spkg
    st = export.check_export(str(p), hull_file=str(h))
    assert st["hull_soundness"] == "hull soundness: assumed, source: test"


def _write(p, name, rows, header="x"):
    sieve.write_pairs(p / name, rows, header)


def test_chain_leaf_moved_to_off(spkg):
    p, _ = spkg
    lv, ws = checks.read_wit(p / "wit.txt")
    off = checks.read_leaves(p / "off.txt")
    rewrite_leaves(p, lv[1:], ws[1:])
    _write(p, "off.txt", off + [lv[0]])
    resign(p)
    assert "hull" in rejected(p, "tiling")


def test_dropped_off_leaf(spkg):
    p, _ = spkg
    _write(p, "off.txt", checks.read_leaves(p / "off.txt")[1:])
    resign(p)
    assert "Kraft" in rejected(p, "tiling")


def test_dropped_chain_leaf_sieved(spkg):
    p, _ = spkg
    lv, ws = checks.read_wit(p / "wit.txt")
    rewrite_leaves(p, lv[:-1], ws[:-1])
    resign(p)
    assert "Kraft" in rejected(p, "tiling")


def test_duplicated_half_off_leaf(spkg):
    p, _ = spkg
    off = checks.read_leaves(p / "off.txt")
    r, k = off[0]
    _write(p, "off.txt", off + [(r, k + 1)])
    resign(p)
    assert "overlap" in rejected(p, "tiling")


def test_hull_grown_over_an_off_leaf(spkg):
    """hull.txt gains a cylinder inside an off leaf (manifest hull sha updated too)."""
    p, h = spkg
    hull = checks.read_leaves(p / "hull.txt")
    hull2 = sieve.normalize(hull + [(0, 3)])
    _write(p, "hull.txt", hull2)
    m = json.loads((p / "manifest.json").read_text())
    m["params"]["hull"]["sha256"] = checks.sha256_file(p / "hull.txt")
    (p / "manifest.json").write_text(json.dumps(m))
    resign(p)
    assert "hull" in rejected(p, "tiling")
    rejected(p, "manifest", hull_file=str(h))


def test_hull_row_not_a_2adic_residue(spkg):
    p, _ = spkg
    with open(p / "hull.txt", "a") as f:
        f.write("9 3\n")                                    # 9 is not a residue mod 2^3
    m = json.loads((p / "manifest.json").read_text())
    m["params"]["hull"]["sha256"] = checks.sha256_file(p / "hull.txt")
    (p / "manifest.json").write_text(json.dumps(m))
    resign(p)
    rejected(p, "parse")


def test_hull_sha_or_soundness_tampered(spkg):
    p, _ = spkg
    m = json.loads((p / "manifest.json").read_text())
    m["params"]["hull"]["soundness"] = "proved"
    (p / "manifest.json").write_text(json.dumps(m))
    rejected(p, "manifest")


def test_shrunk_hull_needs_the_trusted_hull(spkg):
    """dropping a hull cylinder (and its chain leaves -> off) is self-consistent; only --hull catches the premise change."""
    p, h = spkg
    hull = checks.read_leaves(p / "hull.txt")
    gone = hull[-1]
    hull2 = hull[:-1]
    lv, ws = checks.read_wit(p / "wit.txt")
    keep = [i for i, x in enumerate(lv) if not sieve.meets(x, gone)]
    rewrite_leaves(p, [lv[i] for i in keep], [ws[i] for i in keep])
    _write(p, "hull.txt", hull2)
    _write(p, "off.txt", sieve.off_leaves(hull2))
    m = json.loads((p / "manifest.json").read_text())
    m["params"]["hull"]["sha256"] = checks.sha256_file(p / "hull.txt")
    (p / "manifest.json").write_text(json.dumps(m))
    resign(p)
    export.check_export(str(p))                             # consistent on its own terms
    rejected(p, "manifest", hull_file=str(h))


# ---------------------------------------------------------------- estimator

def test_estimate_matches_exact_counts(full_and_sieved):
    from principia.affine import estimate
    d, _ = full_and_sieved
    rows = pools.read_pool(d / "p" / "pool.tsv")
    L = labels.build(C_A, C_S, [(X, Y) for X, Y, _c, _r in rows]).L
    e = estimate.estimate(L, 24, n=600, seed=5)
    lo, hi = e["leaves_ci95"]
    assert lo <= 110 <= hi and abs(e["leaves"] - 110) < 25 and e["open_walks"] == 0
    full = forest.py_forest(L, 0, 24, witness=False)
    assert full.nodes == 2 * 110 - 1 and abs(e["nodes"] - full.nodes) < 50
    hull = sieve.normalize(HULL)
    eh = estimate.estimate(L, 24, n=300, seed=5, classes=hull)
    assert eh["outside_walks"] > 0 and eh["leaves"] < e["leaves"]
    eo = estimate.estimate(L, 5, n=50, seed=1)
    assert eo["open_walks"] > 0 and "WARNING" in estimate.report(eo)


def test_cli_estimate(tmp_path, capsys):
    from principia.affine import cli
    (tmp_path / "c.json").write_text(json.dumps(cfg_dict()))
    assert cli.main(["estimate", str(tmp_path / "c.json"), "--n", "40"]) == 0
    assert "leaves ~" in capsys.readouterr().out

"""Negative controls for `principia affine check-export`: mutate a verified forest package, require rejection.

A control that fails to fail is a bug in the checker.  Every mutation re-signs the manifest (sha256 and the result
fields), as a careful forger would, so the deeper check has to catch it; each test names the stage that must fire.
Idea from DreamingOfClouds, collatz-ray40-witness (negctl), read as specification only; own code (Cannoli5).
"""
import json
import math
import pathlib
import shutil

import pytest

from principia.affine import checks, cli, config, export, labels, pools, ray

DATA = pathlib.Path(__file__).resolve().parent / "data"
C_A, C_S = 12795861003431698, 2 ** 29 * 3 ** 16


def cfg_dict(**kw):
    d = {"name": "cu", "A": C_A, "S": C_S, "limit": 24, "price": "unmarked",
         "pool": {"source": str(DATA / "affine_c_used.tsv.gz")}, "forest": {"engine": "py"}}
    d.update(kw)
    return d


@pytest.fixture(scope="module")
def package(tmp_path_factory):
    d = tmp_path_factory.mktemp("pkg")
    ray.run(config.from_dict(cfg_dict()), str(d), log=lambda *a: None)
    return d


@pytest.fixture
def pkg(package, tmp_path):
    d = tmp_path / "p"
    shutil.copytree(package, d)
    return d


def resign(d, derived=True):
    """the forger's move after a mutation: rewrite the derived files (used.tsv from a lenient replay when it goes
    through, rd.tsv from the leaves), then the manifest's sha256s and result fields."""
    if derived:
        try:
            rows = pools.read_pool(d / "pool.tsv")
            helpers = {(X, Y): (c, r) for X, Y, c, r in rows}
            lv, ws = checks.read_wit(d / "wit.txt")
            used, _ = checks.replay(C_A, C_S, helpers, lv, ws)
            pools.write_pool(d / "used.tsv", [(X, Y, c, r) for (X, Y), (c, r) in sorted(used.items())])
        except Exception:
            pass
        try:
            hull = checks.read_leaves(d / "hull.txt") if (d / "hull.txt").exists() else None
            ray.write_rd(str(d), checks.read_leaves(d / "leaves.txt"), hull)
        except Exception:
            pass
    mp = d / "manifest.json"
    m = json.loads(mp.read_text())
    for n in m["files"]:
        m["files"][n] = checks.sha256_file(d / n)
    res = m["params"].setdefault("result", {})
    res["leaves"] = sum(1 for l in open(d / "leaves.txt") if l.strip())
    res["leaves_sha256"] = m["files"]["leaves.txt"]
    mp.write_text(json.dumps(m, indent=1, sort_keys=True))


def rewrite_leaves(d, leaves, wits):
    (d / "leaves.txt").write_text("".join("%d %d\n" % x for x in leaves))
    out = []
    for (r, k), ch in zip(leaves, wits):
        out.append("L %d %d\n" % (r, k))
        out += ["C %d %d\n" % h for h in ch]
    (d / "wit.txt").write_text("".join(out))


def rejected(d, stage, **kw):
    with pytest.raises(export.ExportError) as e:
        export.check_export(str(d), **kw)
    assert e.value.stage == stage, str(e.value)
    return str(e.value)


def rebuild_labels(d, A=C_A, S=C_S):
    rows = pools.read_pool(d / "pool.tsv")
    labels.build(A, S, [(X, Y) for X, Y, _c, _r in rows]).write(d / "labels.txt")


def wit(d):
    return checks.read_wit(d / "wit.txt")


# ---------------------------------------------------------------- the control itself

def test_unmutated_package_passes(pkg, capsys):
    st = export.check_export(str(pkg), A=C_A, S=C_S)
    assert st["leaves"] == 110 and st["hops"] == 761 and st["tiling"].startswith("leaf masses")
    assert cli.main(["check-export", str(pkg), "--S", "2^29*3^16"]) == 0
    assert "EXPORT OK" in capsys.readouterr().out


def test_resign_alone_keeps_it_valid(pkg):
    resign(pkg)
    export.check_export(str(pkg))


# ---------------------------------------------------------------- leaves

def test_leaf_moved_to_another_class(pkg):
    """swap the classes of two same-depth leaves, keeping their chains: tiling is untouched, the hops must fail."""
    lv, ws = wit(pkg)
    by_d = {}
    for i, (r, k) in enumerate(lv):
        by_d.setdefault(k, []).append(i)
    i, j = next(g for g in by_d.values() if len(g) >= 2 and ws[g[0]] != ws[g[1]])[:2]
    lv[i], lv[j] = lv[j], lv[i]
    rewrite_leaves(pkg, lv, ws)
    resign(pkg)
    rejected(pkg, "replay")


def test_dropped_leaf(pkg):
    lv, ws = wit(pkg)
    rewrite_leaves(pkg, lv[1:], ws[1:])
    resign(pkg)
    assert "mass" in rejected(pkg, "tiling")


def test_duplicated_leaf(pkg):
    lv, ws = wit(pkg)
    rewrite_leaves(pkg, lv + lv[:1], ws + ws[:1])
    resign(pkg)
    assert "overlap" in rejected(pkg, "tiling")


def test_duplicated_half_leaf(pkg):
    """add one child of a leaf next to it (valid chain, but it overlaps its parent)."""
    lv, ws = wit(pkg)
    r, k = lv[0]
    rewrite_leaves(pkg, lv + [(r, k + 1)], ws + ws[:1])
    resign(pkg)
    assert "overlap" in rejected(pkg, "tiling")


def test_split_leaf_is_still_valid(pkg):
    """positive control: replacing a leaf by both its children (same chain) is a correct package."""
    lv, ws = wit(pkg)
    r, k = lv[0]
    rewrite_leaves(pkg, lv[1:] + [(r, k + 1), (r + (1 << k), k + 1)], ws[1:] + ws[:1] * 2)
    resign(pkg)
    export.check_export(str(pkg))


def test_broken_tiling_deepened_leaf(pkg):
    """leaf (r, d) -> (r, d+1): its chain still holds there, only the tiling sees the gap."""
    lv, ws = wit(pkg)
    r, k = lv[3]
    lv[3] = (r, k + 1)
    rewrite_leaves(pkg, lv, ws)
    resign(pkg)
    assert "mass" in rejected(pkg, "tiling")


def test_leaves_and_wit_disagree(pkg):
    lv, ws = wit(pkg)
    (pkg / "leaves.txt").write_text("".join("%d %d\n" % x for x in lv[::-1]))
    resign(pkg)
    rejected(pkg, "parse")


# ---------------------------------------------------------------- hops, helpers, prices

def test_corrupted_hop(pkg):
    lv, ws = wit(pkg)
    nl = len(checks.read_leaves(pkg / "labels.txt")) - 1
    u, v = ws[5][0]
    ws[5][0] = (u, (v + 7) % nl)
    rewrite_leaves(pkg, lv, ws)
    resign(pkg)
    rejected(pkg, "replay")


def test_hop_label_out_of_range(pkg):
    lv, ws = wit(pkg)
    ws[0][0] = (ws[0][0][0], 10 ** 6)
    rewrite_leaves(pkg, lv, ws)
    resign(pkg)
    rejected(pkg, "replay")


def _shift_helper(d, i, new_X):
    for name in ("pool.tsv", "used.tsv"):
        rows = pools.read_pool(d / name)
        X, Y = pools.read_pool(d / "pool.tsv")[i][:2]
        rows = [(new_X(x, y, c) if (x, y) == (X, Y) else x, y, c, r) for x, y, c, r in rows]
        pools.write_pool(d / name, rows)


def _step(cls):
    return cls[1] * 2304 // math.gcd(cls[1], 2304)          # keeps the class and X = 2098 mod 2304


def test_corrupted_helper_form(pkg):
    """change one helper's affine form (still priced, labels rebuilt consistently): the chains must break."""
    _shift_helper(pkg, 0, lambda X, Y, c: X + _step(c))
    rebuild_labels(pkg)
    resign(pkg)
    rejected(pkg, "replay")


def test_corrupted_helper_without_labels(pkg):
    _shift_helper(pkg, 0, lambda X, Y, c: X + _step(c))
    resign(pkg)
    rejected(pkg, "labels")


def test_helper_priced_for_a_bigger_buyer(pkg):
    """X >= 2^30 A: fits the budget of a buyer about twice as big, not this one."""
    def big(X, Y, c):
        s = _step(c)
        return X + s * (((C_A << 30) - X) // s + 1)
    _shift_helper(pkg, 2, big)
    rebuild_labels(pkg)
    resign(pkg)
    assert "budget" in rejected(pkg, "price")


def test_wrong_buyer_in_manifest(pkg):
    """the package re-labelled as the buyer B(t+1) = (A+S) + S t, labels rebuilt for it."""
    m = json.loads((pkg / "manifest.json").read_text())
    m["params"]["A"] = C_A + C_S
    (pkg / "manifest.json").write_text(json.dumps(m))
    rebuild_labels(pkg, C_A + C_S)
    resign(pkg)
    assert rejected(pkg, "replay")


def test_expected_buyer_mismatch(pkg):
    rejected(pkg, "manifest", A=C_A + 1, S=C_S)


def test_corrupted_receipt(pkg):
    rows = pools.read_pool(pkg / "pool.tsv")
    X, Y, c, r = rows[0]
    rows[0] = (X, Y, c, r + "x")
    pools.write_pool(pkg / "pool.tsv", rows)
    resign(pkg)
    assert "receipt" in rejected(pkg, "price")


def test_used_tsv_incomplete(pkg):
    rows = pools.read_pool(pkg / "used.tsv")
    pools.write_pool(pkg / "used.tsv", rows[1:])
    resign(pkg, derived=False)
    rejected(pkg, "replay")


def test_corrupted_labels(pkg):
    t = (pkg / "labels.txt").read_text().split("\n")
    a, k, c = t[5].split()
    t[5] = "%d %s %s" % (int(a) + 2, k, c)
    (pkg / "labels.txt").write_text("\n".join(t))
    resign(pkg)
    rejected(pkg, "labels")


def test_plugin_price_refused(pkg):
    m = json.loads((pkg / "manifest.json").read_text())
    m["params"]["price"] = {"name": "os:system"}
    (pkg / "manifest.json").write_text(json.dumps(m))
    rejected(pkg, "price")


# ---------------------------------------------------------------- manifest, sha, parsing

def test_sha_mismatch(pkg):
    with open(pkg / "leaves.txt", "a") as f:
        f.write("\n")
    rejected(pkg, "sha")


def test_required_file_unlisted(pkg):
    m = json.loads((pkg / "manifest.json").read_text())
    del m["files"]["used.tsv"]
    (pkg / "manifest.json").write_text(json.dumps(m))
    rejected(pkg, "sha")


@pytest.mark.parametrize("tok", ["1.0", "+3", "0x1", "03", "1e3", " 3"])
def test_non_integer_tokens(pkg, tok):
    lv = (pkg / "leaves.txt").read_text().split("\n")
    lv[0] = "%s %s" % (lv[0].split()[0], tok) if tok != " 3" else lv[0] + " "
    (pkg / "leaves.txt").write_text("\n".join(lv))
    resign(pkg)
    rejected(pkg, "parse")


def test_manifest_float_and_path(pkg):
    m = (pkg / "manifest.json").read_text()
    (pkg / "manifest.json").write_text(m.replace('"limit": 24', '"limit": 24.0'))
    rejected(pkg, "manifest")
    mm = json.loads(m)
    mm["files"]["../evil"] = "0" * 64
    (pkg / "manifest.json").write_text(json.dumps(mm))
    rejected(pkg, "manifest")


def test_open_package(pkg):
    m = json.loads((pkg / "manifest.json").read_text())
    m["params"]["result"]["open"] = 1
    (pkg / "manifest.json").write_text(json.dumps(m))
    rejected(pkg, "result")


def test_corrupted_rd(pkg):
    t = (pkg / "rd.tsv").read_text().replace("\t14\t", "\t15\t", 1)
    (pkg / "rd.tsv").write_text(t)
    resign(pkg, derived=False)
    rejected(pkg, "rd")


def test_cli_rejects(pkg, capsys):
    (pkg / "wit.txt").write_text("L 0 0\n")
    assert cli.main(["check-export", str(pkg)]) == 1
    assert "EXPORT REJECTED [sha]" in capsys.readouterr().out


# ---------------------------------------------------------------- class-restricted package

def test_classes_package_and_untiled_class(tmp_path):
    cf = tmp_path / "c.txt"
    cf.write_text("3 2\n5 4\n")
    d = tmp_path / "p"
    ray.run(config.from_dict(cfg_dict(classes=str(cf))), str(d), log=lambda *a: None)
    st = export.check_export(str(d))
    assert st["tiling"].startswith("every one of the 2")
    with open(d / "classes.txt", "a") as f:
        f.write("0 3\n")
    resign(d, derived=False)
    assert "class not tiled" in rejected(d, "tiling")

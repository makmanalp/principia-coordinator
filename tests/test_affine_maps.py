"""Generalised step maps for `principia affine`: presets, validation, forests against ctl.py's outputs, controls."""
import importlib.util
import json
import pathlib
import shutil

import pytest

from principia.affine import checks, cli, config, export, mapforest, maps

ROOT = pathlib.Path(__file__).resolve().parent.parent
CTL = ROOT / "work" / "control-divergent"


def cfg(preset, grammar, levels, C=1, F="1/1", **mp):
    return {"name": "t", "map": dict(preset=preset, **mp),
            "grammar": {"name": grammar, "levels": levels, "C": C, "F": F}}


def ref(tag):
    p = CTL / "out" / (tag + ".json")
    if not p.exists():
        pytest.skip("ctl reference outputs not present")
    return json.loads(p.read_text())


@pytest.mark.parametrize("preset,extra,gram,levels,C,tag", [
    ("matthews-example", {}, "desc", 11, 1, "mat_desc_F1-1_C1_L11"),
    ("matthews-example", {}, "relay", 10, 8, "mat_relay_F1-1_C8_L10"),
    ("5x+1", {}, "merge", 15, 1, None),
    ("5x+1", {}, "relay", 14, 8, None),
    ("ouroboros", {}, "relay", 13, 8, None),
    ("collatz", {}, "desc", 14, 1, None),
])
def test_forest_matches_ctl(tmp_path, preset, extra, gram, levels, C, tag):
    """same leaves sha256 (the leaf file format is ctl.py's) and the same counts, for ctl's own run when stored,
    else for ctl run live at the same depth."""
    out = tmp_path / "o"
    s = mapforest.run(cfg(preset, gram, levels, C, **extra), str(out), log=lambda *a: None)
    assert s["verify"]["tiling"] == "exact measure 1"
    if tag:
        r = ref(tag)
        assert (s["leaves"], s["open"], s["runaway"], s["leaves_sha256"]) == (r["leaves"], r["open"], r["runaway"],
                                                                               r["leaves_sha256"])
    else:
        live_ctl(preset, gram, levels, C, out, s)
    # rd.tsv: R_d = nodes - leaves; first row is the single root node
    rows = [l.split("\t") for l in (out / "rd.tsv").read_text().splitlines() if not l.startswith("#")]
    assert rows[0][:2] == ["0", "1"] and all(int(a[1]) - int(a[2]) == int(a[3]) for a in rows)
    assert export.check_export(str(out))["leaves"] == s["leaves"]


def load_ctl():
    if not (CTL / "ctl.py").exists():
        pytest.skip("work/control-divergent/ctl.py not present")
    spec = importlib.util.spec_from_file_location("ctl_ref", CTL / "ctl.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def live_ctl(preset, gram, levels, C, out, s):
    ctl = load_ctl()
    name = {"5x+1": "c51", "ouroboros": "ouro", "collatz": "c31", "matthews-example": "mat"}[preset]
    leaves, opens, runs, rows, tree = ctl.grow(ctl.MAPS[name], gram, levels, 1, 1, C)
    ctl.write_leaves(str(out / "ref.tsv"), leaves)
    assert (out / "ref.tsv").read_bytes() == (out / "leaves.tsv").read_bytes()
    assert (len(leaves), len(opens), len(runs)) == (s["leaves"], s["open"], s["runaway"])


def test_3x_plus_5_against_ctl_branch_table(tmp_path):
    ctl = load_ctl()
    mp = ctl.Map("c35", 2, {0: (1, 0, 2), 1: (3, 5, 2)})
    for gram, lv, C in (("desc", 14, 1), ("relay", 13, 8)):
        out = tmp_path / gram
        s = mapforest.run(cfg("3x+d", gram, lv, C, d=5), str(out), log=lambda *a: None)
        leaves, opens, runs, rows, tree = ctl.grow(mp, gram, lv, 1, 1, C)
        ctl.write_leaves(str(tmp_path / (gram + ".ref")), leaves)
        assert (tmp_path / (gram + ".ref")).read_bytes() == (out / "leaves.tsv").read_bytes()
        assert (len(opens), len(runs)) == (s["open"], s["runaway"])
        assert s["leaves"] > 0
        assert export.check_export(str(out))["tiling"] == "exact measure 1"


def test_collatz_default_and_explicit_branches_agree():
    a = maps.from_config(None)
    b = maps.from_config({"modulus": 2, "branches": [{"r": 0, "a": 1, "b": 0, "c": 2}, {"r": 1, "a": 3, "b": 1, "c": 2}]})
    assert a.br == b.br and a.is_collatz() and b.is_collatz()
    assert maps.from_config({"preset": "3x+d", "d": 1}).is_collatz()
    assert not maps.from_config({"preset": "5x+1"}).is_collatz()
    mat = maps.from_config({"preset": "matthews-example"})
    assert [mat.step(n) for n in (3, 4, 5)] == [6, 10, 1]
    assert maps.from_config({"preset": "ouroboros"}).step(13) == 20       # (3*13+1)/2


@pytest.mark.parametrize("bad", [
    {"modulus": 2, "branches": [{"r": 0, "a": 1, "b": 0, "c": 2}, {"r": 1, "a": 3, "b": 0, "c": 2}]},   # 2 does not divide 3
    {"modulus": 1, "branches": [{"r": 0, "a": 1, "b": 0, "c": 2}]},                                     # 2 does not divide a*m
    {"modulus": 2, "branches": [{"r": 0, "a": 1, "b": 0, "c": 2}]},                                     # missing residue
    {"modulus": 2, "branches": [{"r": 0, "a": 1, "b": 0, "c": 2}, {"r": 0, "a": 1, "b": 0, "c": 2}]},   # duplicate
    {"modulus": 2, "branches": [{"r": 0, "a": 0, "b": 0, "c": 2}, {"r": 1, "a": 3, "b": 1, "c": 2}]},   # a = 0
    {"modulus": 2, "branches": [{"r": 0, "a": 1.0, "b": 0, "c": 2}, {"r": 1, "a": 3, "b": 1, "c": 2}]}, # float
    {"preset": "nope"},
    {"preset": "3x+d", "d": 2},                                                                         # even d: not integral
    {"preset": "5x+1", "d": 3},
])
def test_non_integral_or_malformed_maps_rejected(bad):
    with pytest.raises(maps.MapError):
        maps.from_config(bad)


def test_cli_run_replay_and_check_export(tmp_path, capsys):
    c = tmp_path / "c.toml"
    c.write_text('name = "m"\n[map]\npreset = "3x+d"\nd = 5\n[grammar]\nname = "merge"\nlevels = 10\n')
    out = tmp_path / "o"
    assert cli.main(["run", str(c), "--out", str(out)]) in (0, 3)
    assert cli.main(["replay", str(c), str(out)]) == 0
    assert cli.main(["check-export", str(out)]) == 0
    assert json.loads((out / "manifest.json").read_text())["params"]["map"]["name"] == "3x+5"
    bad = tmp_path / "b.toml"
    bad.write_text('[map]\nmodulus = 2\nbranches = [{r=0,a=1,b=0,c=2},{r=1,a=3,b=0,c=2}]\n[grammar]\nname = "desc"\n')
    assert cli.main(["run", str(bad), "--out", str(tmp_path / "x")]) == 1
    assert "MAP CONFIG REJECTED" in capsys.readouterr().out


def test_ray_pipeline_refuses_other_maps(tmp_path):
    with pytest.raises(ValueError, match="3x\\+1-only"):
        config.from_dict({"A": 1, "S": 2, "map": {"preset": "5x+1"}})
    config.from_dict({"A": 1, "S": 2, "map": {"preset": "collatz"}})          # the default is fine
    c = tmp_path / "r.toml"
    c.write_text('A = 1\nS = 2\n[map]\npreset = "ouroboros"\n')
    with pytest.raises(ValueError, match="3x\\+1-only"):
        config.load(str(c))


# ---- negative controls on a verified package: re-sign the manifest, the deeper check must still fire
@pytest.fixture(scope="module")
def package(tmp_path_factory):
    d = tmp_path_factory.mktemp("mp")
    mapforest.run(cfg("5x+1", "relay", 12, 8), str(d), log=lambda *a: None)
    return d


@pytest.fixture
def pkg(package, tmp_path):
    d = tmp_path / "p"
    shutil.copytree(package, d)
    return d


def resign(d, **result):
    m = json.loads((d / "manifest.json").read_text())
    for n in m["files"]:
        m["files"][n] = checks.sha256_file(str(d / n))
    m["params"]["result"]["leaves_sha256"] = m["files"]["leaves.tsv"]
    m["params"]["result"].update(result)
    (d / "manifest.json").write_text(json.dumps(m))


def rejected(d, stage):
    with pytest.raises(export.ExportError) as e:
        export.check_export(str(d))
    assert e.value.stage == stage, str(e.value)


def test_package_ok(pkg):
    assert export.check_export(str(pkg))["tiling"] == "exact measure 1"


def test_control_wrong_map_declared(pkg):
    m = json.loads((pkg / "manifest.json").read_text())
    m["params"]["map"] = maps.from_config({"preset": "3x+d", "d": 7}).spec()
    (pkg / "manifest.json").write_text(json.dumps(m))
    rejected(pkg, "leaf")


def test_control_non_integral_map_in_manifest(pkg):
    m = json.loads((pkg / "manifest.json").read_text())
    m["params"]["map"]["branches"][1]["b"] = 2
    (pkg / "manifest.json").write_text(json.dumps(m))
    rejected(pkg, "map")


def test_control_leaf_dropped_duplicated_moved_edited(pkg):
    lines = (pkg / "leaves.tsv").read_text().splitlines(True)
    orig = list(lines)
    for mut, stage in (
            (lambda L: L[:5] + L[6:], "tiling"),                                         # dropped: hole
            (lambda L: L[:5] + [L[5]] + L[5:], "parse"),                                  # duplicated cylinder
            (lambda L: L[:3] + [L[3].replace("\t", "\t", 1).split("\t")[0] + "\t" + L[3].split("\t")[1] + "\t" +
                                "\t".join(L[3].split("\t")[2:7]) + "\t" + str(int(L[3].split("\t")[7]) + 1) + "\n"] + L[4:], "leaf"),
            (lambda L: L[:3] + [L[3].replace(L[3].split("\t")[5], str(int(L[3].split("\t")[5]) + 1), 1)] + L[4:], "leaf"),
    ):
        (pkg / "leaves.tsv").write_text("".join(mut(list(orig))))
        resign(pkg)
        rejected(pkg, stage)


def test_control_leaf_half_cylinder_overlap(pkg):
    lines = (pkg / "leaves.tsv").read_text().splitlines(True)
    w = lines[2].split("\t")                       # replace a leaf by a shallower claim of the same type: overlap or hole
    w[1] = str(int(w[1]) // 2) if int(w[1]) % 2 == 0 else w[1]
    lines[2] = "\t".join(w)
    (pkg / "leaves.tsv").write_text("".join(lines))
    resign(pkg)
    with pytest.raises(export.ExportError):
        export.check_export(str(pkg))


def test_control_sha_and_tokens(pkg):
    (pkg / "leaves.tsv").write_text((pkg / "leaves.tsv").read_text() + "\n")
    rejected(pkg, "sha")
    d2 = pkg
    t = (pkg / "open.tsv").read_text()
    (pkg / "open.tsv").write_text(t.replace("\n0 ", "\n+0 ", 1) if "\n0 " in t else t + "+1 2\n")
    resign(pkg)
    rejected(pkg, "parse")


def test_control_rd_and_result(pkg):
    t = (pkg / "rd.tsv").read_text().splitlines(True)
    t[2] = t[2].rsplit("\t", 1)[0] + "\t999\n"
    (pkg / "rd.tsv").write_text("".join(t))
    resign(pkg)
    rejected(pkg, "rd")


def test_control_result_lies(pkg):
    resign(pkg, leaves=1)
    rejected(pkg, "result")


def test_ray_package_declaring_other_map_is_rejected(tmp_path):
    from principia.affine import ray
    d = tmp_path / "r"
    d.mkdir()
    # minimal: a manifest with a foreign map and no files must stop at the map stage before anything else
    (d / "manifest.json").write_text(json.dumps({"files": {}, "params": {"A": 1, "S": 2, "map": maps.from_config(
        {"preset": "5x+1"}).spec()}}))
    rejected(d, "map")

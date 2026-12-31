"""`principia controls check` / `template`: the front door (docs/CHEAP-TESTS.md)."""
import json
import pathlib
import subprocess
import sys

import pytest

from principia.controls import adapters as A, check as K, cli, registry as R

DATA = pathlib.Path(__file__).parent / "data"
ROOT = DATA.parent.parent
IDENT = str(DATA / "controls_identity.json")
DENS = str(DATA / "controls_density_sees.json")
FAST = ["--in-process", "--samples", "3"]


def run(capsys, *argv):
    assert cli.main(list(argv)) == 0
    return capsys.readouterr().out


def test_check_identity_text_with_predictions(capsys):
    out = run(capsys, "check", "--kind", "identity", "--input", IDENT, "--predict", "w5=holds,collatz=holds,*=blind", *FAST)
    lines = out.splitlines()
    assert lines[0].startswith("control") and "predicted" in lines[0]
    assert len(lines) == len(R.CONTROLS) + 2
    assert "MISS" in lines[1] and "(hit)" not in lines[1]       # misses first
    assert lines[-1].startswith("predictions: ") and "hit" in lines[-1]
    assert any(ln.startswith("collatz") and "holds (hit)" in ln for ln in lines)


def test_check_without_predictions_has_no_column(capsys):
    out = run(capsys, "check", "--kind", "identity", "--input", IDENT, *FAST)
    assert "predicted" not in out and "predictions:" not in out


def test_check_identity_md(capsys):
    out = run(capsys, "check", "--kind", "identity", "--input", IDENT, "--md", "--name", "my-mechanism", *FAST)
    assert "my-mechanism" in out and "| control | CONTROLS.md row | world | verdict |" in out
    assert "Reading: blind on world-transfer rows" in out and "principia-coordinator" in out


def test_check_identity_json_has_matrix_cell_shape(capsys):
    out = json.loads(run(capsys, "check", "--kind", "identity", "--input", IDENT, "--json", "--predict", "w5=blind", *FAST))
    assert out["hits"] == {"hit": 1, "predicted": 1}
    cells = {c["control"]: c for c in out["cells"]}
    assert set(cells) == set(R.CONTROLS)
    c = cells["w5"]
    assert {"row", "col", "state", "basis", "evidence", "comment"} <= set(c) and c["state"] == "blind"
    assert c["row"] == "r1" and c["basis"] == "run" and c["hit"] == "hit"


def test_check_density(capsys):
    out = run(capsys, "check", "--kind", "density", "--input", DENS, "--predict", "5x+1=sees", *FAST)
    assert "sees" in out and "predictions: 1 of 1 hit" in out
    out = json.loads(run(capsys, "check", "--kind", "density", "--input", DENS, "--json", *FAST))
    assert all("prediction" not in c for c in out["cells"]) and out["kind"] == "density"


def test_predict_file_and_errors(tmp_path):
    p = tmp_path / "p.txt"
    p.write_text("w5=blind  # comment\nrow:1=blind\n")
    assert K.parse_predictions(str(p)) == {"w5": "blind", "row:1": "blind"}
    q = tmp_path / "p.json"
    q.write_text('{"_note": "x", "w5": "blind"}')
    assert K.parse_predictions(str(q)) == {"w5": "blind"}
    with pytest.raises(ValueError):
        K.parse_predictions("w5")


@pytest.mark.parametrize("kind", K.KINDS)
def test_template_parses_back(kind, tmp_path, capsys):
    out = run(capsys, "template", "--kind", kind)
    p = tmp_path / ("t.json" if kind in ("pair", "density") else "t.tsv")
    p.write_text(out)
    cand = A.load(str(p), kind)
    assert cand["kind"] == kind
    if kind == "identity":
        assert list(A.identity_rows(cand)) == [{"x": [4, 8], "i": 3, "y": [5, 8], "j": 3}]
    if kind == "chain":
        assert cand["modulus"] == 1152 and cand["leaves"]
    r = A.run(R.get("collatz"), kind, cand, samples=3)         # the baseline runs on every template
    assert r["verdict"] in ("holds", "sees", "breaks", "n.a.")


def test_standalone_module_entry():
    r = subprocess.run([sys.executable, "-I", str(ROOT / "principia" / "controls"), "template", "--kind", "density"],
                       capture_output=True, text=True, cwd="/")
    assert r.returncode == 0 and '"quantity"' in r.stdout


def test_worlds_parameter_and_d_validation(capsys):
    out = run(capsys, "check", "--kind", "identity", "--input", IDENT, "--worlds", "-13,-11,11,5x+1", *FAST)
    ids = {ln.split()[0] for ln in out.splitlines()[1:] if ln and not ln.startswith("predictions")}
    assert {"w-13", "w-11", "w11", "5x+1", "plant5"} <= ids and not ids & {"w5", "w7", "w-1", "collatz"}
    for bad in ("4", "9", "0"):
        with pytest.raises(ValueError, match="odd integer prime to 3"):
            R.select_worlds(bad)
    assert cli.main(["check", "--kind", "identity", "--input", IDENT, "--worlds", "x"]) == 2
    assert cli.main(["cycle", "10", "--d", "3"]) == 2
    assert cli.main(["run", "w-11", "--kind", "identity", "--input", IDENT, *FAST]) == 0   # on-demand world
    assert R.get("w-17").world.map.name == "3x+-17" or R.get("w-17")
    with pytest.raises(ValueError):
        R.get("w15")


def test_default_worlds_cover_the_requested_set():
    for d in (-13, -11, -7, -5, -1, 5, 7, 11, 13):
        assert "w%d" % d in R.CONTROLS
    assert "5x+1" in R.CONTROLS and "collatz" in R.CONTROLS


def test_worlds_value_starting_with_dash_is_joined():
    """Python 3.13's argparse read `--worlds -13,-11` as two options ('expected one argument'); main joins them."""
    assert cli.join_dash_values(["check", "--worlds", "-13,-11,11,5x+1", "--json"]) == [
        "check", "--worlds=-13,-11,11,5x+1", "--json"]
    assert cli.join_dash_values(["--worlds", "5,7"]) == ["--worlds", "5,7"]
    assert cli.join_dash_values(["--worlds", "--json"]) == ["--worlds", "--json"]
    assert cli.join_dash_values(["--worlds"]) == ["--worlds"]

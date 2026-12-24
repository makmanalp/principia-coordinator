"""An empty-id key such as 'hal:' is refused with the record's title (#524)."""

import json
import subprocess
import sys
from pathlib import Path

from principia import corpus_keys

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / "work" / "corpus"
TITLE = "Lean 4 formalization of a fixture"


def node(oa: str, title: str) -> dict[str, object]:
    return {"oa": oa, "title": title, "year": 2026, "hop": 4}


def test_empty_id() -> None:
    assert all(
        corpus_keys.empty_id(k) for k in ("", "  ", "hal:", "doi: ", "title:", None)
    )
    assert not any(
        corpus_keys.empty_id(k) for k in ("hal:hal-01", "W12", "doi:10.1/a:", "ax:x")
    )


def test_build_index_skips_an_empty_hal_id(tmp_path: Path) -> None:
    nodes = {"hal:": node("hal:", TITLE), "W1": node("W1", "Kept")}
    (tmp_path / "snow.json").write_text(json.dumps({"nodes": nodes, "edges": []}))
    (tmp_path / "fs.tsv").write_text("")
    cmd = [sys.executable, "-I", str(SCRIPTS / "build_index.py")]
    cmd += ["snow.json", "fs.tsv", "libmap.json", ""]
    r = subprocess.run(cmd, cwd=tmp_path, capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    lines = (tmp_path / "INDEX.jsonl").read_text().splitlines()
    assert [json.loads(x)["key"] for x in lines] == ["W1"]
    assert "SKIPPED empty-id key 'hal:'" in r.stderr and TITLE in r.stderr


def test_merge_fresh_skips_an_empty_hal_id(tmp_path: Path) -> None:
    cand = dict(title=TITLE, abstract="", year=2026, doi="", arxiv="", authors=[])
    (tmp_path / "fresh.json").write_text(json.dumps({"hal:": {**cand, "venue": "HAL"}}))
    (tmp_path / "snow.json").write_text(json.dumps({"nodes": {}, "edges": []}))
    args = [str(tmp_path / "fresh.json"), str(tmp_path / "snow.json")]
    cmd = [sys.executable, "-I", str(SCRIPTS / "merge_fresh.py"), *args]
    r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    assert json.loads((tmp_path / "snow.json").read_text())["nodes"] == {}
    assert TITLE in r.stderr


def test_build_index_corrects_the_monks_author(tmp_path: Path) -> None:
    """OpenAlex gives the Proc. AMS 2006 paper to Kenneth G. Monks; it is Kenneth M. Monks (#542)."""
    w = node("W1554637149", "Sufficiency of arithmetic progressions")
    w["authors"] = ["Kenneth G. Monks"]
    nodes = {"W1554637149": w}
    (tmp_path / "snow.json").write_text(json.dumps({"nodes": nodes, "edges": []}))
    (tmp_path / "fs.tsv").write_text("")
    cmd = [sys.executable, "-I", str(SCRIPTS / "build_index.py")]
    cmd += ["snow.json", "fs.tsv", "libmap.json", ""]
    r = subprocess.run(cmd, cwd=tmp_path, capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    rec = json.loads((tmp_path / "INDEX.jsonl").read_text())
    assert rec["citation"].startswith("Kenneth M. Monks (")

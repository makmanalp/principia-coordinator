"""Thin stubs of local-only sources in the public export (#399) and the HF upload step's skip/tag logic (#400, hf mocked)."""

from __future__ import annotations

import json
import sqlite3
import subprocess
from pathlib import Path
from typing import Any

from principia import hf_upload, unified_export as X

TEXT_FIELDS = ("text", "authors", "date", "links", "tags", "signals", "ids", "parent")


def _row(**kw: Any) -> sqlite3.Row:
    db = sqlite3.connect(":memory:")
    db.row_factory = sqlite3.Row
    base = dict(
        id="x",
        source="x",
        kind="work",
        subkind="paper",
        trust="ai-written",
        status="n/a",
        title="A hidden title",
        text="abstract words",
        url="https://rstation.ai/problems/collatz/papers/1/v3",
        date="2026-10-25",
        authors='["Someone"]',
        tags='["t"]',
        ids='{"doi": "10.1/x"}',
        signals='{"a": 1}',
        quality=0.35,
        local_only=1,
        extra='{"standing": "accepted", "citations": 16}',
        parent=None,
        cid=None,
    )
    base.update(kw)
    db.execute("CREATE TABLE r(" + ",".join(base) + ")")
    db.execute(
        "INSERT INTO r VALUES(" + ",".join("?" * len(base)) + ")", list(base.values())
    )
    row = db.execute("SELECT * FROM r").fetchone()
    db.close()
    return row


def _ok(rec: dict[str, Any]) -> None:
    assert X.validate(rec, X.record_schema()) == []
    assert rec["stub"] is True and rec["extra"]["stub_note"]
    assert not set(rec) & set(TEXT_FIELDS)


def test_rst_stub_has_id_and_url_only() -> None:
    rec = X.public_record(
        _row(id="rst:collatz_1", source="rst", cid="rst:collatz_1"),
        [("same_as", "doi:10.1/x")],
    )
    assert rec
    _ok(rec)
    assert rec["url"].startswith("https://rstation.ai/")
    assert (
        "hidden" not in json.dumps(rec)
        and "abstract" not in json.dumps(rec)
        and "Someone" not in json.dumps(rec)
    )
    assert "standing" not in rec["extra"]


def test_oeis_stub_keeps_name_and_url_but_no_text() -> None:
    rec = X.public_record(
        _row(
            id="oeis:A006577",
            source="oeis",
            kind="statement",
            title="Number of halving and tripling steps",
            text="comments, formulas",
            url="https://oeis.org/A006577",
        ),
        [],
    )
    assert rec
    _ok(rec)
    assert (
        rec["title"] == "Number of halving and tripling steps"
        and rec["url"] == "https://oeis.org/A006577"
    )
    assert "formulas" not in json.dumps(rec)


def test_oeis_junk_id_is_not_shipped() -> None:
    assert X.public_record(_row(id="oeis:notanumber", source="oeis"), []) is None


def test_stub_for_a_bare_oeis_target() -> None:
    rec = X.stub_record("oeis", "A000001")
    _ok(rec)
    assert rec["title"] == "OEIS A000001" and rec["id"] == rec["cid"] == "oeis:A000001"


def test_scan_rejects_a_stub_with_text_or_links(tmp_path: Path) -> None:
    import gzip

    rec = X.stub_record("rst", "collatz_1")
    f = tmp_path / "s.jsonl.gz"
    for bad, key in (
        ({"text": "t"}, "text"),
        ({"links": [{"rel": "mentions", "target": "doi:1"}]}, "links"),
        ({"authors": ["A"]}, "authors"),
    ):
        with gzip.open(f, "wt") as g:
            g.write(X.line_of({**rec, **bad}))
        assert X.scan(f), key
    with gzip.open(f, "wt") as g:
        g.write(X.line_of(rec))
    assert X.scan(f) == []


def test_stub_prefixes_count_as_own_so_dangling_is_visible() -> None:
    edges = [("mentions", "oeis:A006577", "a"), ("mentions", "oeis:A1", "a")]
    assert X.link_stats(edges, {"oeis:A006577"})["mentions"] == dict(
        total=2, resolved=1, external=0, dangling=1
    )


# ---------------------------------------------------------------- HF upload (hf mocked)
def _out(tmp: Path, version: str = "3.2026-12-20", sha: str = "aa") -> Path:
    (tmp / "unified_public.manifest.json").write_text(
        json.dumps({"version": version, "sha256": sha})
    )
    return tmp


class FakeHf:
    def __init__(self, tags: str = "", fail: str = "") -> None:
        self.calls: list[list[str]] = []
        self.tags, self.fail = tags, fail

    def __call__(self, args: list[str]) -> subprocess.CompletedProcess[str]:
        self.calls.append(args)
        if args[:3] == ["repos", "tag", "list"]:
            return subprocess.CompletedProcess(args, 0, self.tags, "")
        rc = (
            1
            if args[0] == self.fail
            or args[:3] == ["repos", "tag", "create"][: len(args[:3])]
            and self.fail == "tag"
            else 0
        )
        return subprocess.CompletedProcess(args, rc, "", "boom" if rc else "")


def test_upload_stages_uploads_and_tags(tmp_path: Path) -> None:
    hf, built = FakeHf(), []
    code, line = hf_upload.upload(_out(tmp_path), None, "o/r", hf, build=built.append)
    assert code == 0 and "uploaded 3.2026-12-20" in line and built == [tmp_path]
    up = next(c for c in hf.calls if c[0] == "upload")
    assert up[up.index("--commit-message") + 1] == "3.2026-12-20" and "dataset" in up
    assert [
        "repos",
        "tag",
        "create",
        "o/r",
        "3.2026-12-20",
        "--type",
        "dataset",
        "-m",
        "index snapshot 3.2026-12-20",
    ] in hf.calls


def test_upload_skips_when_version_already_tagged(tmp_path: Path) -> None:
    hf = FakeHf(tags="3.2026-12-19\n3.2026-12-20\n")
    code, line = hf_upload.upload(
        _out(tmp_path), None, "o/r", hf, build=lambda o: 1 / 0
    )
    assert code == 0 and "nothing to upload" in line
    assert all(c[0] != "upload" for c in hf.calls)


def test_unchanged_snapshot_uses_the_current_release_version(tmp_path: Path) -> None:
    old = {"version": "3.2026-12-19", "sha256": "aa"}
    hf = FakeHf(tags="3.2026-12-19")
    code, line = hf_upload.upload(
        _out(tmp_path, "3.2026-12-20", "aa"), old, "o/r", hf, build=lambda o: 1 / 0
    )
    assert code == 0 and "3.2026-12-19" in line and "nothing" in line


def test_changed_snapshot_gets_the_new_version(tmp_path: Path) -> None:
    assert (
        hf_upload.release_version(
            {"version": "3.2026-12-20", "sha256": "bb"},
            {"version": "3.2026-12-19", "sha256": "aa"},
        )
        == "3.2026-12-20"
    )


def test_upload_failure_reports_and_does_not_tag(tmp_path: Path) -> None:
    hf = FakeHf(fail="upload")
    code, line = hf_upload.upload(_out(tmp_path), None, "o/r", hf, build=lambda o: None)
    assert code == 1 and "failed" in line
    assert not any(c[:3] == ["repos", "tag", "create"] for c in hf.calls)


def test_dry_run_runs_nothing(tmp_path: Path) -> None:
    hf = FakeHf()
    code, line = hf_upload.upload(_out(tmp_path), None, "o/r", hf, dry=True)
    assert code == 0 and "dry run" in line and hf.calls == []


def test_corpus_record_carries_its_alias_ids_in_the_export(monkeypatch: Any, tmp_path: Path) -> None:
    """#594: a work held under its Zenodo concept DOI also answers to its version DOI (id-aliases.tsv)."""
    from principia import id_aliases

    table = tmp_path / "id-aliases.tsv"
    table.write_text("# scheme\tvalue\tcorpus key\ndoi\t10.5281/zenodo.21728793\tW7172098832\ndoi\t10.1/other\tW1\ndoi\t10.1/other\tW2\n")
    monkeypatch.setattr(id_aliases, "load", lambda path=None: _load(table))
    monkeypatch.setattr(X, "_ALIASES", None)
    row = _row(id="corpus:W7172098832", source="corpus", local_only=0, ids='{"doi": ["10.5281/zenodo.21728792"], "zenodo": ["21728792"]}')
    rec = X.public_record(row, [])
    assert rec is not None
    assert rec["ids"]["doi"] == ["10.5281/zenodo.21728792", "10.5281/zenodo.21728793"]
    assert rec["ids"]["zenodo"] == ["21728792", "21728793"]
    assert X.validate(rec, X.record_schema()) == []
    other = X.public_record(_row(id="corpus:W1", source="corpus", local_only=0, ids='{"doi": ["10.1/a"]}'), [])
    assert other is not None and other["ids"]["doi"] == ["10.1/a"]  # an alias two works claim is never added
    monkeypatch.setattr(X, "_ALIASES", None)


def _load(table: Path) -> dict[tuple[str, str], list[str]]:
    out: dict[tuple[str, str], list[str]] = {}
    for line in table.read_text().splitlines():
        c = line.split("\t")
        if not line.startswith("#") and len(c) >= 3:
            out.setdefault((c[0], c[1]), []).append(c[2])
    return out


def test_exported_record_without_a_stored_cid_gets_one() -> None:
    """31 Dec outside check: 67 jsonl records (corpus 33, erd 32, reservoir 2) had no cid; links join on cid."""
    for rid, src, kind, want in (
        ("erd:integer_sequences/E1134", "erd", "work", "erd:integer_sequences/E1134"),
        ("corpus:title:sevenalignedparityblocksinacollatzorbit", "corpus", "work",
         "principia:corpus:title:sevenalignedparityblocksinacollatzorbit"),
        ("reservoir:Seasawher/Lean Book", "reservoir", "formal",
         "url:https://reservoir.lean-lang.org/@Seasawher/Lean%20Book"),
    ):  # fmt: skip
        rec = X.public_record(_row(id=rid, source=src, kind=kind, local_only=0, extra="{}"), [])
        assert rec is not None and rec["cid"] == want, (rid, rec and rec.get("cid"))


def test_key_terms_drop_run_on_parity_strings() -> None:
    """31 Dec: 94 notes carried raw o/e parity strings of up to 1,500 characters as key_terms (e.g. n-564caf5cac)."""
    from principia import unified

    oe = "oe" * 750
    extra = json.dumps({"key_terms": ["cycle", oe, "Collatz.Syracuse"]})
    rec = X.public_record(
        _row(id="notes:n-564caf5cac", source="notes", kind="internal", subkind="note", local_only=0, extra=extra), []
    )
    assert rec is not None and rec["extra"]["key_terms"] == ["cycle", "Collatz.Syracuse"]
    assert unified.clean_key_terms(["a" * 100, "b" * 101, ""]) == ["a" * 100]
    got = unified.key_terms("t", f"parity word {oe} cycle cycle", lambda st: 1, 10)
    assert got and all(len(t) <= unified.KEY_TERM_MAX for t in got)

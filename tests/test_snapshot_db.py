"""One implementation of the shared snapshot -> SQLite work (#348): principia/litkit/snapshot_db.py is stdlib-only and
importable alone; the standalone build and the CLI import (`./p lit index --import-public`) agree on records, ids,
links and same-paper groups. Small synthetic fixtures only."""
import gzip
import json
import shutil
import sqlite3
import subprocess
import sys
from pathlib import Path

from principia import idents, unified, unified_export as X  # noqa: F401
from principia.litkit import snapshot_db as S

ROOT = Path(__file__).resolve().parents[1]
MOD = ROOT / "principia" / "litkit" / "snapshot_db.py"


def rec(i, **kw):
    r = {"id": i, "source": i.split(":")[0], "kind": "work", "subkind": "paper", "trust": "preprint", "status": "n/a",
         "title": "Title " + i, "quality": 0.5}
    r.update(kw)
    return r


RECS = [
    rec("corpus:A", ids={"doi": ["10.1/a"], "openalex": ["W1"]}, title="Alpha stopping times", date="1985",
        links=[{"rel": "same_as", "target": "doi:10.1/a"}], authors=["A. One", "B. Two"]),
    rec("ccc:a", ids={"doi": ["10.1/a"]}, title="Beta residues"),
    rec("zen:a", ids={"arxiv": ["1001.0001"], "openalex": ["W1"]}, title="Gamma orbits"),  # joins corpus:A by openalex W1
    rec("arx:b", ids={"arxiv": ["1001.0001"]}, title="Delta cycles"),  # joins zen:a: a chain of three twins
    rec("corpus:C", ids={"openalex": ["A99"]}, title="Epsilon sums"),  # OpenAlex author id: not a work id
    rec("corpus:D", ids={"openalex": ["A99"]}, title="Zeta trees"),
    rec("corpus:E", title="Eta alone"),
    rec("stacks:01ZM", kind="statement", subkind="lemma", ids={"doi": ["10.1/a"]}, title="limits-lemma"),  # not a work
]


def snapshot(tmp_path):
    blob = tmp_path / X.BLOB
    with gzip.open(blob, "wt", encoding="utf-8") as f:
        for r in sorted(RECS, key=lambda r: r["id"]):
            f.write(X.line_of(r))
    (tmp_path / X.MANIFEST).write_text(json.dumps({"format": X.FORMAT, "built_at": "2026-12-18T00:00:00Z",
                                                   "sha256": S.sha256_file(blob), "records": len(RECS)}))
    return blob


def multi(pairs):
    g = {}
    for rid, grp in pairs:
        g.setdefault(grp, set()).add(rid)
    return {frozenset(v) for v in g.values() if len(v) > 1}


def test_group_strong_chains_and_names_by_smallest_id():
    g = S.group_strong([("c", [("doi", "1")]), ("b", [("doi", "1"), ("arxiv", "x")]), ("a", [("arxiv", "x")]),
                        ("d", [("doi", "9")]), ("e", [])])
    assert g == {"a": "a", "b": "a", "c": "a", "d": "d", "e": "e"}


def test_strong_ids_match_the_registry():
    assert S.STRONG == idents.STRONG  # the standalone tuple must follow idents.SCHEMES
    ids = {"doi": ["10.1/a"], "openalex": ["W1", "A99"], "orcid": ["0000-0000-0000-0001"]}
    assert S.strong_ids(ids) == idents.strong_ids(ids) == [("doi", "10.1/a"), ("openalex", "W1")]


def test_standalone_and_cli_import_agree(tmp_path, monkeypatch):
    blob = snapshot(tmp_path)
    out = tmp_path / "standalone.sqlite"
    S.build(blob, out, json.loads((tmp_path / X.MANIFEST).read_text()), fts=False, log=lambda m: None)
    cli = tmp_path / "cli.sqlite"
    monkeypatch.setenv("PRINCIPIA_UNIFIED_WORK", str(tmp_path / "nowork"))
    monkeypatch.setenv("PRINCIPIA_SNAPSHOT_DIR", str(tmp_path / "cache"))
    X.import_snapshot(blob, cli, json.loads((tmp_path / X.MANIFEST).read_text()), log=lambda m: None, parts=False)
    a, b = sqlite3.connect(out), sqlite3.connect(cli)
    q = "SELECT id, source, kind, title, year FROM records ORDER BY id"
    assert a.execute(q).fetchall() == b.execute(q).fetchall() and len(RECS) == len(b.execute(q).fetchall())
    assert sorted(a.execute("SELECT scheme, value, rid FROM ids")) == sorted(b.execute("SELECT scheme, value, rid FROM idmap"))
    assert sorted(a.execute("SELECT src, rel, dst FROM links")) == sorted(b.execute("SELECT src, rel, dst FROM links"))
    ga = multi(a.execute("SELECT id, grp FROM records WHERE grp IS NOT NULL"))
    gb = multi(b.execute("SELECT id, grp FROM records WHERE kind='work'"))
    assert ga == gb == {frozenset({"corpus:A", "ccc:a", "zen:a", "arx:b"})}
    # the group is named by its smallest member id in both
    assert {r[0] for r in a.execute("SELECT grp FROM records WHERE id='arx:b'")} == \
        {r[0] for r in b.execute("SELECT grp FROM records WHERE id='arx:b'")} == {"arx:b"}
    for d in (a, b):
        d.close()


def test_verify_sha256(tmp_path):
    blob = snapshot(tmp_path)
    man = json.loads((tmp_path / X.MANIFEST).read_text())
    assert S.verify_sha256(blob, man) == man["sha256"] and S.verify_sha256(blob, None) is None
    man["sha256"] = "0" * 64
    try:
        S.verify_sha256(blob, man)
        raise AssertionError("mismatch not caught")
    except ValueError as e:
        assert "sha256 mismatch" in str(e)


def test_module_imports_alone_with_no_other_principia(tmp_path):
    """The released file must run with only Python: copy it alone to an empty dir and import + run it under -I."""
    d = tmp_path / "alone"
    d.mkdir()
    shutil.copy(MOD, d / "snapshot_to_sqlite.py")
    blob = snapshot(tmp_path)
    code = ("import sys; sys.path.insert(0, %r); import snapshot_to_sqlite as m; "  # -I drops cwd from sys.path
            "assert not [k for k in sys.modules if k == 'principia' or k.startswith('principia.')]; "
            "sys.exit(m.main([%r, '-o', %r, '--no-fts']))" % (str(d), str(blob), str(tmp_path / "o.sqlite")))
    p = subprocess.run([sys.executable, "-I", "-c", code], capture_output=True, text=True)
    assert p.returncode == 0, p.stderr
    assert (tmp_path / "o.sqlite").exists()
    assert "from principia" not in MOD.read_text() and "import principia" not in MOD.read_text()

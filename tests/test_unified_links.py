"""Graph layers of the unified index (#363): note->note target normalisation, corpus `refs` from graph.tsv, mentions of
a doi/arxiv resolved to the work record, and the dangling-link count per relation (build summary, meta, export manifest)."""
import gzip
import json
import sqlite3  # noqa: F401

import pytest

from principia import corpus, unified as U, unified_export as X
from principia.litsrc.base import record


def _note(nid, mentions=None, title="a note"):
    r = record("notes", nid, "internal", "note", trust="unreviewed", title=title, text="A lead. Its second sentence. The body never exported.", local_only=True)
    r["ids"] = {"principia": [nid]}
    r["mentions"] = mentions or {}
    return r


def _paper(key, doi=None, arxiv=None):
    ex = {k: v for k, v in (("doi", doi), ("arxiv", arxiv)) if v}
    return record("corpus", key, "work", "paper", trust="refereed", title=f"Author (2000) Paper {key}. J.", date="2000", extra=ex)


@pytest.fixture
def idx(tmp_path, monkeypatch):
    g = tmp_path / "graph.tsv"
    g.write_text("from\tto\trelation\nW1\tW2\tcites\nW1\tW3\tcites\nW2\tW3\tcites\nW2\tW99\tcites\nW1\tW1\tcites\n")
    monkeypatch.setattr(corpus, "corpus_file", lambda name: g)
    path = tmp_path / "u.sqlite"
    b = U.Builder(path, log=lambda m: None)
    recs = [_paper("W1", doi="10.1234/abc"), _paper("W2", arxiv="2101.00001"), _paper("W3"),
            _note("n-aaaaaaaaaa", {"principia": ["n-bbbbbbbbbb", "m-0123456789ab", "n-ffffffffff"],
                                   "doi": ["10.1234/abc"], "arxiv": ["2101.00001"]}),
            _note("n-bbbbbbbbbb")]
    for r in recs:
        b.insert(r)
    st = U.finish_links(b.db)
    b.db.commit()
    yield b.db, st, path
    b.close()


def _dsts(db, src, rel):
    return {r[0] for r in db.execute("SELECT dst FROM links WHERE src=? AND rel=?", (src, rel))}


def test_norm_target():
    assert U.norm_target("principia:n-0123456789") == "notes:n-0123456789"
    for t in ("principia:m-0123456789ab", "principia:lean-0123456789ab", "principia:think-0123456789ab", "doi:10.1/x"):
        assert U.norm_target(t) == t  # parts, ledger, threads have no records: they stay external


def test_note_links_join_to_note_records(idx):
    db, st, _ = idx
    assert "notes:n-bbbbbbbbbb" in _dsts(db, "notes:n-aaaaaaaaaa", "mentions")
    assert not db.execute("SELECT 1 FROM links WHERE dst LIKE 'principia:n-%'").fetchone()
    assert db.execute("SELECT count(*) FROM links l JOIN records r ON r.id=l.dst WHERE l.src='notes:n-aaaaaaaaaa'").fetchone()[0] >= 1


def test_legacy_principia_n_rows_are_rewritten(idx):
    db, _, _ = idx
    db.execute("INSERT INTO links VALUES('notes:n-bbbbbbbbbb','mentions','principia:n-aaaaaaaaaa')")
    U.finish_links(db)
    assert "notes:n-aaaaaaaaaa" in _dsts(db, "notes:n-bbbbbbbbbb", "mentions")


def test_corpus_refs_from_graph(idx):
    db, st, _ = idx
    assert _dsts(db, "corpus:W1", "refs") == {"corpus:W2", "corpus:W3"}  # direction: W1 cites W2, W3; self-loop dropped
    assert _dsts(db, "corpus:W2", "refs") == {"corpus:W3"}  # W99 is not a record: no dangling edge
    assert st["refs"]["total"] == 3 and st["refs"]["dangling"] == 0


def test_refs_import_is_idempotent(idx):
    db, st, _ = idx
    assert U.finish_links(db) == st
    assert db.execute("SELECT count(*) FROM links WHERE rel='refs'").fetchone()[0] == 3


def test_mentions_resolve_to_work_records(idx):
    db, _, _ = idx
    m = _dsts(db, "notes:n-aaaaaaaaaa", "mentions")
    assert {"corpus:W1", "corpus:W2"} <= m  # by doi and by arxiv id
    assert {"doi:10.1234/abc", "arxiv:2101.00001"} <= m  # the raw edge stays


def test_dangling_count_per_relation(idx):
    db, st, _ = idx
    assert st["mentions"]["dangling"] == 1  # n-ffffffffff is not a record
    assert st["mentions"]["external"] >= 3  # principia:m-..., doi:, arxiv:
    assert st["refs"]["dangling"] == 0
    assert json.loads(db.execute("SELECT v FROM meta WHERE k='link_stats'").fetchone()[0]) == st
    assert U.count_links([("refs", "corpus:X", False), ("refs", "doi:1", False), ("refs", "corpus:Y", True)])["refs"] == \
        dict(total=3, resolved=1, external=1, dangling=1)


def test_build_summary_reports_links(tmp_path, monkeypatch):
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    out = U.build(only=["work"], log=lambda m: None)
    assert "links" in out


def test_export_manifest_carries_links_and_no_bodies(idx, tmp_path):
    _, _, path = idx
    out = tmp_path / "snap.jsonl.gz"
    man = X.export(out, path=path, log=lambda m: None)
    assert man["links"]["refs"]["total"] == 3 and man["links"]["refs"]["dangling"] == 0
    assert man["links"]["mentions"]["dangling"] == 1
    lines = [json.loads(l) for l in gzip.open(out, "rt")]
    w1 = [r for r in lines if r["id"] == "corpus:W1"][0]
    w2 = [r for r in lines if r["id"] == "corpus:W2"][0]
    # the toy key W2 is no OpenAlex id, so the record's cid is principia:corpus:W2 (31 Dec: every record has a cid), and
    # the link names that same cid: links join on cid
    assert w2["cid"] == "principia:corpus:W2" and {"rel": "refs", "target": w2["cid"]} in w1["links"]
    assert not any("body never exported" in json.dumps(r) for r in lines)  # only the lead ships (24 Dec)

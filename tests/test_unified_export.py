"""principia/unified_export.py: the public snapshot of the unified index (#282): export determinism, field policy,
import into an empty index, local-sync override, first-use download, fallback, sha256 checks. No network."""
import gzip
import json
import os  # noqa: F401
import shutil
import sqlite3
import urllib.error
from pathlib import Path

import pytest

from principia import unified as U, unified_export as X
from principia.litsrc.base import record

ROOT = Path(__file__).resolve().parents[1]


def _recs(work):
    paper = record("corpus", "W1", "work", "paper", trust="refereed", date="1985",
                   title="J. Lagarias (1985) The 3x+1 problem and its generalizations. Amer. Math. Monthly",
                   text="A survey of the 3x+1 problem. Contact lagarias@example.edu for reprints.",
                   links=[("same_as", "doi:10.1080/00029890.1985.11971528")],
                   extra={"doi": "10.1080/00029890.1985.11971528", "library_key": "lagarias1985"})
    stmt = record("corpus", "W1#3", "statement", "theorem", title="Theorem 3", text="Every orbit is bounded by ...",
                  links=[("part_of", "corpus:W1")], local_only=True)
    stacks = record("stacks", "01ZM", "statement", "lemma", trust="reviewed", title="limits-lemma-descend",
                    text="Let S be a scheme. GFDL statement text that must stay local.", local_only=True,
                    url="https://stacks.math.columbia.edu/tag/01ZM", extra={"chapter": "limits", "line": 12})
    decl = record("stacks", "lean:Limits.descend", "formal", "decl", trust="reviewed", title="Limits.descend",
                  text="docstring quoting the statement", links=[("formalizes", "stacks:01ZM")],
                  extra={"lean_name": "Limits.descend", "core_or_frontier": "Core"})
    note = record("notes", "n-0123456789", "internal", "note", trust="unreviewed", title="T" * 300,
                  text="Parity vectors repeat. The lead is two sentences. The rest of the note: never exported.", authors=["anton"], local_only=True,
                  extra={"channel": "findings", "key_terms": ["stopping time", "parity vector"]})
    note["ids"] = {"principia": ["n-0123456789"]}
    note["mentions"] = {"doi": ["10.1080/00029890.1985.11971528"]}
    md = record("md", "some-result", "statement", "theorem", trust="ai-written", title="A discovery",
                text="Site abstract without a licence.", extra={"status_text": "Proved: 5 of 5", "badges": ["Proved"]})
    fc = record("fc", "FC/Erdos/1.lean:erdos_1", "formal", "decl", trust="curated", title="erdos_1",
                text="Is every sufficiently large odd number a sum of three primes?", extra={"lean_name": "erdos_1"})
    return [paper, stmt, stacks, decl, note, md, fc]


@pytest.fixture
def env(tmp_path, monkeypatch):
    """A small local index (+ a work/ tree with one public and one private memo) and an empty snapshot cache."""
    work = tmp_path / "work"
    (work / "abc-map").mkdir(parents=True)
    (work / "abc-map" / "NOTE.md").write_text("# abc map\n\nAlpoge effective abc, rosetta grades.\n" + "filler words " * 300)
    (work / "big-strategy.md").write_text("# private strategy\n")
    monkeypatch.setenv("PRINCIPIA_UNIFIED_WORK", str(work))
    monkeypatch.setenv("PRINCIPIA_SNAPSHOT_DIR", str(tmp_path / "cache"))
    monkeypatch.setattr(X, "_STATE", {})
    db = tmp_path / "full.sqlite"
    b = U.Builder(db, log=lambda m: None)
    for r in _recs(work):
        b.insert(r, "extracted statement text" if r["id"] == "corpus:W1" else "")
    b.sync_work()
    b.regroup()
    b.close()
    return dict(tmp=tmp_path, db=db, work=work)


def _lines(path):
    return [json.loads(l) for l in gzip.open(path, "rt")]


def test_export_is_deterministic(env):
    a, b = env["tmp"] / "a" / X.BLOB, env["tmp"] / "b" / X.BLOB
    ma = X.export(a, env["db"], log=lambda m: None)
    mb = X.export(b, env["db"], log=lambda m: None)
    assert a.read_bytes() == b.read_bytes()
    assert ma["sha256"] == mb["sha256"] == X.sha256_file(a)
    ids = [r["id"] for r in _lines(a)]
    assert ids == sorted(ids)
    man = json.loads((a.parent / X.MANIFEST).read_text())
    assert man["records"] == len(ids) and man["sources"]["fc"]["licence"] == "Apache-2.0"
    assert "attribution" in man["sources"]["fc"] and man["format"] == X.FORMAT


def test_field_policy(env):
    out = env["tmp"] / X.BLOB
    X.export(out, env["db"], log=lambda m: None)
    recs = {r["id"]: r for r in _lines(out)}
    raw = gzip.open(out, "rt").read()
    assert X.scan(out) == []
    assert "corpus:W1#3" not in recs and "extracted statement text" not in raw   # statements from full text
    assert "@example.edu" not in raw and "[email]" in recs["corpus:W1"]["text"]  # emails redacted
    assert "library_key" not in recs["corpus:W1"].get("extra", {})
    assert "text" not in recs["stacks:01ZM"] and "GFDL" not in raw                # Stacks statement text (GFDL)
    assert recs["stacks:01ZM"]["extra"]["chapter"] == "limits"
    assert "text" not in recs["stacks:lean:Limits.descend"]
    note = recs["notes:n-0123456789"]
    assert "text" not in note and "never exported" not in raw                     # note bodies
    assert note["lead"] == "Parity vectors repeat. The lead is two sentences. \u2026"  # only the lead (24 Dec)
    assert len(note["title"]) <= X.NOTE_TITLE_MAX and note["authors"] == ["anton"]
    assert note["extra"]["key_terms"] == ["stopping time", "parity vector"] and note["extra"]["channel"] == "findings"
    assert "text" not in recs["md:some-result"] and "status_text" not in recs["md:some-result"].get("extra", {})
    assert "review" not in recs["md:some-result"].get("signals", {})
    assert recs["fc:FC/Erdos/1.lean:erdos_1"]["text"].startswith("Is every")      # Apache-2.0 content ships
    assert "work:abc-map/NOTE.md" in recs and "text" not in recs["work:abc-map/NOTE.md"]
    assert "work:big-strategy.md" not in recs                                      # pubsync-excluded memo


def test_scan_flags_forbidden_content(tmp_path):
    bad = tmp_path / "bad.jsonl.gz"
    rows = [{"id": "notes:n-1", "source": "notes", "kind": "internal", "text": "a note body"},
            {"id": "stacks:01ZM", "source": "stacks", "kind": "statement", "text": "GFDL text"},
            {"id": "corpus:W1#2", "source": "corpus", "kind": "statement", "text": "x"},
            {"id": "corpus:W2", "source": "corpus", "kind": "work", "title": "mail me: someone@uni.ac.uk"},
            {"id": "corpus:W3", "source": "corpus", "kind": "work", "body": "chunk"},
            {"id": "work:x-strategy.md", "source": "work", "kind": "internal"}]
    with gzip.open(bad, "wt") as f:
        f.writelines(json.dumps(r) + "\n" for r in rows)
    probs = " | ".join(X.scan(bad))
    for frag in ("notes:n-1: text", "stacks:01ZM: text", "extracted statement", "email-like", "unexpected fields",
                 "private work file"):
        assert frag in probs, frag


def test_note_lead_is_cut_at_a_boundary():
    """24 Dec: notes ship a lead of their first one or two sentences, at most 300 characters, and nothing more."""
    assert X.note_lead("One. Two.") == "One. Two."
    assert X.note_lead("One.  Two.\n\nThree.") == "One. Two. \u2026"
    long = "word " * 200
    lead = X.note_lead(long)
    assert len(lead) <= X.LEAD_MAX and lead.endswith("word \u2026") and "wor \u2026" not in lead
    assert X.note_lead("x" * 400) == "x" * 298 + " \u2026"  # one unbroken word: cut inside it
    first = "A" * 200 + ". " + "B" * 150 + "."
    assert X.note_lead(first) == "A" * 200 + ". \u2026"  # the second sentence would pass the cap: dropped whole
    assert X.note_lead("") == ""


def test_scan_refuses_a_long_lead_or_a_note_body(tmp_path):
    bad = tmp_path / "bad.jsonl.gz"
    note = {"source": "notes", "kind": "internal", "subkind": "note"}
    rows = [{"id": "notes:n-1", **note, "lead": "x" * 301},
            {"id": "notes:n-2", **note, "lead": "ok", "text": "the whole body"},
            {"id": "corpus:W1", "source": "corpus", "kind": "work", "lead": "not a note"},
            {"id": "notes:n-3", **note, "lead": "fine " * 50}]
    with gzip.open(bad, "wt") as f:
        f.writelines(json.dumps(r) + "\n" for r in rows)
    probs = X.scan(bad)
    joined = " | ".join(probs)
    assert "notes:n-1: note lead longer than 300" in joined
    assert "notes:n-2: note body text" in joined
    assert "corpus:W1: a lead on a record that is not a note" in joined
    assert not [p for p in probs if "notes:n-3" in p]


def test_work_excludes_mirror_pubsync():
    sync = (ROOT / "tools" / "pubsync.sh").read_text()
    for pat in X.WORK_PRIVATE:
        # pubsync may exclude a broader glob (work/library/*/text* covers library/*/text*.txt)
        assert "work/" + pat.removesuffix("/*").removesuffix(".txt") in sync, pat
    assert "work/corpus/lean_attached.json" in sync  # local store like zenodo_lean.json (#558)
    assert X.work_public("abc-map/NOTE.md") and not X.work_public("ultra-decision.md")
    assert X.work_public("ccc-mapping/MEMO.md")  # pubsync's work/*memo* is top-level only
    assert not X.work_public("private/NOTE.md") and not X.work_public("private/plan/deep/x.md")  # work/private/ (31 Dec)


def _snapshot(env):
    out = env["tmp"] / "rel" / X.BLOB
    man = X.export(out, env["db"], log=lambda m: None)
    return out, man


def test_import_into_empty_db_then_local_override(env, monkeypatch):
    blob, man = _snapshot(env)
    fresh = env["tmp"] / "fresh.sqlite"
    res = X.import_snapshot(blob, fresh, man, log=lambda m: None)
    assert res["records"] == len(_lines(blob)) and U.available(fresh)
    ix = U.Index(fresh)
    try:
        assert ix.search("3x+1 generalizations", 3)[0]["id"] == "corpus:W1"
        assert any(h["id"] == "notes:n-0123456789" for h in ix.search("parity vector", 5))  # key_terms searchable
        assert ix.search("rosetta grades", 3)[0]["id"] == "work:abc-map/NOTE.md"           # local file as body chunks
        assert ix.lookup("doi", "10.1080/00029890.1985.11971528")
    finally:
        ix.close()
    assert X.info(fresh)["records"] == res["records"]
    # a local sync of fc replaces the snapshot record of the same id; md (no local data) keeps its snapshot record
    local_fc = record("fc", "FC/Erdos/1.lean:erdos_1", "formal", "decl", trust="curated", title="erdos_1 local",
                      text="local text")
    b = U.Builder(fresh, log=lambda m: None)
    monkeypatch.setattr(b, "records_of", lambda name: {"fc": [local_fc], "md": []}[name])
    b.sync_source("fc")
    b.sync_source("md")
    db = b.db
    assert db.execute("SELECT title, from_snapshot FROM records WHERE id='fc:FC/Erdos/1.lean:erdos_1'").fetchone() == \
        ("erdos_1 local", 0)
    assert db.execute("SELECT from_snapshot FROM records WHERE id='md:some-result'").fetchone() == (1,)
    assert db.execute("SELECT count(*) FROM records WHERE id='fc:FC/Erdos/1.lean:erdos_1'").fetchone() == (1,)
    b.close()
    # re-import: local records win, snapshot records are replaced
    res2 = X.import_snapshot(blob, fresh, man, log=lambda m: None)
    assert res2["skipped"] == 1 and res2["records"] == res["records"] - 1


def test_import_rejects_sha_mismatch(env):
    blob, man = _snapshot(env)
    with pytest.raises(ValueError, match="sha256"):
        X.import_snapshot(blob, env["tmp"] / "x.sqlite", dict(man, sha256="0" * 64), log=lambda m: None)


def _fake_release(monkeypatch, folder, fail=False):
    def get(url, dest=None, timeout=30):
        if fail:
            raise urllib.error.URLError("offline")
        src = Path(folder) / url.rsplit("/", 1)[1]
        if dest is None:
            return src.read_bytes()
        Path(dest).parent.mkdir(parents=True, exist_ok=True)
        tmp = str(dest) + ".part"
        shutil.copy(src, tmp)
        return tmp
    monkeypatch.setattr(X, "_get", get)


def test_first_use_downloads_and_imports(env, monkeypatch, capsys):
    blob, man = _snapshot(env)
    _fake_release(monkeypatch, blob.parent)
    monkeypatch.delenv("PRINCIPIA_NO_SNAPSHOT", raising=False)
    monkeypatch.delenv("PRINCIPIA_LIT_ENGINE", raising=False)
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(env["tmp"] / "first.sqlite"))
    assert U.engine() == "unified"
    assert (env["tmp"] / "cache" / X.BLOB).read_bytes() == blob.read_bytes()
    assert "downloading the public snapshot" in capsys.readouterr().err
    assert X.info()["built_at"] == man["built_at"]


def test_download_sha_mismatch_keeps_old_copy(env, monkeypatch):
    blob, man = _snapshot(env)
    (blob.parent / X.MANIFEST).write_text(json.dumps(dict(man, sha256="f" * 64)))
    _fake_release(monkeypatch, blob.parent)
    with pytest.raises(ValueError, match="sha256"):
        X.fetch("https://example.invalid/")
    assert not (env["tmp"] / "cache" / X.BLOB).exists()
    assert not list((env["tmp"] / "cache").glob("*.part"))


def test_fallback_when_download_fails(env, monkeypatch, capsys):
    _fake_release(monkeypatch, env["tmp"], fail=True)
    monkeypatch.delenv("PRINCIPIA_NO_SNAPSHOT", raising=False)
    monkeypatch.delenv("PRINCIPIA_LIT_ENGINE", raising=False)
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(env["tmp"] / "none.sqlite"))
    assert U.engine() == "old"
    err = capsys.readouterr().err
    assert "snapshot unavailable" in err and "index_public.jsonl" in err
    assert U.engine() == "old" and capsys.readouterr().err == ""  # said once per process


def test_no_snapshot_env_skips_download(env, monkeypatch):
    _fake_release(monkeypatch, env["tmp"], fail=True)
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(env["tmp"] / "none.sqlite"))
    assert U.engine() == "old"  # conftest sets PRINCIPIA_NO_SNAPSHOT=1: no attempt, no message


def test_refresh_only_for_snapshot_seeded_index(env, monkeypatch):
    blob, man = _snapshot(env)
    seeded = env["tmp"] / "seeded.sqlite"
    X.import_snapshot(blob, seeded, dict(man, built_at="2026-01-01T00:00:00Z"), log=lambda m: None)
    _fake_release(monkeypatch, blob.parent)
    monkeypatch.delenv("PRINCIPIA_NO_SNAPSHOT", raising=False)
    assert X.maybe_refresh(env["db"], log=lambda m: None) is False      # built locally: never touched
    monkeypatch.setattr(X, "_STATE", {})
    assert X.maybe_refresh(seeded, log=lambda m: None) is True          # newer release snapshot: re-imported
    assert X.info(seeded)["built_at"] == man["built_at"]
    monkeypatch.setattr(X, "_STATE", {})
    assert X.maybe_refresh(seeded, log=lambda m: None) is False         # checked less than a day ago


def test_scan_flags_keys_not_words():
    from principia import unified_export as ue
    assert ue._keys_named({"extra": {"key_terms": ["chunks", "body"]}}, ("body", "chunks")) is False
    assert ue._keys_named({"extra": {"body": "x"}}, ("body",)) is True


def test_import_builds_partitioned_tables(env):
    """#304: a clone's import must score like main (pt_* tables), not stay on plain v1."""
    blob, man = _snapshot(env)
    fresh = env["tmp"] / "parts.sqlite"
    res = X.import_snapshot(blob, fresh, man, log=lambda m: None)
    db = sqlite3.connect(str(fresh))
    assert db.execute("SELECT v FROM meta WHERE k='parts'").fetchone()
    assert db.execute("SELECT count(*) FROM pt_rec").fetchone()[0] == res["records"]
    db.close()
    ix = U.Index(fresh)
    try:
        from principia import unified_parts
        assert unified_parts.active(ix)
        assert ix.search("3x+1 generalizations", 3)[0]["id"] == "corpus:W1"
    finally:
        ix.close()
    # re-import replaces the snapshot's partition rows instead of doubling them
    X.import_snapshot(blob, fresh, man, log=lambda m: None)
    db = sqlite3.connect(str(fresh))
    assert db.execute("SELECT count(*) FROM pt_rec").fetchone()[0] == res["records"]
    db.close()


def test_import_keeps_plain_index_with_local_records_plain(env):
    """Local records in a plain index have no partition rows: v2 would hide them, so the import stays v1."""
    blob, man = _snapshot(env)
    db = sqlite3.connect(str(env["db"]))
    assert not db.execute("SELECT 1 FROM meta WHERE k='parts'").fetchone()  # built locally without --parts
    db.close()
    local = env["tmp"] / "local.sqlite"
    shutil.copy(env["db"], local)
    X.import_snapshot(blob, local, man, log=lambda m: None)
    db = sqlite3.connect(str(local))
    assert not db.execute("SELECT 1 FROM meta WHERE k='parts'").fetchone()
    db.close()


def test_first_use_import_stays_plain_and_hints(env, monkeypatch, capsys):
    """The automatic first-query import is the fast plain one (the parts build adds ~70 s) and says how to upgrade."""
    blob, man = _snapshot(env)
    _fake_release(monkeypatch, blob.parent)
    dbp = env["tmp"] / "auto.sqlite"
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(dbp))
    monkeypatch.delenv("PRINCIPIA_NO_SNAPSHOT", raising=False)
    monkeypatch.setattr(X, "_STATE", {})
    msgs = []
    assert X.ensure(msgs.append)
    db = sqlite3.connect(str(dbp))
    assert not db.execute("SELECT 1 FROM meta WHERE k='parts'").fetchone()
    db.close()
    assert any("--import-public" in m and "v2" in m for m in msgs)


def test_export_ships_works_and_concepts_tables(env, monkeypatch):
    """#291 step 11: sidecar tables next to the snapshot, listed in the manifest, schema-valid, public members only."""
    from principia import unified_tables as T, works

    mem = works.Membership([works.Row("work:t1", "corpus:W1", "vor", "founder", "auto", "2026-12-19"),
                            works.Row("work:t1", "notes:n-0123456789", "card", "score:0.97", "auto", "2026-12-19"),
                            works.Row("work:t2", "corpus:W1#3", "vor", "founder", "auto", "2026-12-19")])
    monkeypatch.setattr(works, "membership", lambda path=None: mem)
    out, man = _snapshot(env)
    assert set(man["tables"]) == {"works", "concepts"}
    ws = T.read_table(out.with_name(T.WORKS_FILE))
    assert [w["id"] for w in ws] == ["work:t1"]  # work:t2's only member is a local-only statement: never exported
    assert {m["id"] for m in ws[0]["members"]} == {"corpus:W1", "notes:n-0123456789"}
    assert man["tables"]["works"]["sha256"] and man["tables"]["concepts"]["records"] >= 30
    assert X.scan_table(out.with_name(T.WORKS_FILE)) == [] and X.scan_table(out.with_name(T.CONCEPTS_FILE)) == []
    out2 = env["tmp"] / "rel2" / X.BLOB
    man2 = X.export(out2, env["db"], log=lambda m: None)
    assert man2["tables"]["works"]["sha256"] == man["tables"]["works"]["sha256"]


def test_every_link_rel_the_sources_emit_is_in_the_schema():
    """A rel missing from record.schema.json makes export() refuse the whole snapshot (the erd 'bears_on' links did, 19 Dec)."""
    import re

    enum = set(record_enum := X.record_schema()["properties"]["links"]["items"]["properties"]["rel"]["enum"])
    assert record_enum and "bears_on" in enum
    emitted = set()
    for f in (ROOT / "principia").rglob("*.py"):
        emitted |= set(re.findall(r'\(\s*"(bears_on|solves|claims|uses|cites|cited_by)"\s*,\s*f?"', f.read_text(encoding="utf-8")))
    assert emitted <= enum


def test_every_exported_extra_key_is_in_the_schema():
    """An extra key allowed out but missing from record.schema.json refuses the whole export (first_seen, 24 Dec)."""
    assert X.EXTRA_OK <= set(X.record_schema()["properties"]["extra"]["properties"])


# ---- public ids: link targets are CURIEs (format 2, 19 Dec) ----

@pytest.mark.parametrize("old,want", [
    ("notes:n-0123456789", "principia:note:n-0123456789"),
    ("principia:n-0123456789", "principia:note:n-0123456789"),
    ("principia:lean-0022263023cb", "principia:part:lean-0022263023cb"),
    ("principia:think-000600f034cb", "principia:part:think-000600f034cb"),
    ("principia:m-00f5894b9736", "principia:part:m-00f5894b9736"),
    ("oa:W1012432664", "openalex:W1012432664"),
    ("github:abd0r/collatz-m-cycles-launch-gate", "gh:abd0r/collatz-m-cycles-launch-gate"),
    ("corpus:W1012432664", "openalex:W1012432664"),
    ("stacks:lean:Limits.descend", "lean:stacks-axiom:Limits.descend"),
    ("doi:10.1002/2014jd022004", "doi:10.1002/2014jd022004"),
    ("arxiv:0103054", "arxiv:0103054"),
    ("atlas:CH-L01", "atlas:CH-L01"),
])
def test_public_target_forms(old, want):
    assert X.public_target(old) == want


def test_index_target_is_the_inverse_for_externals():
    c2r = {"openalex:W1": "corpus:W1"}
    assert X.index_target("openalex:W1", c2r) == "corpus:W1"
    assert X.index_target("openalex:W2", c2r) == "oa:W2"
    assert X.index_target("principia:part:lean-0022263023cb", c2r) == "principia:lean-0022263023cb"
    assert X.index_target("principia:note:n-0123456789", c2r) == "notes:n-0123456789"
    assert X.index_target("gh:a/b", c2r) == "github:a/b" and X.index_target("doi:10.1/x", c2r) == "doi:10.1/x"


def test_export_writes_cid_targets_and_manifest_prefixes(env):
    from principia.litkit import curie

    out, man = _snapshot(env)
    recs = _lines(out)
    assert man["format"] == "3" == X.FORMAT
    n = 0
    for r in recs:
        for l in r.get("links", []):
            c = curie.decode(l["target"])
            n += 1
            assert c and curie.encode(c) == l["target"], (r["id"], l)  # canonical CURIE, never a record id or `oa:`
    assert n
    assert man["prefixes"] == curie.prefix_table() and {p["prefix"] for p in man["prefixes"]} >= {"principia:part", "principia:chat"}
    assert man["links"]["formalizes"]["dangling"] == 0


def test_import_resolves_cid_links_to_records(env):
    """The imported index keeps record-to-record links on record ids (what search reads) although the snapshot has cids."""
    blob, man = _snapshot(env)
    fresh = env["tmp"] / "fresh2.sqlite"
    X.import_snapshot(blob, fresh, man, log=lambda m: None)
    db = sqlite3.connect(fresh)
    try:
        ids = {r[0] for r in db.execute("SELECT id FROM records")}
        dst = [r[0] for r in db.execute("SELECT dst FROM links WHERE rel IN ('formalizes', 'same_as', 'part_of')")]
        assert dst and any(d in ids for d in dst)
        assert all(not d.startswith(("principia:part:", "gh:", "openalex:")) for d in dst)
    finally:
        db.close()


def test_format_versions_old_client_and_old_snapshot():
    """An old CLI (format 1) refuses this snapshot with the 'git pull' line; this code meets a format-1 snapshot as 'older'."""
    assert X.compat({"format": "3", "unified_schema": U.SCHEMA_VERSION}) is None
    assert X.compat({"format": "2", "unified_schema": U.SCHEMA_VERSION}).kind == "older"
    assert "git pull" in X.explain(X.Incompatible("newer", "snapshot format 3 (this code reads 2)"), {"code_commit": "abc1234567"})
    inc = X.compat({"format": "1", "unified_schema": U.SCHEMA_VERSION})
    assert inc is not None and inc.kind == "older" and "older than this code expects" in X.explain(inc)


def test_tables_refuse_non_canonical_ids(tmp_path):
    from principia import unified_tables as T

    with pytest.raises(ValueError, match="canonical"):
        T.write_table(tmp_path / "x", [{"id": "work:abc1234", "title": "t", "n_members": 1, "members": [{"id": "corpus:W1", "cid": "oa:W1"}]}], "works")
    assert T.non_canonical([{"id": "concept:x", "canonical": ["doi:10.1/X"], "lean": ["lean:fc:a"]}], "concepts") == ["concept:x: doi:10.1/X"]


def test_parent_is_exported_as_cid_and_imported_as_record_id(env):
    """format 3: `parent` is the parent's cid (a format-2 reader would mis-join it as an id); the index keeps record ids."""
    db = sqlite3.connect(env["db"])
    try:
        db.execute("UPDATE records SET parent='stacks:01ZM' WHERE id='stacks:lean:Limits.descend'")
        pcid = db.execute("SELECT cid FROM records WHERE id='stacks:01ZM'").fetchone()[0]
        db.commit()
    finally:
        db.close()
    blob, man = _snapshot(env)
    kid = next(r for r in _lines(blob) if r["id"] == "stacks:lean:Limits.descend")
    assert kid["parent"] == pcid and ":" in pcid
    fresh = env["tmp"] / "fresh_parent.sqlite"
    X.import_snapshot(blob, fresh, man, log=lambda m: None)
    db = sqlite3.connect(fresh)
    try:
        rows = db.execute("SELECT r.parent, p.id FROM records r JOIN records p ON p.id = r.parent WHERE r.id='stacks:lean:Limits.descend'").fetchall()
        assert rows and rows[0][0] == "stacks:01ZM"
    finally:
        db.close()


def _route(**kw):
    rec = {"id": "jack:r1", "cid": "jack:route:r1", "source": "work", "kind": "internal", "subkind": "route", "trust": "unreviewed",
           "title": "a route", "status": "n/a", "quality": 0.5, "extra": {"outcome": "open"}}
    rec.update(kw)
    return rec


def _link(rel, target="principia:part:m-0123456789ab"):
    return [{"rel": rel, "target": target}]


@pytest.mark.parametrize("rec,ok", [
    (_route(), True),
    (_route(extra={"outcome": "abandoned"}), True),
    (_route(extra={"outcome": "refuted"}, links=_link("refuted_by")), True),
    (_route(extra={"outcome": "refuted"}), False),  # refuted without evidence
    (_route(extra={"outcome": "refuted"}, links=_link("same_as", "doi:10.1/x")), False),
    (_route(extra={"outcome": "refuted"}, links=_link("refutes")), False),  # wrong direction: route is the one refuted
    (_route(extra={"outcome": "blocked"}, links=_link("blocked_by", "principia:note:n-0123456789")), True),
    (_route(extra={"outcome": "blocked"}), False),
    (_route(extra={"outcome": "dead"}), False),
    (_route(kind="work"), False),
    (_route(subkind="note"), False),  # outcome only on routes
    ({k: v for k, v in _route(subkind="steer", links=_link("responds_to", "principia:chat:c-424e1f004651")).items() if k != "extra"}, True),
    ({k: v for k, v in _route(subkind="steer", kind="statement").items() if k != "extra"}, False),
])
def test_route_and_steer_rules(rec, ok):
    assert (X.validate(rec, X.record_schema()) == []) is ok


def test_export_refuses_a_refuted_route_without_evidence(env):
    b = U.Builder(env["db"], log=lambda m: None)
    b.insert(record("work", "x", "internal", "route", trust="unreviewed", title="r", extra={"outcome": "refuted"}), "")
    b.close()
    with pytest.raises(ValueError, match="fail record.schema"):
        X.export(env["tmp"] / "bad.jsonl.gz", env["db"])


def test_import_tolerates_a_source_this_client_does_not_know(env):
    """A new source in a snapshot (like `fringe`, 20 Dec) must not break an older client: import keeps it as a plain
    record, search finds it, nothing source-specific is required. The format number stays (docs/DATASET.md)."""
    blob, man = _snapshot(env)
    recs = _lines(blob) + [{"id": "zzfuture:X1", "cid": "openalex:W2000000099", "source": "zzfuture", "kind": "work",
                            "subkind": "paper", "trust": "refereed", "status": "n/a", "title": "Quasiperiodic tilings of the plane",
                            "text": "an abstract", "quality": 0.5, "extra": {"tier": "fringe", "new_key": 1}}]
    blob2 = env["tmp"] / "rel2" / X.BLOB
    blob2.parent.mkdir()
    with gzip.open(blob2, "wt") as f:
        for r in sorted(recs, key=lambda r: r["id"]):
            f.write(json.dumps(r, sort_keys=True) + "\n")
    fresh = env["tmp"] / "fresh2.sqlite"
    res = X.import_snapshot(blob2, fresh, dict(man, sha256=None), log=lambda m: None)
    assert res["records"] == len(recs)
    ix = U.Index(fresh)
    try:
        assert ix.search("quasiperiodic tilings", 3)[0]["id"] == "zzfuture:X1"
    finally:
        ix.close()


def test_manifest_marks_stale_sources_and_chores_reports_them_partial(env, tmp_path):
    """Policy 31 Dec: a source that failed keeps its last good rows; the snapshot says so (source, last ok, error)."""
    from principia import chores

    db = sqlite3.connect(env["db"])
    db.execute("INSERT OR REPLACE INTO meta VALUES('stale:stacks', ?)",
               (json.dumps(dict(since="2026-12-30 02:00", last_ok="2026-12-29 02:00", error="OSError: boom")),))
    db.commit()
    db.close()
    man = X.export(tmp_path / "s.jsonl.gz", env["db"], log=lambda m: None)
    assert man["stale"]["stacks"]["error"] == "OSError: boom" and man["stale"]["stacks"]["last_ok"] == "2026-12-29 02:00"
    why = chores.partial_publish("snapshot v: 5 records\nstale sources in this snapshot (last good rows kept): stacks\n")
    assert why and "stacks" in why


# ---------------------------------------------------------------------- default-closed sources (31 Dec review, blocker 5)
def test_every_licensed_source_has_a_public_fields_rule_and_back():
    assert set(X.PUBLIC_FIELDS) == set(X.LICENCES)
    assert all(rule <= set(X.RECORD_KEYS) for rule in X.PUBLIC_FIELDS.values())


def test_a_new_source_without_licence_or_rule_fails_the_export(env):
    """A new adapter used to ship its metadata the night it landed (LICENCES.get(s, {})): now the export refuses."""
    db = sqlite3.connect(env["db"])
    db.execute("UPDATE records SET source='newsrc', id='newsrc:1' WHERE id='md:some-result'")
    db.commit()
    db.close()
    out = env["tmp"] / "new" / X.BLOB
    with pytest.raises(ValueError, match="'newsrc' has no LICENCES or PUBLIC_FIELDS entry"):
        X.export(out, env["db"], log=lambda m: None)
    assert not out.exists()


def test_scan_refuses_unknown_sources_and_fields_outside_the_rule(tmp_path):
    bad = tmp_path / "bad.jsonl.gz"
    rows = [{"id": "newsrc:1", "source": "newsrc", "kind": "work", "title": "t"},
            {"id": "work:abc/NOTE.md", "source": "work", "kind": "internal", "stub": True},
            {"id": "pa:1", "source": "pa", "kind": "work", "title": "fine"}]
    with gzip.open(bad, "wt") as f:
        f.writelines(json.dumps(r) + "\n" for r in rows)
    probs = " | ".join(X.scan(bad))
    assert "newsrc:1: source 'newsrc' has no LICENCES entry or PUBLIC_FIELDS rule" in probs
    assert "work:abc/NOTE.md: fields outside work's public-fields rule ['stub']" in probs
    assert "pa:1" not in probs

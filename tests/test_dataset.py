"""The public dataset (#344): the record JSON Schema + its stdlib validator, export refusing invalid records,
principia/litkit/snapshot_db.py (standalone, released as snapshot_to_sqlite.py), and the Hugging Face folder (card YAML, configs, croissant.json). No network."""
import gzip
import hashlib
import importlib.util
import json
import sqlite3
from pathlib import Path

import pytest

from principia import idents, unified_export as X, unified_hf as H

ROOT = Path(__file__).resolve().parents[1]


def _load_tool():
    spec = importlib.util.spec_from_file_location("snapshot_to_sqlite", ROOT / "principia" / "litkit" / "snapshot_db.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


RECS = [
    {"id": "corpus:W1", "source": "corpus", "kind": "work", "subkind": "paper", "trust": "refereed", "status": "n/a",
     "title": "J. Lagarias (1985) The 3x+1 problem and its generalizations. Amer. Math. Monthly",
     "text": "A survey of the stopping time of the 3x+1 map.", "date": "1985", "quality": 0.9,
     "ids": {"doi": ["10.1080/00029890.1985.11971528"], "openalex": ["W1"]},
     "links": [{"rel": "same_as", "target": "doi:10.1080/00029890.1985.11971528"}],
     "signals": {"tier": "A", "pagerank": 0.01, "cited_by_others": 40, "claims_full_proof": False, "red_flags": []},
     "extra": {"doi": "10.1080/00029890.1985.11971528", "cited_by_count": 500, "n_statements": 3}},
    {"id": "ccc:lagarias", "source": "ccc", "kind": "work", "subkind": "paper", "trust": "refereed", "status": "n/a",
     "title": "The 3x+1 problem and its generalizations", "authors": ["Jeffrey C. Lagarias"], "quality": 0.7,
     "ids": {"doi": ["10.1080/00029890.1985.11971528"]}, "extra": {"formalisation_status": "none", "formalisations": 0}},
    {"id": "corpus:W2", "source": "corpus", "kind": "work", "subkind": "preprint", "trust": "preprint", "status": "n/a",
     "title": "X (2020) A proof of the Collatz conjecture. viXra", "quality": 0.05, "date": "2020-01-02",
     "signals": {"tier": "D", "claims_full_proof": True, "red_flags": ["claims full proof"]},
     "extra": {"n_statements": 0.5}},
    {"id": "stacks:01ZM", "source": "stacks", "kind": "statement", "subkind": "lemma", "trust": "reviewed", "status": "n/a",
     "title": "limits-lemma-descend", "quality": 0.7, "ids": {"stacks": ["01ZM"]},
     "links": [{"rel": "formalized_by", "target": "stacks:lean:Limits.descend"}], "extra": {"chapter": "limits", "line": 12}},
    {"id": "stacks:lean:Limits.descend", "source": "stacks", "kind": "formal", "subkind": "decl", "trust": "reviewed",
     "status": "n/a", "title": "Limits.descend", "quality": 0.7, "parent": "stacks:01ZM", "ids": {"lean": ["Limits.descend"]},
     "extra": {"lean_name": "Limits.descend", "line": "L40"}},
    {"id": "notes:n-0123456789", "source": "notes", "kind": "internal", "subkind": "note", "trust": "unreviewed",
     "status": "n/a", "title": "Stopping time density", "authors": ["anton"], "quality": 0.6, "date": "2026-12-01",
     "tags": ["findings"], "extra": {"channel": "findings", "key_terms": ["stopping time"]}},
]


def _snapshot(tmp_path, recs=RECS, manifest=True):
    blob = tmp_path / X.BLOB
    with gzip.open(blob, "wt", encoding="utf-8") as f:
        for r in sorted(recs, key=lambda r: r["id"]):
            f.write(X.line_of(r))
    if manifest:
        (tmp_path / X.MANIFEST).write_text(json.dumps({"format": "1", "built_at": "2026-12-18T00:00:00Z",
                                                       "sha256": X.sha256_file(blob), "records": len(recs)}))
    return blob


# ---------------------------------------------------------------------- schema + validator
def test_validator_subset():
    s = {"type": "object", "required": ["a"], "additionalProperties": False,
         "properties": {"a": {"type": "string", "pattern": "^x"}, "b": {"type": "array", "items": {"type": "integer"}},
                        "c": {"enum": ["p", "q"]}, "d": {"type": "object", "additionalProperties": {"type": "number"}},
                        "e": {"type": ["string", "integer"]}}}
    assert X.validate({"a": "xy", "b": [1, 2], "c": "p", "d": {"k": 1.5}, "e": 3}, s) == []
    errs = X.validate({"b": [1, "2", True], "c": "z", "d": {"k": "no"}, "e": 1.5, "zz": 1}, s)
    joined = "\n".join(errs)
    for frag in ("missing a", "$.b[1]: expected integer", "$.b[2]: expected integer", "'z' not in enum",
                 "$.d.k: expected number", "$.e: expected", "unexpected key zz"):
        assert frag in joined, (frag, errs)
    assert X.validate({"a": "nope"}, s) == ["$.a: 'nope' does not match ^x"]
    assert X.validate(True, {"type": "number"}) and X.validate(1, {"type": "number"}) == []  # bool is not a number


def test_schema_matches_export_policy():
    sch = X.record_schema()
    assert sch["$schema"].endswith("2020-12/schema")
    p = sch["properties"]
    assert set(p) == set(X.RECORD_KEYS)
    assert set(p["extra"]["properties"]) == X.EXTRA_OK  # a new whitelisted extra key needs a schema line too
    assert set(p["source"]["enum"]) == set(X.LICENCES)
    exportable = {n for n, s in idents.SCHEMES.items() if not s.local_only}
    assert set(p["ids"]["properties"]) == exportable and "email" not in p["ids"]["properties"]
    used = set()

    def walk(o):
        if isinstance(o, dict):
            used.update(o)
            for k, v in o.items():
                if k == "properties":
                    for x in v.values():
                        walk(x)
                elif isinstance(v, (dict, list)):
                    walk(v)
        elif isinstance(o, list):
            for x in o:
                walk(x)
    walk(sch)
    keywords = used - {k for k in used if k in X.RECORD_KEYS or k in X.EXTRA_OK}
    assert keywords <= {"$schema", "$id", "title", "description", "type", "required", "properties", "enum", "items",
                        "additionalProperties", "pattern", "const", "contains", "allOf", "if", "then"} | set(sch["properties"]["signals"]["properties"]) | \
        set(sch["properties"]["ids"]["properties"]) | {"rel", "target"}


def test_synthetic_records_valid_and_bad_ones_caught():
    sch = X.record_schema()
    for r in RECS:
        assert X.validate(r, sch) == [], r["id"]
    bad = dict(RECS[0], trust="bogus", ids={"email": ["a@b.c"]}, extra={"library_key": "x"})
    errs = "\n".join(X.validate(bad, sch))
    assert "not in enum" in errs and "unexpected key email" in errs and "unexpected key library_key" in errs


def test_export_refuses_a_record_failing_the_schema(tmp_path, monkeypatch):
    monkeypatch.setattr(X, "iter_public", lambda path=None: iter([RECS[0], dict(RECS[1], kind="paper")]))
    out = tmp_path / "out.jsonl.gz"
    with pytest.raises(ValueError, match="record.schema.json"):
        X.export(out, log=lambda m: None)
    assert not out.exists() and not list(tmp_path.glob("*.tmp"))
    monkeypatch.setattr(X, "iter_public", lambda path=None: iter(RECS))
    man = X.export(out, log=lambda m: None)
    assert man["records"] == len(RECS) and out.exists()


# ---------------------------------------------------------------------- snapshot_to_sqlite.py
def test_snapshot_to_sqlite_builds_tables_groups_and_fts(tmp_path):
    T = _load_tool()
    blob = _snapshot(tmp_path)
    out = tmp_path / "u.sqlite"
    assert T.main([str(blob), "-o", str(out), "--json"]) == 0
    db = sqlite3.connect(out)
    assert db.execute("SELECT count(*) FROM records").fetchone()[0] == len(RECS)
    # strong-id lookup + the same-paper group spans corpus and ccc
    rid = db.execute("SELECT rid FROM ids WHERE scheme='doi' AND value=? ORDER BY rid",
                     ("10.1080/00029890.1985.11971528",)).fetchall()
    assert [r[0] for r in rid] == ["ccc:lagarias", "corpus:W1"]
    g = dict(db.execute("SELECT id, grp FROM records WHERE kind='work'"))
    assert g["corpus:W1"] == g["ccc:lagarias"] == "ccc:lagarias" and g["corpus:W2"] is None
    assert db.execute("SELECT rid FROM authors WHERE name='jeffrey c. lagarias' COLLATE NOCASE").fetchone()[0] == "ccc:lagarias"
    assert db.execute("SELECT dst FROM links WHERE src='stacks:01ZM' AND rel='formalized_by'").fetchone()[0] == \
        "stacks:lean:Limits.descend"
    assert db.execute("SELECT year FROM records WHERE id='corpus:W2'").fetchone()[0] == 2020
    assert db.execute("SELECT json_extract(extra,'$.chapter') FROM records WHERE id='stacks:01ZM'").fetchone()[0] == "limits"
    if T.has_fts5():
        hits = [r[0] for r in db.execute("SELECT r.id FROM records_fts JOIN records r ON r.rowid=records_fts.rowid "
                                         "WHERE records_fts MATCH 'stopping' ORDER BY r.id")]
        assert hits == ["corpus:W1", "notes:n-0123456789"]
    meta = dict(db.execute("SELECT k, v FROM meta"))
    assert meta["snapshot_sha256"] == X.sha256_file(blob) and meta["records"] == str(len(RECS))
    idx = {r[0] for r in db.execute("SELECT name FROM sqlite_master WHERE type='index'")}
    assert {"ids_scheme_value", "authors_name", "links_src", "links_dst", "records_source_kind"} <= idx
    db.close()


def test_snapshot_to_sqlite_refuses_sha_mismatch_and_leaves_no_file(tmp_path):
    T = _load_tool()
    blob = _snapshot(tmp_path)
    m = json.loads((tmp_path / X.MANIFEST).read_text())
    m["sha256"] = hashlib.sha256(b"other").hexdigest()
    (tmp_path / X.MANIFEST).write_text(json.dumps(m))
    out = tmp_path / "u.sqlite"
    with pytest.raises(SystemExit, match="sha256 mismatch"):
        T.main([str(blob), "-o", str(out)])
    assert not out.exists()
    assert T.main([str(blob), "-o", str(out), "--no-verify", "--no-fts"]) == 0
    db = sqlite3.connect(out)
    assert not db.execute("SELECT 1 FROM sqlite_master WHERE name='records_fts'").fetchone()
    db.close()


def test_snapshot_to_sqlite_is_standalone():
    src = (ROOT / "principia" / "litkit" / "snapshot_db.py").read_text()
    assert "from principia" not in src and "import principia" not in src
    T = _load_tool()
    assert T.BASE_URL == X.BASE_URL and T.BLOB == X.BLOB and T.MANIFEST == X.MANIFEST


# ---------------------------------------------------------------------- Hugging Face folder
def _yaml(text):
    """Tiny parser for the block YAML the card uses (maps, '- ' lists, scalars) -> python objects."""
    lines = [l for l in text.splitlines() if l.strip()]

    def scalar(v):
        v = v.strip()
        if v.startswith('"'):
            return json.loads(v)
        return {"true": True, "false": False}.get(v, int(v) if v.isdigit() else v)

    def block(i, ind):
        if lines[i].startswith(" " * ind + "- "):
            out = []
            while i < len(lines) and lines[i].startswith(" " * ind + "- "):
                body = lines[i][ind + 2:]
                if ":" in body and not body.startswith('"'):
                    lines[i] = " " * (ind + 2) + body
                    item, i = block(i, ind + 2)
                else:
                    item, i = scalar(body), i + 1
                out.append(item)
            return out, i
        out = {}
        while i < len(lines) and lines[i].startswith(" " * ind) and not lines[i].startswith(" " * ind + "- ") \
                and len(lines[i]) - len(lines[i].lstrip()) == ind:
            k, _, v = lines[i].strip().partition(":")
            if v.strip():
                out[k], i = scalar(v), i + 1
            else:
                nxt = len(lines[i + 1]) - len(lines[i + 1].lstrip())
                out[k], i = block(i + 1, nxt if nxt > ind else ind)
        return out, i
    return block(0, 0)[0]


def test_export_hf_card_configs_and_croissant(tmp_path):
    (tmp_path / "snap").mkdir()
    blob = _snapshot(tmp_path / "snap")
    out = tmp_path / "hf"
    counts = H.export_hf(out, blob, log=lambda m: None)
    assert counts == {"ccc": 1, "corpus": 2, "notes": 1, "stacks": 2}
    text = (out / "README.md").read_text()
    assert text.startswith("---\n")
    fm = _yaml(text.split("---\n")[1])
    assert fm["license"] == "other" and fm["size_categories"] == ["n<1K"] and "text-retrieval" in fm["task_categories"]
    cfg = {c["config_name"]: c for c in fm["configs"]}
    assert set(cfg) == set(counts) and cfg["corpus"]["default"] is True
    assert cfg["stacks"]["data_files"] == [{"split": "train", "path": "data/stacks.jsonl"}]
    info = {d["config_name"]: d for d in fm["dataset_info"]}
    feats = {f["name"]: f for f in info["corpus"]["features"]}
    assert feats["quality"]["dtype"] == "float64"
    extra = {f["name"]: f for f in feats["extra"]["struct"]}
    assert extra["n_statements"]["dtype"] == "float64"  # int 3 + float 0.5 -> the wider type
    assert extra["cited_by_count"]["dtype"] == "int64"
    assert {f["name"] for f in feats["links"]["list"]} == {"rel", "target"}
    assert {f["name"]: f for f in feats["ids"]["struct"]}["doi"]["list"] == "string"
    st_extra = {f["name"]: f for f in {f["name"]: f for f in info["stacks"]["features"]}["extra"]["struct"]}
    assert st_extra["line"]["dtype"] == "string"  # 12 and "L40" -> string, and the value is cast
    assert info["corpus"]["splits"][0]["num_examples"] == 2
    rows = [json.loads(l) for l in (out / "data" / "stacks.jsonl").read_text().splitlines()]
    assert [r["extra"]["line"] for r in rows] == ["12", "L40"]
    assert all(set(r) == {f["name"] for f in info["stacks"]["features"]} for r in rows)  # every column on every row
    corpus_rows = [json.loads(l) for l in (out / "data" / "corpus.jsonl").read_text().splitlines()]
    assert corpus_rows[0]["extra"]["n_statements"] == 3.0
    # the card body is docs/DATASET.md with absolute links, plus the per-config licence table
    assert "## Record schema" in text and "](../" not in text and "| `stacks` | 2 |" in text
    assert "https://github.com/makmanalp/principia-coordinator/blob/main/principia/unified_export.py" in text
    cr = json.loads((out / "croissant.json").read_text())
    assert cr["@type"] == "sc:Dataset" and cr["conformsTo"] == "http://mlcommons.org/croissant/1.0"
    for k in ("name", "description", "license", "url", "creator", "datePublished", "distribution"):
        assert cr[k]
    fo = {d["@id"]: d for d in cr["distribution"]}
    assert fo["corpus-jsonl"]["sha256"] == hashlib.sha256((out / "data" / "corpus.jsonl").read_bytes()).hexdigest()
    rs = {r["@id"]: r for r in cr["recordSet"]}
    assert set(rs) == set(counts)
    f = {x["name"]: x for x in rs["corpus"]["field"]}
    assert f["quality"]["dataType"] == "sc:Float" and f["date"]["dataType"] == "sc:Text"
    sub = {x["name"]: x for x in f["extra"]["subField"]}
    assert sub["doi"]["source"] == {"fileObject": {"@id": "corpus-jsonl"}, "extract": {"column": "extra"},
                                    "transform": {"jsonPath": "doi"}}
    assert f["links"]["repeated"] is True and {x["name"] for x in f["links"]["subField"]} == {"rel", "target"}


def test_export_hf_refuses_invalid_and_policy_breaking_snapshots(tmp_path):
    for d in ("a", "b"):
        (tmp_path / d).mkdir()
    bad = _snapshot(tmp_path / "a", RECS + [dict(RECS[1], id="ccc:x", trust="bogus")])
    with pytest.raises(ValueError, match="record.schema.json"):
        H.export_hf(tmp_path / "hf", bad, log=lambda m: None)
    leak = _snapshot(tmp_path / "b", RECS + [dict(RECS[5], id="notes:n-1", text="a note body")])
    with pytest.raises(ValueError, match="policy"):
        H.export_hf(tmp_path / "hf2", leak, log=lambda m: None)


def test_infer_merge_cast():
    assert H.merge("int64", "float64") == "float64" and H.merge("int64", "string") == "string"
    assert H.merge(("struct", {"a": "int64"}), ("struct", {"b": "bool"})) == ("struct", {"a": "int64", "b": "bool"})
    assert H.merge(("list", "string"), "string") == "string"
    assert H.cast({"a": 1}, "string") == '{"a": 1}' and H.cast(True, "string") == "true"
    assert H.infer([]) == ("list", "string")


def test_dataset_md_sql_examples_run(tmp_path):
    """Every statement in docs/DATASET.md's ```sql block runs on a snapshot_to_sqlite database (an example once failed
    with 'ambiguous column name: title' after the FTS join)."""
    import re
    T = _load_tool()
    if not T.has_fts5():
        pytest.skip("no FTS5 in this SQLite")
    out = tmp_path / "u.sqlite"
    T.build(_snapshot(tmp_path), out, fts=True, log=lambda m: None)
    md = (ROOT / "docs" / "DATASET.md").read_text(encoding="utf-8")
    blocks = re.findall(r"```sql\n(.*?)```", md, re.S)
    assert blocks
    db = sqlite3.connect(out)
    try:
        sql = "\n".join(l for l in "\n".join(blocks).splitlines() if not l.strip().startswith("--"))
        stmts = [s.strip() for s in sql.split(";") if s.strip()]
        assert len(stmts) >= 4
        for s in stmts:
            db.execute(s).fetchall()
        lagarias = db.execute(stmts[0]).fetchall()
        assert {r[1] for r in lagarias} == {"corpus:W1", "ccc:lagarias"}  # the DOI example returns both twins
    finally:
        db.close()


def test_hf_features_come_from_the_schemas(tmp_path):
    """Features are generated from the JSON Schemas: a field added to a schema appears, enums stay strings, the YAML round-trips."""
    sch = json.loads(json.dumps(X.record_schema()))
    sch["properties"]["parent"] = {"type": "string"}
    sch["properties"]["depth"] = {"type": "integer"}
    sch["properties"]["weights"] = {"type": "array", "items": {"type": "number"}}
    feats = H.schema_features(sch, [{"id": "a:1", "depth": 2, "weights": [1, 2.5], "kind": "work"}])
    assert feats["parent"] == "string" and feats["depth"] == "int64" and feats["weights"] == ("list", "float64")
    assert feats["kind"] == "string" and feats["source"] == "string"  # enums: plain strings
    assert list(feats)[: len(H.TOP)] == [c for c in H.TOP if c in feats]  # established order first, additions after
    assert feats["links"][0] == "list" and set(feats["links"][1][1]) == {"rel", "target"}
    assert feats["extra"][0] == "struct" and "doi" in feats["extra"][1]  # no row used it: declared in full, not as text
    # the data may outgrow a schema type (int seen under a number column) and fills a free-form object
    works = json.loads((H.paths.ROOT / "docs" / "dataset" / "works.schema.json").read_text())
    wf = H.schema_features(works, [{"id": "work:1", "ids": {"doi": ["x"]}}], H.TABLE_COLUMNS["works"])
    assert wf["ids"] == ("struct", {"doi": ("list", "string")}) and wf["n_members"] == "int64"
    assert H.schema_node({"type": ["string", "integer"]}) == "string"
    assert H.schema_node({"type": ["integer", "number"]}) == "float64"
    # YAML: what front_matter writes parses back to the same nodes
    y = H.front_matter({"corpus": (feats, 1, 10)}, None)
    info = _yaml(y.split("dataset_info:\n", 1)[1].join(["dataset_info:\n", ""]))
    back = {f["name"]: f for f in info["dataset_info"][0]["features"]}
    assert set(back) == set(feats) and back["weights"]["list"] == "float64" and back["depth"]["dtype"] == "int64"
    assert back["links"]["list"][0]["name"] == "rel"


def test_hf_card_links_schemas_prefixes_and_enums(tmp_path):
    (tmp_path / "snap").mkdir()
    out = tmp_path / "hf"
    H.export_hf(out, _snapshot(tmp_path / "snap"), log=lambda m: None)
    text = (out / "README.md").read_text()
    blob = "https://github.com/makmanalp/principia-coordinator/blob/main/docs/dataset/"
    assert f"[record.schema.json]({blob}record.schema.json)" in text and f"({blob}prefixes.json)" in text
    assert "`kind` (record): `work`, `statement`" in text and "`links[].rel` (record)" in text
    assert "Croissant metadata and per-column statistics are also generated by Hugging Face" in text
    assert "`generated from the JSON Schemas" not in text and "generated from the JSON Schemas" in text


def test_hf_card_front_matter_passes_hub_rules_and_links_graph(tmp_path):
    # the Hub refused the first upload (19 Dec): license_name must match ^[a-z0-9-.]+$
    import re

    from principia import index_release

    (tmp_path / "snap").mkdir()
    out = tmp_path / "hf"
    H.export_hf(out, _snapshot(tmp_path / "snap"), log=lambda m: None)
    text = (out / "README.md").read_text()
    front = text.split("---", 2)[1]
    (name,) = re.findall(r"^license_name: (.*)$", front, re.M)
    assert re.fullmatch(r"[a-z0-9-.]+", name)
    assert f"({index_release.KG_URL})" in text and f'load_dataset("{index_release.HF_REPO}"' in text
    assert "[docs/DATASET.md](https://github.com/makmanalp/principia-coordinator/blob/main/docs/DATASET.md)" in text
    assert text.index("## Why it exists") < text.index("## Configs") < text.index("## Sources")  # motivation leads (user 19 Dec)
    assert text.count("## Why it exists") == 1
    assert text.index("**Explore it interactively:**") < text.index("## Why it exists")  # graph link above the motivation (user 19 Dec)
    notes = index_release.files_notes("makmanalp/principia-coordinator", "10")
    assert f"({index_release.HF_URL})" in notes and f"({index_release.KG_URL})" in notes

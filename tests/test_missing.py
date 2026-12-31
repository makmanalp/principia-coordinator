"""principia/missing.py: ranking signals, library/record exclusion, pins, wants, resolve and fetch-open on tiny fixtures."""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path

from principia import missing
from principia.missing import Sources


def _src(tmp: Path) -> Sources:
    db = tmp / "u.sqlite"
    c = sqlite3.connect(db)
    c.executescript(
        "CREATE TABLE records(id TEXT, source TEXT, kind TEXT, title TEXT, extra TEXT, ids TEXT);"
        "CREATE TABLE idmap(scheme TEXT, value TEXT, rid TEXT);"
        "CREATE TABLE links(src TEXT, rel TEXT, dst TEXT);"
    )
    rows = [
        (
            "corpus:W1",
            "Ann Alpha (2001) Has text. J",
            {"has_fulltext": True, "openalex": "W1"},
            {"openalex": ["W1"]},
        ),
        (
            "corpus:W2",
            "Bob Beta (2002) No text. J",
            {"has_fulltext": False, "openalex": "W2"},
            {"openalex": ["W2"], "doi": ["10.1/b"]},
        ),
    ]
    for rid, t, ex, ids in rows:
        c.execute(
            "INSERT INTO records VALUES(?,?,?,?,?,?)",
            (rid, "corpus", "work", t, json.dumps(ex), json.dumps(ids)),
        )
        for sch, vs in ids.items():
            for v in vs:
                c.execute("INSERT INTO idmap VALUES(?,?,?)", (sch, v, rid))
    links = [
        (
            "notes:n-1111111111",
            "mentions",
            "arxiv:2001.00001",
        ),  # no record, not in library: candidate
        ("notes:n-2222222222", "mentions", "arxiv:2001.00001"),
        (
            "notes:n-1111111111",
            "mentions",
            "arxiv:2002.00002",
        ),  # in the library with text: not a candidate
        ("notes:n-3333333333", "mentions", "corpus:W2"),  # record without text
        ("notes:n-3333333333", "mentions", "corpus:W1"),  # record with text
        (
            "notes:n-1111111111",
            "mentions",
            "doi:10.5281/zenodo.123",
        ),  # folds into zenodo:123
    ]
    c.executemany("INSERT INTO links VALUES(?,?,?)", links)
    c.commit()
    c.close()
    snow = tmp / "snow.json"
    snow.write_text(
        json.dumps(
            {
                "nodes": {
                    "W1": {"refs": ["W2", "W9", "W9x"], "is_oa": True},
                    "W2": {"refs": ["W9"], "is_oa": False, "pdf": "", "oa_url": ""},
                    "W3": {"refs": ["W9", "W7"]},
                }
            }
        )
    )
    lib = tmp / "lib"
    (lib / "arxiv-2002.00002").mkdir(parents=True)
    (lib / "arxiv-2002.00002" / "text.txt").write_text("x" * 500)
    (lib / "arxiv-math_0409604").mkdir()
    (lib / "arxiv-math_0409604" / "text.txt").write_text("y" * 500)
    (lib / "stub").mkdir()
    (lib / "stub" / "summary.md").write_text(
        "cites arXiv:2001.00001 and arXiv:math/0409604"
    )
    nc = tmp / "notes"
    nc.mkdir()
    (nc / "findings.md").write_text(
        '## T\n\n<a id="n-4444444444"></a>*2026-12-01 00:00 UTC · @x*\n\nThe paper Bob (2002) is paywalled here.\n\n'
        '## U\n\n<a id="n-5555555555"></a>*2026-12-01 00:01 UTC · @x*\n\nZed (1999) is secondary-only.\n\n'
        '## V\n\n<a id="n-6666666666"></a>*2026-12-01 00:02 UTC · @x*\n\narXiv:2003.00003 not seen.\n'
    )
    rev = tmp / "dossier.md"
    rev.write_text("needs https://arxiv.org/abs/2001.00001 badly")
    wants = tmp / "wants.tsv"
    wants.write_text(
        "# c\nref:salikhov-2007\tSalikhov 2007\tinput of App. C\tlib:rst-181\n"
    )
    return Sources(db, snow, lib, nc, [rev], wants, tmp / "meta.json", tmp)


def test_signals_and_exclusions(tmp_path: Path) -> None:
    src = _src(tmp_path)
    got = {c.key: c for c in missing.collect(src)}
    a = got["arxiv:2001.00001"]
    assert (
        a.notes == {"n-1111111111", "n-2222222222"}
        and a.docs == {"lib:stub"}
        and a.review == {"dossier.md"}
    )
    assert a.oa == "open" and a.pdf.endswith("2001.00001")
    assert "arxiv:2002.00002" not in got  # library folder with text
    assert "arxiv:math/0409604" not in got  # old-style folder name
    assert "openalex:W1" not in got  # has full text
    b = got[
        "openalex:W2"
    ]  # record without text: cited by W1, mentioned by a note, pinned by author-year
    assert (
        b.reason == "no full text"
        and b.cites == {"corpus:W1"}
        and "n-3333333333" in b.notes
        and "n-4444444444" in b.pins
    )
    assert b.oa == "closed"
    assert got["zenodo:123"].notes == {
        "n-1111111111"
    }  # the Zenodo DOI folds into zenodo:
    assert (
        "openalex:W9" in got and len(got["openalex:W9"].cites) == 3
    )  # outside reference, cited three times
    assert (
        "openalex:W7" not in got and "openalex:W9x" not in got
    )  # cited once, nothing else: below the floor
    assert "ref:zed-1999" in got and got["ref:zed-1999"].pins == {"n-5555555555"}
    assert "arxiv:2003.00003" in got and got["arxiv:2003.00003"].pins == {
        "n-6666666666"
    }
    w = got["ref:salikhov-2007"]
    assert w.wants and "lib:rst-181" in w.blocks() and w.score() == missing.W_WANTS
    order = [c.key for c in missing.collect(src)]
    assert order == sorted(order, key=lambda k: (-got[k].score(), k))


def test_output_names_ids_only(tmp_path: Path) -> None:
    cands = missing.collect(_src(tmp_path))
    out = missing.render(cands)
    assert "n-1111111111" in out and "paywalled here" not in out
    d = [c.as_dict() for c in cands]
    assert all({"id", "score", "signals", "why", "unblocks", "oa"} <= set(x) for x in d)


def test_resolve_fills_cache(tmp_path: Path) -> None:
    src = _src(tmp_path)
    cands = missing.collect(src)

    def fake(url: str) -> dict:
        return {
            "results": [
                {
                    "id": "https://openalex.org/W77",
                    "doi": "https://doi.org/10.9/x",
                    "title": "Found it",
                    "publication_year": 2020,
                    "open_access": {"is_oa": True},
                    "best_oa_location": {"pdf_url": "https://e.org/a.pdf"},
                    "locations": [
                        {"landing_page_url": "https://arxiv.org/abs/2001.00001"}
                    ],
                }
            ]
        }

    missing.resolve(src, cands, get=fake)
    again = {c.key: c for c in missing.collect(src)}
    assert again["arxiv:2001.00001"].label.startswith("Found it")


def test_fetch_open_adds_pdf_and_refuses_politely(tmp_path: Path) -> None:
    src = _src(tmp_path)
    cands = [
        c
        for c in missing.collect(src)
        if c.key in ("arxiv:2001.00001", "arxiv:2003.00003")
    ]
    added: list[list[str]] = []

    def req(url: str, headers=None, timeout=0):  # noqa: ANN001
        if "2003" in url:
            raise RuntimeError("HTTP 403 bot check")
        return b"%PDF-1.5 hello", {}

    res = dict(
        missing.fetch_open(
            cands, src, 5, request=req, add=added.append, sleep=lambda s: None
        )
    )
    assert res["arxiv:2001.00001"].startswith("added as arxiv-2001.00001")
    assert res["arxiv:2003.00003"].startswith("refused") and len(added) == 1
    dry = dict(
        missing.fetch_open(cands, src, 5, dry_run=True, request=req, add=added.append)
    )
    assert dry["arxiv:2001.00001"].startswith("would fetch") and len(added) == 1


def test_non_pdf_is_skipped(tmp_path: Path) -> None:
    src = _src(tmp_path)
    cands = [c for c in missing.collect(src) if c.key == "arxiv:2001.00001"]
    res = missing.fetch_open(
        cands,
        src,
        request=lambda *a, **k: (b"<html>", {}),
        add=lambda a: None,
        sleep=lambda s: None,
    )
    assert "not a PDF" in res[0][1]


# ---------------------------------------------------------------- stub records in the unified index (user 19 Dec)
STUBS = [
    {
        "key": "openalex:W9000000001",
        "ids": ["doi:10.9999/x", "openalex:W9000000001"],
        "title": "Lost paper",
        "authors": ["A B"],
        "year": 2001,
        "url": "https://doi.org/10.9999/x",
        "oa": "open",
        "cites": ["corpus:W1", "corpus:W2"],
        "notes": 2,
    },
    {
        "key": "arxiv:2001.00001",
        "ids": ["arxiv:2001.00001"],
        "title": "",
        "authors": [],
        "year": None,
        "url": "",
        "oa": "closed",
        "cites": [],
        "notes": 1,
    },
]


def _stub_index(tmp: Path):  # noqa: ANN202
    from principia import unified as U
    from principia.litsrc.base import record

    sf = tmp / "stubs.json"
    sf.write_text(json.dumps({"stubs": STUBS}))
    b = U.Builder(tmp / "u.sqlite", log=lambda m: None)
    for rid in ("W1", "W2"):
        r = record(
            "corpus",
            rid,
            "work",
            "paper",
            trust="refereed",
            title=f"Paper {rid}",
            extra={"openalex": rid},
        )
        r["ids"] = {"openalex": [rid]}
        b.insert(r)
    note = record(
        "notes",
        "n-aaaaaaaaaa",
        "internal",
        "note",
        trust="unreviewed",
        title="n",
        text="body",
        local_only=True,
    )
    note["ids"] = {"principia": ["n-aaaaaaaaaa"]}
    note["mentions"] = {"arxiv": ["2001.00001"], "doi": ["10.9999/x"]}
    b.insert(note)
    return b, sf


def test_stub_record_shape() -> None:
    r = missing.stub_record(STUBS[0])
    assert (
        r["id"] == "missing:openalex:W9000000001"
        and r["cid"] == "openalex:W9000000001"
        and r["status"] == "missing"
    )
    assert (
        r["extra"]["stub"] is True
        and r["extra"]["cited_by_corpus"] == 2
        and r["text"] == ""
    )
    assert r["ids"] == {"doi": ["10.9999/x"], "openalex": ["W9000000001"]}
    c = missing.stub_record(STUBS[1])
    assert c["status"] == "missing-closed" and c["title"] == "arxiv:2001.00001"


def test_stubs_in_index_resolve_links_and_yield(tmp_path: Path, monkeypatch) -> None:  # noqa: ANN001
    from principia import unified as U

    b, sf = _stub_index(tmp_path)
    monkeypatch.setattr(missing, "stubs_file", lambda: sf)
    r = b.sync_source("missing")
    assert r["records"] == 2
    st = U.finish_links(b.db)
    links = set(b.db.execute("SELECT src, rel, dst FROM links"))
    assert ("corpus:W1", "refs", "missing:openalex:W9000000001") in links and (
        "corpus:W2",
        "refs",
        "missing:openalex:W9000000001",
    ) in links
    assert (
        "notes:n-aaaaaaaaaa",
        "mentions",
        "missing:openalex:W9000000001",
    ) in links  # the note's DOI now lands on a node
    assert ("notes:n-aaaaaaaaaa", "mentions", "missing:arxiv:2001.00001") in links
    assert st["refs"]["dangling"] == 0
    assert not b.db.execute(
        "SELECT 1 FROM fts WHERE rowid IN (SELECT rowid FROM records WHERE source='missing')"
    ).fetchall()
    # the paper arrives as a real record with the same DOI: the stub goes at the next build, no duplicate
    from principia.litsrc.base import record

    real = record(
        "corpus",
        "W9000000001",
        "work",
        "paper",
        trust="refereed",
        title="Lost paper",
        extra={"openalex": "W9000000001", "doi": "10.9999/x"},
    )
    real["ids"] = {"openalex": ["W9000000001"], "doi": ["10.9999/x"]}
    b.insert(real)
    b.sync_source("missing")
    U.finish_links(b.db)
    ids = [x[0] for x in b.db.execute("SELECT id FROM records WHERE source='missing'")]
    assert ids == ["missing:arxiv:2001.00001"]
    assert ("notes:n-aaaaaaaaaa", "mentions", "corpus:W9000000001") in set(
        b.db.execute("SELECT src, rel, dst FROM links")
    )
    b.close()


def test_stubs_hidden_from_search_and_exported_as_stubs(
    tmp_path: Path, monkeypatch
) -> None:  # noqa: ANN001
    import gzip

    from principia import unified as U
    from principia import unified_export as X

    b, sf = _stub_index(tmp_path)
    monkeypatch.setattr(missing, "stubs_file", lambda: sf)
    b.sync_source("missing")
    U.finish_links(b.db)
    b.db.commit()
    path = tmp_path / "u.sqlite"
    b.close()
    ix = U.Index(path)
    assert not any(h["source"] == "missing" for h in ix.search("Lost paper", n=5))
    out = tmp_path / "snap.jsonl.gz"
    X.export(out, path, log=lambda m: None)
    rows = {json.loads(line)["id"]: json.loads(line) for line in gzip.open(out, "rt")}
    s = rows["missing:openalex:W9000000001"]
    assert (
        s["stub"] is True
        and "text" not in s
        and s["cid"] == "openalex:W9000000001"
        and s["extra"]["cited_by_corpus"] == 2
    )
    assert X.scan(out) == []


def test_indexed_stubs_do_not_hide_their_papers(tmp_path: Path) -> None:
    """31 Dec: stubs already in the unified index counted as records we hold, so the next run dropped all of them
    (776 -> 196 rows). The index also repoints a note's mention from arxiv:X to missing:arxiv:X."""
    src = _src(tmp_path)
    before = missing.build_stubs(src)
    assert {"arxiv:2001.00001", "openalex:W9"} <= {d["key"] for d in before}
    c = sqlite3.connect(src.unified_db)
    for d in before:
        rec = missing.stub_record(d)
        rid = f"missing:{d['key']}"
        for sch, vals in rec["ids"].items():
            for v in vals:
                c.execute("INSERT INTO idmap VALUES(?,?,?)", (sch, v, rid))
        sch, _, loc = d["key"].partition(":")
        c.execute("UPDATE links SET dst=? WHERE dst=?", (rid, f"{sch}:{loc}"))
    c.commit()
    c.close()
    assert missing.build_stubs(src) == before

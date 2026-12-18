"""internal prior: earlier project notes by other authors (mocked cache, no network)."""
from principia import internal_prior as ip

PAGE = """## Counting exponent for the sparse progression set

<a id="n-aaaaaaaaaa"></a>*2026-12-09 18:17 UTC · @edwinhou via X · M1*

The live survivors have counting exponent H=0.9499555271883305 and a cyclic shift starting argument for survivors.

## Same exponent again

<a id="n-bbbbbbbbbb"></a>*2026-12-14 10:03 UTC · @jackrichardson via Y · M2*

S has counting exponent 0.9499555 by a cyclic shift starting argument for survivors. See also n-aaaaaaaaaa.

## Unrelated sieve remark

<a id="n-cccccccccc"></a>*2026-12-10 01:00 UTC · @other*

Completely different topic about prime gaps and sieves with 0.123456789.

## Own earlier note

<a id="n-dddddddddd"></a>*2026-12-01 01:00 UTC · @jackrichardson*

Counting exponent 0.9499555 survivors cyclic shift starting argument.
"""


def setup(tmp_path):
    cache = tmp_path / "cache"
    cache.mkdir()
    (cache / "findings--p2.md").write_text(PAGE)
    return cache, tmp_path / "i.sqlite"


def test_parse_page():
    rows = ip.parse_page("findings--p2", PAGE)
    assert [r["id"] for r in rows][:2] == ["n-aaaaaaaaaa", "n-bbbbbbbbbb"]
    assert rows[0]["author"] == "edwinhou" and rows[0]["channel"] == "findings" and rows[0]["date"] == "2026-12-09 18:17"
    assert rows[0]["title"].startswith("Counting exponent") and "0.9499555271883305" in rows[0]["body"]
    assert "Same exponent" not in rows[0]["body"]


def test_earlier_other_author_only(tmp_path):
    cache, out = setup(tmp_path)
    db = ip.ensure(cache, out, log=lambda *_: None)
    me = ip.lookup(db, "n-bbbbbbbbbb")
    rows = ip.earlier(db, me["title"] + "\n" + me["body"], me["date"], me["author"], 5, exclude_id=me["id"])
    ids = [r["id"] for r in rows]
    assert ids[0] == "n-aaaaaaaaaa"  # edwinhou first; own note (dddd) and later notes never appear
    assert "n-dddddddddd" not in ids
    assert rows[0]["consts"] == ["0.9499555"] and rows[0]["cited"] and rows[0]["phrases"]
    db.close()


def test_sweep_resumable(tmp_path):
    cache, out = setup(tmp_path)
    tsv = tmp_path / "o.tsv"
    q = lambda *_: None  # noqa: E731
    assert ip.sweep(str(tsv), cache=cache, db_file=out, log=q, limit=2) == 2
    assert ip.sweep(str(tsv), cache=cache, db_file=out, log=q) == 2  # the other two (limit counts before skipping)
    lines = [l.split("\t") for l in tsv.read_text().splitlines()]
    row = next(l for l in lines if l[0] == "n-bbbbbbbbbb")
    assert row[4] == "n-aaaaaaaaaa" and row[12] == "n-aaaaaaaaaa" and row[5] == "edwinhou"
    assert len(lines) == 5 and len(lines[0]) == len(lines[1])


def test_rebuild_on_cache_change(tmp_path):
    cache, out = setup(tmp_path)
    ip.ensure(cache, out, log=lambda *_: None).close()
    (cache / "findings--p3.md").write_text("## New\n\n<a id=\"n-eeeeeeeeee\"></a>*2026-12-02 00:00 UTC · @z*\n\nhello\n")
    db = ip.ensure(cache, out, log=lambda *_: None)
    assert ip.lookup(db, "n-eeeeeeeeee")
    db.close()


def test_external_content_and_page_refresh(tmp_path):
    import sqlite3
    cache, out = setup(tmp_path)
    ip.ensure(cache, out, log=lambda *_: None).close()
    raw = sqlite3.connect(out)
    assert "content='notes'" in raw.execute("select sql from sqlite_master where name='notes_fts'").fetchone()[0]
    raw.execute("insert into notes_fts(notes_fts) values('integrity-check')")  # raises if index and content disagree
    raw.close()
    # change one page, add one, keep another untouched: only those are re-read
    (cache / "findings--p2.md").write_text(PAGE.replace("Unrelated sieve remark", "Prime gaps zebra remark"))
    (cache / "other--p1.md").write_text("## Fresh\n\n<a id=\"n-ffffffffff\"></a>*2026-12-03 00:00 UTC · @q*\n\nquokka marsupial words\n")
    msgs = []
    db = ip.ensure(cache, out, log=msgs.append)
    assert any("refreshed 2 changed/added" in m for m in msgs)
    assert db.execute("select title from notes where id='n-cccccccccc'").fetchone()[0].startswith("Prime gaps zebra")
    assert db.execute("select count(*) from notes_fts where notes_fts match 'zebra'").fetchone()[0] == 1
    assert db.execute("select count(*) from notes_fts where notes_fts match 'sieve AND unrelated'").fetchone()[0] == 0
    assert db.execute("select count(*) from notes_fts where notes_fts match 'quokka'").fetchone()[0] == 1
    assert db.execute("select count(*) from notes").fetchone()[0] == 5
    db.close()
    raw = sqlite3.connect(out)
    raw.execute("insert into notes_fts(notes_fts) values('integrity-check')")
    raw.close()
    (cache / "other--p1.md").unlink()  # removed page
    db = ip.ensure(cache, out, log=msgs.append)
    assert db.execute("select count(*) from notes_fts where notes_fts match 'quokka'").fetchone()[0] == 0
    assert db.execute("select count(*) from notes").fetchone()[0] == 4
    db.close()


def test_fallback_server_search_mocked(tmp_path, monkeypatch):
    from principia import api
    monkeypatch.setenv("PRINCIPIA_NOTES_CACHE", str(tmp_path / "cache"))  # save_single writes here, never the real cache
    rows = ip.parse_page("findings--p2", PAGE)
    byid = {r["id"]: dict(r, created_at=1000 * 60 * 60 * 24 * 365 * 56 + i * 86400000) for i, r in enumerate(rows)}
    # all fixtures dated 2026 by the page; give created_at from the parsed date instead
    import calendar, time
    for r in byid.values():
        r["created_at"] = calendar.timegm(time.strptime(r["date"], "%Y-%m-%d %H:%M")) * 1000
    calls = []
    monkeypatch.setattr(api, "note", lambda nid, **k: (calls.append(("note", nid)), byid.get(nid))[1])
    monkeypatch.setattr(api, "notes_search", lambda q, **k: (calls.append(("search", q)), {"notes": [{"id": i} for i in byid]})[1])
    me, got = ip.fallback_rows("n-bbbbbbbbbb", 5)
    assert me["id"] == "n-bbbbbbbbbb" and got[0]["id"] == "n-aaaaaaaaaa"
    assert "n-dddddddddd" not in [r["id"] for r in got]  # same author
    assert sum(1 for c in calls if c[0] == "note") <= 1 + ip.FALLBACK_HITS


def test_show_uses_fallback_without_cache(tmp_path, monkeypatch, capsys):
    monkeypatch.setenv("PRINCIPIA_NOTES_CACHE", str(tmp_path / "nocache"))
    monkeypatch.setenv("PRINCIPIA_INTERNAL_DB", str(tmp_path / "none.sqlite"))
    monkeypatch.setattr(ip, "fallback_rows", lambda nid, n=5, **k: (dict(id=nid, date="2026-12-14 10:03", author="x"), []))
    ip.show("n-bbbbbbbbbb")
    assert "FALLBACK" in capsys.readouterr().out


def test_note_fetch_writes_through_to_side_cache(tmp_path, monkeypatch, capsys):
    from principia import api, notefetch
    monkeypatch.setattr(notefetch, "CACHE", str(tmp_path))
    monkeypatch.setattr(notefetch, "INDEX", str(tmp_path / "index.json"))
    d = {"id": "n-abcdef0123", "title": "T", "channel": "findings", "page": "findings--p9", "author": "a",
         "created_at": 1_790_000_000_000, "body": "hello 0.9499555"}
    monkeypatch.setattr(api, "note", lambda nid, **k: d)
    assert notefetch.note_via_api("n-abcdef0123")
    f = tmp_path / "_single" / "n-abcdef0123.md"
    assert f.exists() and "hello" in f.read_text()
    f.unlink()
    (tmp_path / "findings--p9.md").write_text('## T\n\n<a id="n-abcdef0123"></a>*x*\n')  # page cached: no single
    assert notefetch.note_via_api("n-abcdef0123") and not f.exists()


# ---- unified-index engine (notes source, filters, incremental pages, key_terms)
def uni(tmp_path, monkeypatch):
    from principia import unified
    cache, _ = setup(tmp_path)
    monkeypatch.setenv("PRINCIPIA_NOTES_CACHE", str(cache))
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    return unified, cache


def test_unified_earlier_and_filters(tmp_path, monkeypatch):
    unified, cache = uni(tmp_path, monkeypatch)
    unified.build(only=["notes"], log=lambda *_: None)
    ix = unified.Index()
    pages = ip.Pages(cache)
    me = ip.unified_lookup(ix, "n-bbbbbbbbbb", pages)
    rows = ip.earlier_u(ix, pages, me["title"] + "\n" + me["body"], me["date"], me["author"], 5, exclude_id=me["id"])
    assert rows[0]["id"] == "n-aaaaaaaaaa" and rows[0]["consts"] == ["0.9499555"] and rows[0]["cited"] and rows[0]["phrases"]
    assert "n-dddddddddd" not in [r["id"] for r in rows]  # own earlier note excluded
    f = {"kind": "internal", "type": "note"}
    assert {h["id"] for h in ix.search("counting exponent survivors", 10, dict(f, not_author="jackrichardson"))} == {"notes:n-aaaaaaaaaa"}
    got = {h["id"] for h in ix.search("counting exponent survivors", 10, dict(f, before="2026-12-10 00:00"))}
    assert "notes:n-aaaaaaaaaa" in got and "notes:n-bbbbbbbbbb" not in got
    assert "notes:n-aaaaaaaaaa" not in {h["id"] for h in ix.search("counting exponent survivors", 10, dict(f, before="2026-12-09 18:17"))}  # strict bound
    ix.close()


def test_unified_incremental_pages(tmp_path, monkeypatch):
    unified, cache = uni(tmp_path, monkeypatch)
    unified.build(only=["notes"], log=lambda *_: None)
    assert not unified.notes_stale()
    (cache / "findings--p3.md").write_text("## New\n\n<a id=\"n-eeeeeeeeee\"></a>*2026-12-02 00:00 UTC · @z*\n\nhello zebra\n")
    assert unified.notes_stale()
    r = unified.build(only=["notes"], log=lambda *_: None)["sources"][0]
    assert r["pages"] == 1 and r["added"] == 1 and r["records"] == 5  # only the new page was read
    (cache / "findings--p3.md").unlink()
    r = unified.build(only=["notes"], log=lambda *_: None)["sources"][0]
    assert r["removed"] == 1 and r["records"] == 4 and not unified.notes_stale()
    assert unified.build(only=["notes"], log=lambda *_: None)["sources"][0]["changed"] is False


def test_note_key_terms_and_export(tmp_path, monkeypatch):
    import sqlite3
    unified, cache = uni(tmp_path, monkeypatch)
    (cache / "findings--p3.md").write_text(
        "## Lean\n\n<a id=\"n-ffffffffff\"></a>*2026-12-02 00:00 UTC · @z*\n\nUses Nat.collatz_step and "
        "0.123456789 with the quixotic zymurgy lemma lemma.\n")
    unified.build(only=["notes"], log=lambda *_: None)
    db = sqlite3.connect(unified.db_path())
    db.row_factory = sqlite3.Row
    row = db.execute("SELECT * FROM records WHERE id='notes:n-ffffffffff'").fetchone()
    kt = __import__("json").loads(row["extra"])["key_terms"]
    assert "Nat.collatz_step" in kt and "0.123456789" in kt and "zymurgy" in kt and len(kt) <= 8
    out = unified.exportable_note(row)
    assert out["key_terms"] == kt and "Uses Nat" not in str(out) and "text" not in out and set(out) == set(unified.NOTE_EXPORT_FIELDS) and row["local_only"] == 1
    db.close()


def test_show_text_without_index_says_how_to_build(monkeypatch):
    from principia import internal_prior as ip
    monkeypatch.setattr(ip, "unified_index", lambda *a, **k: None)
    out = []
    assert ip.show_text("some claim about 0.9659", out=out.append) == []
    assert "lit index --build" in out[0]


def test_safe_pages_tolerates_missing_cache(tmp_path):
    from principia import internal_prior as ip
    assert ip._SafePages(tmp_path / "nope").body(("page", "n-1")) == ""


def test_boilerplate_trigrams_are_not_phrases(tmp_path):
    """The sweep drops word trigrams that sit in many notes of the whole cache (template lines)."""
    cache = tmp_path / "c"
    cache.mkdir()
    page = "".join(f'## T{i}\n\n<a id="n-{i:010d}"></a>*2026-12-0{1 + i % 9} 10:00 UTC · @a{i}*\n\nneither callback discharged here, topic{i}word unique{i}word.\n\n' for i in range(12))
    (cache / "findings--p1.md").write_text(page)
    boiler = ip.Pages(cache).boilerplate(min_notes=6, frac=0.0)
    assert "neither callback discharged" in boiler and not any("unique3word" in g for g in boiler)
    cands = [("n-x", "a", "2026-12-01 10:00", "t", "c", "[]", 1.0, "ref")]
    text = "neither callback discharged here, with unique3word claim"
    body = lambda ref: text  # noqa: E731
    plain = ip._rank(cands, text, [], 3, None, body)[0]["phrases"]
    damped = ip._rank(cands, text, [], 3, None, body, boiler)[0]["phrases"]
    assert "neither callback discharged" in plain and "neither callback discharged" not in damped

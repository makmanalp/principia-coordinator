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

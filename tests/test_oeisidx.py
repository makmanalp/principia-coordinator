"""principia/oeisidx.py: OEIS Collatz sequences (search JSON, store, records, blocked-by-Cloudflare handling). Fixtures follow the
documented entry format (number, name, data, keyword, author, time, created, reference, link); no network."""

import json
import urllib.error
from email.message import Message
from pathlib import Path

import pytest

from principia import oeisidx as O

E1 = {
    "number": 6577,
    "name": "Number of halving and tripling steps to reach 1 in '3x+1' problem.",
    "data": "0,1,7,2,5,8,16,3,19,6,14,9,9,17,17,4,12,20,20,7,7,15,15,10,23,10,111,18",
    "keyword": "nonn,nice,core,easy,look",
    "offset": "1,3",
    "author": "_N. J. A. Sloane_",
    "created": "1991-11-14T03:00:00-05:00",
    "time": "2026-05-01T10:00:00-04:00",
    "comment": ["Also called the Collatz total stopping time."],
    "reference": [
        "J. C. Lagarias, The 3x+1 problem and its generalizations, Amer. Math. Monthly 92 (1985), 3-23."
    ],
    "link": [
        'Terence Tao, <a href="https://arxiv.org/abs/1909.03562">Almost all orbits of the Collatz map</a>'
    ],
}
E2 = {
    "number": 396960,
    "name": "A made-up Collatz-flavoured sequence.",
    "data": "1,2,3",
    "keyword": "nonn,more",
    "author": "_A. Person_",
    "time": "2026-12-01T00:00:00-05:00",
}
E3 = {
    "number": 5186,
    "name": "Number of n with exactly k Collatz steps.",
    "data": "1,1,1,1,1,2,2,4",
    "keyword": "nonn",
    "author": "_Sloane_",
}


class Api:
    """Routes like OEIS: id:A... returns one entry, a word query pages 10 at a time; a bare list since 2024."""

    def __init__(self, entries: list[dict] | None = None, dict_form: bool = False):
        self.entries = [dict(e) for e in (entries or [E1, E2, E3])]
        self.dict_form = dict_form
        self.urls: list[str] = []

    def __call__(self, url: str) -> bytes:
        self.urls.append(url)
        q = url.split("q=")[1].split("&")[0]
        start = int(url.split("start=")[1])
        if q.startswith("id%3A"):
            res = [e for e in self.entries if f"A{e['number']:06d}" == q[5:]]
        else:
            res = self.entries[start : start + O.PAGE]
        return json.dumps({"results": res} if self.dict_form else res).encode()


@pytest.fixture
def store(tmp_path, monkeypatch):
    monkeypatch.setattr(O, "store_path", lambda: tmp_path / "oeis" / "collatz.json")
    return tmp_path


def test_parse_accepts_list_and_dict_forms_and_rejects_html():
    assert [r["number"] for r in O.parse_results(json.dumps([E1]).encode())] == [6577]
    assert [
        r["number"] for r in O.parse_results(json.dumps({"results": [E1]}).encode())
    ] == [6577]
    assert O.parse_results(b"null") == [] and O.parse_results(b"") == []
    with pytest.raises(O.OeisBlocked):
        O.parse_results(
            b"<!DOCTYPE html><title>Just a moment...</title>"
        )  # the 19 Dec Cloudflare page


def test_http_403_is_reported_not_worked_around(store):
    def refuse(url: str) -> bytes:
        raise urllib.error.HTTPError(url, 403, "Forbidden", Message(), None)

    with pytest.raises(O.OeisBlocked):
        O.sync(refuse, now=1.0)
    assert O.load()["seqs"] == {}


def test_blocked_keeps_old_store(store):
    O.sync(Api(), now=1.0)

    def html(url: str) -> bytes:
        return b"<html>Just a moment...</html>"

    with pytest.raises(O.OeisBlocked):
        O.sync(html, now=2.0)
    assert sorted(O.load()["seqs"]) == ["A005186", "A006577", "A396960"]


def test_sync_seeds_and_word_queries_then_poll_finds_new(store):
    api = Api()
    r1 = O.sync(api, now=1.0)
    assert sorted(r1["new"]) == ["A005186", "A006577", "A396960"] and not r1["changed"]
    assert any("q=id%3AA396960" in u for u in api.urls)  # the seed is looked up by id
    assert any("q=collatz" in u for u in api.urls) and any(
        "q=3x%2B1" in u for u in api.urls
    )
    assert all("fmt=json" in u for u in api.urls)
    r2 = O.sync(Api(), now=2.0)
    assert not r2["new"] and not r2["changed"]
    e4 = {
        "number": 397001,
        "name": "New 3x+1 sequence.",
        "data": "4,5",
        "keyword": "nonn",
    }
    r3 = O.sync(Api([E1, E2, E3, e4]), now=3.0)
    assert (
        r3["new"] == ["A397001"]
        and "1 new" in O.describe(r3)
        and "A397001" in O.describe(r3)
    )
    assert O.load()["seqs"]["A396960"]["t_first"] == 1.0


def test_sync_pages_until_a_short_page(store):
    many = [dict(E3, number=7000 + i, name=f"3x+1 variant {i}") for i in range(25)]
    api = Api(many)
    O.sync(api, now=1.0)
    starts = sorted({int(u.split("start=")[1]) for u in api.urls if "q=collatz" in u})
    assert starts == [0, 10, 20]


def test_changed_entry_is_reported(store):
    O.sync(Api(), now=1.0)
    e = dict(E2, name="Renamed.")
    assert O.sync(Api([E1, e, E3]), now=2.0)["changed"] == ["A396960"]


def test_import_file_loads_a_hand_saved_search(store, tmp_path):
    f = tmp_path / "saved.json"
    f.write_text(json.dumps({"results": [E2]}))
    res = O.import_file(f, now=9.0)
    assert res["new"] == ["A396960"] and res["calls"] == 0


def test_records_schema_local_only_and_links(store):
    O.sync(Api(), now=1.0)
    recs = {r["id"]: r for r in O.records()}
    assert set(recs) == {"oeis:A005186", "oeis:A006577", "oeis:A396960"}
    r = recs["oeis:A006577"]
    assert (r["source"], r["kind"], r["subkind"], r["trust"], r["local_only"]) == (
        "oeis",
        "statement",
        "definition",
        "curated",
        True,
    )
    assert r["cid"] == "oeis:A006577" and r["url"] == "https://oeis.org/A006577"
    assert r["title"].startswith("Number of halving and tripling steps") and r[
        "authors"
    ] == ["N. J. A. Sloane"]
    assert (
        r["extra"]["first_terms"][:4] == ["0", "1", "7", "2"]
        and "nice" in r["extra"]["keywords"]
    )
    assert r["date"] == "1991-11-14" and r["updated"] == "2026-05-01"
    assert {"rel": "cites", "target": "arxiv:1909.03562"} in r["links"]
    assert "oeis" in r["tags"]


def test_records_never_exported():
    from principia import unified_export as X

    row = {"source": "oeis", "kind": "statement", "id": "oeis:A006577", "local_only": 1, "title": "name", "text": "comments", "url": "u", "quality": 0.5}
    stub = X.public_record(row, [])  # a text-free stub since #399
    assert stub and stub["stub"] is True and "text" not in stub
    assert "oeis" not in X.TEXT_OK


def test_unified_index_finds_a_sequence_by_name(store, tmp_path, monkeypatch):
    from principia import unified as U

    O.sync(Api(), now=1.0)
    db = tmp_path / "u.sqlite"
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(db))
    U.build(db, only=["oeis"], log=lambda m: None)
    ix = U.Index(db)
    try:
        hits = ix.search("halving and tripling steps to reach 1", 5, {"source": "oeis"})
        assert hits and hits[0]["id"] == "oeis:A006577" and hits[0]["local_only"]
        assert not ix.search("halving tripling", 5, {"source": "oeis", "public": True})
    finally:
        ix.close()


def test_store_path_is_in_the_lit_cache():
    assert Path(O.store_path()).parts[-2:] == ("oeis", "collatz.json")

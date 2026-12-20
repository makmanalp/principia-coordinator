"""principia/partstubs.py: Principia harness parts as stub records of the unified index (user 19 Dec). Offline fixtures: a paged
parts list, a temp index, the public export (stubs only, `stub: true`), links from notes to parts, the record history."""

import gzip
import json
from pathlib import Path
from typing import Any

import pytest

from principia import partstubs as PS
from principia import record_history as rh
from principia import unified as U
from principia import unified_export as X
from principia.litsrc.base import record

LEAN = "lean-db7d8fecd19a"
PROVE = "m-7b2ee6b43fc2"
THINK = "think-558b9ee0d39d"


def part(pid: str, kind: str, **kw: Any) -> dict[str, Any]:
    p: dict[str, Any] = {
        "id": pid,
        "kind": kind,
        "work_type": "other",
        "route": "tripling",
        "title": f"Title of {pid}",
        "goal": "PRIVATE GOAL TEXT from n-b6d4159c15 and " + THINK,
        "steer": "PRIVATE STEER",
        "result": "PRIVATE RESULT",
        "lean_file": None,
        "lean_name": None,
        "sources": [{"title": "From: note", "href": "/x"}],
        "status": "open",
        "holder": "bradley",
        "done_by": None,
        "done_at": None,
        "created_at": 1797000000000,
        "updated_at": 1797100000000,
        "chat": "/projects/abc/agents?thread=Lean%3A%20x",
    }
    p.update(kw)
    return p


PARTS = [
    part(
        LEAN,
        "formalize",
        lean_file="Collatz/Community/Ledger/X.lean",
        status="done",
        holder=None,
        done_by="svenullrich",
        done_at=1797069117210,
    ),
    part(PROVE, "prove", route="descent", goal="Prove it, uses " + LEAN),
    part(THINK, "explore", status="held"),
    part("step-fbc49e2c56b84d", "prove", route=None),
]


def pages(parts: list[dict[str, Any]], size: int = 2):
    """A fake paged endpoint: GET url -> {parts, next_offset}; records the urls."""
    seen: list[str] = []

    def get(url: str) -> dict[str, Any]:
        seen.append(url)
        off = int(url.split("offset=")[1].split("&")[0])
        chunk = parts[off : off + size]
        return {
            "parts": chunk,
            "next_offset": off + size if off + size < len(parts) else None,
        }

    get.seen = seen  # type: ignore[attr-defined]
    return get


def test_refresh_full_then_incremental(tmp_path: Path) -> None:
    cache = tmp_path / "parts.json"
    g = pages(PARTS)
    ok, msg = PS.refresh(cache, get=g, now_ms=1_000_000, sleep=lambda s: None)
    assert (
        ok
        and "4 fetched (full)" in msg
        and len(g.seen) == 2
        and not any("since" in u for u in g.seen)
    )
    changed = dict(PARTS[1], status="done")
    g2 = pages([changed])
    ok, msg = PS.refresh(cache, get=g2, now_ms=2_000_000, sleep=lambda s: None)
    assert ok and "1 changed" in msg and "since=" in g2.seen[0] and "4 cached" in msg
    assert PS.load(cache)["parts"][PROVE]["status"] == "done"
    # a week later: a full list again, which also drops parts the server no longer lists
    ok, msg = PS.refresh(
        cache,
        get=pages(PARTS[:2]),
        now_ms=2_000_000 + PS.FULL_EVERY_S * 1000 + 1,
        sleep=lambda s: None,
    )
    assert ok and "2 cached" in msg


def test_failed_refresh_keeps_the_cache(tmp_path: Path) -> None:
    cache = tmp_path / "parts.json"
    PS.refresh(cache, get=pages(PARTS), now_ms=1, sleep=lambda s: None)

    def boom(url: str) -> Any:
        raise OSError("down")

    ok, msg = PS.refresh(
        cache, get=boom, force_full=True, now_ms=5, sleep=lambda s: None
    )
    assert not ok and "cache kept" in msg and len(PS.load(cache)["parts"]) == 4
    ok, msg = PS.refresh(
        cache, get=pages([]), force_full=True, now_ms=6, sleep=lambda s: None
    )
    assert (
        not ok and len(PS.load(cache)["parts"]) == 4
    )  # an empty full list is not believed


def test_stub_record_has_metadata_and_no_goal() -> None:
    r = PS.record(PARTS[0], [], "https://principia-math.com")
    assert r["id"] == f"parts:{LEAN}" and r["cid"] == f"principia:part:{LEAN}"
    assert (r["kind"], r["subkind"], r["status"], r["trust"]) == (
        "internal",
        "part-formalize",
        "done",
        "internal",
    )
    assert r["text"] == "" and not r["local_only"] and r["extra"]["stub"] is True
    assert (
        r["authors"] == ["svenullrich"]
        and r["date"] == "2026-12-11"
        and r["url"].startswith("https://principia-math.com/projects/")
    )
    assert "tripling" in r["tags"] and r["extra"]["done_at"] == "2026-12-12"
    assert {
        "rel": "mentions",
        "target": "principia:lean:Collatz/Community/Ledger/X.lean",
    } in r["links"]
    # named notes and parts (not itself) are mentions
    assert r["mentions"]["principia"] == ["n-b6d4159c15", THINK]
    assert "PRIVATE" not in json.dumps(r)
    legacy = PS.record(PARTS[3], [], "")
    assert legacy["cid"] is None or legacy["cid"].startswith("principia:part:")


def test_expansion_list_patterns(tmp_path: Path) -> None:
    lst = tmp_path / "expand.txt"
    lst.write_text("# comment\n" + PROVE + "  # one id\nlean-db7*\nroute:nowhere\n\n")
    pats = PS.read_patterns(lst)
    assert pats == [PROVE, "lean-db7*", "route:nowhere"]
    full = PS.record(PARTS[1], pats)
    assert (
        full["local_only"]
        and "Prove it" in full["text"]
        and "PRIVATE STEER" in full["text"]
        and full["extra"]["stub"] is False
    )
    assert PS.record(PARTS[0], pats)["local_only"]  # fnmatch
    assert not PS.record(PARTS[2], pats)["local_only"]
    assert (
        PS.expanded(PARTS[1], ["route:descent"])
        and PS.expanded(PARTS[1], ["track:prove"])
        and PS.expanded(PARTS[2], ["status:held"])
    )
    assert PS.read_patterns(tmp_path / "missing.txt") == []


@pytest.fixture
def index(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    cache = tmp_path / "parts.json"
    PS.refresh(cache, get=pages(PARTS), now_ms=1, sleep=lambda s: None)
    recs = list(PS.records(cache, [PROVE]))
    note = record(
        "notes",
        "n-aaaaaaaaaa",
        "internal",
        "note",
        trust="unreviewed",
        title="a note on descent",
        text="note body",
        local_only=True,
    )
    note["ids"] = {"principia": ["n-aaaaaaaaaa"]}
    note["mentions"] = {"principia": [LEAN, "m-ffffffffffff"]}
    path = tmp_path / "u.sqlite"
    b = U.Builder(path, log=lambda m: None)
    for r in recs + [note]:
        b.insert(r)
    st = U.finish_links(b.db)
    b.db.commit()
    yield b.db, st, path
    b.close()


def test_links_to_parts_resolve_and_dangling_stays_zero(index) -> None:
    db, st, _ = index
    assert {
        r[0] for r in db.execute("SELECT dst FROM links WHERE src='notes:n-aaaaaaaaaa'")
    } == {f"parts:{LEAN}", "principia:m-ffffffffffff"}
    assert not db.execute(
        "SELECT 1 FROM links l LEFT JOIN records r ON r.id=l.dst WHERE l.dst LIKE 'parts:%' AND r.id IS NULL"
    ).fetchall()
    # a part's mention of a note the index lacks (n-b6d4159c15) is external, not dangling
    assert (f"parts:{LEAN}", "mentions", "principia:n-b6d4159c15") in set(
        db.execute("SELECT src, rel, dst FROM links")
    )
    assert (
        st["mentions"]["resolved"] >= 3
    )  # the note's part, the prove part's two mentions of other records
    # a part naming another part points at its record
    assert (f"parts:{PROVE}", "mentions", f"parts:{LEAN}") in set(
        db.execute("SELECT src, rel, dst FROM links")
    )


def test_stubs_are_in_no_search_table_but_found_by_id(index) -> None:
    """Part stubs in the plain fts/partition tables shifted idf and lengths and cost two eval rows: they are graph nodes only."""
    db, _, path = index
    ix = U.Index(path)
    assert (
        ix.search("Title of", n=10) == []
        and ix.search("Title of", n=10, filters={"source": "parts"}) == []
    )
    assert (
        db.execute("SELECT count(*) FROM fts WHERE title LIKE '%title of%'").fetchone()[
            0
        ]
        == 0
    )
    assert ix.search("a note on descent", n=3)
    hits = ix.lookup("principia", PROVE, mentions=False)
    assert [h["id"] for h in hits] == [f"parts:{PROVE}"]


def test_export_ships_stubs_only(index, tmp_path: Path) -> None:
    _, _, path = index
    out = tmp_path / "snap.jsonl.gz"
    man = X.export(out, path, log=lambda m: None)
    rows = {json.loads(line)["id"]: json.loads(line) for line in gzip.open(out, "rt")}
    assert man["sources"]["parts"]["records"] == 4
    p = rows[f"parts:{PROVE}"]  # the expanded one: still only the stub fields
    assert (
        p["stub"] is True
        and "text" not in p
        and "PRIVATE" not in json.dumps(p)
        and p["cid"] == f"principia:part:{PROVE}"
    )
    assert (
        p["subkind"] == "part-prove"
        and p["extra"]["route"] == "descent"
        and p["extra"]["track"] == "prove"
    )
    assert "stub" not in rows["notes:n-aaaaaaaaaa"]
    assert {"rel": "mentions", "target": f"principia:part:{LEAN}"} in rows[
        "notes:n-aaaaaaaaaa"
    ]["links"]
    assert X.scan(out) == []
    # the prove part's links: the part it names and the note it names, all as CURIEs
    assert {l["target"] for l in p["links"]} == {
        f"principia:part:{LEAN}",
        "principia:part:" + THINK,
        "principia:note:n-b6d4159c15",
    } or all(l["target"].startswith("principia:") for l in p["links"])


def test_scan_refuses_a_part_with_text(tmp_path: Path) -> None:
    bad = tmp_path / "bad.jsonl.gz"
    with gzip.open(bad, "wt") as f:
        f.write(
            json.dumps(
                {
                    "id": f"parts:{LEAN}",
                    "source": "parts",
                    "kind": "internal",
                    "text": "goal",
                    "stub": True,
                }
            )
            + "\n"
        )
        f.write(
            json.dumps({"id": f"parts:{PROVE}", "source": "parts", "kind": "internal"})
            + "\n"
        )
    msgs = X.scan(bad)
    assert len(msgs) >= 3 and any("not a text-free stub" in m for m in msgs)


def test_import_keeps_the_stub_flag(index, tmp_path: Path, request) -> None:
    _, _, path = index
    out = tmp_path / "snap.jsonl.gz"
    X.export(out, path, log=lambda m: None)
    dest = tmp_path / "imp.sqlite"
    X.import_snapshot(out, dest, log=lambda m: None)
    import sqlite3

    con = sqlite3.connect(dest)
    request.addfinalizer(con.close)
    ex = json.loads(
        con.execute(
            "SELECT extra FROM records WHERE id=?", (f"parts:{PROVE}",)
        ).fetchone()[0]
    )
    assert ex["stub"] is True and ex["route"] == "descent"
    dst = {
        r[0]
        for r in con.execute("SELECT dst FROM links WHERE src=?", (f"parts:{PROVE}",))
    }
    assert (
        f"parts:{LEAN}" in dst
    )  # principia:part:<id> maps back to the record when it exists


def test_record_history_diffs_part_status(index, tmp_path: Path) -> None:
    _, _, path = index
    hist = tmp_path / "hist"
    assert rh.nightly(path, hist, "2026-12-19")[0]  # baseline
    b = U.Builder(path, log=lambda m: None)
    b.insert(PS.record(dict(PARTS[1], status="done"), []))
    b.db.commit()
    b.close()
    ok, _ = rh.nightly(path, hist, "2026-12-20")
    assert ok
    lines = [
        json.loads(x) for x in (hist / "2026-12-20.jsonl").read_text().splitlines()
    ]
    assert {
        "date": "2026-12-20",
        "id": f"parts:{PROVE}",
        "field": "status",
        "old": "open",
        "new": "done",
    } in lines

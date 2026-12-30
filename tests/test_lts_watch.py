"""principia/lts_watch.py: Left to Solve watchlist (backlog #383), offline fixture of /api/problems."""

import json
import sqlite3
from pathlib import Path
from typing import Any

from principia import lts_watch as lw


def item(pid: str, title: str, **kw: Any) -> dict[str, Any]:
    d: dict[str, Any] = {
        "id": pid,
        "title": title,
        "source": "OEIS conjectures (not formalized)",
        "kind": "open",
        "difficulty": 45,
        "excerpt": "",
        "claimed": False,
        "solved": False,
        "pending": False,
    }
    d.update(kw)
    return d


ITEMS = [
    item(
        "CollatzConjecture.collatz_conjecture", "Collatz conjecture", source="Wikipedia"
    ),
    item(
        "oeis-a308149",
        "A308149: Positive integers with Collatz trajectories",
        solved=True,
    ),
    item(
        "mo-476598",
        "Reframing the 3n+1 problem as residues",
        source="MathOverflow (not formalized)",
    ),
    item("oeis-a999999", "A999999: primes", excerpt="nothing relevant"),
]


class FakeApi:
    def __init__(self, items: list[dict[str, Any]]) -> None:
        self.items = items
        self.calls: list[str] = []

    def __call__(self, url: str) -> dict[str, Any]:
        self.calls.append(url)
        if url == lw.RESULTS_URL:
            return {
                "count": 1,
                "byOutcome": {"open": 1},
                "ids": {"open": ["oeis-a308149"]},
            }
        assert url.startswith("https://lefttosolve.com/api/problems?")
        assert "/api/desk" not in url and "verdict" not in url
        off = int(url.split("offset=")[1])
        return {"total": len(self.items), "items": self.items[off : off + 2]}


def fake_api(items: list[dict[str, Any]]) -> FakeApi:
    return FakeApi(items)


def test_fetch_filters_paginates_and_normalises() -> None:
    api = fake_api(ITEMS)
    rows = lw.fetch(api, sleep=lambda s: None)
    ids = [r["id"] for r in rows]
    assert "oeis-a999999" not in ids and len(ids) == 3
    by = {r["id"]: r for r in rows}
    assert (
        by["oeis-a308149"]["state"] == "solved"
        and by["oeis-a308149"]["anum"] == "A308149"
    )
    assert by["mo-476598"]["url"] == "https://lefttosolve.com/p/mo-476598"
    assert any("q=3x%2B1" in u for u in api.calls)


def test_sync_baseline_then_state_change(tmp_path: Path) -> None:
    d = tmp_path / "w"
    ok, line, ch = lw.sync(d, "2026-12-01", fake_api(ITEMS), lambda s: None)
    assert ok and "baseline" in line and ch == []
    later = [dict(i) for i in ITEMS]
    later[2]["claimed"] = True
    later.append(item("oeis-a111111", "A111111: Collatz thing"))
    ok, line, ch = lw.sync(d, "2026-12-02", fake_api(later), lambda s: None)
    got = {(c["id"], c["field"], c["old"], c["new"]) for c in ch}
    assert ("mo-476598", "state", "open", "claimed") in got
    assert ("oeis-a111111", "added", None, "open") in got
    hist = (d / "history" / "2026-12-02.jsonl").read_text().splitlines()
    assert len(hist) == 2 and json.loads(hist[0])["date"] == "2026-12-02"


def test_failed_fetch_keeps_stored_list(tmp_path: Path) -> None:
    d = tmp_path / "w"
    lw.sync(d, "2026-12-01", fake_api(ITEMS), lambda s: None)

    def boom(url: str) -> dict[str, Any]:
        raise OSError("down")

    ok, line, ch = lw.sync(d, "2026-12-02", boom, lambda s: None)
    assert not ok and "fetch failed" in line and len(lw.load(d)) == 3
    assert not (d / "history").exists() or not list((d / "history").glob("2026-12-02*"))


def make_db(path: Path) -> None:
    con = sqlite3.connect(path)
    con.execute(
        "CREATE TABLE records(rowid INTEGER PRIMARY KEY, id TEXT, source TEXT, kind TEXT, subkind TEXT, title TEXT, date TEXT)"
    )
    con.execute(
        "CREATE VIRTUAL TABLE fts USING fts5(title, text, statements, tags, tokenize='porter unicode61', content='')"
    )
    rows = [
        (
            "notes:n-1",
            "notes",
            "internal",
            "note",
            "Counts for A308149 up to 10^9",
            "2026-12-18",
            "A308149 trajectories",
        ),
        (
            "notes:n-2",
            "notes",
            "internal",
            "note",
            "Unrelated A999999",
            "2026-12-18",
            "A999999",
        ),
        (
            "notes:n-3",
            "notes",
            "internal",
            "note",
            "On MO question",
            "2026-12-19",
            "see mathoverflow.net/questions/476598/x",
        ),
        (
            "paper:p-1",
            "arxiv",
            "work",
            "paper",
            "Collatz paper A308149",
            "2026-12-19",
            "A308149",
        ),
    ]
    for i, (rid, src, kind, sub, title, date, text) in enumerate(rows, 1):
        con.execute(
            "INSERT INTO records VALUES(?,?,?,?,?,?,?)",
            (i, rid, src, kind, sub, title, date),
        )
        con.execute(
            "INSERT INTO fts(rowid, title, text, statements, tags) VALUES(?,?,?,?,?)",
            (i, title, text, "", ""),
        )
    con.commit()
    con.close()


def test_touches_anumber_and_mo_link_precisely(tmp_path: Path) -> None:
    db = tmp_path / "u.sqlite"
    make_db(db)
    probs = {r["id"]: r for r in lw.fetch(fake_api(ITEMS), lambda s: None)}
    hits = lw.touches(db, probs)
    pairs = {(h["problem"], h["rid"]) for h in hits}
    assert ("oeis-a308149", "notes:n-1") in pairs
    assert ("mo-476598", "notes:n-3") in pairs
    assert not any(h["rid"] == "notes:n-2" for h in hits)  # A999999 is not on the list
    assert not any(
        h["rid"] == "paper:p-1" for h in hits
    )  # only our own records (kind internal)


def test_new_touches_reported_once(tmp_path: Path) -> None:
    rows = [{"problem": "oeis-a308149", "rid": "notes:n-1"}]
    assert lw.new_touches(rows, tmp_path, "2026-12-01") == rows
    assert lw.new_touches(rows, tmp_path, "2026-12-01") == rows  # same night rerun
    assert lw.new_touches(rows, tmp_path, "2026-12-02") == []


def test_nightly_writes_section_idempotently(tmp_path: Path) -> None:
    db = tmp_path / "u.sqlite"
    make_db(db)
    d, cd = tmp_path / "w", tmp_path / "corpus"
    cd.mkdir()
    (cd / "PRIOR-NEW.md").write_text(
        "# head\n\n## 2026-12-02\n\nsome digest\n\n## 2026-12-01\n\nold\n"
    )
    for _ in range(2):
        ok, line = lw.nightly(cd, "2026-12-02", db, d, fake_api(ITEMS), lambda s: None)
        assert ok
    text = (cd / "PRIOR-NEW.md").read_text()
    assert text.count("### Left to Solve watchlist") == 1
    assert "some digest" in text and "## 2026-12-01" in text
    assert (
        text.index("some digest")
        < text.index("### Left to Solve")
        < text.index("## 2026-12-01")
    )
    assert "notes:n-1" in text and "n-2" not in text


def test_section_created_when_no_prior_digest(tmp_path: Path) -> None:
    p = tmp_path / "PRIOR-NEW.md"
    lw.put_section(p, "2026-12-03", "### Left to Solve watchlist (x)\n\nhi\n")
    assert "## 2026-12-03" in p.read_text() and "hi" in p.read_text()


def test_cli_list_touched_show(tmp_path: Path, capsys: Any) -> None:
    d, db = tmp_path / "w", tmp_path / "u.sqlite"
    make_db(db)
    lw.sync(d, "2026-12-01", fake_api(ITEMS), lambda s: None)
    assert lw.main(["list", "--dir", str(d)]) == 0
    assert "3 of 3 problems" in capsys.readouterr().out
    assert lw.main(["touched", "--dir", str(d), "--db", str(db)]) == 0
    assert "oeis-a308149" in capsys.readouterr().out
    assert lw.main(["show", "oeis-a308149", "--dir", str(d), "--db", str(db)]) == 0
    assert "touched by notes:n-1" in capsys.readouterr().out
    assert lw.main(["show", "nope", "--dir", str(d), "--db", str(db)]) == 1


def test_result_snapshot_matches_whole_ids_and_steps_only() -> None:
    problems = {i["id"]: i for i in ITEMS[:2]}
    ids = [
        "oeis-a308149.R1.H2.R3.H1",
        "oeis-a3081490.R1.H2",
        "oeis-a308149.other",
        "CollatzConjecture.collatz_conjecture.R1.H1",
    ]
    data = {"count": 4, "ids": {"step": ids}, "byOutcome": {"step": 4}}
    assert lw.result_snapshot(data, problems) == {ids[0]: "step", ids[3]: "step"}


def test_nightly_result_changes_and_outage(tmp_path: Path) -> None:
    d, db, cd = tmp_path / "w", tmp_path / "u.sqlite", tmp_path / "corpus"
    cd.mkdir()
    make_db(db)
    api = fake_api(ITEMS)
    rid = "oeis-a308149"
    step = rid + ".R1.H2"
    data: dict[str, Any] = {
        "count": 1,
        "byOutcome": {"pending": 1},
        "ids": {"pending": [rid]},
    }

    def get(url: str) -> dict[str, Any]:
        return data if url == lw.RESULTS_URL else api(url)

    def run(day: str, expected: bool = True) -> str:
        ok, line = lw.nightly(cd, day, db, d, get, lambda s: None)
        assert ok == expected, line
        return (cd / "PRIOR-NEW.md").read_text().split("\n## ")[1]

    assert "baseline" in run("2026-12-01")
    data = {
        "count": 2,
        "byOutcome": {"known": 1, "step": 1},
        "ids": {"known": [rid], "step": [step]},
    }
    for _ in range(2):
        report = run("2026-12-02")
        assert report.count("pending -> known") == 1
        assert f"/p/{step}): first seen -> step" in report
    saved = (d / "results.json").read_bytes()
    data["count"] = 3
    assert "results unavailable" in run("2026-12-03", False)
    assert (d / "results.json").read_bytes() == saved
    data["count"] = 2
    assert "first seen" not in run("2026-12-04")


def test_results_ignore_disappearing_ids_and_reject_conflicts(tmp_path: Path) -> None:
    import pytest

    pid = "oeis-a308149"
    problems = {pid: ITEMS[1]}

    def snapshot(outcomes: dict[str, list[str]]) -> dict[str, Any]:
        counts = {k: len(v) for k, v in outcomes.items()}
        return {"count": sum(counts.values()), "byOutcome": counts, "ids": outcomes}

    first = snapshot({"pending": [pid]})
    lw.watch_results(tmp_path, "2026-12-01", problems, lambda _: first)
    with pytest.raises(ValueError, match="conflicting"):
        lw.watch_results(
            tmp_path,
            "2026-12-02",
            problems,
            lambda _: snapshot({"open": [pid], "pending": [pid]}),
        )
    missing = snapshot({"open": ["unrelated"]})
    assert not lw.watch_results(tmp_path, "2026-12-03", problems, lambda _: missing)[1]
    assert not lw.watch_results(tmp_path, "2026-12-04", problems, lambda _: first)[1]

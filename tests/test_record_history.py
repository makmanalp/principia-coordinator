"""principia/record_history.py: nightly status/trust/kind diff of the unified index records (backlog #364), temp index."""

import json
import sqlite3

from principia import record_history as rh


def make_db(path, rows):
    con = sqlite3.connect(path)
    con.execute(
        "CREATE TABLE records(id TEXT, kind TEXT, trust TEXT, status TEXT, text TEXT)"
    )
    con.executemany(
        "INSERT INTO records VALUES(?,?,?,?,?)",
        [(*r, "body never stored") for r in rows],
    )
    con.commit()
    con.close()


def lines(d, day):
    p = d / f"{day}.jsonl"
    return [json.loads(x) for x in p.read_text().splitlines()] if p.exists() else []


def test_baseline_then_diff(tmp_path):
    db, out = tmp_path / "u.sqlite", tmp_path / "hist"
    make_db(
        db,
        [
            ("a", "work", "unreviewed", "claimed"),
            ("b", "work", "refereed", "n/a"),
            ("c", "note", "unreviewed", "n/a"),
        ],
    )
    ok, line = rh.nightly(db, out, "2026-12-19")
    assert ok and "baseline" in line and not list(out.glob("2026-*.jsonl"))
    db.unlink()
    make_db(
        db,
        [
            ("a", "work", "unreviewed", "checked"),
            ("b", "paper", "refereed", "n/a"),
            ("d", "note", "unreviewed", "n/a"),
        ],
    )
    ok, line = rh.nightly(db, out, "2026-12-20")
    got = {(r["id"], r["field"], r["old"], r["new"]) for r in lines(out, "2026-12-20")}
    assert ok
    assert (
        "a",
        "status",
        "claimed",
        "checked",
    ) in got  # a claimed -> checked transition
    assert ("b", "kind", "work", "paper") in got
    assert ("c", "kind", "note", None) in got and (
        "d",
        "kind",
        None,
        "note",
    ) in got  # vanished / appeared
    assert not any(r[0] == "b" and r[1] != "kind" for r in got)
    assert all(
        set(r) <= {"date", "id", "field", "old", "new"}
        for r in lines(out, "2026-12-20")
    )  # no text stored
    assert "body never stored" not in (out / "2026-12-20.jsonl").read_text()


def test_unchanged_night_writes_nothing_and_rerun_appends(tmp_path):
    db, out = tmp_path / "u.sqlite", tmp_path / "hist"
    make_db(db, [("a", "work", "t", "claimed")])
    rh.nightly(db, out, "2026-12-19")
    ok, _ = rh.nightly(db, out, "2026-12-20")
    assert ok and lines(out, "2026-12-20") == []
    db.unlink()
    make_db(db, [("a", "work", "t", "checked")])
    rh.nightly(db, out, "2026-12-21")
    db.unlink()
    make_db(db, [("a", "work", "t", "hosted")])
    rh.nightly(
        db, out, "2026-12-21"
    )  # same night run twice: appended, snapshot moved on
    assert [r["new"] for r in lines(out, "2026-12-21")] == ["checked", "hosted"]


def test_missing_index_is_a_soft_failure(tmp_path):
    ok, line = rh.nightly(tmp_path / "none.sqlite", tmp_path / "h", "2026-12-19")
    assert not ok and "no index" in line

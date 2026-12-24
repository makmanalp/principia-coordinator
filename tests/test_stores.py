import pathlib
import json

import pytest

from principia import backlog, lines, watchnotes


@pytest.fixture
def store(tmp_path, monkeypatch):
    monkeypatch.setattr(lines, "JS", str(tmp_path / "lines.json"))
    monkeypatch.setattr(lines, "MD", str(tmp_path / "LINES.md"))
    monkeypatch.setattr(lines, "SKIP", str(tmp_path / "skip.txt"))
    monkeypatch.setattr(backlog, "JS", str(tmp_path / "backlog.json"))
    monkeypatch.setattr(backlog, "MD", str(tmp_path / "BACKLOG.md"))
    monkeypatch.setattr(watchnotes, "PATH", str(tmp_path / "watch.json"))
    return tmp_path


def test_lines_round_trip(store, capsys):
    lines.main(["set", "Row 303", "skip", "dead end (n-1234567890)"])
    lines.main(["set", "Alpha", "ACTIVE", "good"])
    d = json.loads(pathlib.Path(store / "lines.json").read_text())
    assert d["Row 303"]["verdict"] == "SKIP" and d["Alpha"]["why"] == "good"
    md = (store / "LINES.md").read_text()
    assert md.index("| Alpha | ACTIVE") < md.index("| Row 303 | SKIP")  # ordered by verdict
    assert lines.load() == d  # JSON is the source of truth
    lines.main(["skip", "lean-abc", "Row 303"])
    lines.main(["skip", "lean-abc", "Row 303"])
    assert (store / "skip.txt").read_text() == "lean-abc  Row 303\n"
    lines.main(["unskip", "lean-abc"])
    assert (store / "skip.txt").read_text() == ""
    with pytest.raises(SystemExit):
        lines.main(["set", "x", "MAYBE", "y"])


def test_lines_imports_existing_md(store):
    (store / "LINES.md").write_text(lines.HEAD + "| Beta | OTHERS | theirs | 2026-12-01 00:00 |\n")
    assert lines.load() == {"Beta": {"verdict": "OTHERS", "why": "theirs", "since": "2026-12-01 00:00"}}


def test_backlog_round_trip(store, capsys):
    backlog.main(["add", "lean", "Land X", "--src", "n-1", "--prio", "1"])
    backlog.main(["add", "thinking", "Think Y", "--src", "n-2", "--draft", "d.txt"])
    d = json.loads(pathlib.Path(store / "backlog.json").read_text())
    assert d["next_id"] == 3 and d["items"]["2"]["draft"] == "d.txt" and d["items"]["1"]["prio"] == 1
    capsys.readouterr()
    backlog.main(["next", "1"])
    assert capsys.readouterr().out.startswith("#1 p1 [lean] Land X")
    backlog.main(["done", "1", "delegated as lean-x"])
    d = json.loads(pathlib.Path(store / "backlog.json").read_text())
    assert d["items"]["1"]["status"] == "done" and d["items"]["1"]["resolved"].startswith("delegated as lean-x")
    assert "| 1 | 1 | lean | Land X |" in (store / "BACKLOG.md").read_text()
    with pytest.raises(SystemExit):
        backlog.main(["add", "poem", "z"])


def test_backlog_edit(store, capsys):
    backlog.main(["add", "lean", "Land X", "--src", "n-1"])
    backlog.main(["done", "1", "ran"])  # edit works on done items too
    backlog.main(["edit", "1", "--append", "(see \u2261 note)"])
    backlog.main(["edit", "1", "--prio", "1", "--kind", "review", "--src", "n-9", "--why", "chain"])
    raw = (store / "backlog.json").read_text()
    assert "\\u2261" not in raw and "≡" in raw
    e = json.loads(raw)["items"]["1"]
    assert e["title"] == "Land X (see \u2261 note)" and e["prio"] == 1 and e["kind"] == "review"
    assert e["src"] == "n-9" and e["why"] == "chain" and e["status"] == "done"
    assert "| 1 | 1 | review | Land X (see \u2261 note) |" in (store / "BACKLOG.md").read_text()
    backlog.main(["edit", "1", "--title", "New"])
    assert backlog.load()["items"]["1"]["title"] == "New"
    for bad in (["edit", "7", "--title", "x"], ["edit", "1"], ["edit", "1", "--prio", "9"],
                ["edit", "1", "--kind", "poem"], ["edit", "1", "--title"]):
        with pytest.raises(SystemExit):
            backlog.main(bad)
    assert backlog.load()["items"]["1"]["title"] == "New"


def test_watchlist_round_trip(store, tmp_path, capsys):
    watchnotes.main(["add", "n-0123456789", "topic A", "--asks", "@bob"])
    watchnotes.main(["add", "n-9876543210", "topic B"])
    with pytest.raises(SystemExit):
        watchnotes.main(["add", "bad-id", "x"])
    watchnotes.main(["done", "n-9876543210", "answered"])
    d = json.loads(pathlib.Path(store / "watch.json").read_text())
    assert d["n-0123456789"]["asks"] == "@bob" and d["n-9876543210"]["status"] == "done"
    capsys.readouterr()
    watchnotes.main(["ids"])
    assert capsys.readouterr().out.strip() == "n-0123456789"
    f = tmp_path / "notif.json"
    f.write_text('{"text": "reply to n-0123456789 and n-9876543210"}')
    watchnotes.main(["match", str(f)])
    out = capsys.readouterr().out
    assert out.startswith("n-0123456789 (topic A)") and "n-9876543210 (" not in out


def test_backlog_list_resolution_and_grep(store, capsys):
    backlog.main(["add", "thinking", "Alpha idea", "--src", "n-1"])
    backlog.main(["add", "lean", "Beta idea", "--src", "n-2"])
    backlog.main(["done", "1", "PARKED: " + "x" * 200])
    backlog.main(["done", "2", "ran as Foo"])
    capsys.readouterr()
    backlog.main(["list"])
    assert capsys.readouterr().out == ""  # nothing open
    backlog.main(["list", "--all", "--grep", "parked"])
    out = capsys.readouterr().out
    assert "Alpha idea" in out and "Beta idea" not in out
    assert "done: PARKED" in out and "…" in out and len(out) < 300  # resolution cut to ~100 chars
    assert "x" * 150 in (store / "BACKLOG.md").read_text()  # BACKLOG.md keeps the full text
    backlog.main(["list", "--all", "--grep", "beta"])
    assert "ran as Foo" in capsys.readouterr().out


@pytest.mark.parametrize("argv", [["take", "99", "me"], ["show", "99"], ["done", "99", "x"]])
def test_backlog_unknown_id_is_one_line(store, argv):
    # #555: a KeyError traceback before
    with pytest.raises(SystemExit) as e:
        backlog.main(argv)
    assert e.value.code == "no backlog item 99"


def test_backlog_show_prints_the_item(store, capsys):
    backlog.main(["add", "lean", "Land X", "--src", "n-1"])
    capsys.readouterr()
    backlog.main(["show", "1"])
    out = capsys.readouterr().out
    assert "#1 p2 [lean] Land X" in out and "src: n-1" in out and "status: open" in out

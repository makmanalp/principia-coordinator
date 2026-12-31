import pathlib
import json

import pytest

from principia import begin, logrun, precheck


def test_begin_class_roundtrip(monkeypatch, tmp_path, capsys):
    (tmp_path / "log").mkdir()
    monkeypatch.setattr(begin, "REPO", tmp_path)
    monkeypatch.setattr(begin, "CLASS_FILE", tmp_path / "log" / "classes.json")
    monkeypatch.setattr(begin, "git", lambda *a: None)
    monkeypatch.setattr(begin, "find_agent", lambda w: "agentX")
    begin.main(["W1", "Sonnet", "none", "--class", "lit"])
    assert json.loads((tmp_path / "log" / "classes.json").read_text()) == {"W1": "lit"}
    assert "| W1 |" in (tmp_path / "log" / "active.md").read_text()
    assert begin.pop_class("W1") == "lit" and begin.pop_class("W1") is None
    with pytest.raises(SystemExit):
        begin.main(["W1", "Sonnet", "none", "--class", "bogus"])


def _rows(tmp_path, monkeypatch, rows):
    f = tmp_path / "workers.jsonl"
    f.write_text("".join(json.dumps(r) + "\n" for r in rows))
    monkeypatch.setattr(logrun, "LOG", f)


def row(worker, outcome, part="none", cost=1.0, note="", cls=None, aid=None):
    r = dict(worker=worker, models=["m"], track="t", part=part, outcome=outcome, note=note, minutes=1,
             tool_calls=1, peak_context=1, cost_usd=cost, agent_id=aid or worker)
    if cls:
        r["class"] = cls
    return r


def test_summary_by_class(monkeypatch, tmp_path, capsys):
    _rows(tmp_path, monkeypatch, [row("a", "landed", cls="grind", cost=2), row("b", "done", cls="grind"),
                                  row("c", "done", cls="lit", cost=0.5), row("d", "done")])
    logrun.summary()
    out = capsys.readouterr().out
    assert "by class" in out and "grind    runs=2 $3.00  done=1 landed=1" in out and "lit      runs=1" in out
    _rows(tmp_path, monkeypatch, [row("d", "done")])
    logrun.summary()
    assert "by class" not in capsys.readouterr().out


def test_plateau(monkeypatch, tmp_path, capsys):
    rs = [row(f"w{i}", "blocked", part="lean-aaa") for i in range(3)]
    rs += [row("x1", "done", note="stuck on Row314Ray40ThreeGates"), row("x2", "released", note="Row314Ray40ThreeGates again"),
           row("x3", "landed", note="Row314Ray40ThreeGates")]
    rs += [row(f"y{i}", "done", part="lean-bbb") for i in range(2)]
    _rows(tmp_path, monkeypatch, rs)
    logrun.plateau(3)
    out = capsys.readouterr().out
    assert "part lean-aaa" in out and "Row314Ray40ThreeGates" not in out and "lean-bbb" not in out
    assert "1 plateau hint" in out


def test_title_tokens():
    t = precheck.title_tokens("Row314Ray40ThreeGates open_steps for b59049_36992 with residual")
    assert "Row314Ray40ThreeGates" in t and "b59049_36992" in t and len(t) <= 3


def test_related(monkeypatch, capsys):
    calls = []

    def fake(q, limit=None):
        calls.append(q)
        return {"notes": [{"id": "n-1", "author": "a", "title": "T " + q}, {"id": "n-2", "author": "b", "title": "U"}]}

    monkeypatch.setattr(precheck.api, "notes_search", fake)
    precheck.show_related("Row314Ray40ThreeGates b59049_36992")
    out = capsys.readouterr().out
    assert "n-1 @a" in out and out.count("n-2") == 1 and len(calls) == 2

    def boom(*a, **k):
        raise OSError("down")

    monkeypatch.setattr(precheck.api, "notes_search", boom)
    precheck.show_related("Row314Ray40ThreeGates")
    assert "search failed" in capsys.readouterr().out


def test_begin_class_alias_critic(monkeypatch, tmp_path):
    (tmp_path / "log").mkdir()
    monkeypatch.setattr(begin, "REPO", tmp_path)
    monkeypatch.setattr(begin, "CLASS_FILE", tmp_path / "log" / "classes.json")
    monkeypatch.setattr(begin, "git", lambda *a: None)
    monkeypatch.setattr(begin, "find_agent", lambda w: "agentX")
    begin.main(["W2", "Sonnet", "none", "--class", "critic"])
    assert begin.pop_class("W2") == "review"


def test_summary_since(monkeypatch, tmp_path, capsys):
    old, new = row("old", "done"), row("new", "done")
    old["end"], new["end"] = "2026-12-01T00:00:00.000Z", "2026-12-16T06:00:00.000Z"
    _rows(tmp_path, monkeypatch, [old, new])
    logrun.summary(since="2026-12-10T00:00:00")
    out = capsys.readouterr().out
    assert "new" in out and "old " not in out and "total: 1 run(s)" in out


def test_lib_ocr(monkeypatch, tmp_path):
    from types import SimpleNamespace
    from principia import libadd
    (tmp_path / "k" ).mkdir()
    (tmp_path / "k" / "paper.pdf").write_bytes(b"%PDF")
    monkeypatch.setattr(libadd, "LIB", str(tmp_path))
    monkeypatch.setattr(libadd.shutil, "which", lambda n: "/usr/bin/swiftc")
    monkeypatch.setattr(libadd.sys, "platform", "darwin")  # fake swiftc: platform-neutral

    def fake(cmd, **kw):
        return SimpleNamespace(returncode=0, stdout="=== page 1 ===\nhello\n", stderr="")

    out = libadd.ocr("k", run=fake)
    assert out == str(tmp_path / "k" / "text.ocr.txt") and "hello" in pathlib.Path(out).read_text()
    with pytest.raises(SystemExit):
        libadd.ocr("../k", run=fake)

"""lit query log, --no-notes, and `lit audit` on a small synthetic transcript."""
import json

from principia import lit, paths


def _tool(name, inp):
    return {"message": {"content": [{"type": "tool_use", "name": name, "input": inp}]}}


def _transcript(tmp_path):
    rows = [
        _tool("WebSearch", {"query": "Collatz cycle impossible 123456 lower bound"}),
        _tool("Bash", {"command": "./p lit all \"renormalization Collatz\" --no-notes --n 5"}),
        _tool("Bash", {"command": "./p notes search \"n-0123456789ab stopping time\" | head"}),
        _tool("Bash", {"command": "./p feed search \"Collatz orbits\""}),
        _tool("Bash", {"command": "ls -l"}),
        {"message": {"content": "plain text"}},
    ]
    d = tmp_path / "proj" / "sess" / "subagents"
    d.mkdir(parents=True)
    f = d / "agent-abc123def.jsonl"
    f.write_text("\n".join(json.dumps(r) for r in rows) + "\nnot json\n")
    return tmp_path / "proj", f


def test_audit_extracts_and_flags(tmp_path, capsys):
    root, f = _transcript(tmp_path)
    assert lit.find_transcript("abc123def", root) == f
    qs = lit.audit_queries(f)
    assert [k for k, _ in qs] == ["WebSearch", "lit all", "notes search", "feed search"]
    assert qs[1][1] == "renormalization Collatz"
    fl = lit.flag_query(qs[0][1])
    assert fl["verdict"] == ["impossible"] and fl["numbers"] == ["123456"]
    assert lit.flag_query(qs[2][1])["notes"] == ["n-0123456789ab"]
    brief = tmp_path / "brief.md"
    brief.write_text("We study renormalisation of the Collatz map and orbits.")
    assert lit.audit_main("abc123def", str(brief), root=root) == 0
    out = capsys.readouterr().out
    assert "4 queries" in out and "VERDICT:impossible" in out and "NUM:123456" in out
    assert "appear in the brief" in out


def test_audit_missing_agent(tmp_path, capsys):
    assert lit.audit_main("nope", root=tmp_path) == 1


def test_brief_share_stems():
    per, tot = lit.brief_share(["renormalization"], "renormalisation of maps")
    assert per == [1.0] and tot == 1.0


def test_log_query_and_no_notes(tmp_path, monkeypatch):
    monkeypatch.setattr(paths, "LOG", tmp_path)
    monkeypatch.setenv("PRINCIPIA_WORKER", "Sorbet6")
    lit.log_query("arxiv", "collatz")
    row = json.loads((tmp_path / "lit_queries.jsonl").read_text())
    assert row["source"] == "arxiv" and row["query"] == "collatz" and row["worker"] == "Sorbet6" and row["ts"]
    roots = [str(r) for r, _ in lit.local_roots(no_notes=True)]
    assert all("notes_cache" not in r for r in roots)
    assert any(r.endswith("work/library") for r in roots)
    assert any("notes_cache" in str(r) for r, _ in lit.local_roots())

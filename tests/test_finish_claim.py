"""./p finish removes the claim the worker actually made (regression: #322, .claims/<part> survived finish)."""
import pytest

from principia import begin, finish

ACTIVE = ("| Worker | Model | Agent ID | Part |\n|---|---|---|---|\n"
          "| Me | Sonnet | a1 | {part} |\n| Other | Opus | a2 | p-other |\n")


@pytest.fixture
def repo(tmp_path, monkeypatch):
    (tmp_path / "log").mkdir()
    (tmp_path / ".claims").mkdir()
    (tmp_path / "NOTES.md").write_text("")
    (tmp_path / "log" / "digest.md").write_text("")
    for m in (begin, finish):
        monkeypatch.setattr(m, "REPO", tmp_path)
    monkeypatch.setattr(begin, "CLAIM_FILE", tmp_path / "log" / "claims.json")
    monkeypatch.setattr(begin, "CLASS_FILE", tmp_path / "log" / "classes.json")
    monkeypatch.setattr(finish, "git", lambda *a: type("R", (), {"returncode": 0, "stderr": ""})())
    monkeypatch.setattr(begin, "git", lambda *a: None)
    monkeypatch.setattr(finish, "find_agent", lambda w: None)
    monkeypatch.setattr(begin, "find_agent", lambda w: None)
    monkeypatch.setattr("principia.jobs.stop_owner", lambda w: [])
    return tmp_path


def claim(repo, name, content=False):
    d = repo / ".claims" / name
    d.mkdir()
    if content:
        (d / "x").write_text("x")
    return d


def test_long_form_removes_part_claim_even_if_nonempty(repo, capsys):
    d = claim(repo, "p-1", content=True)
    begin.main(["Me", "Sonnet", "p-1"])
    finish.main(["Me", "thinking", "p-1", "done", "r"])
    assert not d.exists() and "claim: removed .claims/p-1" in capsys.readouterr().out


def test_short_form_uses_active_row(repo, capsys):
    d = claim(repo, "p-2")
    begin.main(["Me", "Sonnet", "p-2"])
    finish.main(["Me"])
    assert not d.exists() and "claim: removed .claims/p-2" in capsys.readouterr().out
    assert "| Me |" not in (repo / "log" / "active.md").read_text()


def test_none_part_with_custom_claim_name(repo, capsys):
    d = claim(repo, "tower21-cell78")
    keep = claim(repo, "p-other")
    begin.main(["Me", "Sonnet", "none", "--claim", "tower21-cell78"])
    finish.main(["Me", "thinking", "none", "done", "r"])
    assert not d.exists() and keep.exists()
    assert "claim: removed .claims/tower21-cell78" in capsys.readouterr().out


def test_never_removes_other_workers_claim_by_part(repo, capsys):
    (repo / "log" / "active.md").write_text(ACTIVE.format(part="p-other"))
    d = claim(repo, "p-other")
    finish.main(["Me", "thinking", "p-other", "done", "r"])  # no claim recorded
    assert d.exists() and "left in place" in capsys.readouterr().out


def test_none_without_record_says_why(repo, capsys):
    claim(repo, "p-other")
    finish.main(["Me", "thinking", "none", "done", "r"])
    assert "none removed" in capsys.readouterr().out
    assert (repo / ".claims" / "p-other").exists()


def test_bad_claim_name_refused(repo):
    with pytest.raises(SystemExit):
        begin.main(["Me", "Sonnet", "none", "--claim", "../x"])


@pytest.mark.parametrize("row", [None, "none", "range5 landing"])
def test_short_form_infers_lean_part_from_claim(repo, row):
    # #574 (Pandoro431): logged as "(thinking) · none" although the claim was lean-3ea1c24938fb
    claim(repo, "lean-3ea1c24938fb")
    begin.main(["Me", "Opus", row or "none", "--claim", "lean-3ea1c24938fb"])
    if row is None:
        (repo / "log" / "active.md").write_text("")
    finish.main(["Me"])
    assert "Me (lean) · lean-3ea1c24938fb · done" in (repo / "NOTES.md").read_text()


@pytest.mark.parametrize("part,track", [("think-5c77073b4af9", "thinking"), ("m-0123abcd", "thinking"),
                                        ("lean-0123abcd", "lean"), ("none", "thinking")])
def test_track_from_part_id(repo, part, track):
    begin.main(["Me", "Opus", part])
    finish.main(["Me"])
    assert f"Me ({track}) · {part} · done" in (repo / "NOTES.md").read_text()


def test_long_form_none_takes_claim_not_result_line(repo):
    claim(repo, "lean-0123abcd")
    begin.main(["Me", "Opus", "none", "--claim", "lean-0123abcd"])
    finish.main(["Me", "lean", "none", "landed", "delegated think-9999abcd"])
    assert "Me (lean) · lean-0123abcd · landed" in (repo / "NOTES.md").read_text()

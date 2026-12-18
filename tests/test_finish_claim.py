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

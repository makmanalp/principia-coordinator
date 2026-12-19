"""Staying up to date: the snapshot compatibility gate (code vs index data model), the all-or-nothing import, and the
once-a-day "your checkout is behind" line. No network: _get/_api/_git are faked."""
import json
import sqlite3
from pathlib import Path

import pytest

from principia import unified as U, unified_export as X, update_check as UC
from tests.test_unified_export import _snapshot, _fake_release, env  # noqa: F401  (fixtures)


def _publish(env, monkeypatch, **changes):
    """A release folder whose manifest says `changes` (e.g. unified_schema='99'); returns (blob, manifest)."""
    blob, man = _snapshot(env)
    man = dict(man, **changes)
    (blob.parent / X.MANIFEST).write_text(json.dumps(man))
    _fake_release(monkeypatch, blob.parent)
    monkeypatch.delenv("PRINCIPIA_NO_SNAPSHOT", raising=False)
    monkeypatch.delenv("PRINCIPIA_LIT_ENGINE", raising=False)
    return blob, man


def test_manifest_records_code_commit_and_schema(env):
    _, man = _snapshot(env)
    assert man["unified_schema"] == U.SCHEMA_VERSION and man["format"] == X.FORMAT
    assert "code_commit" in man and man["min_code"] == man["code_commit"]


@pytest.mark.parametrize("field,val,kind", [("unified_schema", "99", "newer"), ("format", "4", "newer"), ("format", "2", "older"), ("format", "1", "older"),
                                            ("unified_schema", "0", "older"), ("format", "x", "newer")])
def test_compat_kinds(field, val, kind):
    inc = X.compat({"format": X.FORMAT, "unified_schema": U.SCHEMA_VERSION, field: val})
    assert inc and inc.kind == kind
    assert X.compat({"format": X.FORMAT}) is None  # very old manifest without a schema field: accepted


def test_newer_snapshot_first_use_even_when_silenced_says_git_pull_and_imports_nothing(env, monkeypatch, capsys):
    _publish(env, monkeypatch, unified_schema="99", code_commit="abc1234567890")
    monkeypatch.setattr(UC, "is_public_checkout", lambda: True)
    monkeypatch.setattr(UC, "commits_behind", lambda t="main": 7)
    db = env["tmp"] / "first.sqlite"
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(db))
    assert U.engine() == "old"
    err = capsys.readouterr().err
    assert "can't update until you `git pull`" in err and "git pull" in err and "7 commits behind" in err and "abc1234567" in err
    assert not db.exists() and not Path(str(db) + ".importing").exists()


def test_older_snapshot_first_use_falls_back_with_one_line(env, monkeypatch, capsys):
    _publish(env, monkeypatch, unified_schema="0")
    monkeypatch.delenv("PRINCIPIA_NO_UPDATE_CHECK")  # the older-snapshot line is optional info: silenceable
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(env["tmp"] / "first.sqlite"))
    assert U.engine() == "old"
    err = capsys.readouterr().err
    assert "older than this code expects" in err and err.count("\n") == 1


def test_refresh_keeps_index_when_release_needs_newer_code_even_when_silenced(env, monkeypatch, capsys):
    blob, man = _snapshot(env)
    seeded = env["tmp"] / "seeded.sqlite"
    X.import_snapshot(blob, seeded, dict(man, built_at="2026-01-01T00:00:00Z"), log=lambda m: None)
    _publish(env, monkeypatch, unified_schema="99")
    monkeypatch.setattr(UC, "is_public_checkout", lambda: False)
    assert X.maybe_refresh(seeded, log=X.say) is False
    assert "can't update until you `git pull`" in capsys.readouterr().err
    assert X.info(seeded)["built_at"] == "2026-01-01T00:00:00Z" and U.available(seeded)


def test_import_gate_for_explicit_manifest(env):
    blob, man = _snapshot(env)
    with pytest.raises(X.Incompatible):
        X.import_snapshot(blob, env["tmp"] / "x.sqlite", dict(man, unified_schema="99"), log=lambda m: None)
    assert not (env["tmp"] / "x.sqlite").exists()


def test_failed_import_keeps_old_index_intact(env, monkeypatch):
    blob, man = _snapshot(env)
    seeded = env["tmp"] / "seeded.sqlite"
    X.import_snapshot(blob, seeded, dict(man, built_at="2026-01-01T00:00:00Z"), log=lambda m: None)
    before = X.info(seeded)

    real = X.read_records

    def boom(path):
        for i, r in enumerate(real(path)):
            if i == 2:
                raise OSError("disk full")
            yield r
    monkeypatch.setattr(X, "read_records", boom)
    with pytest.raises(OSError):
        X.import_snapshot(blob, seeded, man, log=lambda m: None)
    assert X.info(seeded) == before and U.available(seeded)
    assert not Path(str(seeded) + ".importing").exists()


def test_seeded_index_reimported_after_schema_bump(env, monkeypatch):
    blob, man = _publish(env, monkeypatch)
    seeded = env["tmp"] / "seeded.sqlite"
    X.import_snapshot(blob, seeded, man, log=lambda m: None)
    db = sqlite3.connect(seeded)
    db.execute("UPDATE meta SET v='0' WHERE k='schema'")
    db.commit()
    db.close()
    assert not U.available(seeded) and X.seeded_stale(seeded)
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(seeded))
    assert U.engine() == "unified" and U.available(seeded)


def test_locally_built_old_schema_index_is_left_alone(env):
    db = sqlite3.connect(env["db"])
    db.execute("UPDATE meta SET v='0' WHERE k='schema'")
    db.commit()
    db.close()
    assert not X.seeded_stale(env["db"])


# ---- code freshness nudge
@pytest.fixture
def nudge_env(tmp_path, monkeypatch):
    monkeypatch.delenv("PRINCIPIA_NO_UPDATE_CHECK", raising=False)
    monkeypatch.setenv("PRINCIPIA_SNAPSHOT_DIR", str(tmp_path / "cache"))
    monkeypatch.setattr(UC, "is_public_checkout", lambda: True)
    monkeypatch.setattr(UC, "head", lambda: "a" * 40)
    monkeypatch.setattr(X, "_STATE", {})
    monkeypatch.setattr(X, "fetch_manifest", lambda base=None: {"format": X.FORMAT, "unified_schema": U.SCHEMA_VERSION,
                                                                "built_at": "2026-01-01T00:00:00Z"})
    calls = []

    def api(url, timeout=4):
        calls.append(url)
        return {"ahead_by": 3, "behind_by": 0}
    monkeypatch.setattr(UC, "_api", api)
    return calls


def test_nudge_prints_once_a_day(nudge_env, capsys):
    assert "3 commits behind main" in UC.nudge(["x"])
    assert "git pull" in capsys.readouterr().err
    X._STATE.clear()  # a new process the same day
    assert UC.nudge(["x"]) is None and capsys.readouterr().err == "" and len(nudge_env) == 1


def test_nudge_silent_cases(nudge_env, monkeypatch, capsys):
    assert UC.nudge(["q", "--json"]) is None           # machine output untouched, and no call made
    monkeypatch.setenv("PRINCIPIA_NO_UPDATE_CHECK", "1")
    assert UC.nudge(["q"]) is None
    monkeypatch.delenv("PRINCIPIA_NO_UPDATE_CHECK")
    monkeypatch.setattr(UC, "is_public_checkout", lambda: False)  # our own coordinator checkout
    assert UC.nudge(["q"]) is None
    assert nudge_env == [] and capsys.readouterr().err == ""


def test_nudge_offline_or_up_to_date_is_silent(nudge_env, monkeypatch, capsys):
    def offline(url, timeout=4):
        raise OSError("offline")
    monkeypatch.setattr(UC, "_api", offline)
    assert UC.nudge(["q"]) is None
    monkeypatch.setattr(UC, "_api", lambda url, timeout=4: {"ahead_by": 0})
    monkeypatch.setattr(UC, "due", lambda now=None: True)
    assert UC.nudge(["q"]) is None and capsys.readouterr().err == ""


@pytest.mark.parametrize("url,expect", [("https://github.com/makmanalp/principia-coordinator.git", True),
                                        ("git@github.com:makmanalp/principia-coordinator", True),
                                        ("https://github.com/someone/else.git", False), ("", False)])
def test_public_checkout_detection(monkeypatch, url, expect):
    monkeypatch.setattr(UC, "_git", lambda *a: url)
    assert UC.is_public_checkout() is expect


def test_cli_run_nudges_lit_but_not_json(nudge_env, monkeypatch, capsys):
    from principia import cli
    import types, sys as _sys
    mod = types.SimpleNamespace(main=lambda argv: 0)
    monkeypatch.setitem(_sys.modules, "principia.fakelit", mod)
    monkeypatch.setattr(cli.importlib, "import_module", lambda n: mod)
    assert cli.run("lit", ["corpus", "x", "--json"]) == 0 and capsys.readouterr().err == ""
    assert cli.run("lit", ["corpus", "x"]) == 0 and "behind main" in capsys.readouterr().err


def test_one_daily_check_serves_refresh_and_nudge(nudge_env, env, monkeypatch, capsys):
    """Release needs newer code: refresh and nudge share one check, one state file, one message."""
    blob, man = _snapshot(env)
    seeded = env["tmp"] / "seeded.sqlite"
    X.import_snapshot(blob, seeded, dict(man, built_at="2025-01-01T00:00:00Z"), log=lambda m: None)
    fetched = []
    monkeypatch.setattr(X, "fetch_manifest", lambda base=None: fetched.append(1) or dict(man, unified_schema="99"))
    monkeypatch.setattr(X, "_STATE", {})
    monkeypatch.delenv("PRINCIPIA_NO_SNAPSHOT")
    assert X.maybe_refresh(seeded) is False
    UC.nudge(["q"])
    err = capsys.readouterr().err
    assert err.count("git pull") == 1 and len(fetched) == 1
    assert json.loads(UC._state_path().read_text())["required"] is True


def test_code_commit_env_override(monkeypatch):
    """Regression: the snapshot is built in the private repo, so the manifest must carry the public hash passed in
    by tools/publish_index.sh, not the private HEAD (public clones can't resolve it)."""
    from principia import unified_export
    monkeypatch.setenv("PRINCIPIA_CODE_COMMIT", "abc123public")
    assert unified_export.code_commit() == "abc123public"
    monkeypatch.delenv("PRINCIPIA_CODE_COMMIT")
    assert unified_export.code_commit() != "abc123public"

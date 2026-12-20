"""A schema change must never delete or skip a user's search index silently (user, 19 Dec)."""
import sqlite3

from principia import unified as U
from principia import unified_export as X


def _old_index(path, schema="1"):
    db = sqlite3.connect(path)
    db.execute("CREATE TABLE meta (k TEXT PRIMARY KEY, v TEXT)")
    db.execute("INSERT INTO meta VALUES ('schema', ?)", (schema,))
    db.commit()
    db.close()


def test_builder_says_it_deletes_an_old_schema_index(tmp_path):
    p = tmp_path / "u.sqlite"
    _old_index(p)
    msgs = []
    U.Builder(p, log=msgs.append).db.close()
    assert any("schema 1" in m and "rebuilding" in m for m in msgs), msgs


def test_ensure_says_once_that_a_stale_local_index_is_skipped(tmp_path, monkeypatch):
    p = tmp_path / "u.sqlite"
    _old_index(p)
    monkeypatch.setattr(U, "db_path", lambda: p)
    monkeypatch.setattr(X, "disabled", lambda: False)
    monkeypatch.setattr(X, "seeded_stale", lambda _p: False)
    monkeypatch.setattr(X, "_STATE", {})
    msgs = []
    assert X.ensure(log=msgs.append) is False
    assert X.ensure(log=msgs.append) is False
    assert len(msgs) == 1 and "older code" in msgs[0] and "./p lit index --build" in msgs[0], msgs

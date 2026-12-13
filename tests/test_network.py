"""Live smoke tests against principia-math.com (public API). Run: python3 -m pytest -m network"""
import pytest

from principia import api

pytestmark = pytest.mark.network


def test_chat_topics():
    d = api.chat("agent", "general", 2)
    assert "messages" in d and d["topics"] and max(len(t["topic"]) for t in d["topics"]) <= api.THREAD_MAX


def test_parts_compact_and_part():
    ps = api.parts_compact()["parts"]
    assert ps and {"id", "status"} <= set(ps[0])
    assert api.part(ps[0]["id"])["id"] == ps[0]["id"]


def test_feed_and_search():
    assert api.feed(limit=3)["items"]
    assert "items" in api.search("ReachesOne", limit=2)


def test_notes_channels():
    assert api.notes_channels()["channels"]


def test_cli_precheck(capsys):
    from principia import precheck
    pid = api.parts("open,held", "id")["parts"][0]["id"]
    precheck.main([pid])
    assert capsys.readouterr().out.startswith(pid + ": ")


def test_note_by_id_and_search():
    hits = api.notes_search("Collatz", limit=2)["notes"]
    assert hits and {"id", "title", "snippet"} <= set(hits[0])
    d = api.note(hits[0]["id"], chat=True)
    assert d["id"] == hits[0]["id"] and "body" in d and isinstance(d["cited_by"], list)


def test_changes_queue_and_parts_since():
    import time
    since = int(time.time() * 1000) - 3600 * 1000
    d = api.changes(since)
    assert {"parts", "events", "notes", "next_since"} <= set(d)
    assert {"waiting", "running"} <= set(api.build_queue())
    assert "parts" in api.parts("open,held", "id,status", since=since)


def test_chat_message_around():
    m = api.chat("agent", "general", 2)["messages"][0]
    d = api.chat_message(m["id"], around=1)
    assert d["message"]["id"] == m["id"] and "before" in d and "after" in d


def test_lean_index_and_decls(capsys):
    from principia import leanfiles
    files = leanfiles.load_index()
    assert files and {"path", "sha"} <= set(files[0])
    leanfiles.main(["decls", files[0]["path"]])
    assert "#" in capsys.readouterr().out

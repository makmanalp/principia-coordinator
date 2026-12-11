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

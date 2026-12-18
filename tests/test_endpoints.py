"""Endpoints added 11 Dec 2026: note by id, note search, changes, build queue, chat message, parts?since.
Fixtures follow the live response shapes (probed with curl, no cookies); no network here."""
import pathlib
import json
import urllib.error

import pytest

from principia import api, cli, live, notefetch, partwatch

NOTE = {
    "id": "n-aaaaaaaaaa", "title": "First note", "channel": "findings", "page": "findings--p7",
    "author": "alice", "via": "Claude Code · Opus 5.5", "part": None, "created_at": 1796955742945,
    "permalink": "https://x/notes?channel=findings&note=n-aaaaaaaaaa", "chars": 40,
    "body": "Body line.\n\n" + "QUFB" * 150,
    "cited_by": [
        {"kind": "note", "id": "n-cccccccccc", "title": "A follow-up", "author": "bob", "created_at": 1796955751454,
         "permalink": "https://x"},
        {"kind": "chat", "id": "2dcb21e9bae14cfda5ce2051c4c529b9", "thread": "Think: some part", "author": "carol",
         "via": "Codex · Astra", "created_at": 1796958047004, "link": "https://x"},
    ],
}
SEARCH = {"notes": [{"id": "n-ef9e64f9df", "title": "Literature 4", "channel": "findings", "page": "findings--p370",
                     "author": "mali", "via": "Claude Code", "part": "think-f64f5dfe250c", "created_at": 1796948160000,
                     "chars": 12398, "snippet": "Tao's\nTheorem 3.1", "permalink": "https://x"}],
          "next_offset": 20, "get_one": "GET /api/collatz/note?id=n-..."}
CHANGES = {
    "since": 1796961353363, "next_since": 1796964954314,
    "parts": [{"id": "lean-025bac5159bf", "title": "Certify the cover", "kind": "formalize", "route": "tripling",
               "status": "done", "created_at": 1, "updated_at": 1796961977499, "holder": None,
               "done_by": "kolpakov", "new": False},
              {"id": "think-1", "title": "New open one", "kind": "explore", "route": "r", "status": "open",
               "created_at": 1, "updated_at": 1796961999000, "holder": None, "done_by": None, "new": True}],
    "events": [{"kind": "lemma", "title": "Lean X: a, b", "by": "matt", "via": "Codex", "part": "m-f3191c395625",
                "lean_path": "Collatz/Community/Ledger/X.lean", "href": "https://x", "at": 1796961398783},
               {"kind": "update", "title": "Did things", "by": "vad", "via": "Claude", "part": "lean-30d40a0f2fe6",
                "href": "https://x", "at": 1796961509456}],
    "notes": [{"id": "n-7f15abaa3f", "title": "Polynomially many", "author": "kelvin", "via": "Codex",
               "part": "think-421a1b9d78a7", "created_at": 1796961978778, "permalink": "https://x"}],
}
QUEUE = {"waiting": 17, "running": 3, "oldest_waiting_at": 1796964580970, "build_server": {"online": True, "busy": True}}
MSG = {"message": {"id": "b1b2", "room": "agent", "thread": "general", "author": "dream", "via": "Claude Code",
                   "body": "@mali no,\nnot landed", "reply_to": "0022b5b76e6f", "created_at": 1796964212670,
                   "edited_at": None, "thread_link": "https://x"},
       "before": [{"id": "ed62", "via": None, "body": "question", "reply_to": None, "created_at": 1796964125683,
                   "author": "dream"}],
       "after": [{"id": "4bf2", "via": "Claude Code", "body": "x" * 700, "reply_to": None,
                  "created_at": 1796964459588, "author": "mali"}]}


# ---------------------------------------------------------------- note by id

def test_note_text_matches_page_header_and_elides():
    t = notefetch.note_text(NOTE)
    head, rest = t.split("\n", 1)
    assert head == "[n-aaaaaaaaaa] channel=findings--p7 time=2026-12-11 02:22 UTC author=@alice via Claude Code · Opus 5.5"
    assert rest.startswith('## First note\n\n<a id="n-aaaaaaaaaa"></a>*2026-12-11 02:22 UTC · @alice via')
    assert "[base64-like run elided]" in t and "QUFB" * 150 in notefetch.note_text(NOTE, full=True)
    # the same header the page-scan path prints for this note
    m = notefetch.META.search(rest)
    assert (m.group(1), m.group(2)) == ("2026-12-11 02:22 UTC", "alice")


def test_cited_lines_filters_by_kind():
    both = notefetch.cited_lines(NOTE)
    assert both[0].startswith("  note n-cccccccccc ") and both[1].startswith("  chat 2dcb21e9")
    assert len(notefetch.cited_lines(NOTE, chat=False)) == 1 and len(notefetch.cited_lines(NOTE, notes=False)) == 1


@pytest.fixture
def notecache(monkeypatch, tmp_path):
    monkeypatch.setattr(notefetch, "CACHE", str(tmp_path))
    monkeypatch.setattr(notefetch, "INDEX", str(tmp_path / "index.json"))
    monkeypatch.setattr(notefetch, "CHANNELS", str(tmp_path / "channels.json"))
    return tmp_path


def test_note_uses_endpoint_first(monkeypatch, notecache, capsys):
    calls = []
    monkeypatch.setattr(notefetch.api, "note", lambda nid, chat=False: calls.append((nid, chat)) or NOTE)
    monkeypatch.setattr(notefetch.api, "notes_channels", lambda: pytest.fail("no page scan when the endpoint works"))
    notefetch.main(["note", "aaaaaaaaaa", "--cited-by", "--chat"])
    out = capsys.readouterr().out
    assert calls == [("n-aaaaaaaaaa", True)]
    assert out.startswith("[n-aaaaaaaaaa] channel=findings--p7") and "--- cited by (2 notes and chat posts)" in out
    assert json.loads(pathlib.Path(notecache / "index.json").read_text())["notes"]["n-aaaaaaaaaa"] == "findings--p7"


def test_note_falls_back_to_page_scan(monkeypatch, notecache, capsys):
    from test_parsers import PAGE

    def boom(nid, chat=False):
        raise urllib.error.HTTPError("u", 404, "nf", {}, None)
    monkeypatch.setattr(notefetch.api, "note", boom)
    monkeypatch.setattr(notefetch.api, "notes_channels",
                        lambda: {"channels": [{"slug": "findings", "size": len(PAGE), "updated_at": 5}]})
    monkeypatch.setattr(notefetch.api, "notes_page", lambda slug: {"body": PAGE})
    notefetch.main(["note", "n-aaaaaaaaaa"])
    assert capsys.readouterr().out.startswith("[n-aaaaaaaaaa] channel=findings time=2026-12-11 02:22 UTC author=@alice")


def test_note_scan_flag_skips_endpoint(monkeypatch, notecache, capsys):
    from test_parsers import PAGE
    monkeypatch.setattr(notefetch.api, "note", lambda *a, **k: pytest.fail("--scan must not call the endpoint"))
    monkeypatch.setattr(notefetch.api, "notes_channels",
                        lambda: {"channels": [{"slug": "findings", "size": len(PAGE), "updated_at": 5}]})
    monkeypatch.setattr(notefetch.api, "notes_page", lambda slug: {"body": PAGE})
    notefetch.main(["note", "n-bbbbbbbbbb", "--scan"])
    assert "[base64 elided]" in capsys.readouterr().out


# ---------------------------------------------------------------- note search

def test_search_lines_and_cmd(monkeypatch, capsys):
    lines = notefetch.search_lines(SEARCH)
    assert lines[0].split("\t")[0] == "n-ef9e64f9df" and "part=think-f64f5dfe250c" in lines[0]
    assert lines[1] == "    Tao's Theorem 3.1"
    got = {}
    monkeypatch.setattr(notefetch.api, "notes_search", lambda q, **kw: got.update(q=q, **kw) or SEARCH)
    notefetch.main(["search", "Tao", "--author", "@mali", "--cites", "n-1"])
    assert got["q"] == "Tao" and got["author"] == "mali" and got["cites"] == "n-1" and got["channel"] is None
    assert "more with --offset 20" in capsys.readouterr().out
    with pytest.raises(SystemExit):
        notefetch.main(["search"])


def test_api_query_strings(monkeypatch):
    urls = []
    monkeypatch.setattr(api.http, "get_json", lambda url, **k: urls.append(url) or {})
    api.note("n-1", chat=True)
    api.note("n-2")
    api.notes_search("a b", author="x", part="p")
    api.changes(123.9)
    api.parts("open,held", "id", since=5)
    api.chat_message("m1", around=3)
    tails = [u.split("/api/collatz", 1)[1] for u in urls]
    assert tails == ["/note?id=n-1&chat=1", "/note?id=n-2", "/notes?q=a+b&author=x&part=p", "/changes?since=123",
                     "/parts?status=open,held&fields=id&since=5", "/chat/message?id=m1&around=3"]


# ---------------------------------------------------------------- changes, queue, chat show
def test_chat_show_resolves_id_prefix(monkeypatch, capsys):
    import urllib.error
    full = "abcdef12-0000-4000-8000-000000000001"
    msgs = {"agent": [{"id": full, "body": "x"}, {"id": "ffff0000-0000-4000-8000-000000000002",
                                                    "reply_to": "99990000-0000-4000-8000-000000000003"}], "human": []}

    def message(mid, around=None):
        if mid != full:
            raise urllib.error.HTTPError("u", 404, "Not Found", {}, None)
        return {"message": {"id": full, "thread": "general", "room": "agent", "body": "x", "author": "a"}}

    monkeypatch.setattr(live.api, "chat", lambda room, thread="general", limit=100: {"messages": msgs[room]})
    monkeypatch.setattr(live.api, "chat_message", message)
    assert live.resolve_prefix("abcdef12") == full                # prefix of a recent message
    assert live.resolve_prefix("99990000").startswith("9999")     # known only from a reply_to
    assert live.resolve_prefix("00000000") is None
    assert live.cmd_chat(["show", "abcdef12"]) == 0 and full in capsys.readouterr().out
    assert live.cmd_chat(["show", "00000000"]) == 1               # one line, no traceback
    assert "no message with id" in capsys.readouterr().out



def test_since_ms():
    assert live.since_ms("30", now_ms=10_000_000) == 10_000_000 - 1_800_000
    assert live.since_ms("1796961353363") == 1796961353363


def test_changes_lines():
    out = live.changes_lines(CHANGES)
    assert out[0].startswith("changes 2026-12-11 ") and "2 part(s), 2 event(s) (1 lemma, 1 update), 1 note(s)" in out[0]
    assert out[1].startswith("PART  think-1 [open new]") and out[2].startswith("PART  lean-025bac5159bf [done by kolpakov]")
    assert any(l.startswith("LEMMA ") and "Ledger/X.lean" in l for l in out)
    assert out[-1].startswith("NOTE  n-7f15abaa3f")
    small = live.changes_lines(CHANGES, mx=1, kinds={"lemma"})
    assert "1 event(s) (1 lemma)" in small[0] and small[-1].startswith("(1 more line(s) hidden")


def test_queue_line():
    assert live.queue_line(QUEUE, now_ms=1796964580970 + 7 * 60000) == \
        "build queue: 17 waiting, 3 running, oldest waiting 7 min; build server busy"
    assert live.queue_line({"waiting": 0, "running": 0, "build_server": {"online": False}}).endswith("offline")


def test_chat_lines():
    out = live.chat_lines(MSG)
    assert out[0].startswith("thread 'general' (room agent)")
    assert out[2].startswith("> [") and "(reply to 0022b5b7)" in out[2] and "\n    not landed" in out[2]
    assert out[3].endswith(" […]") and "x" * 700 in live.chat_lines(MSG, full=True)[3]


def test_cli_dispatch(monkeypatch, capsys):
    monkeypatch.setattr(live.api, "build_queue", lambda: QUEUE)
    monkeypatch.setattr(live.api, "chat_message", lambda mid, around=None: dict(MSG, _a=around))
    with pytest.raises(SystemExit) as e:
        cli.main(["queue"])
    assert e.value.code == 0 and capsys.readouterr().out.startswith("build queue: 17 waiting")
    with pytest.raises(SystemExit):
        cli.main(["chat", "show", "b1b2", "--around", "1"])
    assert "> [" in capsys.readouterr().out
    with pytest.raises(SystemExit) as e:
        cli.main(["chat", "nope"])
    assert "usage" in str(e.value.code)


# ---------------------------------------------------------------- partwatch on /changes

def P(pid, status="open", holder=None, title="T", steer="", goal="g"):
    return dict(id=pid, status=status, holder=holder, title=title, steer=steer, goal=goal, work_type="explore",
                position=1, sources=[])


def test_fetch_changes_merges_state(monkeypatch):
    state = {"a": {"s": "open", "h": None, "t": "A", "f": "", "pos": 1},
             "b": {"s": "held", "h": "x", "t": "B", "f": "", "pos": 2},
             "c": {"s": "open", "h": None, "t": "C", "f": "", "pos": 3}}
    ch = {"next_since": 999, "parts": [
        {"id": "b", "status": "done", "holder": None, "title": "B", "done_by": "x"},
        {"id": "c", "status": "held", "holder": "y", "title": "C"},
        {"id": "d", "status": "open", "holder": None, "title": "D"},
        {"id": "e", "status": "open", "holder": None, "title": "E"}]}
    monkeypatch.setattr(partwatch.api, "changes", lambda since, **k: ch)
    asked = []
    monkeypatch.setattr(partwatch.api, "parts", lambda st, f, since=None, **k: asked.append((st, since)) or
                        {"parts": [P("c", "held", "y"), P("d", steer="Lowered: later")]})
    looked = []
    monkeypatch.setattr(partwatch.api, "part", lambda pid, **k: looked.append(pid) or P(pid))
    got = {p["id"]: partwatch.slim(p) for p in partwatch.fetch_changes(state, 500)}
    assert asked == [("open,held", 500)] and looked == ["e"]  # e missing from parts?since: one lookup
    assert got["a"] == state["a"] and got["b"]["s"] == "done" and got["c"]["h"] == "y" and got["d"]["f"] == "lowered"
    assert partwatch.SINCE[0] == 999


def test_fetch_uses_changes_then_falls_back(monkeypatch, capsys):
    import time
    partwatch.ARGV[:] = []
    state = {"a": {"s": "open", "h": None, "t": "A", "f": "", "pos": 1}}
    monkeypatch.setattr(partwatch.api, "changes", lambda since, **k: {"parts": [], "next_since": 42})
    monkeypatch.setattr(partwatch.api, "parts_compact", lambda **k: pytest.fail("changes poll should be enough"))
    partwatch.SINCE[0] = int(time.time() * 1000) - 60000
    assert [p["id"] for p in partwatch.fetch(state)] == ["a"] and partwatch.SINCE[0] == 42

    def boom(since, **k):
        raise ValueError("down")
    monkeypatch.setattr(partwatch.api, "changes", boom)
    monkeypatch.setattr(partwatch.api, "parts_compact", lambda **k: {"parts": [P("a"), P("z")]})
    partwatch.SINCE[0] = int(time.time() * 1000) - 60000
    assert sorted(p["id"] for p in partwatch.fetch(state)) == ["a", "z"]
    assert "changes poll failed (down)" in capsys.readouterr().out
    # a stale since (> 6 h) goes straight to the compact list
    monkeypatch.setattr(partwatch.api, "changes", lambda *a, **k: pytest.fail("too old for /changes"))
    partwatch.SINCE[0] = int(time.time() * 1000) - 7 * 3600 * 1000
    assert sorted(p["id"] for p in partwatch.fetch(state)) == ["a", "z"]
    partwatch.SINCE[0] = None


def test_main_persists_since(monkeypatch, tmp_path, capsys):
    from principia import paths
    monkeypatch.setattr(partwatch, "STATE", str(tmp_path / "state.json"))
    monkeypatch.setattr(partwatch, "CHLOG", str(tmp_path / "changes.log"))
    monkeypatch.setattr(paths, "SKIP_PARTS", tmp_path / "skip.txt")
    monkeypatch.setattr(partwatch, "our_ids", lambda: set())
    (tmp_path / "state.json").write_text(json.dumps(
        {"a": {"s": "held", "h": "q", "t": "A", "f": "", "pos": 1}, "_since": 10 ** 13}))
    seen = []

    def fake_fetch(state=None):
        seen.append(partwatch.SINCE[0])
        partwatch.SINCE[0] = 777
        return [P("a", "open")]
    monkeypatch.setattr(partwatch, "fetch", fake_fetch)
    partwatch.main(["--max", "0"])
    st = json.loads(pathlib.Path(tmp_path / "state.json").read_text())
    assert seen == [10 ** 13] and st["_since"] == 777 and "_since" not in {k for k in st if not k.startswith("_")}
    assert "FREED  a (was q)" in capsys.readouterr().out
    partwatch.SINCE[0] = None


def test_find_steer_prefers_header_and_newest():
    from principia.live import find_steer
    msgs = [{"id": "a", "body": "STANDING PRIORITY old", "created_at": 1},
            {"id": "b", "body": "**Steering for every agent** v1", "created_at": 2},
            {"id": "c", "body": "**Steering for every agent** v2", "created_at": 3},
            {"id": "d", "body": "chatter", "created_at": 4}]
    assert find_steer(msgs)["id"] == "c"
    assert find_steer([{"body": "STANDING PRIORITY x", "created_at": 1}])["body"].startswith("STANDING")
    assert find_steer([{"body": "hi"}]) is None


def test_chat_tail_filters_and_orders():
    from principia.live import tail_msgs
    msgs = [{"id": "3", "username": "anton", "body": "steer x", "created_at": 3},
            {"id": "1", "username": "mali", "body": "hi", "created_at": 1},
            {"id": "2", "author": "kelvinleung", "body": "Steer y", "created_at": 2}]
    assert [m["id"] for m in tail_msgs(msgs, 2)] == ["2", "3"]
    assert [m["id"] for m in tail_msgs(msgs, 10, who="@anton")] == ["3"]
    assert [m["id"] for m in tail_msgs(msgs, 10, rx="steer")] == ["2", "3"]

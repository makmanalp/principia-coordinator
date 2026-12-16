import json

from principia import notefetch, pj, stale

PAGE = """# Findings

## First note

<a id="n-aaaaaaaaaa"></a>*2026-12-11 02:22 UTC · @alice via Claude Code · Opus 5.5*

Body of the first note.

### a subheading inside the note

more text

## Second note

<a id="n-bbbbbbbbbb"></a>*2026-12-11 03:00 UTC · @bob via Codex · Astra*

Archive:

```base64
""" + ("QUFB" * 150 + "\n") * 2 + """```

end of second
"""


def test_pj_section_spans_subheadings():
    t = pj.section(PAGE, "n-aaaaaaaaaa")
    assert t.lstrip().startswith("## First note")
    assert "### a subheading inside the note" in t and "more text" in t
    assert "Second note" not in t


def test_pj_section_missing():
    assert pj.section(PAGE, "n-cccccccccc") is None


def test_pj_note_elides_base64(tmp_path, capsys):
    f = tmp_path / "page.json"
    f.write_text(json.dumps([{"type": "text", "text": json.dumps({"body": PAGE, "channel": "findings"})}]))
    pj.cmd_note(str(f), "n-bbbbbbbbbb")
    out = capsys.readouterr().out
    assert "[base64 elided]" in out and "QUFBQUFB" not in out and "end of second" in out


def test_pj_part_status_flags():
    d = {"part": {"status": "open", "steer": "Lowered: not now", "goal": "please claim it", "kind": "lean"}}
    assert pj.part_status(d) == "STATUS: OPEN LOWERED/RESERVED kind=lean"
    d = {"part": {"status": "held", "holder": "bob", "kind": "think"}}
    assert pj.part_status(d).startswith("STATUS: HELD by bob")


def test_notefetch_section_split_and_header(capsys):
    t = notefetch.section(PAGE, "n-bbbbbbbbbb")
    assert t.startswith("## Second note") and "First note" not in t
    assert notefetch.print_note("n-aaaaaaaaaa", "findings", PAGE, full=False)
    head = capsys.readouterr().out.splitlines()[0]
    assert head == "[n-aaaaaaaaaa] channel=findings time=2026-12-11 02:22 UTC author=@alice via Claude Code · Opus 5.5"


def test_notefetch_page_key_and_scan_order():
    chs = [{"slug": "findings", "updated_at": 5, "size": 10}, {"slug": "findings--p2", "updated_at": 5, "size": 9},
           {"slug": "findings--p1", "updated_at": 5, "size": 8}, {"slug": "other", "updated_at": 9, "size": 1}]
    assert notefetch.page_key(chs[1]) == [9] and notefetch.page_key(chs[0]) == [5, 10]
    assert [c["slug"] for c in notefetch.scan_order(chs)] == ["other", "findings", "findings--p2", "findings--p1"]


def test_notefetch_opt():
    a = ["n-x", "--channel", "find", "--full"]
    assert notefetch.opt(a, "--channel") == "find" and notefetch.opt(a, "--full", flag=True) is True and a == ["n-x"]


def test_stale_etime():
    assert stale.etime_min("05:37") == 5 + 37 / 60
    assert stale.etime_min("01:02:03") == 62 + 3 / 60
    assert stale.etime_min("2-00:10:00") == 2 * 1440 + 10


def test_stale_is_stuck():
    assert stale.is_stuck("python3 -I tools/waitland.py --check abc", 123)
    assert stale.is_stuck("python3 -I principia.py wait --check abc", 123)
    assert stale.is_stuck("python3 -I /r/tools/partwatch.py --every 2", 1)
    assert stale.is_stuck("python3 -I /r/principia.py parts watch --every 2", 1)
    assert not stale.is_stuck("python3 -I /r/principia.py parts watch --every 2", 4242)  # has a live parent
    assert stale.is_stuck("bash -c until ! pgrep x; do sleep 60; done principia-collatz", 5)
    assert not stale.is_stuck("vim notes.md", 5)


def test_staleness_line():
    from principia import notefetch
    seen = {}

    def fake(q, since=None, limit=None, timeout=None):
        seen["since"] = since
        return {"notes": [{"id": "n-1"}, {"id": "n-2"}]}

    line = notefetch.staleness_line("2026-12-16 06:01", fetch=fake)
    assert line == "index current to 2026-12-16 06:01 UTC; 2 newer notes on the server"
    assert seen["since"] > 1.7e12

    def boom(*a, **k):
        raise OSError("down")

    assert notefetch.staleness_line("2026-12-16 06:01", fetch=boom).endswith("server not checked")
    assert "no cached notes" in notefetch.staleness_line(None, cache="/nonexistent")

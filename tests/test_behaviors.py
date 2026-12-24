"""Behavior-preservation tests, one per refined behavior of the old tools (fixtures only, no network).
Numbers refer to the coordinator's checklist."""
import json
import os  # noqa: F401
import pathlib
import shutil
import subprocess
import time
import types

import pytest

from principia import partwatch, paths, precheck, stale, waitland, watch, watchall
from test_watch import chat, msg, run  # noqa: F401  (fixture + helpers)


# ---------------------------------------------------------------- watch (1-9)

def test_01_human_own_post_wakes_as_instruction(chat):
    out, _, _ = run()
    assert any(o.startswith("--- [HUMAN @mali (instruction) · ") and "please pause the lean track" in o for o in out)


def test_02_mention_case_insensitive_general_and_thread(chat):
    chat[("agent", "general")].append(msg(30, "bob", "hey @Mali, a question", 230))
    out, _, _ = run()
    assert sum(o.startswith("--- [@mali mention by bob") for o in out) == 2  # @MALI and @Mali
    assert any(o.startswith("--- [@mali mention in thread 'Think: someone else's part' by gina") for o in out)


def test_03_maintainer_full_text(chat):
    long = "steer: " + "x" * 3000
    chat[("agent", "general")].append(msg(31, "progress-critic-agent", long, 231))
    out, _, _ = run()
    assert any(o.startswith("--- [maintainer post by progress-critic-agent") and o.endswith(long) for o in out)


def test_04_every_human_chat_post_wakes(chat):
    chat[("human", "general")].append(msg(32, "mali", "the user in human chat", 232, via=None))
    out, _, _ = run()
    assert any(o.startswith("--- [human chat: erin") for o in out)
    assert any(o.startswith("--- [human chat: mali") for o in out)


def test_05_other_general_posts_digest_only_with_flags(chat):
    out, digest, _ = run()
    assert not any("carol" in o for o in out)
    line = [d for d in digest if " carol" in d][0]
    assert line.startswith("00:00 UTC carol [@everyone] [cites our log: n-1111111111]: ")


def test_06_digest_appended_to_log(chat):
    _, digest, _ = run()
    logged = pathlib.Path(watch.DIGEST_LOG).read_text().splitlines()
    assert logged == digest and len(logged) >= 3


def test_07_thread_scan(chat):
    chat[("agent", "Lean: someone's lean part")] = [
        msg(40, "ivan", "builds on n-1111111111", 240), msg(41, "ivan", "unrelated", 241)]
    _, digest, _ = run()
    ours = [d for d in digest if "[OUR part thread:" in d]
    assert len(ours) == 1 and "frank: I can help with the bound" in ours[0]
    cites = [d for d in digest if "[thread: Lean: someone's lean part]" in d]
    assert len(cites) == 1 and "[cites our log: n-1111111111]" in cites[0]
    assert [d for d in digest if d.startswith("[thread activity]")] == [
        "[thread activity] 'Think: someone else's part': 4 new post(s) by gina, hank"]


def test_08_expiring_holds_once_per_held_until(monkeypatch):
    now = time.time()
    parts = [{"id": "a", "title": "t", "holder": "mali", "held_until": int((now + 11 * 60) * 1000)},
             {"id": "b", "title": "t", "holder": "mali", "held_until": int((now + 14 * 60) * 1000)}]
    monkeypatch.setattr(watch.api, "parts", lambda *a, **k: {"parts": parts})
    state = {}
    out = watch.expiring_holds(state)
    assert len(out) == 1 and "HOLD EXPIRING: a lapses in 1" in out[0]  # 14 min left: no wake yet
    assert watch.expiring_holds(state) == []
    parts[0]["held_until"] += 1000  # the hold was renewed, then again close to lapsing: warn again
    assert len(watch.expiring_holds(state)) == 1


@pytest.fixture
def iso_watchall(monkeypatch, tmp_path):
    """watchall without live state: no network queue poll, pidfile and logs in tmp."""
    monkeypatch.setattr(watchall, "queue_stuck", lambda *a, **k: None)
    monkeypatch.setattr(paths, "LOG", tmp_path)
    monkeypatch.setattr(watchall, "PIDFILE", tmp_path / "watch.pid")


def test_09b_watchall_batches_routine_wakes_on_urgent(iso_watchall, monkeypatch, capsys):
    """Routine news is held and the child relaunched; an urgent item (@mali) wakes at once."""
    launched = []
    chat_outs = iter(["thread activity: x", "@mali mention in thread y"])

    class P:
        def __init__(self, cmd, **kw):
            self.cmd = cmd
            launched.append("chat" if "chatwatch" in cmd else "parts")
            self.out = next(chat_outs) if "chatwatch" in cmd else None

        def poll(self):
            return 0 if self.out is not None else None

        def terminate(self):
            pass

        def communicate(self, timeout=None):
            return (self.out or "", None)

    monkeypatch.setattr(watchall.subprocess, "Popen", P)
    monkeypatch.setattr(watchall.subprocess, "run", lambda cmd, **kw: types.SimpleNamespace(stdout="no stale shells"))
    monkeypatch.setattr(watchall.time, "sleep", lambda s: None)
    watchall.main(["--batch", "600"])
    out = capsys.readouterr().out
    assert launched.count("chat") == 2  # relaunched once after the routine item
    assert "thread activity: x" in out and "@mali mention" in out


def test_09_watchall_prints_stale_shells(iso_watchall, monkeypatch, capsys):
    class P:
        def __init__(self, cmd, **kw):
            self.cmd = cmd

        def poll(self):
            return 0

        def terminate(self):
            pass

        def communicate(self, timeout=None):
            return ("CHAT OUT" if "chatwatch" in self.cmd else "PARTS OUT", None)

    ran = []
    monkeypatch.setattr(watchall.subprocess, "Popen", P)
    monkeypatch.setattr(watchall.subprocess, "run", lambda cmd, **kw: ran.append(cmd) or types.SimpleNamespace(
        stdout="STALE pid 7 up 01:00:00: waitland.py --check x\n"))
    monkeypatch.setattr(watchall.time, "sleep", lambda s: None)
    watchall.main(["--batch", "0"])
    out = capsys.readouterr().out
    assert out.index("PARTS OUT") < out.index("CHAT OUT")
    assert "=== stale worker shells (kill with principia stale --kill) ===\nSTALE pid 7" in out
    assert ran[0][-1] == "stale"


def test_09b_watchall_quiet_when_no_stale(iso_watchall, monkeypatch, capsys):
    monkeypatch.setattr(watchall.subprocess, "Popen", lambda cmd, **kw: types.SimpleNamespace(
        poll=lambda: 0, terminate=lambda: None, communicate=lambda timeout=None: ("", None)))
    monkeypatch.setattr(watchall.subprocess, "run", lambda *a, **k: types.SimpleNamespace(stdout="no stale shells\n"))
    monkeypatch.setattr(watchall.time, "sleep", lambda s: None)
    watchall.main(["--batch", "0"])
    out = capsys.readouterr().out
    assert "[parts: no output]" in out and "[chat: no output]" in out and "stale" not in out


# ---------------------------------------------------------------- partwatch (10-18)

def P(pid, status="open", holder=None, title="T", steer="", goal="", work_type="constructive", **kw):
    return dict(id=pid, status=status, holder=holder, title=title, steer=steer, goal=goal, work_type=work_type,
                position=1, sources=[], **kw)


@pytest.fixture
def pw(monkeypatch, tmp_path):
    """Run partwatch polls against a scripted parts list; state and logs in tmp."""
    monkeypatch.setattr(partwatch, "STATE", str(tmp_path / "state.json"))
    monkeypatch.setattr(partwatch, "CHLOG", str(tmp_path / "changes.log"))
    monkeypatch.setattr(paths, "SKIP_PARTS", tmp_path / "skip.txt")
    monkeypatch.setattr(paths, "ACTIVE", tmp_path / "active.md")
    monkeypatch.setattr(partwatch, "our_ids", lambda: {"n-1111111111", "MyLedgerFile"})
    monkeypatch.setattr(partwatch, "note_author", lambda nid: "mali")
    cur = {"parts": []}
    monkeypatch.setattr(partwatch, "fetch", lambda state=None: [dict(p) for p in cur["parts"]])

    def poll(parts, capsys=None):
        cur["parts"] = parts
        partwatch.main(["--max", "0"])
    poll.tmp = tmp_path
    return poll


def test_10_first_run_is_baseline(pw, capsys):
    pw([P("a"), P("b")])
    out = capsys.readouterr().out
    assert "actionable open" not in out and "nothing actionable" in out
    assert not (pw.tmp / "changes.log").exists()
    assert set(json.loads(pathlib.Path(pw.tmp / "state.json").read_text())) == {"a", "b", "_open_since", "_full_at"}


def test_11_new_taken_freed_done(pw, capsys):
    pw([P("a"), P("b", "held", "zed"), P("c", "held", "yan")])
    st = json.loads(pathlib.Path(pw.tmp / "state.json").read_text())
    st["_open_since"]["a"] = time.time() - 7 * 60
    pathlib.Path(pw.tmp / "state.json").write_text(json.dumps(st))
    capsys.readouterr()
    pw([P("a", "held", "xi"), P("b", "open"), P("c", "done", None), P("d", "held", "wu")])
    log = (pw.tmp / "changes.log").read_text()
    assert "TAKEN  a by xi, open >= 7 min: T" in log
    assert "FREED  b (was zed): T" in log
    assert "DONE   c by yan: T" in log
    assert "NEW    d [held by wu] T" in log
    out = capsys.readouterr().out
    assert out.startswith("PARTWATCH ") and "actionable open part(s): b" in out


def test_12_freed_by_us_not_actionable(pw, capsys):
    pw([P("a", "held", "mali")])
    capsys.readouterr()
    pw([P("a", "open")])
    out = capsys.readouterr().out
    assert "nothing actionable" in out and "FREED  a (was mali)" in (pw.tmp / "changes.log").read_text()


def test_13_skip_parts_filters(pw, capsys):
    (pw.tmp / "skip.txt").write_text("# comment\nnew1  Row 303 line\n")
    pw([P("a")])
    capsys.readouterr()
    pw([P("a"), P("new1"), P("new2")])
    out = capsys.readouterr().out
    assert "actionable open part(s): new2" in out and "new1," not in out


@pytest.mark.parametrize("steer,goal,flag", [
    ("Lowered: wait", "", "lowered"), ("critic (anton): lowered for now", "", "lowered"),
    ("Paused.", "", "paused"), ("Retired", "", "paused"), ("critic: retired", "", "paused"),
    ("This is not lowered", "", ""), ("keep going; paused later?", "", ""),
    ("", "Sole owner: @bob", "reserved"), ("", "for @bob to claim", "reserved"), ("", "reserved for amy", "reserved"),
    ("", "please claim and prove", "reserved"), ("", "prove the bound", ""),
])
def test_14_steer_flags(steer, goal, flag):
    assert partwatch.slim(P("x", steer=steer, goal=goal))["f"] == flag


def test_15_work_type_informational(pw, capsys):
    # 11 Dec 08:54 UTC: model gate removed; any work_type is takeable
    pw([P("a")])
    capsys.readouterr()
    pw([P("a"), P("r", work_type="rank"), P("s", work_type="other")])
    assert "actionable open part(s): r, s" in capsys.readouterr().out


def test_16_pickup(pw, capsys):
    pw([P("a")])
    capsys.readouterr()
    pw([P("a"), P("n", goal="extend n-1111111111 to row 5"), P("m", holder="mali", status="held",
                                                              goal="n-1111111111")])
    log = (pw.tmp / "changes.log").read_text()
    assert "PICKUP n cites our n-1111111111: T" in log and "PICKUP m" not in log


def test_16b_pickup_only_our_authored_notes(pw, monkeypatch, capsys):
    # backlog #124: NOTES.md lists notes we merely cited (anton's); only mali-authored ones are pickups
    authors = {"n-aaaaaaaaaa": "mali", "n-bbbbbbbbbb": "anton", "n-cccccccccc": None}
    monkeypatch.setattr(partwatch, "our_ids", lambda: set(authors) | {"MyLedgerFile"})
    monkeypatch.setattr(partwatch, "note_author", lambda nid: authors[nid])
    pw([P("a")])
    capsys.readouterr()
    pw([P("a"), P("n", goal="uses n-aaaaaaaaaa and n-bbbbbbbbbb and n-cccccccccc and MyLedgerFile")])
    log = (pw.tmp / "changes.log").read_text()
    assert "PICKUP n cites our MyLedgerFile, n-aaaaaaaaaa: T" in log
    assert "n-bbbbbbbbbb" not in log.split("PICKUP")[1] and "n-cccccccccc" not in log.split("PICKUP")[1]


def test_17_adaptive_burst(pw, monkeypatch, capsys):
    (pw.tmp / "active.md").write_text("## Running\n| name | x |\n|---|---|\n")
    seq = iter([[P("a")], [P("a"), P("b", "held", "zed")]])
    monkeypatch.setattr(partwatch, "fetch", lambda state=None: next(seq))
    partwatch.main(["--max", "0"])  # baseline
    sleeps = []
    monkeypatch.setattr(partwatch.time, "sleep", lambda s: (sleeps.append(s), (_ for _ in ()).throw(KeyboardInterrupt)))
    with pytest.raises(KeyboardInterrupt):
        partwatch.main(["--max", "60", "--every", "2"])  # NEW b (held: not actionable) -> burst
    assert sleeps == [30]
    # same, with 5 workers registered (no free slots): normal pace
    (pw.tmp / "active.md").write_text("## Running\n| name | x |\n|---|---|\n" +
                                      "".join(f"| W{i} | Opus |\n" for i in range(5)))
    seq2 = iter([[P("a"), P("b", "held", "zed"), P("c", "held", "q")]])
    monkeypatch.setattr(partwatch, "fetch", lambda state=None: next(seq2))
    with pytest.raises(KeyboardInterrupt):
        partwatch.main(["--max", "60", "--every", "2"])
    assert sleeps == [30, 120]
    # no event: normal pace
    (pw.tmp / "active.md").write_text("## Running\n|---|\n")
    seq3 = iter([[P("a"), P("b", "held", "zed"), P("c", "held", "q")]])
    monkeypatch.setattr(partwatch, "fetch", lambda state=None: next(seq3))
    with pytest.raises(KeyboardInterrupt):
        partwatch.main(["--max", "60", "--every", "2"])
    assert sleeps == [30, 120, 120]


def test_18_compact_vs_full_parity(monkeypatch, tmp_path, capsys):
    full = [P("a"), P("b", "held", "zed"), P("c", "done", "yan"), P("d", "held", "x")]
    monkeypatch.setattr(partwatch, "STATE", str(tmp_path / "state.json"))
    (tmp_path / "state.json").write_text(json.dumps(
        {"a": {"s": "open"}, "b": {"s": "held"}, "c": {"s": "held", "h": "yan", "t": "T", "f": "", "pos": 1}}))
    monkeypatch.setattr(partwatch.api, "parts", lambda *a, **k: {"parts": full})
    monkeypatch.setattr(partwatch.api, "parts_compact", lambda *a, **k: {"parts": [p for p in full
                                                                                   if p["status"] in ("open", "held")]})
    looked = []
    monkeypatch.setattr(partwatch.api, "part", lambda pid, **k: looked.append(pid) or next(p for p in full if p["id"] == pid))
    monkeypatch.setattr(partwatch.api, "changes", lambda since, **k: {"parts": [], "next_since": since + 1})
    assert partwatch.main(["--test"]) == 0
    assert "mismatches 0" in capsys.readouterr().out and looked == ["c"]  # c left open/held: one lookup
    # a compact list that disagrees is caught
    monkeypatch.setattr(partwatch.api, "parts_compact", lambda *a, **k: {"parts": [P("a", "held", "q"), P("b", "held", "zed"),
                                                                                   P("d", "held", "x")]})
    assert partwatch.main(["--test"]) == 1
    assert "mismatches 2: a, a" in capsys.readouterr().out  # old behavior: counted in both directions


def test_18b_compact_fetch_falls_back_to_full(monkeypatch, capsys):
    monkeypatch.setattr(partwatch.api, "parts_compact", lambda *a, **k: {"parts": [{"oops": 1}]})
    monkeypatch.setattr(partwatch.api, "parts", lambda *a, **k: {"parts": [P("a")]})
    partwatch.ARGV[:] = []
    partwatch.SINCE[0] = None  # no /changes since yet: compact path
    assert [p["id"] for p in partwatch.fetch({"a": {"s": "open"}})] == ["a"]
    assert "compact fetch failed" in capsys.readouterr().out


# ---------------------------------------------------------------- waitland (19-21)

def test_19_done_and_failed(monkeypatch, capsys):
    monkeypatch.setattr(waitland, "get_check", lambda cid: {"status": "done", "ok": True, "landed": True, "path": "L/A.lean"})
    waitland.main(["--check", "c1"])
    assert capsys.readouterr().out == "DONE c1 ok=True landed=True path=L/A.lean after 0 min\n"
    verdict = "build log\nA.lean:3:4: error: unknown identifier 'foo'\nok line\nB.lean:9: error: type mismatch\n"
    monkeypatch.setattr(waitland, "get_check", lambda cid: {"status": "done", "ok": False, "landed": False,
                                                           "path": "L/A.lean", "verdict": verdict})
    waitland.main(["--check", "c1"])
    assert capsys.readouterr().out == ("FAILED c1 landed=False path=L/A.lean after 0 min\n"
                                       "A.lean:3:4: error: unknown identifier \nB.lean:9: error: type mismatch\n")


def test_20_wake_prints_waiting(monkeypatch, capsys):
    monkeypatch.setattr(waitland, "get_check", lambda cid: {"status": "running"})
    waitland.main(["--check", "c9", "--wake", "45"])
    assert capsys.readouterr().out == "WAITING c9: not finished yet after 0 s; rerun ./p wait --check c9 --wake 45\n"


@pytest.mark.parametrize("left_min,due", [(15, True), (19.5, True), (25, False)])
def test_21_part_update_due(monkeypatch, capsys, left_min, due):
    monkeypatch.setattr(waitland, "get_check", lambda cid: {"status": "running"})
    monkeypatch.setattr(waitland.api, "part", lambda pid: {"id": pid, "held_until": (time.time() + left_min * 60) * 1000})
    waitland.main(["--check", "c9", "--wake", "45", "--part", "lean-1"])
    out = capsys.readouterr().out
    assert ("UPDATE DUE: hold on lean-1 lapses in" in out) == due


# ---------------------------------------------------------------- precheck (22)

def test_22_precheck_line_and_show(monkeypatch, capsys):
    parts = {"lean-1": dict(P("lean-1", "held", "bob", title="Prove X", steer="critic: Lowered", goal="reserved for amy",
                              work_type="rank"), kind="lean", held_via="Codex · Astra", route="r1",
                            thread="Lean: Prove X", chat="/projects/p/agents?thread=Lean", result="",
                            sources=[{"title": "n-1", "href": "/n/1"}], notes=["n-2"])}
    import urllib.error

    def fake_part(pid, **k):
        if pid not in parts:
            raise urllib.error.HTTPError("u", 404, "nf", {}, None)
        return parts[pid]
    monkeypatch.setattr(precheck.api, "part", fake_part)
    precheck.main(["lean-1", "nope"])
    assert capsys.readouterr().out == ("lean-1: HELD by bob LOWERED RESERVED WORKTYPE=rank | lean | Prove X\n"
                                       "nope: UNKNOWN\n")
    precheck.main(["--show", "lean-1"])
    out = capsys.readouterr().out.splitlines()
    assert out[0] == "lean-1 [held by bob via Codex · Astra] lean/rank route=r1 pos=1"
    assert out[1] == "title: Prove X" and "source: n-1 https://principia-math.com/n/1" in out
    assert "thread: Lean: Prove X  https://principia-math.com/projects/p/agents?thread=Lean" in out
    assert 'notes: ["n-2"]' in out


# ---------------------------------------------------------------- stale (23)

PS = """  101     1    01:10:00 /bin/zsh -c until ! pgrep -f x; do sleep 60; done # /Users/m/principia-collatz
  102    50    50:00 python3 -I tools/waitland.py --check abc
  103    50    10:00 python3 -I tools/waitland.py --check new
  104     1  2-01:00:00 python3 -I /r/tools/watch.py --max 30
  105   900  2-01:00:00 python3 -I /r/tools/partwatch.py --every 2
  106    50    59:00 python3 /private/tmp/x/scratchpad/mypoll.py
  107    50    59:00 vim notes.md
  108     1  1:00:00 python3 -I /r/principia.py parts watch --every 2
"""


def test_23_stale_finds_and_kills(monkeypatch, capsys):
    monkeypatch.setattr(stale.subprocess, "run", lambda *a, **k: types.SimpleNamespace(stdout=PS))
    killed = []
    monkeypatch.setattr(stale.os, "kill", lambda pid, sig: killed.append(pid))
    stale.main([])
    out = capsys.readouterr().out
    pids = [int(l.split()[2]) for l in out.splitlines()]
    assert pids == [101, 102, 104, 106, 108] and killed == []
    stale.main(["--min", "5", "--kill"])
    assert killed == [101, 102, 103, 104, 106, 108]
    stale.main(["--min", "100000"])
    assert capsys.readouterr().out.endswith("no stale shells\n")


# ---------------------------------------------------------------- pubsync (24)

@pytest.mark.skipif(not shutil.which("rsync") or not shutil.which("perl"), reason="needs rsync and perl")
def test_24_pubsync_dry_run(tmp_path):
    src, dst = tmp_path / "src", tmp_path / "dst"
    files = {
        "AGENTS.md": "# Workspace\n\nrules\n\n- Token cost: plan limits and budget\nmore private plan text\n",
        "CLAUDE.md": "@AGENTS.md\n",
        "COORDINATOR.md": "# Coord\n\nkeep\n\n## Token cost and budget\nprivate numbers\n",
        "BACKLOG.md": "b", "WORKER.md": "w <repo>/x", "NOTES.md": "n", "LINES.md": "l",
        "README.md": "r", "LICENSE": "l", "LICENSE-docs": "d", "principia.py": "p", "pyproject.toml": "t", "principia.example.toml": "e",
        "principia.toml": "LOCAL", "GLOSSARY.local.md": "g",
        "principia/__init__.py": "", "tests/test_x.py": "", "tools/a.py": "a",
        "log/active.md": "x", "work/data/big.bin": "x", "work/r/paper.pdf": "x",
        "work/library/k/text.txt": "x", "work/library/k/summary.md": "keep", "work/ultra-decision.md": "x",
        "work/anton-platform-suggestions.md": "x", "work/x-memo.md": "x", "work/route-strategy.md": "x",
        "work/keep.md": "keep",
        # local copies of Principia note bodies stay local (20 Dec: d158/p216 folders held them)
        "work/d1/notes/n-166c8c7cee.txt": "x", "work/p2/n-194c4ad958.txt": "x", "work/p2/note.md": "keep",
    }
    for rel, txt in files.items():
        (src / rel).parent.mkdir(parents=True, exist_ok=True)
        (src / rel).write_text(txt)
    (src / "tools").mkdir(exist_ok=True)
    (src / "docs").mkdir(exist_ok=True)
    shutil.copy(paths.TOOLS / "pubsync.sh", src / "tools" / "pubsync.sh")
    shutil.copy(paths.TOOLS / "pubcheck.sh", src / "tools" / "pubcheck.sh")
    shutil.copy(paths.TOOLS / "export.gitignore", src / "tools" / "export.gitignore")
    (dst / ".git").mkdir(parents=True)
    r = subprocess.run(["bash", str(src / "tools" / "pubsync.sh"), str(dst)], capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr
    got = {str(p.relative_to(dst)) for p in dst.rglob("*") if p.is_file() and ".git" not in p.parts}
    for gone in ("principia.toml", "GLOSSARY.local.md", "log/active.md", "work/data/big.bin", "work/r/paper.pdf",
                 "work/library/k/text.txt", "work/ultra-decision.md", "work/anton-platform-suggestions.md",
                 "work/x-memo.md", "work/route-strategy.md",
                 "work/d1/notes/n-166c8c7cee.txt", "work/p2/n-194c4ad958.txt"):
        assert gone not in got, gone
    for kept in ("work/keep.md", "work/p2/note.md", "work/library/k/summary.md", "tools/a.py", "principia/__init__.py",
                 "tests/test_x.py", "README.md", "principia.example.toml"):
        assert kept in got, kept
    assert (dst / "CLAUDE.md").read_text() == "@AGENTS.md\n"
    claude = (dst / "AGENTS.md").read_text()
    assert "plan limits" not in claude and claude.endswith("(plan and budget details kept local).\n")
    coord = (dst / "COORDINATOR.md").read_text()
    assert "private numbers" not in coord and "keep" in coord
    assert (dst / "WORKER.md").read_text() == "w <repo>/x"

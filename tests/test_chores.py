"""`./p chores`: order, selection, resume, gates, network retries, disk refusal, dry-run, state file, summary.

Every step is a stub subprocess (python -c) whose behaviour is read from `modes` at command-build time; nothing real runs.
"""

from __future__ import annotations

import io
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

import pytest

from principia import chores, guard


class Rig:
    def __init__(self, tmp: Path, monkeypatch: pytest.MonkeyPatch) -> None:
        self.dir = tmp / "chores"
        self.root = tmp / "root"
        self.root.mkdir()
        self.order = tmp / "order.txt"
        self.modes: dict[str, str] = {}
        self.out: list[str] = []
        self.sleeps: list[float] = []
        monkeypatch.setenv("PRINCIPIA_CHORES_DIR", str(self.dir))
        monkeypatch.setattr(guard, "free_gb", lambda p: 50.0)
        self.steps = {n: self._step(n) for n in chores.STEP_NAMES}

    def _step(self, name: str) -> chores.Step:
        def cmds(ctx: chores.Ctx) -> list[list[str]]:
            mode = self.modes.get(name, "ok")
            script = (
                "import sys; open(sys.argv[1],'a').write(sys.argv[2]+'\\n');"
                "m=sys.argv[3]\n"
                "if m=='net': print('urllib.error.URLError: <urlopen error timed out>'); sys.exit(1)\n"
                "if m=='fail': print('boom'); sys.exit(1)\n"
                "if m=='partial': print('stopped early: rate limit')\n"
                "if m=='count': print('fetched 7 page(s); 9 cached, 100 note ids indexed')\n"
            )
            extra = [f"x{a}" for a in ctx.extra(name)]
            return [[sys.executable, "-c", script, str(self.order), name, mode, *extra]]

        parse = {"notes": chores.parse_notes}.get(name, lambda out: {})
        part = chores.partial_github if name == "github" else (lambda out: None)
        return chores.Step(
            name,
            name,
            cmds,
            parse,
            part,
            needs={"eval": ("index",), "publish": ("index", "eval")}.get(name, ()),
            skip_if=chores._site_skip if name == "site" else (lambda ctx: None),
            retry_network=name != "eval",
        )

    def run(self, *argv: str) -> chores.Result:
        opts = chores.build_parser().parse_args(list(argv))
        opts.argv = list(argv)
        return chores.run_chores(
            opts,
            steps=self.steps,
            root=self.root,
            sleep=self.sleeps.append,
            say=self.out.append,
        )

    def ran(self) -> list[str]:
        return self.order.read_text().split() if self.order.exists() else []

    def state(self) -> dict[str, Any]:
        return json.loads((self.dir / "state.json").read_text())


@pytest.fixture
def rig(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Rig:
    return Rig(tmp_path, monkeypatch)


def test_order_and_summary(rig: Rig) -> None:
    rig.modes["notes"] = "count"
    r = rig.run()
    assert r.code == 0
    assert rig.ran() == list(chores.STEP_NAMES)
    assert any(
        line.startswith("notes ok") and "7 new pages" in line for line in rig.out
    )
    summ = (rig.dir / r.run_id / "SUMMARY.md").read_text()
    assert (
        "Agent steps left:" in summ and "publish the knowledge graph artifact" in summ
    )
    assert (rig.dir / r.run_id / "notes.log").is_file()
    st = rig.state()
    assert set(st["last_ok"]) == set(chores.STEP_NAMES)


def test_only_skip_from(rig: Rig) -> None:
    rig.run("--only", "notes,papers")
    assert rig.ran() == ["notes", "papers"]
    rig.order.unlink()
    rig.run("--skip", "index,eval,publish,site,graph,prior,pack")
    assert rig.ran() == ["notes", "papers", "library", "github"]
    rig.order.unlink()
    rig.run("--from", "site")
    assert rig.ran() == ["site", "graph", "prior", "pack"]
    with pytest.raises(SystemExit):
        rig.run("--only", "nope")


def test_failure_stops_and_resume_restarts_there(rig: Rig) -> None:
    rig.modes["library"] = "fail"
    r = rig.run()
    assert r.code == 1
    assert rig.ran() == ["notes", "papers", "library"]
    assert any(
        line.startswith("library failed") and "library.log" in line for line in rig.out
    )
    assert rig.state()["cycle"]["steps"]["library"]["status"] == "failed"
    rig.modes["library"] = "ok"
    rig.order.unlink()
    r = rig.run("--resume")
    assert r.code == 0
    assert rig.ran() == [
        "library",
        "github",
        "index",
        "eval",
        "publish",
        "site",
        "graph",
        "prior",
        "pack",
    ]


def test_redo_reruns_a_done_step_in_the_open_cycle(rig: Rig) -> None:
    rig.modes["github"] = "fail"
    rig.run()
    rig.modes["github"] = "ok"
    rig.order.unlink()
    rig.run("--resume", "--redo", "notes")
    assert (
        rig.ran()[0] == "notes" and "github" in rig.ran() and "papers" not in rig.ran()
    )


def test_publish_blocked_by_failed_eval_and_accept_eval(rig: Rig) -> None:
    rig.modes["eval"] = "fail"
    r = rig.run("--keep-going")
    assert "publish" not in rig.ran()
    assert any(line.startswith("publish blocked: eval failed") for line in rig.out)
    assert r.code == 1
    # accept with a reason: eval output has no 'regressed' counts in the stub, so the gate stays closed
    rig.order.unlink()
    rig.out.clear()
    rig.steps["eval"].parse = lambda out: {"regressed": 6}
    r = rig.run(
        "--resume", "--accept-eval", "six known rows from laptop data gaps (#593)"
    )
    assert "publish" in rig.ran()
    st = rig.state()
    assert st["cycle"]["steps"]["eval"]["status"] == "accepted"
    assert "six known rows" in st["cycle"]["accept_eval"]
    summ = (rig.dir / r.run_id / "SUMMARY.md").read_text()
    assert "six known rows" in summ
    assert r.code == 0


def test_eval_failure_without_regressions_is_not_acceptable(rig: Rig) -> None:
    """A crashed eval (no 'baseline check' line) must not be waved through by --accept-eval."""
    rig.modes["eval"] = "fail"
    rig.run("--accept-eval", "whatever")
    assert rig.state()["cycle"]["steps"]["eval"]["status"] == "failed"
    assert "publish" not in rig.ran()


def test_publish_alone_needs_the_cycle(rig: Rig) -> None:
    rig.run("--only", "publish")
    assert rig.ran() == []
    rig.run("--dry-run", "--only", "publish")
    assert any("blocked" in line for line in rig.out)


def test_allow_shrink_only_when_asked(rig: Rig) -> None:
    ctx = chores.Ctx(
        root=rig.root,
        rundir=rig.dir / "r",
        state=chores.new_state(),
        opts=chores.build_parser().parse_args([]),
    )
    ctx.opts.extra_args = {}
    cmd = chores.default_steps()["publish"].commands(ctx)[0]
    assert "--allow-shrink" not in cmd
    ctx.opts = chores.build_parser().parse_args(["--allow-shrink", "pa"])
    ctx.opts.extra_args = {}
    cmd = chores.default_steps()["publish"].commands(ctx)[0]
    assert cmd[-2:] == ["--allow-shrink", "pa"]


def test_network_retries_then_failed_network(rig: Rig) -> None:
    rig.modes["notes"] = "net"
    r = rig.run()
    assert r.code == 1
    assert rig.ran() == ["notes"] * 4  # first try + 3 retries
    assert rig.sleeps == list(chores.BACKOFF_S)
    rec = rig.state()["cycle"]["steps"]["notes"]
    assert rec["status"] == "failed" and rec["network"] is True and rec["attempts"] == 4
    assert any(line.startswith("notes failed (network)") for line in rig.out)
    assert "failed (network)" in (rig.dir / r.run_id / "SUMMARY.md").read_text()


def test_network_blip_recovers(rig: Rig) -> None:
    rig.modes["notes"] = "net"

    def heal(s: float) -> None:
        rig.sleeps.append(s)
        rig.modes["notes"] = "ok"

    opts = chores.build_parser().parse_args(["--only", "notes"])
    opts.argv = []
    chores.run_chores(
        opts, steps=rig.steps, root=rig.root, sleep=heal, say=rig.out.append
    )
    assert rig.state()["cycle"]["steps"]["notes"]["status"] == "ok"
    assert rig.state()["cycle"]["steps"]["notes"]["attempts"] == 2


def test_plain_failure_is_not_retried(rig: Rig) -> None:
    rig.modes["notes"] = "fail"
    rig.run("--only", "notes")
    assert rig.ran() == ["notes"] and rig.sleeps == []


def test_partial_output_is_not_ok(rig: Rig) -> None:
    rig.modes["github"] = "partial"
    r = rig.run("--only", "github")
    rec = rig.state()["cycle"]["steps"]["github"]
    assert rec["status"] == "partial" and "stopped early" in rec["detail"]
    assert r.code == chores.PARTIAL_RC  # distinct from 1 (failed), 3 (disk), 4 (locked)
    assert "github" not in rig.state()["last_ok"]


def test_since_comes_from_last_success(rig: Rig) -> None:
    rig.run("--only", "github")
    last = rig.state()["last_ok"]["github"]
    ctx = chores.Ctx(
        root=rig.root,
        rundir=rig.dir,
        state=rig.state(),
        opts=chores.build_parser().parse_args([]),
    )
    ctx.opts.extra_args = {}
    cmd = chores.default_steps()["github"].commands(ctx)[0]
    assert cmd[-2:] == ["--since", last[:10]]
    cmd = chores.default_steps()["prior"].commands(ctx)[0]
    assert "--since" not in cmd and "--resume" in cmd  # prior has no last success yet


def test_disk_refusal(rig: Rig, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(guard, "free_gb", lambda p: 0.3)
    r = rig.run()
    assert r.code == 3 and rig.ran() == []
    assert "refusing to start" in rig.out[-1]


def test_dry_run_touches_nothing(rig: Rig) -> None:
    r = rig.run("--dry-run")
    assert r.code == 0 and rig.ran() == []
    assert not rig.dir.exists()
    assert len([line for line in rig.out if line.startswith("  ")]) == len(
        chores.STEP_NAMES
    )


def test_site_skipped_when_unchanged(rig: Rig, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(chores, "_site_tree", lambda root: "abc123")
    rig.run("--only", "site")
    assert rig.state()["site_tree"] == "abc123"
    rig.order.unlink()
    rig.run("--only", "site")
    assert rig.ran() == [] and any("nothing to run" in line for line in rig.out)
    rig.run("--only", "site,notes")
    assert rig.ran() == ["notes"]
    assert rig.state()["cycle"]["steps"]["site"]["status"] == "unchanged"
    rig.order.unlink()
    monkeypatch.setattr(chores, "_site_tree", lambda root: "def456")
    rig.run("--only", "site")
    assert rig.ran() == ["site"]


def test_state_roundtrip_and_corrupt(rig: Rig) -> None:
    rig.run("--only", "notes")
    s, warn = chores.load_state(rig.dir)
    assert warn is None and "notes" in s["last_ok"]
    (rig.dir / "state.json").write_text("{not json")
    s, warn = chores.load_state(rig.dir)
    assert warn and "unreadable" in warn and s["last_ok"] == {}
    assert list(rig.dir.glob("state.corrupt-*.json"))
    rig.out.clear()
    (rig.dir / "state.json").write_text("{not json")
    rig.run("--only", "notes")
    assert any("unreadable" in line for line in rig.out)
    assert (
        "WARNING"
        in (rig.dir / rig.state()["runs"][-1]["id"] / "SUMMARY.md").read_text()
    )


def test_foreign_state_version_is_set_aside(rig: Rig) -> None:
    rig.dir.mkdir(parents=True)
    (rig.dir / "state.json").write_text(json.dumps({"version": 99, "last_ok": {}}))
    _, warn = chores.load_state(rig.dir)
    assert warn


def test_second_run_refused_while_locked(rig: Rig) -> None:
    lock = chores.acquire_lock(rig.dir)
    try:
        r = rig.run("--only", "notes")
        assert r.code == 4 and rig.ran() == []
    finally:
        lock.unlink()


def test_stale_lock_is_taken_over(rig: Rig) -> None:
    rig.dir.mkdir(parents=True)
    (rig.dir / "chores.lock").write_text("999999999")
    assert rig.run("--only", "notes").code == 0


def test_arg_passthrough_and_bad_arg(rig: Rig) -> None:
    rig.run("--only", "library", "--arg", "library=--big --rotate-big")
    assert rig.ran() == ["library"]
    with pytest.raises(SystemExit):
        rig.run("--arg", "nostep=1")


def test_finished_cycle_resume_starts_new(rig: Rig) -> None:
    rig.run()
    rig.order.unlink()
    rig.run("--resume", "--only", "notes")
    assert any("finished" in line for line in rig.out)
    assert rig.ran() == ["notes"]


def test_parsers() -> None:
    assert chores.parse_library(
        "lit sync: 5/6 ok, failed: fc; free disk 1 -> 2 GB"
    ) == {
        "sources_ok": 5,
        "sources": 6,
        "failed_sources": "fc",
    }
    assert chores.partial_library("lit sync: 5/6 ok, failed: fc; x")
    assert chores.partial_library("lit sync: 6/6 ok; x") is None
    assert (
        chores.parse_publish(
            "uploaded index-2026-12-30 (version 3.2026-12-30): link\nsnapshot 3.x: 120 records, 1 MB\n  notes       80\n"
        )["release"]
        == "index-2026-12-30"
    )
    assert chores.partial_publish("publish_index: hf upload did not finish (see above)")
    assert chores.parse_prior(
        "prior sweep: 40 note(s) swept, 3 over min-score 30; candidates: log/x.tsv"
    ) == {
        "swept": 40,
        "candidates": 3,
        "min_score": 30.0,
        "file": "log/x.tsv",
    }
    assert (
        chores.parse_eval(
            "REGRESSED a rank 1 -> miss: 'q'\nbaseline check: 1 regressed, 0 improved, 2 new, 3 unmeasured, 0 not run"
        )["regressed"]
        == 1
    )


def test_resume_after_from_run_continues_at_the_failed_step(rig: Rig) -> None:
    """30 Dec: `--from index` then `--resume` restarted at notes (steps never run in the cycle counted as pending)."""
    rig.modes["eval"] = "fail"
    r = rig.run("--from", "index", "--skip", "site")
    assert r.code == 1
    assert rig.ran() == ["index", "eval"]
    rig.modes["eval"] = "ok"
    rig.order.unlink()
    r = rig.run("--resume", "--skip", "site")
    assert r.code == 0
    assert rig.ran() == ["eval", "publish", "graph", "prior", "pack"]


def test_from_carries_over_done_steps_and_blocked_publish_exits_nonzero(
    rig: Rig,
) -> None:
    """30 Dec: `--from eval` opened a cycle with index not done: eval/publish silently blocked, exit 0."""
    rig.run("--only", "index")
    rig.order.unlink()
    r = rig.run("--from", "eval", "--skip", "site")
    assert r.code == 0
    assert rig.ran() == ["eval", "publish", "graph", "prior", "pack"]
    carried = rig.state()["cycle"]["steps"]["index"]
    assert carried["carried"] is True and carried["status"] == "ok"


def test_from_does_not_carry_what_a_publish_already_shipped(
    rig: Rig, capsys: pytest.CaptureFixture[str]
) -> None:
    rig.run("--only", "index,eval,publish")
    rig.order.unlink()
    r = rig.run("--from", "eval")
    assert r.code == 1
    assert "publish" not in rig.ran() and "eval" not in rig.ran()
    assert "eval blocked: index not done" in capsys.readouterr().err
    summ = (rig.dir / r.run_id / "SUMMARY.md").read_text()
    assert "publish blocked" in summ and "index not done" in summ
    assert rig.state()["cycle"]["steps"]["publish"]["status"] == "blocked"


def test_step_timeout_fails_with_timeout_in_summary(
    rig: Rig, capsys: pytest.CaptureFixture[str]
) -> None:
    """A hung step (a network read that never returns) used to hang the night and its lock."""

    def cmds(ctx: chores.Ctx) -> list[list[str]]:
        return [[sys.executable, "-c", "import time; time.sleep(60)"]]

    rig.steps["notes"] = chores.Step("notes", "notes", cmds)
    t0 = time.time()
    r = rig.run("--only", "notes", "--timeout", "notes=0.02")  # 1.2 s
    assert time.time() - t0 < 30 and r.code == 1
    rec = rig.state()["cycle"]["steps"]["notes"]
    assert rec["status"] == "failed" and rec["timeout"] is True
    assert "timeout" in (rig.dir / r.run_id / "SUMMARY.md").read_text()
    assert "timeout" in capsys.readouterr().err
    assert rig.sleeps == []  # not retried as a network failure


def test_timeout_defaults_and_override() -> None:
    steps = chores.default_steps()
    opts = chores.build_parser().parse_args(
        ["--timeout", "publish=90", "--timeout", "5"]
    )
    assert chores.timeout_for(steps["publish"], opts) == 90 * 60
    assert chores.timeout_for(steps["index"], opts) == 300
    base = chores.build_parser().parse_args([])
    assert chores.timeout_for(steps["index"], base) == 1800
    assert chores.timeout_for(steps["publish"], base) == 3600
    assert chores.timeout_for(steps["library"], base) > 3600
    zero = chores.build_parser().parse_args(["--timeout", "index=0"])
    assert chores.timeout_for(steps["index"], zero) is None


def test_index_failure_names_the_source() -> None:
    out = "index: sources stale (last good rows kept): erd (since x)\nindex: sources failed: erd (stale over 3 days)\n"
    why = chores.fail_index(out)
    assert why and "stale (last good rows kept): erd" in why and "failed: erd" in why
    assert chores.fail_index("unified index x: 5 records") is None


def _index_step(code: int, line: str) -> chores.Step:
    def cmds(ctx: chores.Ctx) -> list[list[str]]:
        script = f"import sys; print({line!r}, file=sys.stderr); sys.exit({code})"
        return [
            [sys.executable, "-c", script],
            [sys.executable, "-c", "print('stats ran')"],
        ]

    return chores.Step("index", "index", cmds, fail_why=chores.fail_index, partial_rc=5)


def test_stale_source_makes_index_partial_and_the_run_goes_on(rig: Rig) -> None:
    """Policy 31 Dec: one source that failed keeps its last good rows; eval and publish still run; exit PARTIAL_RC."""
    rig.steps["index"] = _index_step(
        5, "index: sources stale (last good rows kept): erd (boom)"
    )
    r = rig.run()
    assert r.code == chores.PARTIAL_RC, r.summary
    cyc = rig.state()["cycle"]["steps"]
    assert cyc["index"]["status"] == "partial" and "erd" in cyc["index"]["detail"]
    assert cyc["eval"]["status"] == "ok" and cyc["publish"]["status"] == "ok"
    assert "erd" in (rig.dir / r.run_id / "SUMMARY.md").read_text()


def test_expired_stale_source_is_a_failure_that_blocks_publish(rig: Rig) -> None:
    rig.steps["index"] = _index_step(
        1, "index: sources failed: erd (stale for over 3 days)"
    )
    r = rig.run("--keep-going")
    assert r.code == 1
    cyc = rig.state()["cycle"]["steps"]
    assert cyc["index"]["status"] == "failed" and "erd" in cyc["index"]["detail"]
    assert cyc["publish"]["status"] == "blocked"


def test_fetch_step_timeout_is_partial_not_fatal(rig: Rig) -> None:
    def cmds(ctx: chores.Ctx) -> list[list[str]]:
        return [[sys.executable, "-c", "import time; time.sleep(60)"]]

    rig.steps["library"] = chores.Step("library", "library", cmds, timeout_partial=True)
    r = rig.run("--only", "library,index", "--timeout", "library=0.02")
    cyc = rig.state()["cycle"]["steps"]
    assert (
        cyc["library"]["status"] == "partial" and "timeout" in cyc["library"]["detail"]
    )
    assert cyc["index"]["status"] == "ok" and r.code == chores.PARTIAL_RC


def test_resume_after_a_killed_run_continues_the_cycle(rig: Rig) -> None:
    """31 Dec: the laptop died mid-papers. Only `notes: ok` was in the cycle and the lock named a dead pid, so
    `--resume` called the cycle finished, opened a new one and re-ran notes."""

    def die(argv: list[str], cwd: Path, logfile: Path, timeout: float = 0) -> int:
        if "papers" in argv:
            raise KeyboardInterrupt
        return chores.run_subprocess(argv, cwd, logfile)

    opts = chores.build_parser().parse_args([])
    opts.argv = []
    with pytest.raises(KeyboardInterrupt):
        chores.run_chores(
            opts,
            steps=rig.steps,
            root=rig.root,
            runner=die,
            say=rig.out.append,
        )
    cycle = rig.state()["cycle"]
    assert set(cycle["steps"]) == {"notes"} and cycle["finished"] is False
    dead = subprocess.Popen([sys.executable, "-c", ""])
    dead.wait()
    (rig.dir / "chores.lock").write_text(str(dead.pid))  # a killed process left it
    rig.order.unlink()
    r = rig.run("--resume")
    assert r.code == 0 and rig.ran()[0] == "papers"
    assert rig.state()["cycle"]["id"] == cycle["id"]
    assert rig.state()["cycle"]["finished"] is True


def test_step_lines_reach_a_redirected_log_at_once(
    rig: Rig, monkeypatch: pytest.MonkeyPatch
) -> None:
    """31 Dec: under `./p jobs run` stdout is a file, block-buffered, and the job log stayed empty for 20 minutes."""
    raw = io.BytesIO()
    monkeypatch.setattr(sys, "stdout", io.TextIOWrapper(raw, encoding="utf-8"))
    assert chores.main(["--status"]) == 0
    assert raw.getvalue()  # no flush by us


def test_papers_leaves_the_index_to_the_index_step(rig: Rig) -> None:
    """31 Dec: `corpus refresh` built the unified index inside papers (599 s) and the index step built it again."""

    def cmds(*argv: str) -> str:
        rig.out.clear()
        real = chores.default_steps()
        opts = chores.build_parser().parse_args([*argv, "--dry-run"])
        opts.argv = []
        chores.run_chores(opts, steps=real, root=rig.root, say=rig.out.append)
        return "\n".join(x for x in rig.out if " run " in x)

    full = cmds()
    assert "corpus refresh --fringe --no-index" in full
    assert full.index("lit index --build") < full.index("corpus refresh --after-index")
    assert "--no-index" not in cmds("--only", "papers")
    assert "--no-index" not in cmds("--skip", "index")


# ---------------------------------------------------------------- CHORES-STATUS lines, ALERT, notify (31 Dec handover)
from principia import chores_status  # noqa: E402


def _said_step(name: str, body: str, code: int = 0) -> chores.Step:
    """A step whose one command runs `body` (python) and exits `code`; it sees the real environment chores gives it."""

    def cmds(ctx: chores.Ctx) -> list[list[str]]:
        return [[sys.executable, "-c", f"import os, sys\n{body}\nsys.exit({code})"]]

    return chores.Step(name, name, cmds)


def test_status_line_parse_merges_worst_and_flags_garbage() -> None:
    assert chores_status.parse("no line here") is None
    out = (
        'CHORES-STATUS {"status": "ok"}\n'
        'CHORES-STATUS {"status": "partial", "detail": "hf", "counts": {"n": 3}}\n'
        'CHORES-STATUS {"status": "partial", "detail": "hf"}\n'
    )
    assert chores_status.parse(out) == {
        "status": "partial",
        "detail": "hf",
        "counts": {"n": 3},
    }
    bad = chores_status.parse('CHORES-STATUS {"status": "great"}\nCHORES-STATUS {nope}')
    assert bad and bad["status"] == "failed" and "unreadable" in bad["detail"]
    with pytest.raises(ValueError):
        chores_status.line("fine")


def test_emit_only_under_chores(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.delenv("PRINCIPIA_CHORES_STEP", raising=False)
    chores_status.emit("partial", "x")
    assert capsys.readouterr().err == ""
    monkeypatch.setenv("PRINCIPIA_CHORES_STEP", "index")
    chores_status.emit("partial", "x")
    assert chores_status.parse(capsys.readouterr().err) == {
        "status": "partial",
        "detail": "x",
        "counts": {},
    }


def test_status_line_makes_an_exit_0_step_partial(rig: Rig) -> None:
    """31 Dec review: publish_index.sh exits 0 after a Hugging Face failure; its status line (only printed because chores
    sets PRINCIPIA_CHORES_STEP for the step) makes the step partial without any regex over its prose."""
    rig.steps["publish"] = _said_step(
        "publish",
        "if os.environ.get('PRINCIPIA_CHORES_STEP') == 'publish':\n"
        '    print(\'CHORES-STATUS {"status": "partial", "detail": "upload half done"}\')',
    )
    r = rig.run()
    cyc = rig.state()["cycle"]["steps"]
    assert cyc["publish"]["status"] == "partial", cyc["publish"]
    assert cyc["publish"]["detail"] == "upload half done"
    assert r.code == chores.PARTIAL_RC


def test_status_line_failed_beats_exit_0_and_never_loosens(rig: Rig) -> None:
    rig.steps["graph"] = _said_step(
        "graph", 'print(\'CHORES-STATUS {"status": "failed", "detail": "bad"}\')'
    )
    # github's regex says partial; an "ok" status line must not hide it
    rig.modes["github"] = "partial"
    rig.steps["github"].commands = lambda ctx, old=rig.steps["github"].commands: [
        old(ctx)[0][:2]
        + [old(ctx)[0][2] + 'print(\'CHORES-STATUS {"status": "ok"}\')\n']
        + old(ctx)[0][3:]
    ]
    r = rig.run("--keep-going")
    cyc = rig.state()["cycle"]["steps"]
    assert cyc["graph"]["status"] == "failed" and cyc["graph"]["detail"] == "bad"
    assert (
        cyc["github"]["status"] == "partial"
        and "stopped early" in cyc["github"]["detail"]
    )
    assert r.code == 1


def test_index_status_line_from_unified(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """`lit index --build` says stale, allowed and warned sources in one machine-readable line under chores."""
    from principia import unified

    monkeypatch.setenv("PRINCIPIA_CHORES_STEP", "index")
    stale = [
        {
            "source": "erd",
            "since": "x",
            "last_ok": "y",
            "error": "boom",
            "expired": False,
        },
        {
            "source": "fm",
            "since": "x",
            "last_ok": "y",
            "error": "gone",
            "expired": False,
        },
    ]
    built = {"stale": stale, "warnings": ["corpus signals"]}
    monkeypatch.setattr(unified, "build", lambda *a, **k: built)
    monkeypatch.setattr(
        unified,
        "stats",
        lambda p: {"records": 0, "chunks": 0, "mb": 0, "built": None, "by": []},
    )
    monkeypatch.setattr(unified, "available", lambda p: True)
    monkeypatch.setattr(unified, "db_path", lambda: tmp_path / "u.sqlite")
    assert (
        unified.main(["--build", "--json", "--allow-failed", "fm"])
        == unified.PARTIAL_RC
    )
    said = chores_status.parse(capsys.readouterr().err)
    assert said and said["status"] == "partial"
    assert "erd" in said["detail"] and "corpus signals" in said["detail"]
    assert said["counts"] == {"stale": ["erd"], "allowed_failed": ["fm"]}


def test_allow_failed_reaches_the_index_build(tmp_path: Path) -> None:
    opts = chores.build_parser().parse_args(
        ["--allow-failed", "erd", "--allow-failed", "fm"]
    )
    opts.extra_args = {}
    ctx = chores.Ctx(
        root=tmp_path, rundir=tmp_path, state=chores.new_state(), opts=opts
    )
    build = chores._cmds_index(ctx)[0]
    assert build[-2:] == ["--allow-failed", "erd,fm"]
    opts2 = chores.build_parser().parse_args([])
    opts2.extra_args = {}
    ctx2 = chores.Ctx(
        root=tmp_path, rundir=tmp_path, state=chores.new_state(), opts=opts2
    )
    assert "--allow-failed" not in chores._cmds_index(ctx2)[0]


def test_failed_run_writes_alert_and_runs_notify_hook(rig: Rig, tmp_path: Path) -> None:
    """Blocker 3: a cron trusts the exit code and nobody reads SUMMARY.md. A non-zero run leaves log/chores/ALERT (and
    <run>/ALERT) and pipes the text to $PRINCIPIA_CHORES_NOTIFY; nothing external by default."""
    rig.modes["eval"] = "fail"
    r = rig.run()
    assert r.code == 1
    got = tmp_path / "notified.txt"
    hook = f"{sys.executable} -c \"import os,sys; open({str(got)!r},'w').write(os.environ['CHORES_EXIT']+'|'+sys.stdin.read())\""
    lines = chores.raise_alert(rig.dir, r, rig.out, hook)
    alert = (rig.dir / "ALERT").read_text()
    assert "exited 1" in alert and "eval failed" in alert
    assert (rig.dir / r.run_id / "ALERT").read_text() == alert
    assert got.read_text() == "1|" + alert
    assert lines == [f"chores: ALERT written to {rig.dir / 'ALERT'}"]
    # a clean run takes the latest ALERT away
    ok = chores.Result(code=0, run_id="later")
    assert chores.raise_alert(rig.dir, ok, [], hook) == []
    assert not (rig.dir / "ALERT").exists()


def test_early_refusal_alerts_and_a_broken_hook_is_only_a_line(tmp_path: Path) -> None:
    d = tmp_path / "chores"
    res = chores.Result(code=3, run_id="r1")
    lines = chores.raise_alert(
        d, res, ["chores: refusing to start: 0.2 GB free"], "false"
    )
    assert (
        "low disk" in (d / "ALERT").read_text()
        and "0.2 GB" in (d / "ALERT").read_text()
    )
    assert any("notify hook exited 1" in ln for ln in lines)
    lines = chores.raise_alert(d, res, [], "/no/such/hook-binary")
    assert any("notify hook did not run" in ln for ln in lines)
    assert res.code == 3


def test_main_alerts_on_failure_and_not_on_dry_run(
    rig: Rig, monkeypatch: pytest.MonkeyPatch
) -> None:
    calls: list[int] = []

    def fake_run(opts: Any, **kw: Any) -> chores.Result:
        return chores.Result(
            code=5, run_id="r9", summary="# chores r9\n- index partial"
        )

    monkeypatch.setattr(chores, "run_chores", fake_run)
    monkeypatch.setattr(
        chores,
        "raise_alert",
        lambda d, res, said, notify=None: calls.append(res.code) or [],
    )
    assert chores.main(["--dry-run"]) == 5 and calls == []
    assert chores.main([]) == 5 and calls == [5]


def test_publish_script_says_hf_failure_as_a_status_line() -> None:
    """The shared prose "hf upload did not finish" was an unwritten contract between publish_index.sh and chores.py; the
    script now also prints a CHORES-STATUS line, and only under chores."""
    src = (
        Path(chores.__file__).resolve().parent.parent / "tools/publish_index.sh"
    ).read_text()
    fn = next(ln for ln in src.splitlines() if ln.startswith("chores_status()"))
    hf = next(ln for ln in src.splitlines() if "hf upload did not finish" in ln)
    assert "chores_status " in hf
    call = 'chores_status "GitHub release done, Hugging Face upload did not finish"'
    run = lambda env: (
        subprocess.run(  # noqa: E731
            ["bash", "-c", f"{fn}\n{call}"], capture_output=True, text=True, env=env
        ).stdout
    )
    assert run({"PATH": "/usr/bin:/bin"}) == ""
    said = chores_status.parse(
        run({"PATH": "/usr/bin:/bin", "PRINCIPIA_CHORES_STEP": "publish"})
    )
    assert said and said["status"] == "partial" and "Hugging Face" in said["detail"]


def test_publish_counts_say_when_the_github_release_was_skipped() -> None:
    out = "skip github release: this session type cannot write releases (HF upload still runs)\n"
    rec = {"status": "ok", "counts": chores.parse_publish(out)}
    assert "HF only" in chores.counts_text("publish", rec)


def test_prior_skipped_notes_make_the_step_partial(
    rig: Rig, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: Any
) -> None:
    """#605: notes the sweep skipped left the prior step "ok". Feeds the sweep's real summary line to the step."""
    from principia import prior_sweep

    skipped = [{"note": "n-1", "reason": "x"}, {"note": "n-2", "reason": "y"}]

    def fake(*a: Any, **k: Any) -> tuple[list[Any], int, list[Any], dict[str, Any]]:
        return [], 5, [], {"last": None, "swept": [], "skipped": skipped}

    monkeypatch.setattr(prior_sweep, "sweep", fake)
    monkeypatch.setattr(prior_sweep, "save_state", lambda *a: None)
    assert prior_sweep.main(["--no-fetch", "--out", str(tmp_path / "c.tsv")]) == 0
    out = capsys.readouterr().out
    real = chores.default_steps()["prior"]
    rig.steps["prior"] = chores.Step(
        "prior",
        "prior",
        lambda ctx: [[sys.executable, "-c", f"print({out!r})"]],
        real.parse,
        real.partial,
    )
    r = rig.run("--only", "prior")
    rec = rig.state()["cycle"]["steps"]["prior"]
    assert rec["status"] == "partial" and "2 note(s) skipped" in rec["detail"]
    assert rec["counts"]["skipped"] == 2 and r.code == chores.PARTIAL_RC
    assert "prior" not in rig.state()["last_ok"]


def test_redo_publish_on_a_finished_cycle_reuses_index_and_eval(rig: Rig) -> None:
    """#605: `--redo publish` after a clean cycle opened a new one and rebuilt everything."""
    assert rig.run().code == 0
    first = rig.state()["cycle"]["id"]
    rig.order.unlink()
    assert rig.run("--redo", "publish").code == 0
    assert rig.ran() == ["publish"]
    cycle = rig.state()["cycle"]
    assert cycle["id"] == first and cycle["finished"] is True
    assert cycle["steps"]["index"]["status"] == "ok" and not cycle["only"]


def test_redo_publish_stays_blocked_without_an_index_in_the_cycle(rig: Rig) -> None:
    assert rig.run("--only", "notes").code == 0
    rig.order.unlink()
    r = rig.run("--redo", "publish")
    assert rig.ran() == [] and r.code == 1


def test_since_seeds_only_steps_that_never_ran(rig: Rig) -> None:
    """#605: a fresh machine had no --since, so its first run treated everything as new."""
    assert rig.run("--since", "2026-12-01", "--only", "github").code == 0
    last = rig.state()["last_ok"]
    assert last["prior"].startswith("2026-12-01T00:00:00")
    assert last["github"] > "2026-12-02" and "index" not in last
    github = last["github"]
    rig.run("--since", "2026-11-01", "--only", "notes")
    assert rig.state()["last_ok"]["github"] == github
    with pytest.raises(SystemExit):
        rig.run("--since", "yesterday")


def test_prior_since_is_passed_in_utc(tmp_path: Path) -> None:
    """The sweep reads --since as UTC: a local +03:00 stamp skipped the notes of the three hours after a run."""
    opts = chores.build_parser().parse_args([])
    opts.extra_args = {}
    state = chores.new_state()
    state["last_ok"]["prior"] = "2026-12-31T02:00:00+03:00"
    cmd = chores._cmds_prior(chores.Ctx(tmp_path, tmp_path, state, opts))[0]
    assert cmd[cmd.index("--since") + 1] == "2026-12-30T23:00:00Z"

"""`./p chores`: order, selection, resume, gates, network retries, disk refusal, dry-run, state file, summary.

Every step is a stub subprocess (python -c) whose behaviour is read from `modes` at command-build time; nothing real runs.
"""

from __future__ import annotations

import json
import sys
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
    rig.run("--skip", "index,eval,publish,site,graph,prior")
    assert rig.ran() == ["notes", "papers", "library", "github"]
    rig.order.unlink()
    rig.run("--from", "site")
    assert rig.ran() == ["site", "graph", "prior"]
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
    assert r.code == 1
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

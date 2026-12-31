"""`./p chores`: the whole refresh cycle in one resumable command (a farmhand's daily round).

Step 0 is the doctor (principia/datadoctor.py: inputs present and not shrunk, logins; `--doctor` runs it alone).
Steps, in order: notes, papers, library, github, index, eval, publish, site, graph, prior, pack. Each runs as a subprocess whose
output goes to log/chores/<run>/<step>.log; the terminal gets one line per step and a short summary (also written to
log/chores/<run>/SUMMARY.md). State lives in log/chores/state.json (override the directory with $PRINCIPIA_CHORES_DIR):
the last successful time per step (that is where `--since` dates come from), the current cycle's per-step status, and the
record counts of the last published snapshot. See skills/principia-cli/SKILL.md ("Chores") and docs/CLI.md.

    ./p chores [--only a,b] [--skip a,b] [--from step] [--resume] [--redo step] [--dry-run] [--keep-going]
               [--accept-eval "reason"] [--allow-shrink SOURCE] [--max-pages N] [--workers N] [--arg step=ARGS]
               [--retries N] [--pack] [--status]

Long runs: `./p jobs run chores --owner <you> -- ./p chores ...`, then `./p wait --job chores --wake 270`.
Never started by tests against the network: every step command is data (`Step.commands`), tests swap in fakes.
"""

from __future__ import annotations

import argparse
import datetime as dt
import io
import json
import os
import re
import shlex
import signal
import subprocess
import sys
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from principia import chores_status, datapublish, flags, guard, paths

STEP_NAMES = (
    "notes",
    "papers",
    "library",
    "github",
    "index",
    "eval",
    "publish",
    "site",
    "graph",
    "prior",
    "pack",
)
OK_STATES = (
    "ok",
    "accepted",
    "unchanged",
)  # a step in one of these is done for this cycle
PARTIAL_RC = 5  # chores exit code: everything that could run did, but a step is partial (1 = failed, 3 = disk, 4 = locked)
CMD_MARK = "$ "
STATE_VERSION = 1
KEEP_RUNS = 20
BACKOFF_S = (30.0, 120.0, 300.0)  # waits before retry 1, 2, 3 of a network failure
NETWORK_RX = re.compile(
    r"URLError|ConnectionError|ConnectionReset|ConnectionRefused|RemoteDisconnected|timed out|TimeoutError|"
    r"Name or service not known|nodename nor servname|Temporary failure in name resolution|Network is unreachable|"
    r"Could not resolve host|SSL: |HTTP Error 5\d\d|HTTP Error 429|\b(?:502|503|504) (?:Bad|Service|Gateway)|"
    r"network error|Failed to connect|unable to access 'https",
    re.I,
)

Doctor = Callable[
    [argparse.Namespace, list[str], Callable[[str], None]],
    tuple[int, Callable[[], None] | None],
]  # (opts, planned steps, say) -> (exit code, call after a good cycle); principia/datadoctor.py
Runner = Callable[
    ..., int
]  # (argv, cwd, logfile[, timeout seconds]) -> exit code; appends to logfile; TIMEOUT_RC when it had to kill


# ---------------------------------------------------------------- the steps
@dataclass
class Ctx:
    """What a step may look at when it builds its commands."""

    root: Path
    rundir: Path
    state: dict[str, Any]
    opts: argparse.Namespace
    py: str = sys.executable

    def last_ok(self, step: str) -> str | None:
        return (self.state.get("last_ok") or {}).get(step)

    def p(self, *args: str) -> list[str]:
        return [str(self.root / "p"), *args]

    def extra(self, step: str) -> list[str]:
        return list(self.opts.extra_args.get(step, ()))


@dataclass
class Step:
    name: str
    what: str  # one line for --dry-run
    commands: Callable[[Ctx], list[list[str]]]
    parse: Callable[[str], dict[str, Any]] = lambda out: {}
    partial: Callable[[str], str | None] = lambda out: (
        None
    )  # exit 0 but the output says part of it failed -> why
    needs: tuple[str, ...] = ()  # steps that must be done in this cycle first
    skip_if: Callable[[Ctx], str | None] = lambda ctx: (
        None
    )  # a reason not to run (nothing to do)
    retry_network: bool = True
    partial_rc: int | None = (
        None  # this exit code means "finished, but part of it failed": partial, not failed
    )
    timeout_partial: bool = (
        False  # a timeout loses only part of the step (one source): partial, not failed
    )
    timeout_s: float = (
        1800.0  # a step still running after this is killed and fails ("timeout")
    )
    fail_why: Callable[[str], str | None] = lambda out: (
        None
    )  # exit != 0: a line of the output that names the cause -> detail


def _num(rx: str, out: str, grp: int = 1) -> int | None:
    m = None
    for m in re.finditer(rx, out):
        pass
    return int(m.group(grp).replace(",", "")) if m else None


def parse_notes(out: str) -> dict[str, Any]:
    m = None
    for m in re.finditer(
        r"fetched (\d+) page\(s\); (\d+) cached, (\d+) note ids indexed", out
    ):
        pass
    return (
        {
            "new_pages": int(m.group(1)),
            "cached_pages": int(m.group(2)),
            "notes_indexed": int(m.group(3)),
        }
        if m
        else {}
    )


def parse_papers(out: str) -> dict[str, Any]:
    d: dict[str, Any] = {}
    for key, rx in (
        ("new_papers", r"(\d+) new papers"),
        ("new_edges", r"(\d+) new edges"),
        ("indexed", r"(\d+) records indexed"),
    ):
        n = _num(rx, out)
        if n is not None:
            d[key] = n
    return d


def parse_library(out: str) -> dict[str, Any]:
    m = None
    for m in re.finditer(r"lit sync: (\d+)/(\d+) ok(?:, failed: ([^;\n]+))?", out):
        pass
    if not m:
        return {}
    d: dict[str, Any] = {"sources_ok": int(m.group(1)), "sources": int(m.group(2))}
    if m.group(3):
        d["failed_sources"] = m.group(3).strip()
    return d


def fail_index(out: str) -> str | None:
    """The build exits 1 and prints which sources failed to load or lost their records (principia/unified.py)."""
    found = re.findall(r"^index: (sources (?:stale|failed)\b.+)$", out, re.M)
    return "; ".join(found) or None


def partial_library(out: str) -> str | None:
    d = parse_library(out)
    if d.get("failed_sources"):
        return f"sources failed: {d['failed_sources']}"
    if re.search(r"lit sync: refusing", out):
        return "refused (low disk)"
    return None


def parse_github(out: str) -> dict[str, Any]:
    n = _num(r"(\d+) new or updated repos", out)
    return {"repos": n} if n is not None else {}


def partial_github(out: str) -> str | None:
    m = re.search(
        r"stopped early[^;)\n]*", out
    )  # ghpoll prints it in the `notes` of its summary line, exit 0
    return m.group(0).strip() if m else None


def parse_index(out: str) -> dict[str, Any]:
    d: dict[str, Any] = {}
    m = None
    for m in re.finditer(r"unified index [^:]*: (\d+) records, (\d+) body chunks", out):
        pass
    if m:
        d = {"records": int(m.group(1)), "chunks": int(m.group(2))}
    return d


def parse_eval(out: str) -> dict[str, Any]:
    m = None
    for m in re.finditer(
        r"baseline check: (\d+) regressed, (\d+) improved, (\d+) new, (\d+) unmeasured",
        out,
    ):
        pass
    d: dict[str, Any] = {}
    if m:
        d = {
            "regressed": int(m.group(1)),
            "improved": int(m.group(2)),
            "new": int(m.group(3)),
            "unmeasured": int(m.group(4)),
        }
    rows = [
        ln.split(":")[0].strip()
        for ln in out.splitlines()
        if ln.startswith("REGRESSED ")
    ]
    if rows:
        d["regressed_rows"] = rows[:12]
    return d


def parse_publish(out: str) -> dict[str, Any]:
    d: dict[str, Any] = {}
    m = re.search(r"uploaded (index-\S+) \(version (\S+)\)", out)
    if m:
        d["release"], d["version"] = m.group(1), m.group(2)
    elif "unchanged since the current release" in out:
        d["release"] = "unchanged"
    elif re.search(r"^skip github release:", out, re.M):
        d["release"] = "skipped (HF only: this session cannot write releases)"
    m = re.search(r"^snapshot (\S+): (\d+) records", out, re.M)
    if m:
        d["version"] = d.get("version") or m.group(1).rstrip(":")
        d["records"] = int(m.group(2))
    src = {k: int(v) for k, v in re.findall(r"^  (\w+)\s+(\d+)\s*$", out, re.M)}
    if src:
        d["sources"] = src
    return d


def partial_publish(out: str) -> str | None:
    if (
        "hf upload did not finish" in out
    ):  # the script goes on after a Hugging Face failure and exits 0
        return "GitHub release done, Hugging Face upload did not finish"
    m = re.search(r"^stale sources in this snapshot[^:]*: (.+)$", out, re.M)
    if m:
        return f"stale source(s) in the snapshot: {m.group(1).strip()}"
    return None


def parse_site(out: str) -> dict[str, Any]:
    return {"line": out.strip().splitlines()[-1][:160]} if out.strip() else {}


def parse_graph(out: str) -> dict[str, Any]:
    return {"graph": "work/kg/index.html"}


def parse_prior(out: str) -> dict[str, Any]:
    d: dict[str, Any] = {}
    m = re.search(
        r"prior sweep: (\d+) note\(s\) swept, (\d+) over min-score ([\d.]+); candidates: (\S+)",
        out,
    )
    if m:
        d = {
            "swept": int(m.group(1)),
            "candidates": int(m.group(2)),
            "min_score": float(m.group(3)),
            "file": m.group(4),
        }
    n = _num(r"prior sweep: .*; (\d+) skipped \(see", out)
    if n:
        d["skipped"] = n
    return d


def partial_prior(out: str) -> str | None:
    """A note whose fetch or ranking failed is skipped and the sweep exits 0: the step is partial, with the count."""
    n = parse_prior(out).get("skipped")
    return f"{n} note(s) skipped or failed (retried next run)" if n else None


def _site_tree(root: Path) -> str | None:
    try:
        r = subprocess.run(
            ["git", "-C", str(root), "rev-parse", "HEAD:site"],
            capture_output=True,
            text=True,
            timeout=30,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    return r.stdout.strip() if r.returncode == 0 and r.stdout.strip() else None


def _site_skip(ctx: Ctx) -> str | None:
    tree = _site_tree(ctx.root)
    if tree and tree == ctx.state.get("site_tree"):
        return "site/ unchanged since the last deploy"
    return None


def _pack_skip(ctx: Ctx) -> str | None:
    """Publish a data pack only with --pack or when the newest data release is old (one cheap read, cached)."""
    if ctx.opts.dry_run:
        return "dry run (runs with --pack, or when the newest data release is over 7 days old)"
    if ctx.opts.pack:
        return None
    if not hasattr(ctx.opts, "pack_skip"):
        ctx.opts.pack_skip = _pack_check()
    return ctx.opts.pack_skip


def _pack_check() -> str | None:
    try:
        age = datapublish.age_days(datapublish.list_releases(datapublish.REPO))
    except (datapublish.PublishError, ValueError, OSError) as e:
        return f"cannot check the newest data release (--pack forces): {e}"
    if age is None or age > datapublish.STALE_DAYS:
        return None
    return f"newest data release is {age:.1f} days old (--pack forces)"


def parse_pack(out: str) -> dict[str, Any]:
    m = re.search(r"^data publish: published (data-\S+)", out, re.M)
    if m:
        return {"release": m.group(1)}
    m = re.search(r"^data publish: (skipped: .+?) \(refused", out, re.M)
    return {"skipped": m.group(1)} if m else {}


def _cmds_pack(ctx: Ctx) -> list[list[str]]:
    return [ctx.p("data", "publish", *ctx.extra("pack"))]


def _cmds_notes(ctx: Ctx) -> list[list[str]]:
    return [
        ctx.p(
            "notes", "scan", "--max-pages", str(ctx.opts.max_pages), *ctx.extra("notes")
        )
    ]


def _cmds_papers(ctx: Ctx) -> list[list[str]]:
    fringe = [] if ctx.opts.no_fringe else ["--fringe"]
    # the index step of this run builds the unified index, so the refresh must not build it too
    no_index = ["--no-index"] if getattr(ctx.opts, "index_planned", False) else []
    return [ctx.p("corpus", "refresh", *fringe, *no_index, *ctx.extra("papers"))]


def _cmds_library(ctx: Ctx) -> list[list[str]]:
    return [ctx.p("lit", "sync", *ctx.extra("library"))]


def _cmds_github(ctx: Ctx) -> list[list[str]]:
    since = (ctx.last_ok("github") or "")[:10]
    return [
        ctx.p(
            "lit",
            "ghpoll",
            "--docs",
            *(["--since", since] if since else []),
            *ctx.extra("github"),
        )
    ]


def _cmds_index(ctx: Ctx) -> list[list[str]]:
    known = getattr(ctx.opts, "allow_failed", None) or []
    allow = ["--allow-failed", ",".join(known)] if known else []
    return [
        ctx.p("lit", "index", "--build", *allow, *ctx.extra("index")),
        ctx.p("corpus", "refresh", "--after-index"),  # digests deferred by papers
        ctx.p("lit", "index", "--stats"),
    ]


def _cmds_eval(ctx: Ctx) -> list[list[str]]:
    return [ctx.p("eval", "check", "--quick", *ctx.extra("eval"))]


def _cmds_publish(ctx: Ctx) -> list[list[str]]:
    allow = [x for s in ctx.opts.allow_shrink for x in ("--allow-shrink", s)]
    return [
        [
            str(ctx.root / "tools" / "publish_index.sh"),
            str(ctx.rundir / "export"),
            *allow,
            *ctx.extra("publish"),
        ]
    ]


def _cmds_site(ctx: Ctx) -> list[list[str]]:
    return [ctx.p("farmhand", "deploy", *ctx.extra("site"))]


def _cmds_graph(ctx: Ctx) -> list[list[str]]:
    kg = ctx.root / "work" / "kg"
    return [
        [ctx.py, "-I", str(kg / "build_data.py"), *ctx.extra("graph")],
        [ctx.py, "-I", str(kg / "build_site.py")],
    ]


def _cmds_prior(ctx: Ctx) -> list[list[str]]:
    since = ctx.last_ok("prior")
    if since:  # the sweep reads the stamp as UTC and ignores an offset: +03:00 would skip 3 hours of notes
        utc = dt.datetime.fromisoformat(since).astimezone(dt.timezone.utc)
        since = utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    return [
        ctx.p(
            "prior",
            "--sweep",
            *(["--since", since] if since else []),
            "--resume",
            "--workers",
            str(ctx.opts.workers),
            *ctx.extra("prior"),
        )
    ]


# seconds a step may run before it is killed and fails with "timeout" (override: --timeout STEP=MINUTES)
STEP_TIMEOUT_S = {
    "notes": 7200.0,
    "papers": 7200.0,
    "library": 10800.0,
    "github": 7200.0,
    "index": 1800.0,
    "eval": 1800.0,
    "publish": 3600.0,
    "site": 1800.0,
    "graph": 1800.0,
    "prior": 14400.0,
    "pack": 7200.0,
}


def timeout_for(step: Step, opts: argparse.Namespace | None) -> float | None:
    """--timeout STEP=MIN (or a bare MIN for every step) beats the default; 0 means no limit."""
    secs = STEP_TIMEOUT_S.get(step.name, step.timeout_s)
    specs = [spec.rpartition("=") for spec in getattr(opts, "timeout", None) or []]
    for name, _, val in sorted(
        specs, key=lambda t: t[0] != ""
    ):  # a bare number first, a named step beats it
        if name in ("", step.name):
            secs = float(val) * 60
    return secs or None


def default_steps() -> dict[str, Step]:
    steps = _default_steps()
    for name in ("notes", "papers", "library", "github"):
        steps[name].timeout_partial = True  # one slow source must not lose the night
    return steps


def _default_steps() -> dict[str, Step]:
    return {
        s.name: s
        for s in (
            Step(
                "notes",
                "Principia notes: incremental page scan into log/notes_cache",
                _cmds_notes,
                parse_notes,
            ),
            Step(
                "papers",
                "paper corpus refresh (with --fringe)",
                _cmds_papers,
                parse_papers,
            ),
            Step(
                "library",
                "library sources (big ones stay opt-in)",
                _cmds_library,
                parse_library,
                partial_library,
            ),
            Step(
                "github",
                "GitHub repo poll with docs, since the last good run",
                _cmds_github,
                parse_github,
                partial_github,
            ),
            Step(
                "index",
                "unified index build + stats (fails when a source fails to load or vanishes)",
                _cmds_index,
                parse_index,
                fail_why=fail_index,
                partial_rc=5,  # unified.PARTIAL_RC: a source is stale, the rest is built
            ),
            Step(
                "eval",
                "eval gate (no row may drop vs the baseline)",
                _cmds_eval,
                parse_eval,
                needs=("index",),
                retry_network=False,
            ),
            Step(
                "publish",
                "tools/publish_index.sh: GitHub release + Hugging Face + Farmhand data (refuses a >10% source shrink)",
                _cmds_publish,
                parse_publish,
                partial_publish,
                needs=("index", "eval"),
            ),
            Step(
                "site",
                "Farmhand site deploy, only when site/ changed since the last deploy",
                _cmds_site,
                parse_site,
                skip_if=_site_skip,
            ),
            Step(
                "graph",
                "knowledge graph data + page (publishing the artifact is an agent step)",
                _cmds_graph,
                parse_graph,
                retry_network=False,
            ),
            Step(
                "prior",
                "prior-art sweep over notes new since the last good run",
                _cmds_prior,
                parse_prior,
                partial_prior,
            ),
            Step(
                "pack",
                "./p data publish: data pack as a release on the private repo (--pack, or the last one is over 7 days old)",
                _cmds_pack,
                parse_pack,
                skip_if=_pack_skip,
                retry_network=False,
                partial_rc=1,  # a failed upload alerts (exit 5) but does not fail the cycle
                timeout_partial=True,
            ),
        )
    }


SINCE_STEPS = ("github", "prior")  # the steps whose command takes its --since from last_ok


def seed_since(state: dict[str, Any], date: str) -> list[str]:
    """--since on a fresh machine: give the date-based steps a last_ok. A step with a real one keeps it."""
    try:
        when = dt.datetime.fromisoformat(date).astimezone()
    except ValueError:
        raise SystemExit(
            f"chores: --since wants YYYY-MM-DD or an ISO time (got {date!r})"
        ) from None
    seeded = [n for n in SINCE_STEPS if not state["last_ok"].get(n)]
    for name in seeded:
        state["last_ok"][name] = when.isoformat(timespec="seconds")
    return seeded


# ---------------------------------------------------------------- state
def chores_dir() -> Path:
    env = flags.get("PRINCIPIA_CHORES_DIR")
    return Path(env) if env else paths.LOG / "chores"


def now_iso() -> str:
    return dt.datetime.now(dt.timezone.utc).astimezone().isoformat(timespec="seconds")


def new_state() -> dict[str, Any]:
    return {
        "version": STATE_VERSION,
        "last_ok": {},
        "last_counts": {},
        "site_tree": None,
        "cycle": None,
        "runs": [],
    }


def load_state(d: Path) -> tuple[dict[str, Any], str | None]:
    """-> (state, warning). A corrupt or foreign state file is moved aside and a fresh one used (last-success dates are lost)."""
    f = d / "state.json"
    if not f.is_file():
        return new_state(), None
    try:
        s = json.loads(f.read_text())
        if (
            not isinstance(s, dict)
            or s.get("version") != STATE_VERSION
            or not isinstance(s.get("last_ok"), dict)
        ):
            raise ValueError("not a chores state file of this version")
    except (OSError, ValueError) as e:
        aside = d / f"state.corrupt-{int(time.time())}.json"
        try:
            f.rename(aside)
        except OSError:
            pass
        return (
            new_state(),
            f"state file unreadable ({e}); moved to {aside.name}, starting fresh (last-success dates are lost)",
        )
    for k, v in new_state().items():
        s.setdefault(k, v)
    return s, None


def save_state(d: Path, state: dict[str, Any]) -> None:
    d.mkdir(parents=True, exist_ok=True)
    tmp = d / f"state.json.tmp{os.getpid()}"
    tmp.write_text(json.dumps(state, indent=1, sort_keys=True) + "\n")
    os.replace(tmp, d / "state.json")


class Locked(RuntimeError):
    pass


def acquire_lock(d: Path) -> Path:
    d.mkdir(parents=True, exist_ok=True)
    lock = d / "chores.lock"
    for _ in range(2):
        try:
            fd = os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
        except FileExistsError:
            try:
                pid = int(lock.read_text().strip() or 0)
                os.kill(pid, 0)
            except (ValueError, ProcessLookupError, OSError):
                lock.unlink(missing_ok=True)  # stale: its process is gone
                continue
            raise Locked(f"another chores run holds {lock} (pid {pid})") from None
        with os.fdopen(fd, "w") as fh:
            fh.write(str(os.getpid()))
        return lock
    raise Locked(f"cannot take {lock}")


# ---------------------------------------------------------------- running a step
TIMEOUT_RC = 124  # as timeout(1)
TIMEOUT_MARK = "[chores] timeout after "


def run_subprocess(
    argv: list[str], cwd: Path, logfile: Path, timeout: float | None = None
) -> int:
    with open(logfile, "ab") as fh:
        line = f"{CMD_MARK}{shlex.join(argv)}".replace("\n", " ")
        fh.write(f"\n{line}\n".encode())
        fh.flush()
        try:
            proc = subprocess.Popen(
                argv,
                cwd=cwd,
                stdout=fh,
                stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL,
                env=flags.environ(
                    {"PRINCIPIA_CHORES_STEP": logfile.stem}
                ),  # asks for a CHORES-STATUS line
                start_new_session=True,  # so a timeout can stop the step's children too
            )
        except OSError as e:
            fh.write(f"cannot start: {e}\n".encode())
            return 127
        try:
            return proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except OSError:
                proc.kill()
            proc.wait()
            fh.write(f"\n{TIMEOUT_MARK}{fmt_secs(timeout or 0)}\n".encode())
            return TIMEOUT_RC


def _raw_since(logfile: Path, offset: int) -> str:
    try:
        with open(logfile, "rb") as fh:
            fh.seek(offset)
            return fh.read().decode("utf-8", "replace")
    except OSError:
        return ""


def _tail_since(logfile: Path, offset: int) -> str:
    try:
        with open(logfile, "rb") as fh:
            fh.seek(offset)
            text = fh.read().decode("utf-8", "replace")
    except OSError:
        return ""
    # the command lines we log ("$ cmd", one line each) and our own notes are not command output
    return "\n".join(
        ln for ln in text.splitlines() if not ln.startswith((CMD_MARK, "[chores]"))
    )


def execute(
    step: Step, ctx: Ctx, runner: Runner, sleep: Callable[[float], None], retries: int
) -> dict[str, Any]:
    """Run a step's commands in order (stop at the first non-zero exit), retrying network failures with backoff."""
    logfile = ctx.rundir / f"{step.name}.log"
    ctx.rundir.mkdir(parents=True, exist_ok=True)
    rec: dict[str, Any] = {"started": now_iso(), "attempts": 0, "log": str(logfile)}
    t0 = time.time()
    waits = list(BACKOFF_S)[: max(retries, 0)]
    said: dict[str, Any] | None = None
    while True:
        rec["attempts"] += 1
        offset = logfile.stat().st_size if logfile.exists() else 0
        rc = 0
        limit = timeout_for(step, ctx.opts)
        started = time.time()
        saw_partial = False
        for argv in step.commands(ctx):
            left = None if limit is None else max(1.0, limit - (time.time() - started))
            rc = (
                runner(argv, ctx.root, logfile, left)
                if left
                else runner(argv, ctx.root, logfile)
            )
            if rc != 0 and rc == step.partial_rc:
                saw_partial, rc = True, 0  # go on (the stats line); partial at the end
            elif rc != 0:
                break
        out = _tail_since(logfile, offset)
        said = chores_status.parse(out)  # the step's own CHORES-STATUS lines, if any
        rec["rc"] = rc
        if rc == TIMEOUT_RC and TIMEOUT_MARK in _raw_since(logfile, offset):
            rec["status"], rec["timeout"] = (
                "partial" if step.timeout_partial else "failed",
                True,
            )
            rec["detail"] = (
                f"timeout after {fmt_secs(limit or 0)} (--timeout {step.name}=MINUTES to change)"
            )
            print(f"chores: {step.name}: {rec['detail']}", file=sys.stderr)
        elif rc != 0 and step.retry_network and NETWORK_RX.search(out):
            if waits:
                w = waits.pop(0)
                with open(logfile, "a") as fh:
                    fh.write(
                        f"[chores] network error; retry {rec['attempts']} after {w:.0f}s\n"
                    )
                sleep(w)
                continue
            rec["status"], rec["network"] = "failed", True
        elif rc != 0:
            rec["status"] = "failed"
            why = (said or {}).get("detail") or step.fail_why(out)
            if why:
                rec["detail"] = why
        else:
            # the step's status line first, the regexes as a fallback; the worse of the two wins
            why = step.partial(out) or (step.fail_why(out) if saw_partial else None)
            st = "partial" if why or saw_partial else "ok"
            if said:
                st = chores_status.worst(st, said["status"])
                why = said["detail"] or why
            rec["status"] = st
            if why and st != "ok":
                rec["detail"] = why
        break
    rec["counts"] = step.parse(_tail_since(logfile, 0))
    if said and said["counts"]:
        rec["reported"] = said["counts"]  # what the step's status line counted (kept apart from the parsed counts)
    rec["seconds"] = round(time.time() - t0, 1)
    rec["ended"] = now_iso()
    return rec


# ---------------------------------------------------------------- planning
def parse_names(spec: str | None, what: str) -> list[str]:
    names = [x.strip() for x in (spec or "").split(",") if x.strip()]
    bad = [x for x in names if x not in STEP_NAMES]
    if bad:
        raise SystemExit(
            f"chores: unknown step(s) for {what}: {', '.join(bad)}; steps: {', '.join(STEP_NAMES)}"
        )
    return names


def fmt_secs(s: float) -> str:
    s = int(round(s))
    return f"{s}s" if s < 120 else (f"{s // 60}m" if s < 7200 else f"{s / 3600:.1f}h")


def status_word(rec: dict[str, Any]) -> str:
    st = rec.get("status", "?")
    return "failed (network)" if st == "failed" and rec.get("network") else st


def decide(
    steps: dict[str, Step], ctx: Ctx, opts: argparse.Namespace, cycle: dict[str, Any]
) -> list[tuple[str, str, str]]:
    """-> [(step, 'run'|'skip', why)] in order. Pure: touches nothing."""
    only, skip = set(opts.only_l), set(opts.skip_l)
    frm = opts.from_step
    started = frm is None
    done = cycle["steps"]
    plan: list[tuple[str, str, str]] = []
    will_ok: set[str] = {
        n
        for n, r in done.items()
        if r.get("status") in OK_STATES and (opts.resume or r.get("carried"))
    }
    for name in STEP_NAMES:
        step = steps[name]
        if name == frm:
            started = True
        if not started:
            plan.append((name, "skip", f"before --from {frm}"))
            continue
        if only and name not in only:
            plan.append((name, "skip", "not in --only"))
            continue
        if name in skip:
            plan.append((name, "skip", "--skip"))
            continue
        if opts.resume and name in will_ok and name not in opts.redo_l:
            plan.append((name, "skip", f"already {done[name]['status']} in this cycle"))
            continue
        why_not = step.skip_if(ctx) if name not in opts.redo_l else None
        if why_not:
            plan.append((name, "skip", why_not))
            will_ok.add(name)  # nothing to do counts as done for the steps that need it
            continue
        missing = [n for n in step.needs if n not in will_ok]
        if missing and name == "publish":
            plan.append(
                (
                    name,
                    "skip",
                    f"blocked: {', '.join(missing)} not done in this cycle (run them first)",
                )
            )
            continue
        if missing:
            plan.append(
                (name, "skip", f"blocked: {', '.join(missing)} not done in this cycle")
            )
            continue
        plan.append((name, "run", "; ".join(ctx_why(step, ctx))))
        will_ok.add(name)
    return plan


def ctx_why(step: Step, ctx: Ctx) -> list[str]:
    """The step's commands for --dry-run, paths relative to the checkout (the interpreter shown as python3)."""
    root = str(ctx.root) + os.sep

    def show(a: str) -> str:
        return "python3" if a == ctx.py else a.removeprefix(root)

    last = ctx.last_ok(step.name)
    cmds = [" ".join(shlex.quote(show(a)) for a in c) for c in step.commands(ctx)]
    return [
        " ; ".join(cmds) + (f"   [last ok {last[:16]}]" if last else "   [never ok]")
    ]


# ---------------------------------------------------------------- the run
@dataclass
class Result:
    code: int = 0
    lines: list[str] = field(default_factory=list)
    run_id: str = ""
    summary: str = ""


def _disk_ok(root: Path) -> str | None:
    try:
        guard.check_disk(str(root), guard.MIN_FREE_GB, what="chores: refusing to start")
        guard.check_disk(
            str(chores_dir()), guard.MIN_FREE_GB, what="chores: refusing to start"
        )
    except guard.DiskLow as e:
        return str(e)
    return None


def _new_cycle() -> dict[str, Any]:
    return {
        "id": dt.datetime.now().strftime("%Y%m%dT%H%M%S"),
        "started": now_iso(),
        "steps": {},
        "accept_eval": None,
    }


def carry_over(
    state: dict[str, Any], prev: dict[str, Any] | None, frm: str
) -> dict[str, dict[str, Any]]:
    """Steps before `--from frm` that count as done in the new cycle (so later steps are not blocked by them).

    A step before frm is carried when its last ok (in the previous cycle, else `last_ok`) is newer than the last
    publish: its result is real and not yet in a release. Nothing is carried that a publish has already shipped.
    """
    pub = (state.get("last_ok") or {}).get("publish") or ""
    psteps = (prev or {}).get("steps") or {}
    published = (psteps.get("publish") or {}).get("status") == "ok"
    out: dict[str, dict[str, Any]] = {}
    for name in STEP_NAMES[: STEP_NAMES.index(frm)]:
        rec = psteps.get(name) or {}
        ended = ""
        if rec.get("status") in OK_STATES and not published:
            ended = rec.get("ended") or now_iso()
        ended = ended or (state.get("last_ok") or {}).get(name) or ""
        if ended and ended > pub:
            out[name] = {
                "status": "ok",
                "detail": "carried over (--from)",
                "ended": ended,
                "carried": True,
                "counts": {},
            }
    return out


def run_chores(
    opts: argparse.Namespace,
    steps: dict[str, Step] | None = None,
    root: Path | None = None,
    runner: Runner = run_subprocess,
    sleep: Callable[[float], None] = time.sleep,
    say: Callable[[str], None] = print,
    doctor: Doctor | None = None,
) -> Result:
    if doctor is None and steps is None:  # the real pipeline: step 0 checks inputs and logins (principia/datadoctor.py)
        from principia import datadoctor

        doctor = datadoctor.step0
    steps = steps or default_steps()
    root = root or paths.ROOT
    d = chores_dir()
    res = Result()
    opts.only_l, opts.skip_l = (
        parse_names(opts.only, "--only"),
        parse_names(opts.skip, "--skip"),
    )
    opts.redo_l = parse_names(opts.redo, "--redo")
    opts.from_step = (
        (parse_names(opts.from_step, "--from") or [None])[0] if opts.from_step else None
    )
    opts.extra_args = parse_extra(opts.arg)
    state, warn = load_state(d)
    if warn:
        say(f"chores: {warn}")
    cycle = state.get("cycle")
    prev_cycle = cycle
    # --redo on a finished cycle reuses it: its index/eval results stand, only the named steps run
    reopen = bool(opts.redo_l and cycle and not _cycle_open(cycle))
    if not (opts.resume or opts.redo_l) or not cycle or not (reopen or _cycle_open(cycle)):
        if opts.resume and cycle and not _cycle_open(cycle):
            say("chores: the last cycle finished; starting a new one")
        if (opts.resume or opts.redo_l) and not cycle:
            say("chores: no cycle to resume; starting a new one")
        cycle = _new_cycle()
        opts.resume = False
        cycle["from"] = opts.from_step
        cycle["only"] = list(opts.only_l)
        if opts.from_step:
            cycle["steps"].update(carry_over(state, prev_cycle, opts.from_step))
    else:
        opts.resume = True  # --redo alone continues the open cycle too
        # a resumed cycle keeps the scope it was opened with, unless this call names its own
        opts.from_step = opts.from_step or cycle.get("from")
        opts.only_l = opts.only_l or list(cycle.get("only") or [])
        if reopen:
            opts.from_step, opts.only_l = None, list(opts.redo_l)
    run_id = dt.datetime.now().strftime("%Y%m%dT%H%M%S")
    res.run_id = run_id
    if opts.since:  # after carry_over: a seeded date is not a finished step
        seeded = seed_since(state, opts.since)
        kept = [n for n in SINCE_STEPS if n not in seeded]
        say(
            f"chores: --since {opts.since} seeds {', '.join(seeded) or 'nothing'}"
            + (f"; {', '.join(kept)} keep their own last run" if kept else "")
        )
    ctx = Ctx(root=root, rundir=d / run_id, state=state, opts=opts)
    if opts.accept_eval:
        cycle["accept_eval"] = opts.accept_eval
    plan = decide(steps, ctx, opts, cycle)
    opts.index_planned = any(n == "index" and a == "run" for n, a, _ in plan)
    plan = decide(steps, ctx, opts, cycle)  # again: the listed commands depend on it
    if opts.dry_run:
        say(
            f"chores plan (cycle {'resumed' if opts.resume else 'new'}; nothing is run or written):"
        )
        for name, act, why in plan:
            say(f"  {name:8s} {act:4s} {why}")
        if cycle.get("accept_eval"):
            say(f"  eval gate accepted by --accept-eval: {cycle['accept_eval']}")
        return res
    if not any(act == "run" for _, act, _ in plan):
        say(
            "chores: nothing to run ("
            + "; ".join(f"{n}: {w}" for n, _, w in plan[:3])
            + " ...)"
        )
        blocked = [f"{n}: {w}" for n, a, w in plan if w.startswith("blocked:")]
        if blocked:
            print("chores: " + "; ".join(blocked), file=sys.stderr)
            res.code = 1
        return res
    low = _disk_ok(root)
    if low:
        say(low)
        res.code = 3
        return res
    after_ok = None
    if doctor is not None:
        rc, after_ok = doctor(opts, [n for n, a, _ in plan if a == "run"], say)
        if rc:
            res.code = rc
            return res
    try:
        lock = acquire_lock(d)
    except Locked as e:
        say(f"chores: {e}")
        res.code = 4
        return res
    run = {"id": run_id, "started": now_iso(), "argv": opts.argv, "results": {}}
    try:
        cycle.setdefault("steps", {})
        cycle["finished"] = False  # stays so if this process dies: --resume continues it
        state["cycle"] = cycle
        save_state(d, state)
        failed_here: list[str] = []
        stop = False
        for name, act, why in plan:
            step = steps[name]
            if act == "skip":
                if why.startswith("blocked:"):
                    reason = why.removeprefix("blocked: ")
                    cycle["steps"][name] = {"status": "blocked", "detail": reason}
                    say(f"{name} blocked: {reason}")
                    print(f"chores: {name} blocked: {reason}", file=sys.stderr)
                    continue
                if why.startswith("site/ unchanged"):
                    cycle["steps"][name] = {
                        "status": "unchanged",
                        "detail": why,
                        "ended": now_iso(),
                    }
                    say(f"{name} skipped: {why}")
                continue
            if stop:
                cycle["steps"][name] = {
                    "status": "blocked",
                    "detail": "an earlier step failed",
                }
                say(
                    f"{name} not run: an earlier step failed (use --resume, or --keep-going)"
                )
                continue
            # a step whose prerequisite failed in this run is blocked, not run
            bad = [n for n in step.needs if n in failed_here]
            if bad:
                cycle["steps"][name] = {
                    "status": "blocked",
                    "detail": f"{', '.join(bad)} failed",
                }
                say(f"{name} blocked: {', '.join(bad)} failed")
                print(
                    f"chores: {name} blocked: {', '.join(bad)} failed", file=sys.stderr
                )
                continue
            rec = execute(step, ctx, runner, sleep, opts.retries)
            if (
                name == "eval"
                and rec["status"] == "failed"
                and cycle.get("accept_eval")
                and "regressed" in rec["counts"]
            ):
                rec["status"] = "accepted"
                rec["detail"] = f"eval gate accepted: {cycle['accept_eval']}"
            _after_step(name, rec, state, cycle, ctx)
            cycle["steps"][name] = rec
            run["results"][name] = rec["status"]
            say(step_line(name, rec, d / run_id))
            save_state(d, state)
            if (
                rec["status"] == "partial"
            ):  # go as far as we can: later steps still run, the run exits PARTIAL_RC
                print(
                    f"chores: {name} PARTIAL: {rec.get('detail') or 'part of it failed'}",
                    file=sys.stderr,
                )
            if rec["status"] == "failed":
                failed_here.append(name)
                if not opts.keep_going:
                    stop = True
        cycle["finished"] = True
        run["ended"] = now_iso()
        state["runs"] = ([*state.get("runs", []), run])[-KEEP_RUNS:]
        save_state(d, state)
        res.summary = write_summary(d / run_id, state, cycle, run_id, plan, warn)
        say(res.summary.rstrip())
        stat = [r.get("status") for r in cycle["steps"].values()]
        res.code = (
            1
            if failed_here or "failed" in stat or "blocked" in stat
            else PARTIAL_RC
            if "partial" in stat
            else 0
        )
        if after_ok is not None and res.code in (0, PARTIAL_RC):
            after_ok()
    finally:
        lock.unlink(missing_ok=True)
    return res


def _cycle_open(cycle: dict[str, Any]) -> bool:
    steps = cycle.get("steps", {})
    return cycle.get("finished") is False or any(
        r.get("status") in ("failed", "partial", "blocked") for r in steps.values()
    )


def parse_extra(items: list[str] | None) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for it in items or []:
        name, _, rest = it.partition("=")
        if name not in STEP_NAMES or not _:
            raise SystemExit(
                f"chores: --arg wants STEP=ARGS with STEP one of {', '.join(STEP_NAMES)} (got {it!r})"
            )
        out.setdefault(name, []).extend(shlex.split(rest))
    return out


def _after_step(
    name: str,
    rec: dict[str, Any],
    state: dict[str, Any],
    cycle: dict[str, Any],
    ctx: Ctx,
) -> None:
    if rec["status"] not in ("ok", "accepted"):
        return
    if rec["status"] == "ok":
        state["last_ok"][name] = rec["ended"]
    if name == "site":
        tree = _site_tree(ctx.root)
        if tree:
            state["site_tree"] = tree
    if name == "publish" and rec["counts"].get("sources"):
        state["prev_counts"] = state.get("last_counts") or {}
        state["last_counts"] = {
            "version": rec["counts"].get("version"),
            "sources": rec["counts"]["sources"],
        }


def step_line(name: str, rec: dict[str, Any], rundir: Path) -> str:
    st = status_word(rec)
    head = f"{name} {st} {fmt_secs(rec.get('seconds', 0))}"
    if st.startswith("failed") or st == "partial":
        why = rec.get("detail") or f"exit {rec.get('rc')}"
        return f"{head}: {why}; see {rundir}/{name}.log"
    if st == "blocked":
        return f"{head}: {rec.get('detail') or 'a prerequisite is not done'}"
    return head + (": " + counts_text(name, rec) if counts_text(name, rec) else "")


def counts_text(name: str, rec: dict[str, Any]) -> str:
    c = rec.get("counts") or {}
    if rec.get("status") == "accepted":
        return rec.get("detail", "")
    bits: list[str] = []
    if name == "notes" and c:
        bits.append(
            f"{c['new_pages']} new pages, {c['notes_indexed']} note ids indexed"
        )
    elif name == "papers" and c:
        bits.append(", ".join(f"{v} {k.replace('_', ' ')}" for k, v in c.items()))
    elif name == "library" and c:
        bits.append(f"{c['sources_ok']}/{c['sources']} sources ok")
    elif name == "github" and c:
        bits.append(f"{c['repos']} new or updated repos")
    elif name == "index" and c:
        bits.append(f"{c['records']} records, {c['chunks']} body chunks")
    elif name == "eval" and c:
        bits.append(
            f"{c['regressed']} regressed, {c['improved']} improved, {c['new']} new"
        )
    elif name == "publish" and c:
        bits.append(
            f"release {c.get('release', '?')}"
            + (f", {c['records']} records" if c.get("records") else "")
        )
    elif name == "site" and c:
        bits.append(c["line"])
    elif name == "graph" and c:
        bits.append("graph built")
    elif name == "pack" and c:
        bits.append(c.get("skipped") or f"published {c['release']}")
    elif name == "prior" and c:
        bits.append(
            f"{c['swept']} notes swept, {c['candidates']} candidates >= {c['min_score']:g}"
        )
    if rec.get("detail"):
        bits.append(rec["detail"])
    return "; ".join(bits)


def source_deltas(
    state: dict[str, Any], rec: dict[str, Any], prev: dict[str, int]
) -> str:
    cur = (rec.get("counts") or {}).get("sources") or {}
    if not cur:
        return ""
    parts = []
    for s in sorted(cur):
        d = cur[s] - prev.get(s, cur[s])
        parts.append(
            f"{s} {cur[s]}" + (f" ({d:+d})" if prev.get(s) is not None and d else "")
        )
    return ", ".join(parts)


def write_summary(
    rundir: Path,
    state: dict[str, Any],
    cycle: dict[str, Any],
    run_id: str,
    plan: list[tuple[str, str, str]],
    warn: str | None,
) -> str:
    L = [f"# chores {run_id}", ""]
    if warn:
        L += [f"WARNING: {warn}", ""]
    steps = cycle["steps"]
    for name in STEP_NAMES:
        r = steps.get(name)
        if r is None:
            why = next(
                (w for n, a, w in plan if n == name and a == "skip"),
                "not in this cycle",
            )
            L.append(f"- {name}: not run ({why})")
            continue
        L.append(f"- {name}: {step_line(name, r, rundir)}")
    pub = steps.get("publish") or {}
    prev = (state.get("prev_counts") or {}).get("sources", {})
    delta = source_deltas(state, pub, prev)
    if delta:
        L += [
            "",
            f"Records per source in the snapshot (vs the previous release): {delta}",
        ]
    if steps.get("eval", {}).get("status") == "accepted" or cycle.get("accept_eval"):
        L += ["", f"Eval gate accepted by hand: {cycle.get('accept_eval')}"]
    left: list[str] = []
    g = steps.get("graph") or {}
    if g.get("status") == "ok":
        left.append(
            f"publish the knowledge graph artifact ({(g.get('counts') or {}).get('graph', 'work/kg/index.html')})"
        )
    p = steps.get("prior") or {}
    if p.get("status") in ("ok", "partial") and (p.get("counts") or {}).get("candidates"):
        left.append(
            f"judge {p['counts']['candidates']} prior-art candidates in {p['counts']['file']} (docs/PRIOR-SWEEP.md)"
        )
    if (
        steps.get("notes", {}).get("status") == "ok"
        or steps.get("papers", {}).get("status") == "ok"
    ):
        left.append("post the digest")
    bad = [
        n
        for n in STEP_NAMES
        if steps.get(n, {}).get("status") in ("failed", "partial", "blocked")
    ]
    if bad:
        left.insert(0, f"fix and `./p chores --resume`: {', '.join(bad)}")
    L += ["", "Agent steps left: " + ("; ".join(left) if left else "none")]
    text = "\n".join(L) + "\n"
    rundir.mkdir(parents=True, exist_ok=True)
    (rundir / "SUMMARY.md").write_text(text)
    return text


def status_text(d: Path) -> str:
    state, warn = load_state(d)
    L = [warn] if warn else []
    last = state.get("last_ok", {})
    L.append(
        "last good run: "
        + (
            ", ".join(f"{n} {last[n][:16]}" for n in STEP_NAMES if n in last)
            or "none yet"
        )
    )
    c = state.get("cycle")
    if c:
        L.append(
            f"cycle {c['id']}: "
            + ", ".join(f"{n} {status_word(r)}" for n, r in c.get("steps", {}).items())
        )
    return "\n".join(L)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        prog="./p chores",
        description="the whole refresh cycle ("
        + ", ".join(STEP_NAMES)
        + "), resumable; quiet: one line per step and a summary. "
        "State: log/chores/state.json (or $PRINCIPIA_CHORES_DIR). Long run: ./p jobs run chores --owner <you> -- ./p chores",
    )
    ap.add_argument("--only", metavar="A,B", help="only these steps")
    ap.add_argument("--skip", metavar="A,B", help="leave these steps out")
    ap.add_argument(
        "--from", dest="from_step", metavar="STEP", help="start at this step"
    )
    ap.add_argument(
        "--resume",
        action="store_true",
        help="continue the open cycle: steps already ok are not repeated",
    )
    ap.add_argument(
        "--redo",
        metavar="A,B",
        help="run these again even if ok (continues the open cycle; in a finished one only these run, "
        "and its ok index/eval count, so --redo publish does not rebuild)",
    )
    ap.add_argument(
        "--since",
        metavar="DATE",
        help="fresh machine: start "
        + " and ".join(SINCE_STEPS)
        + " from this date (only where they never ran; kept in state.json)",
    )
    ap.add_argument(
        "--pack",
        action="store_true",
        help="publish a data pack at the end even if the newest release is fresh",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="print the plan with commands and why; touch nothing",
    )
    ap.add_argument(
        "--keep-going",
        action="store_true",
        help="after a failure still run steps that do not need the failed one",
    )
    ap.add_argument(
        "--accept-eval",
        metavar="REASON",
        help="let publish run although the eval gate failed; the reason is recorded",
    )
    ap.add_argument(
        "--allow-shrink",
        metavar="SOURCE",
        action="append",
        default=[],
        help="pass to publish_index.sh (repeatable; only when intended)",
    )
    ap.add_argument(
        "--allow-failed",
        metavar="SOURCE",
        action="append",
        default=[],
        help="index: a source with a known outage (repeatable); it keeps its last good rows and does not make the "
        "step partial. Any other source that fails to load still does",
    )
    ap.add_argument(
        "--max-pages",
        type=int,
        default=200,
        help="notes: pages per scan (default %(default)s)",
    )
    ap.add_argument(
        "--workers",
        type=int,
        default=2,
        help="prior: sweep processes (default %(default)s, max 4)",
    )
    ap.add_argument(
        "--no-fringe", action="store_true", help="papers: leave out --fringe"
    )
    ap.add_argument(
        "--arg",
        metavar="STEP=ARGS",
        action="append",
        default=[],
        help='extra flags for a step, e.g. --arg library="--big"',
    )
    ap.add_argument(
        "--timeout",
        metavar="[STEP=]MINUTES",
        action="append",
        default=[],
        help="kill a step that runs longer and fail it (repeatable; bare number = every step; 0 = no limit; "
        "defaults: index/eval/site/graph 30m, publish 60m, network fetch steps 2-3h, pack 2h, prior 4h)",
    )
    ap.add_argument(
        "--retries",
        type=int,
        default=len(BACKOFF_S),
        help="network retries per step (backoff 30s, 2m, 5m; default %(default)s)",
    )
    ap.add_argument(
        "--status", action="store_true", help="print the state in one line and exit"
    )
    ap.add_argument(
        "--doctor",
        action="store_true",
        help="check inputs (missing, or >5%% smaller than the last good manifest/cycle) and logins, then exit; "
        "also runs as step 0 of every run",
    )
    ap.add_argument(
        "--allow-small",
        nargs=2,
        metavar=("ENTRY", "REASON"),
        action="append",
        default=[],
        help="accept an intended shrink of one input (repeatable)",
    )
    return ap


# ---------------------------------------------------------------- telling someone
EXIT_MEANING = {
    1: "a step failed or is blocked",
    3: "refused: low disk",
    4: "refused: another chores run holds the lock",
    PARTIAL_RC: "partial: a step finished only in part",
}
NOTIFY_TIMEOUT_S = 120.0


def alert_text(res: Result, said: list[str]) -> str:
    head = f"chores {res.run_id or '?'} exited {res.code} ({EXIT_MEANING.get(res.code, 'failed')}) at {now_iso()}"
    body = res.summary.rstrip() or "\n".join(said[-20:])
    return f"{head}\n\n{body}\n"


def raise_alert(
    d: Path,
    res: Result,
    said: list[str],
    notify: str | None = None,
    run: Callable[..., Any] = subprocess.run,
) -> list[str]:
    """After a run: on a non-zero exit write <run>/ALERT and the latest copy log/chores/ALERT, then pipe the text to
    the $PRINCIPIA_CHORES_NOTIFY command if one is set (never anything external by default). A clean run removes the
    latest ALERT. Returns the stderr lines to print; a failing hook never changes the exit code."""
    latest = d / "ALERT"
    if res.code == 0:
        latest.unlink(missing_ok=True)
        return []
    text = alert_text(res, said)
    out: list[str] = []
    try:
        if res.run_id:
            (d / res.run_id).mkdir(parents=True, exist_ok=True)
            (d / res.run_id / "ALERT").write_text(text)
        d.mkdir(parents=True, exist_ok=True)
        latest.write_text(text)
        out.append(f"chores: ALERT written to {latest}")
    except OSError as e:
        out.append(f"chores: cannot write the ALERT file: {e}")
    if notify:
        env = {
            **os.environ,
            "CHORES_EXIT": str(res.code),
            "CHORES_RUN": res.run_id,
            "CHORES_ALERT": str(latest),
        }
        try:
            r = run(
                shlex.split(notify),
                input=text,
                text=True,
                env=env,
                timeout=NOTIFY_TIMEOUT_S,
                capture_output=True,
            )
            if r.returncode != 0:
                out.append(
                    f"chores: notify hook exited {r.returncode}: {(r.stderr or '').strip()[-200:]}"
                )
        except (OSError, ValueError, subprocess.TimeoutExpired) as e:
            out.append(f"chores: notify hook did not run: {e}")
    return out


def main(argv: list[str] | None = None) -> int:
    av = list(sys.argv[1:] if argv is None else argv)
    opts = build_parser().parse_args(av)
    opts.argv = av
    opts.workers = max(1, min(4, opts.workers))
    if isinstance(sys.stdout, io.TextIOWrapper):
        sys.stdout.reconfigure(line_buffering=True)  # a job log shows each step as it ends
    if opts.status:
        print(status_text(chores_dir()))
        return 0
    if opts.doctor:
        from principia import datadoctor

        return datadoctor.main_doctor(opts)
    said: list[str] = []

    def say(line: str) -> None:
        print(line)
        said.append(line)

    res = run_chores(opts, say=say)
    if not opts.dry_run:
        for line in raise_alert(
            chores_dir(), res, said, flags.get("PRINCIPIA_CHORES_NOTIFY")
        ):
            print(line, file=sys.stderr)
    return res.code

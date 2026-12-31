"""`./p chores --doctor` (also step 0 of every chores run): are the inputs and logins there before the night starts?

Refuses (exit 1, naming the entry with expected and actual counts) when
  - a required input is missing (REQUIRED), or
  - a guarded input (GUARDED) is gone or more than TOLERANCE smaller than in the last good manifest
    (<data root>/log/data_manifest.json, written by `./p data pack|unpack`) or the last successful chores cycle
    (<chores dir>/doctor.json, written when a cycle ends ok or partial), or
  - a login or tool that a planned step needs is absent (NEEDS: every run -> python3 >= 3.11; publish -> gh, hf;
    site -> gh, node, rsync, an export checkout). Every missing tool is printed with its fix (FIX).
In a session that may not write GitHub releases (cloud), publish gets a note ("HF only"), not a refusal.
Only presence is reported for logins (`gh auth status`, `hf auth whoami`): no account names, no tokens.
  - publish is planned but the unified index has no rows (a fresh machine: it is derived, never packed), so a source
    that fails has no last good rows to fall back on (`--allow-small unified_db REASON` accepts it).
A refusal prints CHORES-STATUS (principia/chores_status.py) and, through chores, writes log/chores/ALERT.
`--allow-small ENTRY REASON` accepts one intended shrink (the reason is printed and saved with the next good cycle).
"""

from __future__ import annotations

import argparse
import datetime as dt
import functools
import json
import shutil
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

from principia import datapack, paths

TOLERANCE = 0.05
REQUIRED = ("index", "library", "notes_cache", "lit_cache", "config")
GUARDED = (
    "index",
    "fringe",
    "library",
    "notes_cache",
    "lit_cache",
    "lean_cache",
    "lean_attached",
    "zenodo_lean",
    "cards",
    "kg_raw",
    "oeis_bulk",
    "fringe_pool",
    "seen",
    "latex_statements",
)
# step -> tools it needs; "*" = every run (./p runs the system `python3 -I`, not .venv)
NEEDS: dict[str, tuple[str, ...]] = {
    "*": ("python3",),
    "publish": ("gh", "hf"),
    "site": ("gh", "node", "rsync", "export"),
}
FIX: dict[str, str] = {
    "gh": "gh auth login (install: https://cli.github.com)",
    "hf": "uv sync (installs huggingface_hub into .venv, group publish), then .venv/bin/hf auth login (or HF_TOKEN)",
    "node": "install Node.js 18+ (site tests and ./p farmhand search)",
    "rsync": "apt-get update && apt-get install -y rsync (sudo if not root; tools/cloud-setup.sh does it); "
    "needed by the site step (farmhand deploy) and ./p pub (tools/pubsync.sh)",
    "perl": "apt-get install -y perl (tools/pubsync.sh, ./p pub)",
    "python3": "system python3 >= 3.11 on PATH (./p runs `python3 -I`; uv python install 3.13 does not add it to PATH)",
    "uv": "curl -LsSf https://astral.sh/uv/install.sh | sh, then uv sync",
    "export": "set PRINCIPIA_EXPORT_DIR or principia.toml [paths] export_dir to the public export checkout",
}
GOOD_NAME = "doctor.json"
FIRST_BUILD = "unified_db"  # derived, never packed: absent on a fresh machine, so failed sources have no fallback rows


def prior_rows(root: Path) -> bool:
    """True when the unified index under root has rows (the last good rows a failing source falls back on)."""
    p = root / paths.REGISTRY[FIRST_BUILD][0]
    return p.is_file() and bool(paths._count(FIRST_BUILD, p))


Say = Callable[[str], None]


def _ok_run(argv: list[str]) -> bool:
    try:
        return subprocess.run(argv, capture_output=True, timeout=30).returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def _emit(status: str, detail: str = "") -> None:
    """A CHORES-STATUS line (principia/chores_status.py, when this checkout has it; a no-op outside a chores step)."""
    import importlib

    try:  # by name: a branch cut before main's 0e076cb8 has no chores_status
        mod: Any = importlib.import_module("principia.chores_status")
    except ImportError:
        return
    mod.emit(status, detail)


def tool_checks() -> dict[str, bool]:
    """name -> present. Logins are checked by exit code only; their output is discarded."""
    from principia import hf_upload

    hf = hf_upload.hf_bin()
    try:
        from principia import pub

        d, _how = pub.export_dir_source()
        export = bool(d and (Path(d) / ".git").exists())
    except Exception:  # noqa: BLE001 - reported as missing
        export = False
    return {
        "gh": bool(shutil.which("gh"))
        and (
            _ok_run(["gh", "auth", "status"]) or _ok_run(["gh", "api", "rate_limit"])
        ),  # cloud: proxy token, REST only
        "hf": bool(hf)
        and (
            _ok_run([hf or "hf", "auth", "whoami"]) or hf_upload.proxy_injects_token()
        ),  # cloud: the proxy adds the key
        "node": bool(shutil.which("node")),
        "uv": bool(shutil.which("uv")),
        "rsync": bool(shutil.which("rsync")),
        "perl": bool(shutil.which("perl")),
        "python3": bool(shutil.which("python3"))
        and _ok_run(
            ["python3", "-I", "-c", "import sys; sys.exit(sys.version_info < (3, 11))"]
        ),
        "export": export,
    }


HF_ONLY_NOTE = "  publish: github releases: refused in this session; publish will do HF only"


def releases_refused() -> bool:
    """Side-effect-free probe (index_release.releases_refused), bounded to 30 s."""
    from principia import index_release, publish_config

    gh = functools.partial(index_release.run_gh, timeout=30)
    return index_release.releases_refused(publish_config.repo(), gh)


def _metrics(a: dict[str, Any], b: dict[str, Any]) -> list[tuple[str, int, int]]:
    """[(what, baseline, now)] for two disk_stats rows: records when counted, files when the baseline had more than
    one (a directory: records may count only its top level), bytes for a single file without records. Empty when the
    baseline had nothing."""
    if not a.get("exists"):
        return []
    out = []
    if a.get("records") is not None:
        out.append(("records", int(a["records"]), int(b.get("records") or 0)))
    if a.get("files", 0) > 1:
        out.append(("files", int(a["files"]), int(b.get("files") or 0)))
    if not out:
        out.append(("bytes", int(a.get("bytes") or 0), int(b.get("bytes") or 0)))
    return out


def baselines(root: Path, chores_dir: Path) -> dict[str, dict[str, dict[str, Any]]]:
    """label -> {entry -> disk_stats} for the last good manifest and the last successful cycle (absent ones left out)."""
    out: dict[str, dict[str, dict[str, Any]]] = {}
    for label, f, get in (
        (
            "last good manifest",
            root / datapack.BASELINE_REL,
            lambda d: {n: e.get("disk") or {} for n, e in d.get("entries", {}).items()},
        ),
        (
            "last successful cycle",
            chores_dir / GOOD_NAME,
            lambda d: d.get("stats") or {},
        ),
    ):
        try:
            out[label] = get(json.loads(f.read_text()))
        except (OSError, ValueError, AttributeError):
            continue
    return out


def check(
    root: Path,
    chores_dir: Path,
    planned: list[str],
    allow_small: dict[str, str] | None = None,
    tools: dict[str, bool] | None = None,
) -> tuple[list[str], list[str], dict[str, dict[str, Any]]]:
    """-> (problems, info lines, current stats). Empty problems = go."""
    allow = allow_small or {}
    probs: list[str] = []
    info: list[str] = [f"doctor: data root {root}"]
    unknown = [n for n in allow if n not in datapack.entries() and n != FIRST_BUILD]
    if unknown:
        probs.append(
            f"--allow-small: unknown entry {', '.join(unknown)} (known: {', '.join(datapack.entries())})"
        )
    now = datapack.status(root)
    bases = baselines(root, chores_dir)
    if not bases:
        info.append(
            "  no baseline yet (no log/data_manifest.json, no successful cycle): only presence is checked"
        )
    for n in REQUIRED:
        if not now[n]["exists"]:
            probs.append(
                f"{n}: required input missing at {root / now[n]['rel']} (expected present, found nothing)"
            )
    for n in GUARDED:
        for label, base in bases.items():
            for what, was, cur in _metrics(base.get(n) or {}, now[n]):
                floor = int(was * (1 - TOLERANCE))
                if cur >= floor:
                    continue
                gone = "" if now[n]["exists"] else " (missing)"
                msg = f"{n}: expected >= {floor} {what} ({label} had {was}), found {cur}{gone}"
                if n in allow:
                    info.append(f"  allowed small: {msg}; reason: {allow[n]}")
                else:
                    probs.append(msg)
    if "publish" in planned and not prior_rows(root):
        msg = (
            f"{FIRST_BUILD}: no prior index rows at {root / paths.REGISTRY[FIRST_BUILD][0]} (first build here): a source that "
            "fails has no last good rows to fall back on, so publish could ship it empty; build first "
            "(./p chores --skip publish,site), read the build summary, then publish"
        )
        if FIRST_BUILD in allow:
            info.append(f"  allowed: {msg}; reason: {allow[FIRST_BUILD]}")
        else:
            probs.append(msg)
    have = tools if tools is not None else tool_checks()
    if "publish" in planned and have.get("gh") and releases_refused():
        info.append(HF_ONLY_NOTE)  # a note, never a refusal
    for step in ["*", *planned] if planned else []:
        for t in NEEDS.get(step, ()):
            if not have.get(t):
                kind = {"gh": "login", "hf": "login", "export": "config"}.get(
                    t, "on PATH"
                )
                who = "every run" if step == "*" else step
                probs.append(
                    f"{who}: needs {t} ({kind}), not present; fix: {FIX.get(t, '?')}"
                )
    info.append(
        "  logins/tools: "
        + ", ".join(f"{k} {'present' if v else 'MISSING'}" for k, v in have.items())
    )
    for k, v in have.items():
        if not v:
            info.append(f"    {k} missing; fix: {FIX.get(k, '?')}")
    try:
        from principia import pub

        d, how = pub.export_dir_source()
        info.append(f"  export checkout: {d or 'none'} ({how})")
    except Exception as e:  # noqa: BLE001 - informational only
        info.append(f"  export checkout: unknown ({type(e).__name__})")
    n_ok = sum(1 for s in now.values() if s["exists"])
    info.append(
        f"  inputs: {n_ok}/{len(now)} present; baselines: {', '.join(bases) or 'none'}"
    )
    return probs, info, now


def record_good(
    chores_dir: Path, root: Path, allow_small: dict[str, str] | None = None
) -> None:
    """Save the current counts as the last successful cycle's."""
    chores_dir.mkdir(parents=True, exist_ok=True)
    doc = {
        "saved": dt.datetime.now().isoformat(timespec="seconds"),
        "data_root": str(root),
        "allowed_small": allow_small or {},
        "stats": datapack.status(root),
    }
    tmp = chores_dir / (GOOD_NAME + ".tmp")
    tmp.write_text(json.dumps(doc, indent=1, sort_keys=True))
    tmp.replace(chores_dir / GOOD_NAME)


def allow_map(opts: argparse.Namespace) -> dict[str, str]:
    return {e: r for e, r in (getattr(opts, "allow_small", None) or [])}


def step0(
    opts: argparse.Namespace, planned: list[str], say: Say
) -> tuple[int, Callable[[], None] | None]:
    """Chores step 0. -> (exit code, callback for a successful cycle)."""
    from principia import chores

    root, cdir, allow = paths.data_root(), chores.chores_dir(), allow_map(opts)
    probs, info, _now = check(root, cdir, planned, allow)
    if probs:
        for line in info:
            say(line)
        for p in probs:
            say(f"doctor: REFUSED: {p}")
        _emit("failed", "doctor: " + "; ".join(probs)[:400])
        say(
            "doctor: fix the data (./p data unpack PACK) or log in; an intended shrink: --allow-small ENTRY REASON"
        )
        return 1, None
    if HF_ONLY_NOTE in info:
        say(f"doctor: {HF_ONLY_NOTE.strip()}")
    say(f"doctor ok: {info[-1].strip()}")
    return 0, lambda: record_good(cdir, root, allow)


def main_doctor(opts: argparse.Namespace, say: Say = print) -> int:
    """`./p chores --doctor`: every check, as if all steps were planned; prints everything."""
    from principia import chores

    probs, info, now = check(
        paths.data_root(), chores.chores_dir(), list(chores.STEP_NAMES), allow_map(opts)
    )
    for line in info:
        say(line)
    for n, s in now.items():
        rec = "" if s["records"] is None else f", {s['records']} records"
        say(
            f"  {n:17s} {'ok     ' if s['exists'] else 'MISSING'} {s['files']} files{rec}"
        )
    for p in probs:
        say(f"doctor: REFUSED: {p}")
    if not probs:
        say("doctor: ok")
    else:  # a refusal writes the ALERT file like a failed run (chores.raise_alert); a clean check never clears one.
        # No notify hook here: a refusal inside a chores run goes through chores.main, which runs it.
        raise_alert = getattr(chores, "raise_alert", None)
        if raise_alert is not None:
            res = chores.Result(
                code=1,
                summary="./p chores --doctor refused:\n"
                + "\n".join(f"doctor: REFUSED: {p}" for p in probs),
            )
            for line in raise_alert(chores.chores_dir(), res, []):
                say(line)
    _emit(
        "failed" if probs else "ok",
        "doctor: " + "; ".join(probs)[:400] if probs else "",
    )
    return 1 if probs else 0

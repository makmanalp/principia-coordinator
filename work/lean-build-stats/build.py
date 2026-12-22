"""Build data.json (per-module Lean build time and memory) from the `./p lean exact` cache and the ledger snapshot.

Run from anywhere: `python3 work/lean-build-stats/build.py`. Reads texts only; builds and runs nothing.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any, cast

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO))

from principia import leanexact  # noqa: E402

JOBS = range(1, 7)
WORD = r"(?<![\w.'\[])(?:{})(?![\w'])"
TACTICS = {
    "decide": "decide",
    "native_decide": "native_decide",
    "norm_num": "norm_num",
    "omega": "omega",
    "simp": "simp|simpa|simp_all|simp_rw|dsimp",
    "interval_cases": "interval_cases",
    "fin_cases": "fin_cases",
}
PATTERNS = {k: re.compile(WORD.format(v)) for k, v in TACTICS.items()}
DECL = r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*(?:{})\s"
THEOREMS = re.compile(DECL.format("theorem|lemma"), re.M)
DEFS = re.compile(DECL.format("def|abbrev"), re.M)
HEARTBEATS = re.compile(r"set_option\s+maxHeartbeats\s+(\d+)")


def header_imports(path: Path) -> list[str]:
    """The import lines at the top of a file, without reading past the header."""
    mods: list[str] = []
    depth = 0
    with path.open(errors="replace") as f:
        for line in f:
            s = line.strip()
            if depth or s.startswith("/-"):
                depth += s.count("/-") - s.count("-/")
                continue
            if not s or s.startswith("--") or s in ("module", "prelude"):
                continue
            m = leanexact.IMPORT.match(s.split("--")[0])
            if not m:
                break
            mods += m.group(1).split()
    return mods


def features(text: str) -> dict[str, Any]:
    code = leanexact.blank_code(text)
    beats = [int(x) for x in HEARTBEATS.findall(code)]
    # 0 means "no limit" in Lean, so it outranks any number
    top = None if not beats else 0 if 0 in beats else max(beats)
    return {
        "lines": text.count("\n"),
        **{k: len(p.findall(code)) for k, p in PATTERNS.items()},
        "maxHeartbeats": top,
        "theorems": len(THEOREMS.findall(code)),
        "defs": len(DEFS.findall(code)),
    }


def topological(deps: dict[str, list[str]], roots: list[str]) -> list[str]:
    """Dependencies-first depth-first order over `roots`, then any module not reached."""
    order: list[str] = []
    seen: set[str] = set()
    for root in [*roots, *sorted(deps)]:
        stack = [(root, False)]
        while stack:
            mod, ready = stack.pop()
            if ready:
                order.append(mod)
            elif mod in deps and mod not in seen:
                seen.add(mod)
                stack.append((mod, True))
                stack.extend((d, False) for d in reversed(deps[mod]))
    return order


def chains(
    order: list[str], deps: dict[str, list[str]], secs: dict[str, int]
) -> tuple[dict[str, int], list[str]]:
    """-> (longest time from each module to the end of the build, the longest chain in build order)."""
    users: dict[str, list[str]] = {m: [] for m in order}
    for m in order:
        for d in deps[m]:
            users[d].append(m)
    tail: dict[str, int] = {}
    after: dict[str, str | None] = {}
    for m in reversed(order):
        best = max(users[m], key=lambda u: (tail[u], u), default=None)
        after[m] = best
        tail[m] = secs[m] + (tail[best] if best else 0)
    cur: str | None = max(order, key=lambda m: (tail[m], not deps[m]))
    path: list[str] = []
    while cur:
        path.append(cur)
        cur = after[cur]
    return tail, path


def simulate(
    pending: list[str],
    deps: dict[str, list[str]],
    secs: dict[str, int],
    footprint: dict[str, int],
    jobs: int,
    pick: Callable[[str], Any] | None,
) -> dict[str, Any]:
    """List scheduling: a free worker takes the first ready module in `pending`, or the ready one maximising `pick`.
    Untimed modules take 0 s. Peak memory is the largest sum of footprints of modules running together."""
    pending = list(pending)
    done: set[str] = set()
    running: dict[int, tuple[int, str]] = {}  # worker -> (end, module)
    bars: list[tuple[str, int, int]] = []  # module, worker, start
    now = peak = 0
    while pending or running:
        while len(running) < jobs:
            ready = [m for m in pending if all(d in done for d in deps[m])]
            if not ready:
                break
            m = max(ready, key=pick) if pick else ready[0]
            pending.remove(m)
            if not secs[m]:
                done.add(m)
                continue
            worker = next(i for i in range(jobs) if i not in running)
            running[worker] = (now + secs[m], m)
            bars.append((m, worker, now))
        peak = max(peak, sum(footprint[m] for _, m in running.values()))
        if not running:
            break
        now = min(end for end, _ in running.values())
        for w, (end, m) in list(running.items()):
            if end == now:
                done.add(m)
                del running[w]
    return {"wall": now, "peak_mb": peak, "bars": bars}


def build(cache: dict[str, Any], snap: Path) -> dict[str, Any]:
    timing: dict[str, Any] = cache["modules"]
    skipped: dict[str, list[str]] = cache.get("skipped", {})
    failed: dict[str, str] = cache.get("failed", {})
    read = leanexact.snapshot_reader(snap)
    every = leanexact.snapshot_modules(snap)

    # reverse imports over the whole snapshot, for dependents counts
    users: dict[str, list[str]] = {m: [] for m in every}
    imports: dict[str, list[str]] = {}
    for m in every:
        path = snap / leanexact.module_path(m)
        imports[m] = [d for d in header_imports(path) if d in users]
        for d in imports[m]:
            users[d].append(m)

    rows: list[dict[str, Any]] = []
    for m in sorted(set(timing) | set(skipped) | set(failed)):
        text, _ = read(m)
        rec = timing.get(m, {})
        secs = rec.get("secs", 0)
        status = (
            "failed"
            if m in failed
            else "skipped"
            if m in skipped
            else "timed"
            if secs
            else "untimed"
        )
        why = {
            "failed": "did not compile",
            "skipped": "; ".join(skipped.get(m, [])),
            "untimed": "an existing olean was reused, so no time was recorded",
            "timed": "",
        }[status]
        seen: set[str] = set()
        todo = [m]
        while todo:
            for u in users.get(todo.pop(), []):
                if u not in seen:
                    seen.add(u)
                    todo.append(u)
        stale = text is not None and rec.get("source_hash") not in (
            None,
            leanexact.source_hash(text),
        )
        rows.append(
            {
                "module": m,
                "status": status,
                "why": why,
                "secs": secs or None,
                "footprint_mb": rec.get("footprint_mb") or None,
                "peak_mb": rec.get("peak_mb") or None,
                "built_at": rec.get("built_at"),
                "source_changed": stale,
                "imports": imports.get(m, []),
                "dependents": len(seen),
                **(features(text) if text is not None else {}),
            }
        )

    built = {r["module"]: r for r in rows if r["status"] in ("timed", "untimed")}
    deps = {m: [d for d in r["imports"] if d in built] for m, r in built.items()}
    secs_of = {m: r["secs"] or 0 for m, r in built.items()}
    foot = {m: r["footprint_mb"] or 0 for m, r in built.items()}
    order = topological(deps, cache.get("targets", []))
    tail, critical = chains(order, deps, secs_of)
    for r in rows:
        r["tail_secs"] = tail.get(r["module"])

    alpha = sorted(order)
    strategies: list[tuple[str, list[str], Callable[[str], Any] | None]] = [
        ("Current (import order)", order, None),
        ("Alphabetical", alpha, None),
        ("Longest module first", alpha, lambda m: secs_of[m]),
        ("Longest remaining chain first", alpha, lambda m: tail[m]),
    ]
    sims = [
        {"order": name, "jobs": n, **simulate(p, deps, secs_of, foot, n, pick)}
        for name, p, pick in strategies
        for n in JOBS
    ]
    last = (cache.get("runs") or [{}])[-1]
    # modules are referred to by row number, to keep the file small
    at = {r["module"]: i for i, r in enumerate(rows)}
    for r in rows:
        r["imports"] = [at[d] for d in r["imports"] if d in at]
    for s in sims:
        bars = cast("list[tuple[str, int, int]]", s["bars"])
        s["bars"] = [[at[m], w, t] for m, w, t in bars]
    return {
        "built_at": cache.get("built_at"),
        "lean": cache.get("lean"),
        "commit": (cache.get("snapshot") or {}).get("commit"),
        "snapshot_commit_now": leanexact.snapshot_commit(snap),
        "snapshot_modules": len(every),
        "run": {k: last.get(k) for k in ("jobs", "wall_secs", "compiled")},
        "critical": [at[m] for m in critical if secs_of[m]],
        "critical_secs": sum(secs_of[m] for m in critical),
        "sims": sims,
        "rows": rows,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--cache", type=Path, default=REPO / "log/lean_cache/deps-exact.json"
    )
    ap.add_argument("--snapshot", type=Path, default=leanexact.DEFAULT_SNAPSHOT)
    ap.add_argument("--out", type=Path, default=HERE / "data.json")
    a = ap.parse_args()
    data = build(json.loads(a.cache.read_text()), a.snapshot)
    a.out.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    timed = [r for r in data["rows"] if r["status"] == "timed"]
    print(
        f"{len(data['rows'])} modules ({len(timed)} timed, {sum(r['secs'] for r in timed)} s), "
        f"critical chain {data['critical_secs']} s -> {a.out}"
    )


if __name__ == "__main__":
    main()

"""Plan usage: snapshots the user pastes, and an estimate of the weekly % now (stdlib, local files only).

usage: principia usage record --weekly N --code N --fable N [--at ISO] [--free-reset-used]
       principia usage [now]

record   store the percentages /usage shows (of the weekly plan) in log/usage.jsonl. --at: when they were read
         (ISO 8601, UTC unless it carries an offset; default now).
now      last snapshot + our spend since then, converted to percentage points at a rate fitted from consecutive
         snapshots (least squares through 0 over the last few pairs; a default until two snapshots exist). Also the
         top spenders since the snapshot and the time to the weekly reset. Everything marked "~" is an estimate:
         spend is list-rate cost of the messages after the snapshot in this project's transcripts (coordinator,
         running and finished subagents), so nothing waits for a worker to finish. A finished worker whose
         transcript is gone counts with its whole-run cost from log/workers.jsonl, labelled. Parsed messages are
         cached per transcript (log/usage_cache.json); only what was appended since is read again.
         Duet sessions (cloud) and other projects are not counted; they only show up through the fitted rate.
"""

from __future__ import annotations

import argparse
import contextlib
import dataclasses
import datetime as dt
import json
import pathlib
import time
import zoneinfo
from collections.abc import Iterator
from typing import Any

from principia import config, cost, paths

HEARTBEAT_S = 15 * 60  # watchd posts the one-liner this often
ALERT_PCTS = (90, 97)
STALE_SNAPSHOT_S = 12 * 3600
ACTIVE_S = 30 * 60  # a worker is running if its transcript was written this recently
try:
    RESET_TZ: dt.tzinfo = zoneinfo.ZoneInfo("America/New_York")
except zoneinfo.ZoneInfoNotFoundError:  # Windows without the tzdata package (public CI smoke): EST, ignoring DST
    RESET_TZ = dt.timezone(dt.timedelta(hours=-5), "EST")
RESET_WEEKDAY, RESET_HOUR = 4, 2  # Friday 02:00
FREE_RESET_EXPIRES = dt.datetime(
    2026, 12, 25, 2, 59, tzinfo=RESET_TZ
)  # the one-off holiday reset
# percentage points per API-equivalent dollar until two snapshots allow a fit (20 Dec reading: ~$10 and ~$5 a point)
DEFAULT_RATE = {"weekly": 0.1, "fable": 0.2}
FIT_PAIRS = 6
MIN_PAIR_USD = (
    2.0  # less spend than this between two snapshots says nothing about the rate
)
COORDINATOR = "coordinator"

Snapshot = dict  # {"ts", "weekly", "code", "fable", "prev_ts", "spend": {"all", "fable"} | None, "free_reset_used"}


@dataclasses.dataclass
class Spender:
    name: str
    usd: float = 0.0
    fable_usd: float = 0.0
    models: set[str] = dataclasses.field(default_factory=set)
    whole_run: bool = (
        False  # includes a workers.jsonl cost that may start before the window
    )


@dataclasses.dataclass
class Status:
    now: float
    snapshot: Snapshot | None
    snap_ts: float | None
    age: float | None  # seconds since the snapshot
    weekly: float | None  # estimated %
    fable: float | None
    rates: dict[
        str, tuple[float, int]
    ]  # name -> (points per $, pairs fitted; 0 = default)
    spenders: list[Spender]
    running: int
    reset_passed: bool


# ---------------------------------------------------------------- reset times
def next_reset(now: float) -> float:
    local = dt.datetime.fromtimestamp(now, RESET_TZ)
    day = local.date() + dt.timedelta(days=(RESET_WEEKDAY - local.weekday()) % 7)
    at = dt.datetime.combine(day, dt.time(RESET_HOUR), RESET_TZ)
    if at.timestamp() <= now:
        at = dt.datetime.combine(
            day + dt.timedelta(days=7), dt.time(RESET_HOUR), RESET_TZ
        )
    return at.timestamp()


def last_reset(now: float) -> float:
    day = dt.datetime.fromtimestamp(next_reset(now), RESET_TZ).date() - dt.timedelta(
        days=7
    )
    return dt.datetime.combine(day, dt.time(RESET_HOUR), RESET_TZ).timestamp()


def countdown(seconds: float) -> str:
    m = max(0, int(seconds // 60))
    d, h, m = m // 1440, m % 1440 // 60, m % 60
    return f"{d}d {h}h" if d else f"{h}h {m:02d}m"


# ---------------------------------------------------------------- spend
def _epoch(iso: object) -> float | None:
    if not isinstance(iso, str):
        return None
    try:
        t = dt.datetime.fromisoformat(iso)
    except ValueError:
        return None
    return (t if t.tzinfo else t.replace(tzinfo=dt.UTC)).timestamp()


def _stamped(raw: bytes) -> tuple[float | None, dict]:
    try:
        d = json.loads(raw)
    except ValueError:
        return None, {}
    return (_epoch(d.get("timestamp")), d) if isinstance(d, dict) else (None, {})


def seek_to(path: pathlib.Path, since: float) -> int:
    """A byte offset at or before the first record stamped >= `since`. Binary search: the coordinator's transcript
    is hundreds of MB."""
    with open(path, "rb") as f:
        lo, hi = 0, path.stat().st_size
        while hi - lo > 1 << 16:
            mid = (lo + hi) // 2
            f.seek(mid)
            f.readline()
            at = None
            for _ in range(50):
                at, _d = _stamped(f.readline())
                if at is not None:
                    break
            if at is not None and at < since:
                lo = mid
            else:
                hi = mid
        lo = max(0, lo - (1 << 20))  # slack for slightly out-of-order records
        f.seek(lo)
        if lo:
            f.readline()
        return f.tell()


def parse_from(path: pathlib.Path, offset: int, since: float) -> tuple[list[list], int]:
    """([time, message id, request id, model family, usd] per usage record since `since`, offset after the last
    complete line): a line still being written is read next time."""
    rows: list[list] = []
    with open(path, "rb") as f:
        f.seek(offset)
        for raw in f:
            if not raw.endswith(b"\n"):
                break
            offset += len(raw)
            if b'"usage"' not in raw:
                continue
            at, d = _stamped(raw)
            m = d.get("message")
            if at is None or at < since or not isinstance(m, dict):
                continue
            if m.get("role") != "assistant" or not m.get("usage"):
                continue
            fam = cost.family(m.get("model"))
            rows.append(
                [
                    at,
                    m.get("id"),
                    d.get("requestId"),
                    fam,
                    cost.message_cost(m["usage"], fam),
                ]
            )
    return rows, offset


def transcript_rows(
    path: pathlib.Path, since: float, cache: dict[str, Any]
) -> list[list]:
    """Usage rows of one transcript since `since`, from `cache` (updated in place) plus whatever was appended."""
    st = path.stat()
    if st.st_mtime < since:
        return []
    e: Any = cache.get(str(path))
    if e and e["since"] <= since and e["end"] <= st.st_size:
        if (e["mtime"], e["size"]) != (st.st_mtime, st.st_size):
            new, e["end"] = parse_from(path, e["end"], e["since"])
            e["rows"] += new
    else:  # unknown, rewritten, or cached from a later start
        rows, end = parse_from(path, seek_to(path, since), since)
        e = {"since": since, "end": end, "rows": rows}
        cache[str(path)] = e
    e["mtime"], e["size"] = st.st_mtime, st.st_size
    return [r for r in cache[str(path)]["rows"] if r[0] >= since]


def load_cache() -> dict:
    try:
        d = json.loads(paths.data_path("usage_cache", quiet=True).read_text())
    except (OSError, ValueError):
        return {}
    return d if isinstance(d, dict) else {}


def session_dirs() -> list[pathlib.Path]:
    own = "-" + str(paths.data_root()).strip("/").replace("/", "-").replace(".", "-")
    dirs = [
        pathlib.Path(config.get().sessions_dir),
        pathlib.Path.home() / ".claude" / "projects" / own,
    ]
    return [d for d in dict.fromkeys(dirs) if d.is_dir()]


def transcripts() -> Iterator[tuple[str | None, pathlib.Path]]:
    """(agent id, or None for a main session) of every transcript of this project."""
    for d in session_dirs():
        for p in d.glob("*.jsonl"):
            yield None, p
        for p in d.glob("*/subagents/agent-*.jsonl"):
            yield p.stem.removeprefix("agent-"), p


def _jsonl(path: pathlib.Path) -> list[dict]:
    try:
        lines = path.read_text(errors="replace").splitlines()
    except OSError:
        return []
    out = []
    for line in lines:
        try:
            d = json.loads(line)
        except ValueError:
            continue
        if isinstance(d, dict):
            out.append(d)
    return out


def agent_names() -> dict[str, str]:
    try:
        d = json.loads(paths.data_path("agent_names", quiet=True).read_text())
    except (OSError, ValueError):
        return {}
    return d if isinstance(d, dict) else {}


def spend(since: float, until: float) -> list[Spender]:
    """Who spent what in [since, until], biggest first."""
    rows = _jsonl(paths.data_path("workers_log", quiet=True))
    names = {k: v.split(" · ")[0] for k, v in agent_names().items()}
    names.update(
        {
            r["agent_id"]: r.get("worker")
            for r in rows
            if r.get("agent_id") and r.get("worker")
        }
    )
    out: dict[str, Spender] = {}
    seen: set[tuple[str | None, str | None]] = (
        set()
    )  # forks repeat their parent's messages
    have = set()
    cache = load_cache()
    for agent, path in transcripts():
        if agent:
            have.add(agent)
        try:
            found = transcript_rows(path, since, cache)
        except OSError:
            continue
        for at, mid, req, fam, usd in found:
            if at > until:
                continue
            if (mid, req) != (None, None):
                if (mid, req) in seen:
                    continue
                seen.add((mid, req))
            name = names.get(agent, agent[:8]) if agent else COORDINATOR
            s = out.setdefault(name, Spender(name))
            s.usd += usd
            s.fable_usd += usd if fam == "fable" else 0.0
            s.models.add(fam)
    with contextlib.suppress(OSError):  # only a cache
        target = paths.data_path("usage_cache", quiet=True)
        target.parent.mkdir(parents=True, exist_ok=True)
        paths.write_json(target, cache)
    for r in rows:  # finished workers whose transcript is gone
        end = _epoch(r.get("end"))
        if end is None or not since < end <= until or r.get("agent_id") in have:
            continue
        usd = r.get("cost_usd") or 0.0
        fams = {cost.family(x) for x in r.get("models") or []}
        name = r.get("worker") or "?"
        s = out.setdefault(name, Spender(name))
        s.usd += usd
        s.fable_usd += usd if "fable" in fams else 0.0
        s.models |= fams
        s.whole_run = True
    return sorted(out.values(), key=lambda s: -s.usd)


def running_workers(now: float) -> int:
    """Entries of log/agent_names.json not yet logged as finished whose transcript was written lately."""
    done = {
        r.get("agent_id") for r in _jsonl(paths.data_path("workers_log", quiet=True))
    }
    live = {a for a, p in transcripts() if a and now - p.stat().st_mtime <= ACTIVE_S}
    return len([a for a in agent_names() if a in live and a not in done])


# ---------------------------------------------------------------- snapshots and rate
def snapshots() -> list[Snapshot]:
    rows = [
        r
        for r in _jsonl(paths.data_path("usage_log", quiet=True))
        if isinstance(r.get("ts"), int | float)
    ]
    return sorted(rows, key=lambda r: r["ts"])


def record(
    weekly: float,
    code: float,
    fable: float,
    at: float | None = None,
    free_reset_used: bool = False,
) -> Snapshot:
    at = time.time() if at is None else at
    before = [r for r in snapshots() if r["ts"] < at]
    prev = before[-1]["ts"] if before else None
    spent = None
    if (
        prev is not None and last_reset(at) <= prev
    ):  # across a reset the two readings are not comparable
        ss = spend(prev, at)
        spent = {
            "all": round(sum(s.usd for s in ss), 4),
            "fable": round(sum(s.fable_usd for s in ss), 4),
        }
    row = {
        "at": dt.datetime.fromtimestamp(at, dt.UTC).isoformat(timespec="seconds"),
        "ts": at,
        "weekly": weekly,
        "code": code,
        "fable": fable,
        "prev_ts": prev,
        "spend": spent,
        "free_reset_used": free_reset_used,
    }
    path = paths.data_path("usage_log", quiet=True)
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a") as f:
        f.write(json.dumps(row) + "\n")
    return row


def fit_rate(snaps: list[Snapshot], name: str) -> tuple[float, int]:
    """(points per $, pairs used) for "weekly" or "fable"; (default, 0) without a usable pair."""
    key = "all" if name == "weekly" else "fable"
    pairs: list[tuple[float, float]] = []
    for a, b in zip(snaps, snaps[1:]):
        sp = b.get("spend")
        if not sp or b.get("prev_ts") != a["ts"]:
            continue
        usd, points = sp.get(key, 0.0), b[name] - a[name]
        if (
            usd >= MIN_PAIR_USD and points >= 0
        ):  # a falling meter means a reset in between
            pairs.append((usd, points))
    pairs = pairs[-FIT_PAIRS:]
    den = sum(x * x for x, _ in pairs)
    rate = sum(x * y for x, y in pairs) / den if den else 0.0
    return (rate, len(pairs)) if rate > 0 else (DEFAULT_RATE[name], 0)


def status(now: float | None = None) -> Status:
    now = time.time() if now is None else now
    snaps = [s for s in snapshots() if s["ts"] <= now]
    rates = {n: fit_rate(snaps, n) for n in ("weekly", "fable")}
    running = running_workers(now)
    if not snaps:
        return Status(now, None, None, None, None, None, rates, [], running, False)
    snap = snaps[-1]
    reset = last_reset(now)
    passed = reset > snap["ts"]
    spenders = spend(max(snap["ts"], reset), now)
    total, fable_usd = sum(s.usd for s in spenders), sum(s.fable_usd for s in spenders)
    weekly = (0 if passed else snap["weekly"]) + rates["weekly"][0] * total
    fable = (0 if passed else snap["fable"]) + rates["fable"][0] * fable_usd
    return Status(
        now,
        snap,
        snap["ts"],
        now - snap["ts"],
        weekly,
        fable,
        rates,
        spenders,
        running,
        passed,
    )


# ---------------------------------------------------------------- output
def one_line(s: Status) -> str:
    reset = f"reset in {countdown(next_reset(s.now) - s.now)}"
    workers = f"{s.running} worker(s) running"
    if s.age is None:
        return f"no snapshot yet (./p usage record) · {reset} · {workers}"
    return (
        f"~{s.weekly:.0f}% weekly, ~{s.fable:.0f}% fable (snapshot {countdown(s.age)} old) · "
        f"{sum(x.usd for x in s.spenders):.0f}$ since · {reset} · {workers}"
    )


def report(s: Status) -> str:
    lines = [one_line(s)]
    if s.snapshot:
        p = s.snapshot
        lines.append(
            f"snapshot {p.get('at')}: weekly {p['weekly']:g}% · code {p['code']:g}% · fable {p['fable']:g}%"
        )
    if s.reset_passed:
        lines.append(
            "the weekly reset has passed since that snapshot: estimate counts from 0 at the reset"
        )
    for name, (rate, n) in s.rates.items():
        how = f"fitted from {n} pair(s)" if n else "default"
        lines.append(f"rate ({name}): {how}, {rate:.3f} points/$")
    if s.spenders:
        lines.append("top spenders since the snapshot:")
        lines += [
            f"  {x.name}  {'+'.join(sorted(x.models))}  ${x.usd:.2f}"
            + (" (whole run)" if x.whole_run else "")
            for x in s.spenders[:5]
        ]
    free = FREE_RESET_EXPIRES.timestamp()
    if s.now < free and not any(p.get("free_reset_used") for p in snapshots()):
        lines.append(
            f"free reset unused: expires Fri 25 Dec 02:59 ET, in {countdown(free - s.now)}"
        )
    lines.append("not counted: Duet sessions (cloud), other projects, claude.ai chat")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        prog="principia usage", description=(__doc__ or "").split("\n")[0]
    )
    sub = p.add_subparsers(dest="cmd")
    r = sub.add_parser("record", help="store a pasted /usage reading")
    for n in ("weekly", "code", "fable"):
        r.add_argument(f"--{n}", type=float, required=True, help="percent")
    r.add_argument("--at", help="ISO 8601, UTC unless it carries an offset")
    r.add_argument("--free-reset-used", action="store_true")
    sub.add_parser("now", help="estimate the usage now")
    a = p.parse_args(argv)
    if a.cmd == "record":
        at = None
        if a.at:
            at = _epoch(a.at)
            if at is None:
                p.error(f"--at is not ISO 8601: {a.at}")
        row = record(a.weekly, a.code, a.fable, at, a.free_reset_used)
        print(
            f"recorded {row['at']}: weekly {a.weekly:g}% code {a.code:g}% fable {a.fable:g}%"
        )
        return 0
    print(report(status()))
    return 0

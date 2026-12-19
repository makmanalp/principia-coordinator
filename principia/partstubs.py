"""Principia harness parts as unified-index records (`parts:<harness id>`, cid `principia:part:<harness id>`).

Parts (lean-…, m-…, think-…) were only link targets in the index. Now each one is a *stub* record: metadata only (title, status,
track, route, dates, holder handle, url, links to the notes and parts it names). The export ships stubs for every part
(`stub: true`, no goal text), so outside datasets can point at real nodes: failed Lean check -> failed part -> failed route.

Source: the public parts list `GET /api/collatz/parts?limit=5000&offset=N` (about 6 MB over two requests; with created_at and
updated_at, which the plain list lacks). Cache: `<lit_cache>/parts/parts.json`. Refresh is incremental through `since=`
(parts changed since the last fetch, usually a few hundred KB); a full re-fetch every week drops parts the server no longer lists.

Expansion: ids or patterns in `work/lit/expand_parts.txt` become full records in the LOCAL index: goal, steer and result as
text, `local_only`. The export still ships only the stub fields for them. Pattern forms: `m-7b2ee6b43fc2`, `lean-db7*`
(fnmatch), `route:descent`, `track:prove`, `status:open`. `#` starts a comment.

  ./p lit index --build           reads the cache (build never fetches)
  python3 -I -m principia.partstubs [--full]   refresh the cache (the nightly refresh calls refresh())
"""

from __future__ import annotations

import datetime
import fnmatch
import json
import os
import sys
import time
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

from principia import paths

Part = dict[str, Any]
Getter = Callable[[str], Any]

PAGE = 5000
FULL_EVERY_S = 7 * 86400
OVERLAP_MS = 600_000
PACE_S = 0.5
TEXT_MAX = 12000
TRACKS = {"lean": "lean", "think": "thinking", "m": "harness"}
SOURCE = "parts"


def cache_file() -> Path:
    return paths.data_path("lit_cache") / "parts" / "parts.json"


def expand_file() -> Path:
    return paths.ROOT / "work" / "lit" / "expand_parts.txt"


def _get_json(url: str) -> Any:
    from principia import http

    return http.get_json(url, timeout=90)


def fetch_pages(
    since: int | None = None,
    get: Getter = _get_json,
    sleep: Callable[[float], None] = time.sleep,
) -> list[Part]:
    """Every part (or those updated since `since` ms), following next_offset. GET only, paced."""
    from principia import api

    base = api._api() + "/parts"
    out: list[Part] = []
    off: int | None = 0
    while off is not None:
        q = f"?limit={PAGE}&offset={off}" + (f"&since={int(since)}" if since else "")
        d = get(base + q)
        out += d.get("parts") or []
        off = d.get("next_offset")
        if off is not None:
            sleep(PACE_S)
    return out


def load(path: Path | None = None) -> dict[str, Any]:
    p = path or cache_file()
    try:
        d = json.loads(p.read_text(encoding="utf-8"))
        if isinstance(d.get("parts"), dict):
            return d
    except (OSError, ValueError):
        pass
    return {"fetched_ms": 0, "full_ms": 0, "parts": {}}


def refresh(
    path: Path | None = None,
    force_full: bool = False,
    get: Getter = _get_json,
    now_ms: int | None = None,
    sleep: Callable[[float], None] = time.sleep,
) -> tuple[bool, str]:
    """Update the cache (incrementally unless it is missing or a week old). Returns (ok, one-line message)."""
    p = path or cache_file()
    now = int(time.time() * 1000) if now_ms is None else now_ms
    st = load(p)
    full = force_full or not st["parts"] or now - st["full_ms"] > FULL_EVERY_S * 1000
    try:
        got = fetch_pages(
            None if full else max(1, st["fetched_ms"] - OVERLAP_MS), get, sleep
        )
    except Exception as e:  # noqa: BLE001  a failed refresh keeps the old cache
        return False, f"parts refresh failed, cache kept: {type(e).__name__}: {e}"[:200]
    if full and not got:
        return False, "parts refresh: the full list came back empty, cache kept"
    parts = (
        {x["id"]: x for x in got}
        if full
        else {**st["parts"], **{x["id"]: x for x in got}}
    )
    st = {"fetched_ms": now, "full_ms": now if full else st["full_ms"], "parts": parts}
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(json.dumps(st, separators=(",", ":")), encoding="utf-8")
    os.replace(tmp, p)
    return (
        True,
        f"parts: {len(got)} {'fetched (full)' if full else 'changed'}, {len(parts)} cached",
    )


# ---------------------------------------------------------------------- records
def track_of(part: Part) -> str:
    """The harness kind of a part (formalize, explore, critique, prove, understand, ...)."""
    return str(part.get("kind") or "other")


def _date(ms: Any) -> str | None:
    if not isinstance(ms, (int, float)) or ms <= 0:
        return None
    return datetime.datetime.fromtimestamp(ms / 1000, datetime.timezone.utc).strftime(
        "%Y-%m-%d"
    )


def read_patterns(path: Path | None = None) -> list[str]:
    try:
        lines = (path or expand_file()).read_text(encoding="utf-8").splitlines()
    except OSError:
        return []
    return [s for s in (ln.split("#", 1)[0].strip() for ln in lines) if s]


def expanded(part: Part, patterns: list[str]) -> bool:
    """True when the part matches a line of the expansion list."""
    for pat in patterns:
        key, _, val = pat.partition(":")
        if key == "route" and val and part.get("route") == val:
            return True
        if key == "track" and val and track_of(part) == val:
            return True
        if key == "status" and val and part.get("status") == val:
            return True
        if ":" not in pat and fnmatch.fnmatchcase(part["id"], pat):
            return True
    return False


def full_text(part: Part) -> str:
    bits = [
        part.get("goal"),
        "Steer: " + part["steer"] if part.get("steer") else "",
        "Result: " + part["result"] if part.get("result") else "",
    ]
    return "\n\n".join(b for b in bits if b)[:TEXT_MAX]


def record(part: Part, patterns: list[str], site: str = "") -> dict[str, Any]:
    """One unified-index record for a part: a stub, or a full local-only record when the expansion list names it."""
    from principia.litkit import idents
    from principia.litsrc.base import record as mk

    pid = part["id"]
    full = expanded(part, patterns)
    track = track_of(part)
    route = part.get("route") or ""
    handles = list(
        dict.fromkeys(h for h in (part.get("holder"), part.get("done_by")) if h)
    )
    chat = part.get("chat") or ""
    tags = [
        t for t in ("part", track, route, TRACKS.get(pid.split("-", 1)[0], "")) if t
    ]
    extra = {
        "track": track,
        "route": route,
        "work_type": part.get("work_type"),
        "updated": _date(part.get("updated_at")),
        "done_at": _date(part.get("done_at")),
        "lean_file": part.get("lean_file"),
        "stub": not full,
    }
    rec = mk(
        SOURCE,
        pid,
        "internal",
        f"part-{track}",
        trust="internal",
        status=part.get("status") or "n/a",
        title=part.get("title") or pid,
        text=full_text(part) if full else "",
        url=(site.rstrip("/") + chat) if chat.startswith("/") and site else None,
        date=_date(part.get("created_at")),
        authors=handles,
        tags=tags,
        local_only=full,
        extra=extra,
    )
    rec["ids"] = {"principia": [pid]}
    named = " ".join(str(part.get(k) or "") for k in ("goal", "steer", "result"))
    named += " " + " ".join(
        str(s.get("title") or "")
        for s in part.get("sources") or []
        if isinstance(s, dict)
    )
    ments = idents.find_all(named, ("principia",))
    ments["principia"] = [m for m in ments.get("principia", []) if m != pid]
    rec["mentions"] = {k: v for k, v in ments.items() if v}
    if part.get("lean_file"):
        rec["links"].append(
            {"rel": "mentions", "target": f"principia:lean:{part['lean_file']}"}
        )
    return rec


def records(
    path: Path | None = None, patterns: list[str] | None = None
) -> Iterator[dict[str, Any]]:
    """Records of every cached part, in id order (none when the cache is missing: run refresh first)."""
    from principia import config

    st = load(path)
    pats = read_patterns() if patterns is None else patterns
    try:
        site = config.get().site
    except Exception:  # noqa: BLE001
        site = ""
    for pid in sorted(st["parts"]):
        yield record(st["parts"][pid], pats, site)


def main(argv: list[str]) -> int:
    ok, msg = refresh(force_full="--full" in argv)
    print(msg)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

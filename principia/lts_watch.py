"""Left to Solve watchlist (backlog #383): the Collatz-related open problems on lefttosolve.com, synced nightly.

Read-only: GET /api/problems and /api/solved?view=ids (robots.txt disallows /api/desk/ and /api/verdict, never called), one request a second,
the generic User-Agent of principia/http.py. The site has no terms page (/terms is a 404); its footer says statements come
from google-deepmind/formal-conjectures (Apache-2.0), Wikipedia lists (CC BY-SA 4.0), Open Problem Garden (links only).
So the local copy keeps only metadata (id, title, origin, state, difficulty, URL, A-number) and is local_only:
it lives under log/lts_watch/ (not exported), never in the unified-index export.

Files in log/lts_watch/:
  problems.json        current list {id: row}, replaced each night
  history/<date>.jsonl one line per change {date, id, field, old, new}; field state|difficulty|kind|title|added|removed
  results.json         last observed outcome per watched result and today's changes (local only)
  near_seen.json       (problem, record) pairs already reported as near hits, so each is new once

Near hits (nightly, soft step of the corpus refresh): records of ours in the unified index (notes, Lean files, memos; titles
and metadata only, never a body) that either mention a listed OEIS A-number, or cite the problem's MathOverflow / Math.SE
question number, or share a specific concept in their title with the problem title. They go into a short section of
work/corpus/PRIOR-NEW.md. A hit only says "read it": it is not a claim that the problem is solved.

  ./p lit watchlist [list|touched|show <id>|sync]
"""

from __future__ import annotations

import datetime
import json
import os
import re
import sqlite3
import sys
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

from principia import paths

BASE = "https://lefttosolve.com"
QUERIES = ("collatz", "3x+1", "3n+1", "hailstone", "syracuse")
PAGE = 50
MAX_PAGES = 20  # per query: a loop guard (the real counts are about 5 pages)
PACE = 1.0  # seconds between requests
MATCH = re.compile(r"collatz|\b3\s*[xn]\s*\+\s*1\b|hailstone|syracuse", re.I)
ANUM = re.compile(r"\bA\d{6}\b")
MO_ID = re.compile(r"^(mo|mse)-(\d+)$")
MAX_SPECIFIC = (
    3  # a concept in more problem titles than this is too generic to count as a touch
)
Row = dict[str, Any]
GetJson = Callable[[str], dict[str, Any]]


def store_dir() -> Path:
    return paths.LOG / "lts_watch"


def state_of(it: Row) -> str:
    return (
        "solved"
        if it.get("solved")
        else "claimed"
        if it.get("claimed")
        else "pending"
        if it.get("pending")
        else "open"
    )


def a_number(it: Row) -> str | None:
    """OEIS A-number from an id like oeis-a308149 / OeisA153330.conjecture1, else from a title starting "A308149:"."""
    for s in (str(it.get("id", "")), str(it.get("title", ""))):
        m = re.search(r"(?i)\bA(\d{6})\b", s) or re.search(r"(?i)oeis-?a(\d{6})", s)
        if m:
            return "A" + m.group(1)
    return None


def normalize(it: Row) -> Row:
    pid = str(it["id"])
    return {
        "id": pid,
        "title": " ".join(str(it.get("title") or pid).split())[:200],
        "origin": it.get("source") or "?",
        "kind": it.get("kind") or "",
        "state": state_of(it),
        "difficulty": it.get("difficulty"),
        "url": f"{BASE}/p/{pid}",
        "anum": a_number(it),
    }


def is_collatz(it: Row) -> bool:
    return bool(MATCH.search(f"{it.get('title') or ''} {it.get('excerpt') or ''}"))


def fetch(
    get_json: GetJson | None = None, sleep: Callable[[float], None] = time.sleep
) -> list[Row]:
    """Every Collatz-matching problem the site lists (normalised rows, sorted by id). Raises on a failed page, so a
    half-read list can never look like a night of removals."""
    if get_json is None:
        from principia import http

        get_json = http.get_json
    found: dict[str, Row] = {}
    for q in QUERIES:
        offset = 0
        for _ in range(MAX_PAGES):
            url = (
                f"{BASE}/api/problems?q={q.replace('+', '%2B')}"
                f"&limit={PAGE}&offset={offset}"
            )
            d = get_json(url)
            items = d.get("items") if isinstance(d, dict) else None
            if not isinstance(items, list):
                raise ValueError("lts: unexpected response shape")
            for it in items:
                if isinstance(it, dict) and it.get("id") and is_collatz(it):
                    found[str(it["id"])] = normalize(it)
            offset += len(items)
            sleep(PACE)
            if not items or offset >= int(d.get("total") or 0):
                break
    return [found[k] for k in sorted(found)]


FIELDS = ("state", "difficulty", "kind", "title")


def diff(old: dict[str, Row], new: dict[str, Row], today: str) -> list[Row]:
    out: list[Row] = []
    for pid in sorted(old.keys() | new.keys()):
        a, b = old.get(pid), new.get(pid)
        if a is None or b is None:
            out.append(
                {
                    "date": today,
                    "id": pid,
                    "field": "added" if a is None else "removed",
                    "old": None,
                    "new": (b or {}).get("state") if a is None else None,
                }
            )
            continue
        for f in FIELDS:
            if a.get(f) != b.get(f):
                out.append(
                    {
                        "date": today,
                        "id": pid,
                        "field": f,
                        "old": a.get(f),
                        "new": b.get(f),
                    }
                )
    return out


def load(d: Path | None = None) -> dict[str, Row]:
    try:
        return json.loads(((d or store_dir()) / "problems.json").read_text("utf-8"))
    except (OSError, ValueError):
        return {}


def _write(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(obj, ensure_ascii=False, indent=1), encoding="utf-8")
    os.replace(tmp, path)


def sync(
    d: Path | None = None,
    today: str | None = None,
    get_json: GetJson | None = None,
    sleep: Callable[[float], None] = time.sleep,
) -> tuple[bool, str, list[Row]]:
    """Fetch, diff against the stored list, append changes, replace the list -> (ok, summary line, change rows).
    The first run only writes the baseline."""
    d = d or store_dir()
    today = today or datetime.date.today().isoformat()
    t0 = time.time()
    try:
        rows = fetch(get_json, sleep)
    except Exception as e:  # noqa: BLE001  network trouble must not fail the night
        return False, f"fetch failed: {type(e).__name__}: {str(e)[:100]}", []
    if not rows:
        return (
            False,
            "the site listed no Collatz problems (not replacing the stored list)",
            [],
        )
    new = {r["id"]: r for r in rows}
    old = load(d)
    changes = diff(old, new, today) if old else []
    if changes:
        hp = d / "history" / f"{today}.jsonl"
        hp.parent.mkdir(parents=True, exist_ok=True)
        with open(hp, "a", encoding="utf-8") as f:
            for c in changes:
                f.write(json.dumps(c, ensure_ascii=False) + "\n")
    _write(d / "problems.json", new)
    states: dict[str, int] = {}
    for r in rows:
        states[r["state"]] = states.get(r["state"], 0) + 1
    sdesc = ", ".join(f"{n} {s}" for s, n in sorted(states.items()))
    line = (
        f"{len(rows)} problems ({sdesc}), "
        + (f"{len(changes)} change(s)" if old else "baseline, no diff yet")
        + f" in {time.time() - t0:.0f}s"
    )
    return True, line, changes


# ---------------------------------------------------------------- near hits


def _fts_hits(con: sqlite3.Connection, match: str) -> list[Row]:
    q = (
        "SELECT r.id, r.source, r.subkind, r.date, r.title FROM fts f JOIN records r ON r.rowid = f.rowid "
        "WHERE fts MATCH ? AND r.kind = 'internal' ORDER BY r.date DESC LIMIT 20"
    )
    try:
        cur = con.execute(q, (match,))
    except sqlite3.Error:
        return []
    return [
        {
            "rid": r[0],
            "source": r[1],
            "subkind": r[2],
            "date": r[3],
            "title": r[4] or "",
        }
        for r in cur
    ]


def _concept_labels(title: str) -> dict[str, str]:
    from principia import concepts

    try:
        hits = concepts.match(title)
    except Exception:  # noqa: BLE001  no concepts file in this root
        return {}
    return {c["id"]: lab for c, lab, _t in hits}


def touches(db_file: str | Path, problems: dict[str, Row]) -> list[Row]:
    """Records of ours that touch listed problems -> [{problem, rid, source, subkind, date, title, why}], deduplicated
    per (problem, record). Titles are our own note titles; no body text is read."""
    if not Path(db_file).is_file():
        return []
    con = sqlite3.connect(f"file:{db_file}?mode=ro", uri=True)
    out: dict[tuple[str, str], Row] = {}

    def add(pid: str, h: Row, why: str) -> None:
        out.setdefault((pid, h["rid"]), {"problem": pid, **h, "why": why})

    try:
        # concept labels per problem title; a concept naming more than MAX_SPECIFIC problems is too generic
        by_concept: dict[str, list[str]] = {}
        labs: dict[str, str] = {}
        for pid, p in problems.items():
            for cid, lab in _concept_labels(p["title"]).items():
                by_concept.setdefault(cid, []).append(pid)
                labs[cid] = lab
        for pid, p in sorted(problems.items()):
            if p.get("anum"):
                for h in _fts_hits(con, f'"{p["anum"].lower()}"'):
                    add(pid, h, f"mentions {p['anum']}")
            m = MO_ID.match(pid)
            if m:
                site = "mathoverflow" if m.group(1) == "mo" else "math.stackexchange"
                for h in _fts_hits(con, f'"questions {m.group(2)}"'):
                    add(pid, h, f"cites {site} question {m.group(2)}")
        for cid, pids in by_concept.items():
            if len(pids) > MAX_SPECIFIC:
                continue
            lab = labs[cid]
            toks = re.sub(r"[^\w ]", " ", lab).split()
            if not toks:
                continue
            for h in _fts_hits(con, "title : " + '"' + " ".join(toks) + '"'):
                if cid in _concept_labels(h["title"]):
                    for pid in pids:
                        add(pid, h, f"title shares concept '{lab}'")
    finally:
        con.close()
    return sorted(out.values(), key=lambda r: (r["problem"], r["date"] or "", r["rid"]))


def seen_path(d: Path) -> Path:
    return d / "near_seen.json"


def new_touches(
    rows: list[Row], d: Path | None = None, today: str = "", mark: bool = True
) -> list[Row]:
    """The rows first seen tonight (a rerun the same night returns them again); with mark=True new ones are remembered."""
    d = d or store_dir()
    try:
        seen: dict[str, str] = json.loads(seen_path(d).read_text("utf-8"))
    except (OSError, ValueError):
        seen = {}
    if not isinstance(seen, dict):
        seen = {}
    fresh = [r for r in rows if seen.get(f"{r['problem']}|{r['rid']}", today) == today]
    if mark and fresh:
        for r in fresh:
            seen.setdefault(f"{r['problem']}|{r['rid']}", today)
        _write(seen_path(d), seen)
    return fresh


def render(
    today: str, line: str, changes: list[Row], near: list[Row], problems: dict[str, Row]
) -> str:
    L = [f"### Left to Solve watchlist ({today})", "", line, ""]
    if changes:
        L.append("State changes on the site:")
        for c in changes[:20]:
            p = problems.get(c["id"], {})
            what = (
                f"{c['field']}"
                if c["field"] in ("added", "removed")
                else f"{c['field']} {c['old']} -> {c['new']}"
            )
            L.append(
                f"- {c['id']} {p.get('title', '')[:70]}: {what} {p.get('url', '')}"
            )
        L.append("")
    if near:
        L.append(
            "New records of ours that touch a listed problem (read before saying anything):"
        )
        for r in near[:15]:
            p = problems.get(r["problem"], {})
            L.append(
                f"- {r['problem']} ({p.get('state', '?')}, {p.get('title', '')[:50]}) <- {r['rid']} [{r['why']}]"
            )
        L.append("")
    if not changes and not near:
        L += ["_No state changes and no new touches tonight._", ""]
    return "\n".join(L)


def put_section(path: Path, today: str, block: str) -> None:
    """The watchlist block of tonight's PRIOR-NEW.md section (prior_digest.put_section)."""
    from principia import prior_digest

    prior_digest.put_section(path, today, block, "Left to Solve watchlist")


RESULTS_URL = f"{BASE}/api/solved?view=ids"
REDUCTION = re.compile(r"(?:[.]R[0-9]+[.]H[0-9]+)+$")


def result_snapshot(data: Row, problems: dict[str, Row]) -> dict[str, str]:
    """Join result IDs to a watched problem or one of its nested reduction steps."""
    groups = data.get("ids")
    if not isinstance(groups, dict) or not groups:
        raise ValueError("missing result groups")
    matched: dict[str, str] = {}
    counts: dict[str, int] = {}
    for outcome, ids in groups.items():
        if not isinstance(ids, list):
            raise ValueError("invalid result group")
        counts[outcome] = len(ids)
        if not re.fullmatch(r"[a-z_]+", outcome):
            raise ValueError("invalid result outcome")
        for rid in ids:
            if not isinstance(rid, str) or not rid:
                raise ValueError("invalid result id")
            if rid in problems or REDUCTION.sub("", rid) in problems:
                if not re.fullmatch(r"[a-zA-Z0-9_.-]+", rid):
                    raise ValueError("invalid watched result id")
                if rid in matched and matched[rid] != outcome:
                    raise ValueError("conflicting outcomes for watched result")
                matched[rid] = outcome
    if counts != data.get("byOutcome") or sum(counts.values()) != data.get("count"):
        raise ValueError("incomplete result snapshot")
    return matched


def watch_results(
    d: Path, today: str, problems: dict[str, Row], get_json: GetJson | None
) -> tuple[str, str]:
    """First successful read sets a baseline. Preserve same-day changes when the digest is rebuilt."""
    if get_json is None:
        from principia import http

        get_json = http.get_json
    current = result_snapshot(get_json(RESULTS_URL), problems)
    path = d / "results.json"
    old = json.loads(path.read_text("utf-8")) if path.exists() else None
    known = old["known"] if old else {}
    changes = old["changes"] if old and old["date"] == today else []
    if old:
        for rid, outcome in sorted(current.items()):
            if known.get(rid) != outcome:
                changes.append([rid, known.get(rid), outcome])
    # An absent ID does not establish that a result was withdrawn.
    known.update(current)
    _write(path, dict(date=today, known=known, changes=changes))
    summary = f"{len(current)} watched result IDs, " + (
        f"{len(changes)} change(s)" if old else "baseline"
    )
    if not changes:
        return summary, ""
    lines = [
        "",
        "Left to Solve result changes ([outcome definitions](https://lefttosolve.com/research-data/README.md)). A reduction step leaves its parent’s status unchanged.",
    ]
    for rid, before, after in changes[:20]:
        lines.append(f"- [{rid}]({BASE}/p/{rid}): {before or 'first seen'} -> {after}")
    if len(changes) > 20:
        lines.append(f"- {len(changes) - 20} more in log/lts_watch/results.json")
    return summary, "\n".join(lines) + "\n"


def nightly(
    corpus_dir: Path,
    today: str,
    db_file: str | Path,
    d: Path | None = None,
    get_json: GetJson | None = None,
    sleep: Callable[[float], None] = time.sleep,
) -> tuple[bool, str]:
    """One night: sync, find new touches, write the PRIOR-NEW.md section. -> (ok, summary line)."""
    d = d or store_dir()
    ok, line, changes = sync(d, today, get_json, sleep)
    problems = load(d)
    if not ok and not problems:
        return False, line
    catalogue_ok = ok
    try:
        near = new_touches(touches(db_file, problems), d, today)
    except Exception as e:  # noqa: BLE001
        near = []
        line += f"; near hits failed: {type(e).__name__}: {str(e)[:60]}"
        ok = False
    _write(
        d / "near_last.json",
        dict(
            date=today,
            near=near,
            problems={
                r["problem"]: {
                    k: problems.get(r["problem"], {}).get(k) for k in ("state", "title")
                }
                for r in near
            },
        ),
    )  # read by tagged_post
    block = ""
    if catalogue_ok:
        try:
            summary, block = watch_results(d, today, problems, get_json)
            line += f"; {summary}"
        except Exception as e:  # noqa: BLE001
            line += f"; results unavailable: {type(e).__name__}: {str(e)[:80]}"
            ok = False
    put_section(
        corpus_dir / "PRIOR-NEW.md",
        today,
        render(today, line, changes, near, problems) + block,
    )
    return ok, f"{line}; {len(near)} new near hit(s)"


# ---------------------------------------------------------------- CLI


def _fmt(p: Row) -> str:
    return (
        f"{p['id']:<26} {p['state']:<8} d={p.get('difficulty') or '-':<3} "
        f"{(p.get('anum') or '-'):<8} {p['origin'][:22]:<22} {p['title'][:70]}"
    )


def main(argv: list[str] | None = None) -> int:
    import argparse

    ap = argparse.ArgumentParser(
        prog="principia lit watchlist", description=__doc__.split("\n")[0]
    )
    ap.add_argument(
        "cmd", nargs="?", default="list", choices=("list", "touched", "show", "sync")
    )
    ap.add_argument("id", nargs="?")
    ap.add_argument(
        "--state", help="list: only this state (open|claimed|solved|pending)"
    )
    ap.add_argument("--db", help="unified index (default: the shared one)")
    ap.add_argument("--dir", help="store folder (default log/lts_watch)")
    a = ap.parse_args(sys.argv[1:] if argv is None else argv)
    d = Path(a.dir) if a.dir else store_dir()
    if a.cmd == "sync":
        ok, line, _c = sync(d)
        print(line)
        return 0 if ok else 1
    problems = load(d)
    if not problems:
        print("no watchlist yet: run `./p lit watchlist sync`")
        return 1
    if a.cmd == "list":
        rows = [p for p in problems.values() if not a.state or p["state"] == a.state]
        by_origin: dict[str, int] = {}
        for p in problems.values():
            by_origin[p["origin"]] = by_origin.get(p["origin"], 0) + 1
        for p in rows:
            print(_fmt(p))
        print(
            f"{len(rows)} of {len(problems)} problems; "
            + ", ".join(
                f"{n} {o}" for o, n in sorted(by_origin.items(), key=lambda t: -t[1])
            )
        )
        return 0
    from principia import unified

    db = a.db or unified.db_path()
    hits = touches(db, problems)
    if a.cmd == "touched":
        for h in hits:
            p = problems[h["problem"]]
            print(
                f"{h['problem']} ({p['state']}) <- {h['rid']} {h['date'] or ''} [{h['why']}] {h['title'][:60]}"
            )
        print(
            f"{len({h['problem'] for h in hits})} problem(s) touched by {len(hits)} record(s)"
        )
        return 0
    p = problems.get(a.id or "")
    if not p:
        print(f"unknown problem id {a.id!r} (see `list`)")
        return 1
    print(_fmt(p) + f"\n{p['url']}")
    mine = [h for h in hits if h["problem"] == p["id"]]
    for h in mine:
        print(
            f"  touched by {h['rid']} {h['date'] or ''} [{h['why']}] {h['title'][:60]}"
        )
    if not mine:
        print("  nothing of ours touches it")
    hp = d / "history"
    for f in sorted(hp.glob("*.jsonl")) if hp.is_dir() else []:
        for line in f.read_text("utf-8").splitlines():
            c = json.loads(line)
            if c["id"] == p["id"]:
                print(f"  {c['date']} {c['field']}: {c['old']} -> {c['new']}")
    return 0

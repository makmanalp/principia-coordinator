"""Nightly history of record status / trust / kind in the unified index (backlog #364).

After the nightly index build, `nightly()` compares the index's (kind, trust, status) per record id with the snapshot kept
from the night before and appends one JSON line per change to `log/record_history/<date>.jsonl`:
`{"date", "id", "field", "old", "new"}` with field kind|trust|status; a record that appeared has old null, one that
vanished has new null. Nothing else is stored (no titles, no text), but the folder is local-only (log/ is not exported):
it names every record id, including local-only ones. The first run only writes the baseline snapshot.
This makes status-transition flows and claimed -> checked lags measurable; it cannot be rebuilt later except roughly
from git, so the nightly refresh runs it every night.

  ./p corpus history [--db FILE] [--dir DIR] [--today YYYY-MM-DD]     (one run; the nightly refresh calls it too)
"""

from __future__ import annotations

import datetime
import gzip
import json
import os
import sqlite3
import sys
from pathlib import Path

from principia import paths

FIELDS = ("kind", "trust", "status")
Snap = dict[str, list[str | None]]


def history_dir() -> Path:
    return paths.LOG / "record_history"


def read_index(db_file: str | Path) -> Snap:
    """{record id: [kind, trust, status]} from a unified index (read-only)."""
    con = sqlite3.connect(f"file:{db_file}?mode=ro", uri=True)
    try:
        return {
            r[0]: [r[1], r[2], r[3]]
            for r in con.execute("SELECT id, kind, trust, status FROM records")
        }
    finally:
        con.close()


def load_snapshot(path: Path) -> Snap | None:
    try:
        with gzip.open(path, "rt", encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def save_snapshot(path: Path, snap: Snap) -> None:
    tmp = path.with_name(path.name + ".tmp")
    with gzip.open(tmp, "wt", encoding="utf-8") as f:
        json.dump(snap, f, separators=(",", ":"))
    os.replace(tmp, path)


def diff(old: Snap, new: Snap, today: str) -> list[dict[str, str | None]]:
    """Change lines between two snapshots, sorted by id."""
    out: list[dict[str, str | None]] = []
    for rid in sorted(old.keys() | new.keys()):
        a, b = old.get(rid), new.get(rid)
        if a == b:
            continue
        for i, field in enumerate(FIELDS):
            va = a[i] if a else None
            vb = b[i] if b else None
            if va != vb or (a is None) != (b is None):
                out.append(
                    {"date": today, "id": rid, "field": field, "old": va, "new": vb}
                )
    return out


def nightly(
    db_file: str | Path, out_dir: Path | None = None, today: str | None = None
) -> tuple[bool, str]:
    """One run: diff against the last snapshot, append the changes, replace the snapshot. -> (ok, one summary line)."""
    out_dir = Path(out_dir) if out_dir else history_dir()
    today = today or datetime.date.today().isoformat()
    if not Path(db_file).is_file():
        return False, f"no index at {db_file}"
    new = read_index(db_file)
    out_dir.mkdir(parents=True, exist_ok=True)
    snap_path = out_dir / "snapshot.json.gz"
    old = load_snapshot(snap_path)
    if old is None:
        save_snapshot(snap_path, new)
        return True, f"baseline snapshot of {len(new)} records (no diff yet)"
    rows = diff(old, new, today)
    if rows:
        with open(out_dir / f"{today}.jsonl", "a", encoding="utf-8") as f:
            for r in rows:
                f.write(json.dumps(r, ensure_ascii=False) + "\n")
    save_snapshot(snap_path, new)
    changed = len({r["id"] for r in rows})
    moved = sum(1 for r in rows if r["old"] is not None and r["new"] is not None)
    return (
        True,
        f"{len(rows)} change line(s) on {changed} record(s) ({moved} field edits, rest added/removed) of {len(new)}",
    )


def main(argv: list[str] | None = None) -> int:
    import argparse

    ap = argparse.ArgumentParser(
        prog="principia corpus history", description=__doc__.split("\n")[0]
    )
    ap.add_argument("--db", help="unified index (default: the shared one)")
    ap.add_argument("--dir", help="output folder (default log/record_history)")
    ap.add_argument("--today")
    a = ap.parse_args(sys.argv[1:] if argv is None else argv)
    from principia import unified

    ok, line = nightly(
        a.db or unified.db_path(), Path(a.dir) if a.dir else None, a.today
    )
    print(line)
    return 0 if ok else 1

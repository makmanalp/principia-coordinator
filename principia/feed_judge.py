"""./p corpus judge: verdicts on "new paper may be related to project note" pairs (the gate of the public feed).

  ./p corpus judge --pending [--json] [--limit N]     other authors' pairs with no verdict yet (local output only)
  ./p corpus judge --set <paper key> <note id> same|overlaps|different|noise --reason "..." [--judge NAME]

Verdicts go to log/prior_sweep_judged.jsonl, the file and format of the prior-art sweep (local: log/ is not exported);
one JSON line per decision, the latest line for a (paper, note) wins, sweep rows (matched by the paper's DOI/arXiv id)
included. Rows written here carry `origin: paper_judge` and `key`; the sweep metrics skip them.
principia/atom_feed.py publishes our own notes' pairs unless judged different/noise, and other authors' pairs only when
the verdict is same or overlaps.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import sqlite3
from pathlib import Path
from typing import Any

from principia import paths

Record = dict[str, Any]

FILE = "prior_sweep_judged.jsonl"
VERDICTS = ("same", "overlaps", "different", "noise")
PUBLISHABLE = ("same", "overlaps")
OURS = "mali"
ORIGIN = "paper_judge"
SNIPPET = 300


def publishable(author: str, verdict: str) -> bool:
    """verdict is "" when nobody has judged the pair."""
    return verdict in PUBLISHABLE or (not verdict and author == OURS)


def paper_keys(rec: Record) -> set[str]:
    from principia.rediscovery import link_keys

    ids = rec.get("ids") or {}
    out = link_keys(rec.get("url") or "") | link_keys(ids.get("doi") or "")
    if ids.get("arxiv"):
        out.add(f"arxiv:{ids['arxiv']}")
    return out


class Verdicts:
    """The judged file, looked up by (paper record, note id)."""

    def __init__(self, log_dir: Path) -> None:
        from principia.rediscovery import link_keys, read_jsonl

        self.by_note: dict[str, list[tuple[str, set[str], Record]]] = {}
        for row in read_jsonl(log_dir / FILE):
            if row.get("note") and row.get("verdict"):
                keys = link_keys(row.get("link") or "")
                self.by_note.setdefault(row["note"], []).append(
                    (row.get("key") or "", keys, row)
                )

    def get(self, rec: Record, note: str) -> tuple[str, str]:
        """-> (verdict, YYYY-MM-DD) of the latest matching line, ("", "") when there is none."""
        mine = paper_keys(rec)
        for key, keys, row in reversed(self.by_note.get(note, [])):
            if key == rec["key"] or keys & mine:
                return str(row["verdict"]).lower(), str(row.get("ts") or "")[:10]
        return "", ""


def pairs(cdir: Path, log_dir: Path) -> list[tuple[Record, str, str]]:
    """(public paper record, note id, author) for every digest resemblance the feed could carry."""
    from principia import atom_feed

    byk = {r["key"]: r for r in atom_feed.public_records(cdir)}
    by_link = {r["url"]: k for k, r in byk.items() if r.get("url")}
    found = atom_feed.resemblances(cdir, log_dir, by_link)
    return [
        (byk[key], note, author)
        for key, row in sorted(found.items())
        if key in byk
        for note, author in sorted(row["notes"].items())
    ]


def note_titles(db: Path, ids: list[str]) -> dict[str, str]:
    if not db.is_file():
        return {}
    con = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
    try:
        q = "SELECT title FROM records WHERE id=?"
        found = ((i, con.execute(q, (f"notes:{i}",)).fetchone()) for i in ids)
        return {i: row[0] or "" for i, row in found if row}
    except sqlite3.Error:
        return {}
    finally:
        con.close()


def pending(cdir: Path, log_dir: Path, db: Path) -> list[Record]:
    """Other authors' pairs with no verdict."""
    from principia import atom_feed

    seen = Verdicts(log_dir)
    todo = [
        (r, n, a)
        for r, n, a in pairs(cdir, log_dir)
        if a != OURS and not seen.get(r, n)[0]
    ]
    titles = note_titles(db, sorted({n for _, n, _ in todo}))
    return [
        {
            "key": r["key"],
            "link": r.get("url") or "",
            "paper": r.get("citation") or "",
            "abstract": atom_feed.trim(r.get("abstract") or "", SNIPPET),
            "note": n,
            "author": a,
            "note_title": titles.get(n, ""),
        }
        for r, n, a in todo
    ]


def record(
    cdir: Path,
    log_dir: Path,
    key: str,
    note: str,
    verdict: str,
    why: str,
    judge: str,
    now: dt.datetime | None = None,
) -> Record:
    """Append one verdict -> the row. Raises ValueError for a pair the digest does not hold."""
    if verdict not in VERDICTS:
        raise ValueError(f"verdict must be one of {', '.join(VERDICTS)}")
    if not why.strip():
        raise ValueError("a reason is needed")
    found = [p for p in pairs(cdir, log_dir) if p[0]["key"] == key and p[1] == note]
    if not found:
        raise ValueError(
            f"no resemblance of {key} to {note} (see ./p corpus judge --pending)"
        )
    rec, _, author = found[0]
    stamp = (now or dt.datetime.now(dt.timezone.utc)).strftime("%Y-%m-%dT%H:%M:%SZ")
    row = {
        "ts": stamp,
        "note": note,
        "author": author,
        "score": None,
        "key": key,
        "paper": rec.get("citation") or "",
        "link": rec.get("url") or "",
        "verdict": verdict,
        "why": " ".join(why.split()),
        "judge": judge,
        "origin": ORIGIN,
    }
    log_dir.mkdir(parents=True, exist_ok=True)
    with open(log_dir / FILE, "a", encoding="utf-8") as f:
        f.write(json.dumps(row) + "\n")
    return row


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="principia corpus judge")
    what = ap.add_mutually_exclusive_group(required=True)
    what.add_argument("--pending", action="store_true")
    what.add_argument("--set", nargs=3, metavar=("PAPER_KEY", "NOTE_ID", "VERDICT"))
    ap.add_argument("--reason", default="")
    ap.add_argument("--judge", default="sonnet-judge")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--limit", type=int)
    a = ap.parse_args(argv)
    root = paths.data_root()
    cdir, log_dir = root / "work" / "corpus", root / "log"
    if a.set:
        try:
            row = record(cdir, log_dir, *a.set, why=a.reason, judge=a.judge)
        except ValueError as e:
            ap.error(str(e))
        print(f"{row['verdict']}: {row['key']} <- {row['note']}")
        return 0
    rows = pending(cdir, log_dir, paths.data_path("unified_db", quiet=True))
    shown = rows[: a.limit]
    if a.json:
        print(json.dumps(shown, indent=1))
        return 0
    print(f"{len(rows)} pair(s) without a verdict")
    for r in shown:
        print(f"\n{r['key']}  {r['link']}\n  {r['paper']}\n  {r['abstract']}")
        print(f"  <- {r['note']} @{r['author']}: {r['note_title']}")
    return 0

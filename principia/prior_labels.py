"""Confirm labels for prior-art candidates (backlog #379 step 2a). Nothing is ever confirmed automatically.

  principia prior rediscovery label <note> <source> confirmed|not|unsure --who NAME --why "reason" [--kind paper|note]
  principia prior rediscovery queue [--limit N] [--origin lit|internal|digest] [--unsure] [--min-internal S] [--json]

Labels live in log/prior_labels.jsonl (tracked; ids, links, a short reason by a named person; never note bodies), one JSON line per
decision {ts, note, source, kind, label, who, why}; for one (note, source) the latest line wins, so a label can be changed.
Candidates are what the tools surfaced and no one has decided yet:
  lit       log/prior_sweep_candidates.tsv rows with no hand verdict in log/prior_sweep_judged.jsonl
  internal  work/prior-sweep/internal.tsv rows the note did not cite, score >= --min-internal
  digest    the nightly prior-art digest (work/corpus/PRIOR-NEW.md): new notes that resemble known papers
The queue is the candidates without a label (or only an `unsure` one with --unsure), best score first.
`rediscovery` counts a `confirmed` label like a hand verdict `same`; `not` removes the pair; `unsure` counts for nothing.
"""

from __future__ import annotations

import datetime as dt
import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

LABELS = ("confirmed", "not", "unsure")
KINDS = ("paper", "note")
NOTE_ID = re.compile(r"^n-[0-9a-f]{10}$")
DIGEST_LINE = re.compile(
    r"^- \[(\d+(?:\.\d+)?)\] (n-[0-9a-f]{10}) @(\S+) -> (.*?)\s+(\S+)\s*$"
)
LABEL_FILE = "prior_labels.jsonl"
DEFAULT_MIN_INTERNAL = 25.0


@dataclass
class Candidate:
    note: str
    source: str  # paper link or earlier note id
    kind: str  # paper | note
    origin: str  # lit | internal | digest
    score: float
    author: str = ""
    label: str = ""  # latest label, "" when none


def source_key(source: str) -> str:
    """One key per source: a note id as is, a paper by its first DOI/arXiv/zenodo key, else the normalised string."""
    from principia.rediscovery import _norm, link_keys

    s = source.strip()
    if NOTE_ID.match(s):
        return s
    ks = sorted(link_keys(s))
    return ks[0] if ks else _norm(s)


def labels_path(base: Path) -> Path:
    return base / "log" / LABEL_FILE


def read_labels(base: Path) -> dict[tuple[str, str], dict[str, Any]]:
    """Latest label per (note, source key)."""
    from principia.rediscovery import read_jsonl

    out: dict[tuple[str, str], dict[str, Any]] = {}
    for r in read_jsonl(labels_path(base)):
        if r.get("label") in LABELS and r.get("note") and r.get("source"):
            out[(r["note"], source_key(r["source"]))] = r
    return out


def record(
    base: Path,
    note: str,
    source: str,
    label: str,
    who: str,
    why: str,
    kind: str = "",
    now: dt.datetime | None = None,
) -> dict[str, Any]:
    """Append one decision; raises ValueError on a bad id/label or a missing who/why (a decision needs a person and a reason)."""
    if not NOTE_ID.match(note):
        raise ValueError(f"not a note id: {note!r}")
    if label not in LABELS:
        raise ValueError(f"label must be one of {', '.join(LABELS)}")
    source = source.strip()
    if not source:
        raise ValueError("source is empty (a paper link or an earlier note id)")
    if not who.strip():
        raise ValueError("--who is required: say who decided")
    if len(why.strip()) < 3:
        raise ValueError("--why is required: say in a few words why")
    k = kind or ("note" if NOTE_ID.match(source) else "paper")
    if k not in KINDS:
        raise ValueError(f"kind must be one of {', '.join(KINDS)}")
    if k == "note" and not NOTE_ID.match(source):
        raise ValueError("a note source must be a note id")
    ts = (now or dt.datetime.now(dt.timezone.utc)).strftime("%Y-%m-%dT%H:%M:%SZ")
    row = {
        "ts": ts,
        "note": note,
        "source": source,
        "kind": k,
        "label": label,
        "who": who.strip(),
        "why": " ".join(why.split())[:300],
    }
    p = labels_path(base)
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open("a", encoding="utf-8") as f:
        f.write(json.dumps(row, ensure_ascii=False) + "\n")
    return row


def parse_digest(text: str) -> list[Candidate]:
    """Lines `- [score] n-id @author -> paper title link` of the notes half of PRIOR-NEW.md (every night kept)."""
    out: list[Candidate] = []
    for line in text.splitlines():
        m = DIGEST_LINE.match(line)
        if m:
            out.append(
                Candidate(
                    m.group(2),
                    m.group(5),
                    "paper",
                    "digest",
                    float(m.group(1)),
                    m.group(3),
                )
            )
    return out


def candidates(
    base: Path, min_internal: float = DEFAULT_MIN_INTERNAL
) -> list[Candidate]:
    from principia.rediscovery import latest_verdicts, read_jsonl, read_tsv

    out: list[Candidate] = []
    judged = {
        (n, source_key(link or paper))
        for (n, _), r in latest_verdicts(
            read_jsonl(base / "log" / "prior_sweep_judged.jsonl")
        ).items()
        for link, paper in [(r.get("link", ""), r.get("paper", ""))]
    }
    for r in read_tsv(base / "log" / "prior_sweep_candidates.tsv"):
        if r.get("link") and (r["note"], source_key(r["link"])) not in judged:
            out.append(
                Candidate(
                    r["note"],
                    r["link"],
                    "paper",
                    "lit",
                    _f(r.get("score")),
                    r.get("author", ""),
                )
            )
    for r in read_tsv(base / "work" / "prior-sweep" / "internal.tsv"):
        if (
            r.get("cited") == "no"
            and r.get("earlier")
            and _f(r.get("score")) >= min_internal
        ):
            out.append(
                Candidate(
                    r["note"],
                    r["earlier"],
                    "note",
                    "internal",
                    _f(r.get("score")),
                    r.get("author", ""),
                )
            )
    dig = base / "work" / "corpus" / "PRIOR-NEW.md"
    if dig.is_file():
        for c in parse_digest(dig.read_text(encoding="utf-8")):
            if (c.note, source_key(c.source)) not in judged:
                out.append(c)
    seen: dict[tuple[str, str], Candidate] = {}
    for c in out:
        k = (c.note, source_key(c.source))
        if k not in seen or c.score > seen[k].score:
            seen[k] = c
    return list(seen.values())


def _f(s: Any) -> float:
    try:
        return float(s)
    except (TypeError, ValueError):
        return 0.0


def queue(
    base: Path,
    origin: str = "",
    unsure: bool = False,
    min_internal: float = DEFAULT_MIN_INTERNAL,
) -> list[Candidate]:
    """Candidates still to decide, best first: no label, or with `unsure` only the unsure ones."""
    labels = read_labels(base)
    res: list[Candidate] = []
    for c in candidates(base, min_internal):
        lab = labels.get((c.note, source_key(c.source)), {}).get("label", "")
        c.label = lab
        if origin and c.origin != origin:
            continue
        if (lab == "unsure") if unsure else (lab == ""):
            res.append(c)
    return sorted(res, key=lambda c: (-c.score, c.note))


def format_queue(rows: list[Candidate], limit: int = 20) -> str:
    if not rows:
        return "Nothing to label."
    out = [
        f"{len(rows)} candidate(s) to label (best score first; showing {min(limit, len(rows))}):"
    ]
    for c in rows[:limit]:
        src = c.source if len(c.source) < 52 else c.source[:49] + "..."
        out.append(
            f"  [{c.score:5.1f}] {c.note} @{c.author or '?'}  {c.origin:<8} {c.kind:<5} {src}"
        )
    out.append(
        'Decide with: ./p prior rediscovery label <note> <source> confirmed|not|unsure --who <you> --why "<reason>"'
    )
    return "\n".join(out)

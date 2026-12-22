"""libindex: library-only papers as unified-index records (backlog #461).

`./p lib add` puts a paper in work/library, but the index carries records of its sources only, so a paper no source knows
(a web manuscript, a preprint OpenAlex misses) could not be found. This source adds one record per such folder: the
citation from INDEX.md plus our summary.md paraphrase. Never text.txt or a PDF. Records are local_only, so no export
carries them. A folder that an index record already stands for (its library_key, its DOI / arXiv / Zenodo id, or its
title inside the citation) is skipped, as are rStation folders (the `rst` source has them).
"""

from __future__ import annotations

import json
import re
import sqlite3
from collections.abc import Iterator
from pathlib import Path
from typing import Any

from principia import paths, unified
from principia.litkit import idents, textfold
from principia.litsrc.base import record

SOURCE = "library"
STUB_MARK = "(stub: no summary yet."
CITE_MAX = 300
TITLE_MIN = (
    25  # a shorter normalised title is too weak to say a citation names that record
)


def citations(lib: Path) -> dict[str, str]:
    """{key: citation} from the library's INDEX.md table."""
    try:
        text = (lib / "INDEX.md").read_text(encoding="utf-8", errors="replace")
    except OSError:
        return {}
    out: dict[str, str] = {}
    for line in text.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if line.startswith("|") and len(cells) >= 4 and cells[0] not in ("key", "---"):
            out[cells[0]] = " | ".join(cells[1:-2])
    return out


def paraphrase(summary: str) -> str:
    """summary.md without its '# key' heading and the unread-stub boilerplate."""
    body = summary.split(STUB_MARK, 1)[0]
    return "\n".join(x for x in body.splitlines() if not x.startswith("# ")).strip()


def cite_ids(key: str, cite: str) -> list[tuple[str, str]]:
    """(scheme, value) strong ids named by the key or citation (not the summary: it cites other papers)."""
    text = f"{cite} {key.replace('arxiv-math-', 'arXiv:math/').replace('arxiv-', 'arXiv:')}"
    found = idents.find_all(text, ("doi", "arxiv", "zenodo"))
    return [(s, v) for s, vs in found.items() for v in vs]


def _held_keys(db: sqlite3.Connection) -> set[str]:
    rows = db.execute(
        "SELECT extra FROM records WHERE source<>? AND extra LIKE '%library_key%'",
        (SOURCE,),
    )
    return {k for (e,) in rows if (k := json.loads(e).get("library_key"))}


def _titles(db: sqlite3.Connection) -> set[str]:
    rows = db.execute(
        "SELECT title, source FROM records WHERE kind='work' AND source<>?", (SOURCE,)
    )
    out = {
        unified.norm_title(unified.paper_title({"title": t, "source": s}))
        for t, s in rows
    }
    return {t for t in out if len(t) >= TITLE_MIN}


def records(
    db: sqlite3.Connection, lib: Path | None = None
) -> Iterator[dict[str, Any]]:
    """Records for the library folders that nothing in the index `db` stands for."""
    lib = lib or Path(paths.data_path("library", quiet=True))
    if not lib.is_dir():
        return
    cites = citations(lib)
    keys, titles = _held_keys(db), _titles(db)
    for folder in sorted(lib.iterdir()):
        key = folder.name
        summ = folder / "summary.md"
        if key.startswith("rstation-") or key in keys or not summ.is_file():
            continue
        body = paraphrase(summ.read_text(encoding="utf-8", errors="replace"))
        cite = cites.get(key) or " ".join(body.split("\n\n", 1)[0].split())
        cite = cite[:CITE_MAX]
        ids = cite_ids(key, cite)
        if any(
            db.execute(
                "SELECT 1 FROM idmap WHERE scheme=? AND value=? AND rid NOT LIKE ? LIMIT 1",
                (s, v, f"{SOURCE}:%"),
            ).fetchone()
            for s, v in ids
        ):
            continue
        flat = re.sub(r"[^a-z0-9]", "", textfold.fold(cite))
        if any(t in flat for t in titles):
            continue
        rec = record(
            SOURCE,
            key,
            "work",
            "paper",
            trust="unreviewed",
            title=cite or key,
            text=body,
            url=f"work/library/{key}/summary.md",
            tags=[key],
            local_only=True,
            extra={"library_key": key},
        )
        rec["ids"] = {s: [v] for s, v in ids}
        yield rec

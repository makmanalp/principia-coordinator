"""Remember what the statement parsers made of a document, between unified index builds (#553).

Parsing TeX and markdown into statements was about 17 of the 39 s of a build that changed nothing (openai/math
manuscripts, github repo docs). The result depends only on the text and the parser code, so it is stored under a hash of
both in `<unified db>.memo` (local data, next to the index: gitignored and never published). No active memo (every
caller but `unified.build`), or any sqlite trouble: just parse.
"""

from __future__ import annotations

import contextlib
import hashlib
import json
import sqlite3
from collections.abc import Callable, Generator, Iterable
from pathlib import Path
from typing import Any

_DB: sqlite3.Connection | None = None
_USED: set[str] = set()
_CODE: str | None = None


def _code_sig() -> str:
    """Hash of the parsers' source: any edit to them starts the memo over."""
    global _CODE
    if _CODE is None:
        here = Path(__file__).resolve().parent
        h = hashlib.sha1()
        for p in (
            here / "children.py",
            here / "latex_stmts.py",
            here / "ghdocs.py",
            here.parent / "work" / "corpus" / "extract.py",
        ):
            with contextlib.suppress(OSError):
                h.update(p.read_bytes())
        _CODE = h.hexdigest()
    return _CODE


@contextlib.contextmanager
def active(path: str | Path, prune: bool = True) -> Generator[None]:
    """Use the memo at `path` inside the block. With prune, entries not asked for in the block are dropped (a full build)."""
    global _DB
    if _DB is not None:
        yield
        return
    try:
        db = sqlite3.connect(str(path))
        db.execute("CREATE TABLE IF NOT EXISTS memo(k TEXT PRIMARY KEY, v TEXT)")
    except sqlite3.Error:
        yield
        return
    _DB = db
    _USED.clear()
    try:
        yield
        if prune:
            old = [(k,) for (k,) in db.execute("SELECT k FROM memo") if k not in _USED]
            db.executemany("DELETE FROM memo WHERE k=?", old)
        db.commit()
    except sqlite3.Error:
        pass
    finally:
        _DB = None
        db.close()


def get(kind: str, parts: Iterable[str], compute: Callable[[], Any]) -> Any:
    """compute() (a JSON-able value) remembered under (kind, parts, parser code). Tuples come back as lists."""
    if _DB is None:
        return compute()
    h = hashlib.sha1(_code_sig().encode())
    for s in (kind, *parts):
        b = s.encode("utf-8", "surrogatepass")
        h.update(b"%d:" % len(b))
        h.update(b)
    k = h.hexdigest()
    _USED.add(k)
    try:
        row = _DB.execute("SELECT v FROM memo WHERE k=?", (k,)).fetchone()
        if row:
            return json.loads(row[0])
    except (sqlite3.Error, ValueError):
        return compute()
    value = compute()
    with contextlib.suppress(sqlite3.Error, TypeError, ValueError):
        _DB.execute("INSERT OR REPLACE INTO memo VALUES(?,?)", (k, json.dumps(value)))
    return value

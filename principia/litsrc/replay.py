"""Record and replay the answers of live sources, so `lit all` can be evaluated offline (#378).

PRINCIPIA_LIT_RECORD=FILE appends one JSONL row per live-source answer ({source, query, hits}); PRINCIPIA_LIT_REPLAY=FILE
makes every `live` source answer from that file (the last row per source and query wins; no network, no cache TTL) and
a query it never recorded count as skipped (`not-cached`). Local and cache sources run as usual. The file holds
third-party titles and abstracts: keep it local (default log/lit_cache/all_fixture.jsonl, gitignored), never commit it.
"""

import json
import os
import threading

from principia import flags, paths

_LOCK = threading.Lock()
_LOADED: dict[str, tuple[float, dict[tuple[str, str], list]]] = {}


def default_path() -> str:
    return str(paths.data_path("lit_cache") / "all_fixture.jsonl")


def replay_path() -> str | None:
    return flags.get("PRINCIPIA_LIT_REPLAY") or None


def record_path() -> str | None:
    return flags.get("PRINCIPIA_LIT_RECORD") or None


def load(path: str) -> dict[tuple[str, str], list]:
    """{(source, query): hits}, re-read when the file changes; a truncated last line is ignored."""
    mtime = os.path.getmtime(path) if os.path.exists(path) else -1.0
    with _LOCK:
        got = _LOADED.get(path)
        if got and got[0] == mtime:
            return got[1]
        rows: dict[tuple[str, str], list] = {}
        if mtime >= 0:
            with open(path, encoding="utf-8") as f:
                for line in f:
                    try:
                        r = json.loads(line)
                        rows[(r["source"], r["query"])] = r["hits"]
                    except (ValueError, KeyError):
                        continue
        _LOADED[path] = (mtime, rows)
        return rows


def lookup(path: str, source: str, query: str, n: int) -> list | None:
    """The recorded hits (first n) or None when this source never answered this query."""
    hits = load(path).get((source, query))
    return None if hits is None else hits[:n]


def record(path: str, source: str, query: str, hits: list) -> None:
    with _LOCK, open(path, "a", encoding="utf-8") as f:
        f.write(
            json.dumps(
                {"source": source, "query": query, "hits": hits}, ensure_ascii=False
            )
            + "\n"
        )

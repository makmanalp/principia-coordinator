"""`lit local` for the Principia Lean ledger (#453): a landed file or declaration name returns its file.

The ledger (~29k files) is not a source of the unified index: adding it would reshuffle every other ranking. This is a name
lookup instead, run only for queries that hold a Lean-shaped identifier (`Neg41PhaseSwitchAllHeights`, `odd_reaches_one`,
`Foo.bar`). File names come from the cached file list (`./p lean index`), declaration names from the files already
fetched (`./p lean get` / `grep --fetch`). Offline: nothing is downloaded here.
"""

from __future__ import annotations

import json
import os
import re
from typing import Any
from urllib.parse import quote

from principia import leanfiles

# letters, digits, _, ' with optional dots; checked further by lean_tokens
_TOKEN = re.compile(r"(?<![\w.'])[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
_SHAPE = re.compile(r"_|[a-z0-9][A-Z]")
_DECL = (
    r"^(?:@\[[^\]\n]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|scoped|local)\s+)*"
    r"(?:{kinds})\s+((?:[\w'.]*\.)?(?:{names}))(?![\w'.])"
)
MIN_LEN = 6  # shorter identifiers ("arXiv") are ordinary words
PARTIAL_LEN = 10  # a part of a file name matches from this length


def lean_tokens(q: str, any_word: bool = False) -> list[str]:
    """The query's Lean-shaped identifiers (snake_case or CamelCase, maybe dotted); any_word: every long word."""
    out = []
    for t in _TOKEN.findall(q):
        if len(t) >= MIN_LEN and (any_word or _SHAPE.search(t.rsplit(".", 1)[-1])):
            out.append(t)
    return list(dict.fromkeys(out))


def _files() -> list[dict[str, Any]]:
    try:
        return json.loads((leanfiles.cache_dir() / "index.json").read_text())["files"]
    except (OSError, ValueError, KeyError):
        return []


def _stem(path: str) -> str:
    return os.path.basename(path).removesuffix(".lean")


def _order(f: dict[str, Any]) -> tuple[bool, int, str]:
    return (not f["path"].startswith("Collatz/Community/"), len(f["path"]), f["path"])


def _decl_matches(
    files: list[dict[str, Any]], names: list[str]
) -> list[tuple[dict[str, Any], str]]:
    """(file, qualified name as written) for cached files declaring one of `names`."""
    pat = re.compile(
        _DECL.format(
            kinds="|".join(leanfiles.KINDS), names="|".join(map(re.escape, names))
        ),
        re.M,
    )
    needles = [n.encode() for n in names]
    out = []
    for f in files:
        try:
            raw = leanfiles.local_path(f).read_bytes()
        except OSError:
            continue  # not fetched
        if any(n in raw for n in needles):
            m = pat.search(raw.decode("utf-8", "replace"))
            if m:
                out.append((f, m.group(1)))
    return out


def find(
    q: str, limit: int = 3, any_word: bool = False
) -> list[tuple[dict[str, Any], str]]:
    """-> [(index entry, matched declaration or '')], best first: file name, then declaration, then part of a file name."""
    toks = lean_tokens(q, any_word)
    if not toks:
        return []
    files = _files()
    low = {t.lower() for t in toks}
    exact = [(f, "") for f in files if _stem(f["path"]).lower() in low]
    decls = []
    if not exact:
        decls = _decl_matches(files, list(dict.fromkeys(t for t in toks)))
    long = [t for t in low if len(t) >= PARTIAL_LEN]
    partial = (
        [(f, "") for f in files if any(t in _stem(f["path"]).lower() for t in long)]
        if long and not decls
        else []
    )
    out: list[tuple[dict[str, Any], str]] = []
    seen: set[str] = set()
    for group in (exact, decls, partial):
        for f, d in sorted(group, key=lambda x: _order(x[0])):
            # one file per name: the same module under both ledger roots is one hit
            if _stem(f["path"]) not in seen:
                seen.add(_stem(f["path"]))
                out.append((f, d))
    return out[:limit]


def hit(f: dict[str, Any], decl: str) -> dict[str, Any]:
    """One `lit local` hit in the unified index's shape."""
    path, stem = f["path"], _stem(f["path"])
    rid = f"ledger:{path}"
    sorries = f.get("sorries") or 0
    status = f"sorries={sorries}" if sorries else "landed"
    day = leanfiles.when(f.get("updated_at"))[:10]
    return {
        "source": "ledger",
        "id": rid,
        "id_curie": rid,
        "title": f"{stem}: {decl}" if decl else stem,
        "url": f"{leanfiles.BASE}/file?path={quote(path, safe='/')}&raw=1",
        "kind": "formal",
        "subkind": "lean-file",
        "trust": "lean-claimed" if sorries else "lean-checked",
        "status": status,
        "date": day or None,
        "year": int(day[:4]) if day[:4].isdigit() else None,
        "score": 0.0,
        "text_score": 0.0,
        "quality": 0.7,
        "signals": {},
        "red_flags": [],
        "ids": {},
        "snippet": f"Principia ledger: {path} (./p lean show {stem} <decl>)",
        "local_only": False,
        "grp": rid,
        "grp_weak": False,
        "parent": None,
        "sources": ["ledger"],
        "also": [],
        "work": None,
        "authors": [],
        "links": {},
    }


def search(
    q: str, filters: dict[str, Any] | None, limit: int = 3
) -> list[dict[str, Any]]:
    """The ledger hits `lit local` puts first; [] when a filter rules a Lean file out."""
    f = filters or {}
    if set(f) - {"kind", "source", "type"}:
        return []

    def wants(key: str, value: str) -> bool:
        return not f.get(key) or value in str(f[key]).split(",")

    if not (wants("kind", "formal") and wants("source", "ledger")):
        return []
    if not wants("type", "lean-file"):
        return []
    return [
        hit(*x) for x in find(q, limit, any_word="ledger" in str(f.get("source") or ""))
    ]

"""Lean files attached to Zenodo deposits of corpus papers: which records "come with Lean" (step 1, names only).

  ./p corpus zenodo-lean <DOI|record id>...        look up these deposits
  ./p corpus zenodo-lean --backfill [--limit N]    Zenodo records of INDEX.jsonl not looked up yet

The refresh does this for the records it adds (principia/corpus_refresh.py). For each deposit: one record API call; its
`.lean` files are downloaded (size-capped) into ~/.cache/principia/zenodo-lean/<id>/ and their declaration names read
with a regex. The files are DATA from strangers: never built, run or imported. Store: work/corpus/zenodo_lean.json
(local, {record id: {checked, files, decls: {name: file}}}; `error` instead of `checked` = retried next run).
`lit local` finds a deposit by a declaration or file name, and hits print "comes with Lean". No formal child records.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import re
import time
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import Any

from principia import pacer, paths

Entry = dict[str, Any]
Store = dict[str, Entry]
GetJson = Callable[[str], Any]
GetBytes = Callable[[str], bytes]

API = "https://zenodo.org/api/records/"
MAX_FILES = 20
MAX_BYTES = 1_000_000  # per .lean file
MAX_DECLS = 500  # per deposit
NAME_MIN = 10  # shorter declaration names ("oddCount") are too common to pull a paper to the top
_NAME = re.compile(r"[\w][\w.\- ]*\.lean\Z")
_DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec|scoped|local|partial|unsafe)[ \t]+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class)[ \t]+([^\W\d][\w'.]*)",
    re.M,
)
_REC = re.compile(r"(?:zenodo[.:/]|zenodo\.org/records?/)(\d{4,})", re.I)


def store_path() -> Path:
    return paths.data_path("zenodo_lean")


def cache_dir() -> Path:
    return Path(os.path.expanduser("~/.cache/principia/zenodo-lean"))


_LOADED: dict[str, tuple[int, Store]] = {}


def load(path: Path | None = None) -> Store:
    """The store (cached by mtime); {} when there is none or it is unreadable."""
    p = path or store_path()
    try:
        mt = p.stat().st_mtime_ns
    except OSError:
        return {}
    got = _LOADED.get(str(p))
    if got and got[0] == mt:
        return got[1]
    try:
        d = json.loads(p.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    d = d if isinstance(d, dict) else {}
    _LOADED[str(p)] = (mt, d)
    return d


def save(store: Store, path: Path) -> None:
    from principia import fileio

    fileio.atomic_write(path, json.dumps(store, indent=0, sort_keys=True))


def record_id(ident: str) -> str | None:
    """'10.5281/zenodo.25544969', a record URL, 'zenodo:N' or a bare number -> the record id."""
    s = ident.strip()
    if s.isdigit():
        return s
    m = _REC.search(s)
    return m.group(1) if m else None


def decl_names(text: str) -> list[str]:
    """Declaration names as written (regex over the source text; nothing is elaborated)."""
    return list(dict.fromkeys(m.rstrip(".") for m in _DECL.findall(text)))


def _default_json(url: str) -> Any:
    from principia import http

    return http.get_json(url, timeout=60)


def _default_bytes(url: str) -> bytes:
    from principia import http

    return http.request(url, timeout=60)[0]


def look_up(
    rid: str,
    get_json: GetJson,
    get_bytes: GetBytes,
    cache: Path,
    today: str,
    sleep: Callable[[float], None] = time.sleep,
) -> Entry:
    """One deposit -> its store entry. Raises when the record or a file cannot be read."""
    d = pacer.paced("zenodo_lean", lambda: get_json(API + rid), sleep=sleep)
    files: list[str] = []
    decls: dict[str, str] = {}
    for f in d.get("files") or []:
        name = str(f.get("key") or "")
        url = str((f.get("links") or {}).get("self") or "")
        size = f.get("size") or 0
        if not name.lower().endswith(".lean") or len(files) >= MAX_FILES:
            continue
        base = os.path.basename(name)
        if not _NAME.match(base):
            continue
        files.append(base)
        if size > MAX_BYTES or not url.startswith("https://zenodo.org/"):
            continue  # listed, not read
        local = cache / rid / base
        if local.is_file() and local.stat().st_size == size:
            raw = local.read_bytes()
        else:
            raw = pacer.paced(
                "zenodo_lean", lambda u=url: get_bytes(u), sleep=sleep
            )[:MAX_BYTES]
            local.parent.mkdir(parents=True, exist_ok=True)
            local.write_bytes(raw)
        for n in decl_names(raw.decode("utf-8", "replace")):
            if len(decls) < MAX_DECLS:
                decls.setdefault(n, base)
    entry: Entry = {"checked": today, "files": files, "decls": decls}
    concept = str(d.get("conceptrecid") or "")
    if concept and files:
        entry["concept"] = concept
    return entry


def scan(
    ids: Iterable[str],
    path: Path,
    get_json: GetJson | None = None,
    get_bytes: GetBytes | None = None,
    cache: Path | None = None,
    today: str | None = None,
    sleep: Callable[[float], None] = time.sleep,
    again: bool = False,
) -> tuple[int, int, int]:
    """Look up the deposits not yet checked (plus earlier failures) -> (looked up, with Lean, failed)."""
    store = dict(load(path))
    want = [r for r in (record_id(i) for i in ids) if r]
    want += [r for r, e in store.items() if "error" in e]
    today = today or datetime.date.today().isoformat()
    done = lean = failed = 0
    for rid in dict.fromkeys(want):
        if not again and "checked" in store.get(rid, {}):
            continue
        try:
            store[rid] = look_up(
                rid,
                get_json or _default_json,
                get_bytes or _default_bytes,
                cache or cache_dir(),
                today,
                sleep,
            )
            done += 1
            lean += bool(store[rid]["files"])
        except Exception as e:  # noqa: BLE001  one deposit must not stop the run
            if getattr(e, "code", None) in (404, 410):  # deleted: never retry (#618)
                print(f"SKIPPED zenodo record {rid}: gone (HTTP 404/410)", flush=True)
                store[rid] = {"checked": today, "files": [], "decls": {}}
                done += 1
            else:
                store[rid] = {"error": f"{type(e).__name__}: {str(e)[:100]}"}
                failed += 1
        if (done + failed) % 20 == 0:
            save(store, path)
    if done + failed:
        save(store, path)
    return done, lean, failed


def index_ids(index: Path, keys: set[str] | None = None) -> list[str]:
    """Zenodo record ids of INDEX.jsonl records (all, or those with these keys)."""
    out: list[str] = []
    try:
        with open(index, encoding="utf-8") as f:
            for line in f:
                if "zenodo" not in line:
                    continue
                r = json.loads(line)
                if keys is None or r.get("key") in keys:
                    rid = record_id((r.get("ids") or {}).get("doi") or "")
                    if rid:
                        out.append(rid)
    except OSError:
        pass
    return out


def _by_record(store: Store) -> Store:
    """The entries with Lean files, under their record and concept ids."""
    out = {r: dict(e, record=r) for r, e in store.items() if e.get("files")}
    for e in list(out.values()):
        out.setdefault(e.get("concept") or e["record"], e)
    return out


def entry_for(h: dict[str, Any], store: Store | None = None) -> Entry | None:
    """The Lean entry of a search hit, from any Zenodo DOI or URL it carries."""
    by = _by_record(load() if store is None else store)
    if not by:
        return None
    ids = h.get("ids") if isinstance(h.get("ids"), dict) else {}
    seen = [h.get("doi"), h.get("url"), h.get("id"), h.get("title")]
    seen += list((ids or {}).get("doi") or []) if ids else []
    seen += list(h.get("also") or [])
    for s in seen:
        for rid in _REC.findall(str(s or "")):
            if rid in by:
                return by[rid]
    return None


def card_line(h: dict[str, Any]) -> str:
    """'comes with Lean: …' for a hit of a deposit that has .lean files, else ''."""
    e = entry_for(h)
    if not e:
        return ""
    files = e["files"]
    shown = ", ".join(files[:3]) + (f" (+{len(files) - 3})" if len(files) > 3 else "")
    m = h.get("lean_match")
    return (
        f"comes with Lean: {shown}"
        + (f" [matched {m}]" if m else "")
        + " (attached to the Zenodo deposit; not built or checked by us)"
    )


def find(q: str, store: Store | None = None, limit: int = 3) -> list[tuple[str, str]]:
    """[(record id, matched name)] for the query's Lean-shaped identifiers: a declaration or a file name."""
    from principia import ledgersearch

    toks = {t.lower() for t in ledgersearch.lean_tokens(q) if len(t) >= NAME_MIN}
    if not toks:
        return []
    out: list[tuple[str, str]] = []
    for rid, e in sorted((load() if store is None else store).items()):
        names = [n for n in e.get("decls") or {} if n.lower() in toks]
        names += [f for f in e.get("files") or [] if f[:-5].lower() in toks]
        if names:
            out.append((rid, names[0]))
    return out[:limit]


def wanted(filters: dict[str, Any] | None) -> bool:
    """A corpus paper is a `work` of source `corpus`: any other filter rules the name lookup out."""
    f = filters or {}
    if set(f) - {"kind", "source"}:
        return False
    return all(
        not f.get(k) or v in str(f[k]).split(",")
        for k, v in (("kind", "work"), ("source", "corpus"))
    )


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(prog="principia corpus zenodo-lean")
    ap.add_argument("ids", nargs="*", metavar="ID")
    ap.add_argument("--backfill", action="store_true")
    ap.add_argument(
        "--limit", type=int, default=50, help="backfill: at most N deposits"
    )
    a = ap.parse_args(argv)
    path = store_path()
    ids = [r for r in (record_id(i) for i in a.ids) if r]
    if len(ids) != len(a.ids):
        ap.error("not a Zenodo DOI or record id")
    if a.backfill:
        from principia import corpus

        have = load(path)
        todo = [
            r
            for r in index_ids(corpus.index_path())
            if "checked" not in have.get(r, {})
        ]
        print(f"{len(todo)} Zenodo record(s) not looked up yet")
        ids += todo[: a.limit]
    if not ids:
        ap.print_usage()
        return 2
    done, lean, failed = scan(ids, path, again=not a.backfill)
    store = load(path)
    print(f"{done} looked up, {lean} with .lean files, {failed} failed -> {path}")
    for rid in ids:
        e = store.get(rid) or {}
        if e.get("files"):
            print(f"  {rid}: {', '.join(e['files'])} ({len(e['decls'])} declarations)")
    return 1 if failed else 0

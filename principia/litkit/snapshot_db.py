#!/usr/bin/env python3
"""Build a SQLite database from the public snapshot of the Principia Collatz unified index.

Standalone: Python 3.8+ standard library only, no repo imports, so this one file is also the release asset
`snapshot_to_sqlite.py`. The repo's own `./p lit index --import-public` uses its helpers too (reading, sha256 check, row
mapping, same-paper groups), so there is one implementation of those. Download from the release
https://github.com/makmanalp/principia-coordinator/releases/tag/index-latest . Docs: docs/DATASET.md in that repo.

  python3 snapshot_to_sqlite.py                          download the latest snapshot + manifest, build unified_public.sqlite
  python3 snapshot_to_sqlite.py unified_public.jsonl.gz  use a local file (its manifest next to it is used when present)
  python3 snapshot_to_sqlite.py FILE -o out.sqlite --no-verify

The sha256 of the blob is checked against the manifest whenever a manifest is available (a mismatch stops the build).
The database is written to a temp file and renamed at the end, so a failed build never leaves a half-written file.

Schema (one row per record; JSON columns hold the record's nested values as JSON text, query them with json_extract):
  records  rowid, id (unique), source, kind, subkind, trust, status, title, text, url, date, year, quality, parent,
           grp, authors, tags, ids, signals, extra (JSON)
  ids      (scheme, value, rid)      strong-id lookup: doi, arxiv, openalex, zenodo, isbn, orcid, lean, stacks, ...
  authors  (rid, pos, name)          one row per author name
  tags     (rid, tag)
  links    (src, rel, dst)           typed edges: same_as, formalized_by, mentions, part_of, ...
  records_fts  FTS5 over title, text, tags (external content = records), when this SQLite has FTS5
  meta     (k, v)                    manifest fields and build info
grp: set on records of kind `work` with a strong id; those that share a strong id (doi, arxiv, zenodo, openalex W-ids, isbn) get the same grp (the smallest
member id), so one paper seen by several sources is one group: SELECT grp, count(*) FROM records GROUP BY grp.
"""
from __future__ import annotations

import argparse
from collections.abc import Callable, Iterable, Iterator
from typing import Any
import gzip
import hashlib
import http.client
import json
import os
import shutil
import socket
import sqlite3
import sys
import tempfile
import time
import urllib.request

BASE_URL = "https://github.com/makmanalp/principia-coordinator/releases/download/index-latest/"
BLOB = "unified_public.jsonl.gz"
MANIFEST = "unified_public.manifest.json"
STRONG = ("doi", "arxiv", "zenodo", "openalex", "isbn")
VERSION = "1"
CONNECT_TIMEOUT = 4.0  # seconds per address: one dead address (a broken IPv6 route) must not cost the read timeout

SCHEMA = """
CREATE TABLE records(rowid INTEGER PRIMARY KEY, id TEXT NOT NULL UNIQUE, source TEXT NOT NULL, kind TEXT, subkind TEXT,
  trust TEXT, status TEXT, title TEXT, text TEXT, url TEXT, date TEXT, year INTEGER, quality REAL, parent TEXT, grp TEXT,
  authors TEXT, tags TEXT, ids TEXT, signals TEXT, extra TEXT, cid TEXT);
CREATE TABLE ids(scheme TEXT NOT NULL, value TEXT NOT NULL, rid TEXT NOT NULL);
CREATE TABLE authors(rid TEXT NOT NULL, pos INTEGER NOT NULL, name TEXT NOT NULL);
CREATE TABLE tags(rid TEXT NOT NULL, tag TEXT NOT NULL);
CREATE TABLE links(src TEXT NOT NULL, rel TEXT NOT NULL, dst TEXT NOT NULL);
CREATE TABLE meta(k TEXT PRIMARY KEY, v TEXT);
"""
INDEXES = """
CREATE INDEX records_source_kind ON records(source, kind, subkind);
CREATE INDEX records_year ON records(year);
CREATE INDEX records_quality ON records(quality);
CREATE INDEX records_grp ON records(grp);
CREATE INDEX records_parent ON records(parent);
CREATE INDEX records_cid ON records(cid);
CREATE INDEX ids_scheme_value ON ids(scheme, value);
CREATE INDEX ids_rid ON ids(rid);
CREATE INDEX authors_name ON authors(name COLLATE NOCASE);
CREATE INDEX authors_rid ON authors(rid);
CREATE INDEX tags_tag ON tags(tag);
CREATE INDEX links_src ON links(src, rel);
CREATE INDEX links_dst ON links(dst, rel);
"""
FTS = ("CREATE VIRTUAL TABLE records_fts USING fts5(title, text, tags, content='records', content_rowid='rowid', "
       "tokenize='porter unicode61 remove_diacritics 2')")


def say(msg: str) -> None:
    print(msg, file=sys.stderr, flush=True)


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def _connect(address: tuple[str, int], timeout: Any = None, source_address: Any = None) -> socket.socket:
    """socket.create_connection with a short limit on each address's connect; `timeout` then covers reads."""
    last: OSError = OSError("getaddrinfo returns an empty list")
    for family, kind, proto, _, addr in socket.getaddrinfo(address[0], address[1], 0, socket.SOCK_STREAM):
        s = None
        try:
            s = socket.socket(family, kind, proto)
            s.settimeout(CONNECT_TIMEOUT)
            if source_address:
                s.bind(source_address)
            s.connect(addr)
            s.settimeout(timeout if isinstance(timeout, (int, float)) else None)
            return s
        except OSError as e:
            last = e
            if s is not None:
                s.close()
    raise last


class _HTTPConnection(http.client.HTTPConnection):
    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self._create_connection = _connect


class _HTTPSConnection(http.client.HTTPSConnection):
    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self._create_connection = _connect


class _HTTPHandler(urllib.request.HTTPHandler):
    def http_open(self, req: urllib.request.Request) -> Any:
        return self.do_open(_HTTPConnection, req)


class _HTTPSHandler(urllib.request.HTTPSHandler):
    def https_open(self, req: urllib.request.Request) -> Any:
        return self.do_open(_HTTPSConnection, req)


def download(url: str, dest: str) -> None:
    req = urllib.request.Request(url, headers={"User-Agent": "snapshot_to_sqlite"})
    opener = urllib.request.build_opener(_HTTPHandler, _HTTPSHandler)
    with opener.open(req, timeout=120) as r, open(dest, "wb") as f:
        shutil.copyfileobj(r, f, 1 << 20)


def read_json(path: str) -> Any:
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def has_fts5() -> bool | None:
    try:
        c = sqlite3.connect(":memory:")
        c.execute("CREATE VIRTUAL TABLE t USING fts5(x)")
        c.close()
        return True
    except sqlite3.Error:
        return False


def read_records(path: str) -> Iterator[dict[str, Any]]:
    with gzip.open(path, "rt", encoding="utf-8") as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


def json_col(v: Any) -> str | None:
    """A record's nested value as JSON text for a column (None when empty)."""
    return json.dumps(v, ensure_ascii=False, sort_keys=True) if v not in (None, "", [], {}) else None


_j = json_col


def year_of(date: str | None) -> int | None:
    return int(date[:4]) if date and str(date)[:4].isdigit() else None


def id_rows(r: dict[str, Any]) -> list[tuple[str, str, str]]:
    """[(scheme, value, rid)] of a record's ids."""
    return [(s, v, r["id"]) for s, vs in (r.get("ids") or {}).items() for v in vs]


def link_rows(r: dict[str, Any]) -> list[tuple[str, str, str]]:
    return [(r["id"], l["rel"], l["target"]) for l in r.get("links") or []]


def author_rows(r: dict[str, Any]) -> list[tuple[str, int, Any]]:
    return [(r["id"], i, a) for i, a in enumerate(r.get("authors") or [])]


def tag_rows(r: dict[str, Any]) -> list[tuple[str, str]]:
    return [(r["id"], str(t)) for t in r.get("tags") or []]


def strong_ids(ids: dict[str, Any] | None) -> list[tuple[str, str]]:
    """[(scheme, value)] of an ids dict that identify the same work across sources (OpenAlex: work ids `W...` only)."""
    out = []
    for k in STRONG:
        for v in (ids or {}).get(k) or []:
            if k == "openalex" and not v.startswith("W"):
                continue
            out.append((k, v))
    return out


def group_strong(items: Iterable[tuple[str, list[tuple[str, str]]]]) -> dict[str, str]:
    """items: iterable of (record id, [(scheme, value), ...]) for work records -> {record id: group name} where records
    that share any strong id are joined transitively (union-find) and the group is named by its smallest member id."""
    parent = {}

    def find(x: str) -> str:
        while parent.get(x, x) != x:
            parent[x] = parent.get(parent[x], parent[x])
            x = parent[x]
        return x

    first = {}
    for rid, sids in items:
        parent.setdefault(rid, rid)
        for k in sids:
            if k in first:
                a, b = find(first[k]), find(rid)
                if a != b:
                    parent[max(a, b)] = min(a, b)
            else:
                first[k] = rid
    return {r: find(r) for r in parent}


def groups(db: sqlite3.Connection) -> int:
    """Fill grp for work records that have a strong id (see group_strong) -> number of groups."""
    rows = {}
    for rid, ids in db.execute("SELECT id, ids FROM records WHERE kind = 'work' AND ids IS NOT NULL"):
        sids = strong_ids(json.loads(ids))
        if sids:
            rows[rid] = sids
    g = group_strong(rows.items())
    db.executemany("UPDATE records SET grp = ? WHERE id = ?", [(v, k) for k, v in g.items()])
    return len(set(g.values()))


def verify_sha256(blob: str, manifest: dict[str, Any] | None) -> str | None:
    """Raise ValueError when the manifest's sha256 is not the blob's (no manifest or no sha256: nothing to check)."""
    if manifest and manifest.get("sha256"):
        got = sha256_file(blob)
        if got != manifest["sha256"]:
            raise ValueError(f"sha256 mismatch: {blob} is {got[:12]}, the manifest says {manifest['sha256'][:12]}")
        return got
    return None


def build(blob: str, out: str, manifest: dict[str, Any] | None = None, fts: bool = True,
          log: Callable[[str], None] = say) -> dict[str, Any]:
    """Build out (sqlite) from blob (gz JSONL) -> counts dict. Atomic: written to a temp file, then renamed."""
    t0 = time.time()
    out = os.path.abspath(out)
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(out) or ".", prefix=os.path.basename(out) + ".", suffix=".tmp")
    os.close(fd)
    db = None
    try:
        db = sqlite3.connect(tmp)
        db.execute("PRAGMA journal_mode=OFF")
        db.execute("PRAGMA synchronous=OFF")
        db.executescript(SCHEMA)
        n = 0
        for r in read_records(blob):
            date = r.get("date") or None
            year = year_of(date)
            tags = r.get("tags") or []
            db.execute("INSERT INTO records(id,source,kind,subkind,trust,status,title,text,url,date,year,quality,parent,"
                       "authors,tags,ids,signals,extra,cid) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                       (r["id"], r["source"], r.get("kind"), r.get("subkind"), r.get("trust"), r.get("status"),
                        r.get("title"), r.get("text"), r.get("url"), date, year, r.get("quality"), r.get("parent"),
                        _j(r.get("authors")), _j(tags), _j(r.get("ids")), _j(r.get("signals")), _j(r.get("extra")), r.get("cid")))
            db.executemany("INSERT INTO ids VALUES(?,?,?)", id_rows(r))
            db.executemany("INSERT INTO authors VALUES(?,?,?)", author_rows(r))
            db.executemany("INSERT INTO tags VALUES(?,?)", tag_rows(r))
            db.executemany("INSERT INTO links VALUES(?,?,?)", link_rows(r))
            n += 1
        db.executescript(INDEXES)
        ngrp = groups(db)
        fts = fts and bool(has_fts5())
        if fts:
            db.execute(FTS)
            db.execute("INSERT INTO records_fts(rowid, title, text, tags) SELECT rowid, title, text, tags FROM records")
            db.execute("INSERT INTO records_fts(records_fts) VALUES('optimize')")
        meta = {"built_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "script_version": VERSION,
                "records": str(n), "fts5": str(int(fts))}
        for k in ("built_at", "sha256", "format", "unified_schema", "code_commit", "source_commit", "version", "release", "policy", "url"):
            if manifest and manifest.get(k) is not None:
                meta["snapshot_" + k] = str(manifest[k])
        if manifest and manifest.get("sources"):
            meta["snapshot_sources"] = json.dumps(manifest["sources"], sort_keys=True)
        db.executemany("INSERT INTO meta VALUES(?,?)", sorted(meta.items()))
        db.commit()
        db.execute("ANALYZE")
        counts = {"records": n, "groups": ngrp, "fts5": fts,
                  "by_source": dict(db.execute("SELECT source, count(*) FROM records GROUP BY source ORDER BY source")),
                  "ids": db.execute("SELECT count(*) FROM ids").fetchone()[0],
                  "authors": db.execute("SELECT count(*) FROM authors").fetchone()[0],
                  "links": db.execute("SELECT count(*) FROM links").fetchone()[0]}
        db.commit()
        db.close()
        os.replace(tmp, out)
    except BaseException:
        if db is not None:
            db.close()
        if os.path.exists(tmp):
            os.remove(tmp)
        raise
    counts["seconds"] = round(time.time() - t0, 1)
    counts["bytes"] = os.path.getsize(out)
    return counts


def resolve(src: str | None, verify: bool = True, workdir: str | None = None,
            log: Callable[[str], None] = say) -> tuple[str, dict[str, Any] | None]:
    """src (a local .jsonl.gz, a URL of the blob or its directory, or None = the latest release) -> (blob, manifest)."""
    if src and not src.startswith(("http://", "https://")):
        mp = os.path.join(os.path.dirname(os.path.abspath(src)), MANIFEST)
        man = read_json(mp) if os.path.isfile(mp) else None
        blob = src
    else:
        base = (src.rsplit("/", 1)[0] + "/" if src and src.endswith(".gz") else (src or BASE_URL)).rstrip("/") + "/"
        workdir = workdir or "."
        man_path, blob = os.path.join(workdir, MANIFEST), os.path.join(workdir, BLOB)
        log(f"downloading {base}{MANIFEST}")
        download(base + MANIFEST, man_path)
        man = read_json(man_path)
        log(f"downloading {base}{BLOB} ({man.get('bytes', 0) / 1e6:.1f} MB)")
        download(base + BLOB, blob)
    if verify and man and man.get("sha256"):
        try:
            got = verify_sha256(blob, man)
        except ValueError as e:
            raise SystemExit(str(e))
        log(f"sha256 ok ({(got or '')[:12]})")
    elif verify:
        log("no manifest next to the file: sha256 not checked")
    return blob, man


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 epilog="Tables, indexes and example queries: docs/DATASET.md")
    ap.add_argument("snapshot", nargs="?", help="unified_public.jsonl.gz or its URL (default: download the latest release)")
    ap.add_argument("-o", "--out", default="unified_public.sqlite", help="output database (default: %(default)s)")
    ap.add_argument("--no-verify", action="store_true", help="skip the sha256 check against the manifest")
    ap.add_argument("--no-fts", action="store_true", help="skip the FTS5 table")
    ap.add_argument("--json", action="store_true", help="print the counts as JSON")
    a = ap.parse_args(argv)
    blob, man = resolve(a.snapshot, verify=not a.no_verify, workdir=os.path.dirname(os.path.abspath(a.out)))
    c = build(blob, a.out, man, fts=not a.no_fts)
    if a.json:
        print(json.dumps(c, sort_keys=True))
        return 0
    print(f"{a.out}: {c['records']} records, {c['ids']} ids, {c['authors']} author rows, {c['links']} links, "
          f"{c['groups']} same-paper groups, fts5 {'yes' if c['fts5'] else 'no'}, {c['bytes'] / 1e6:.1f} MB, {c['seconds']}s")
    for s, k in c["by_source"].items():
        print(f"  {s:10s} {k:7d}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

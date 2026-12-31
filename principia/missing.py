"""Missing-paper finder (backlog #372): which papers we lack, ranked by how much they would unblock.

`./p lit missing [--limit N] [--json] [--resolve] [--fetch-open [--max-fetch N] [--dry-run]]`

Ranking is a pure read of local data (the unified index, the corpus snowball, the notes cache, the library, the dossiers). Signals,
each counted per distinct citing thing and summed with the weights below:

  cites    records of our corpus (OpenAlex referenced works) that cite it: 2 * log2(1 + n)
  notes    distinct project notes that name its DOI / arXiv / Zenodo / OpenAlex id (the index's `mentions` links): 3 * min(n, 5)
  docs     library summaries that name it: 2 * min(n, 3)
  pins     notes that call it "secondary-only", "paywalled" or "not seen" next to its id or "Author year": 4 * min(n, 3)
  review   dossiers and referee folders that name it: 5 * min(n, 3)
  wants    a line in work/lit/missing-wants.tsv (inputs a live review depends on, written by hand): +10

A paper is a candidate when it has no record at all, or a corpus record without full text and no library folder with text.
Open-access status comes from what OpenAlex gave us (snow.json, or the cache `--resolve` fills for the top rows); arXiv is open.
`--fetch-open` adds open-access PDFs to the library through `./p lib add` (never around a 403, a landing page or a bot check).
Output names note ids and library keys only, never note text.
"""

from __future__ import annotations

import argparse
import collections
import json
import math
import os
import re
import sqlite3
import sys
import tempfile
import time
import urllib.parse
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from principia import http, paths
from principia.litkit import curie, idents

SCHEMES = ("doi", "arxiv", "zenodo", "openalex")
W_CITES, W_NOTES, W_DOCS, W_PINS, W_REVIEW, W_WANTS = 2.0, 3.0, 2.0, 4.0, 5.0, 10.0
CAP_NOTES, CAP_DOCS, CAP_PINS, CAP_REVIEW = 5, 3, 3, 3
MIN_CITES_ONLY = 2  # an outside reference cited by one record alone, with no other signal, is not listed
PIN = re.compile(r"secondary[- ]only|paywall(?:ed)?|not seen|unseen", re.I)
AUTHOR_YEAR = re.compile(
    r"\b([A-Z][a-z]{2,}(?:-[A-Z][a-z]+)?)(?: et al\.?| (?:and|&) [A-Z][a-z]+)?[ ,]*\(?((?:19|20)\d\d)\b"
)
ANCHOR = re.compile(r'<a id="(n-[0-9a-f]{10})"></a>')
PAUSE = {"arxiv": 3.1, "openalex": 0.5, "zenodo": 10.0, "other": 1.5}
MAX_PDF = 60_000_000
UA_ACCEPT = {"Accept": "application/pdf,*/*;q=0.5"}


def canon(c: str) -> str | None:
    """Any id spelling -> the one CURIE string used as a candidate key (arXiv and Zenodo DOIs fold into their own scheme)."""
    d = curie.decode(c)
    if d is None or d.prefix not in SCHEMES:
        return None
    if d.prefix == "doi":
        m = re.match(r"10\.5281/zenodo\.(\d+)$", d.local, re.I)
        if m:
            return f"zenodo:{m.group(1)}"
    return curie.encode(d)


def _ids_in(text: str) -> list[str]:
    out: list[str] = []
    for sch, vals in idents.find_all(text, SCHEMES).items():
        for v in vals:
            k = canon(f"{sch}:{v}")
            if k and k not in out:
                out.append(k)
    return out


@dataclass
class Cand:
    key: str
    label: str = ""
    reason: str = "no record"  # or "no full text"
    cites: set[str] = field(default_factory=set)  # citing corpus record ids
    notes: set[str] = field(default_factory=set)
    docs: set[str] = field(default_factory=set)
    pins: set[str] = field(default_factory=set)
    review: set[str] = field(default_factory=set)
    wants: list[str] = field(default_factory=list)  # why-lines from the wants file
    unblocks: set[str] = field(default_factory=set)  # extra names (wants file)
    oa: str = "unknown"  # open | closed | unknown
    pdf: str = ""
    url: str = ""

    def score(self) -> float:
        return (
            W_CITES * math.log2(1 + len(self.cites))
            + W_NOTES * min(len(self.notes), CAP_NOTES)
            + W_DOCS * min(len(self.docs), CAP_DOCS)
            + W_PINS * min(len(self.pins), CAP_PINS)
            + W_REVIEW * min(len(self.review), CAP_REVIEW)
            + (W_WANTS if self.wants else 0.0)
        )

    def why(self) -> str:
        bits = [
            f"{n} {name}"
            for n, name in (
                (len(self.cites), "citing records"),
                (len(self.notes), "notes"),
                (len(self.docs), "library summaries"),
                (len(self.pins), "pins"),
                (len(self.review), "reviews/dossiers"),
            )
            if n
        ]
        if self.wants:
            bits.append("wanted: " + "; ".join(self.wants))
        return ", ".join(bits)

    def blocks(self) -> list[str]:
        ids = sorted(self.notes | self.pins | self.review | self.docs | self.unblocks)
        return ids

    def as_dict(self) -> dict[str, Any]:
        return {
            "id": self.key,
            "label": self.label,
            "reason": self.reason,
            "score": round(self.score(), 2),
            "signals": {
                "cites": len(self.cites),
                "notes": len(self.notes),
                "docs": len(self.docs),
                "pins": len(self.pins),
                "review": len(self.review),
                "wants": len(self.wants),
            },
            "why": self.why(),
            "unblocks": self.blocks(),
            "oa": self.oa,
            "pdf": self.pdf,
            "url": self.url,
        }


@dataclass
class Sources:
    """Where the data is. Tests build one over tmp files."""

    unified_db: Path
    snow: Path
    library: Path
    notes_cache: Path
    review_files: list[Path]
    wants: Path
    meta_cache: Path
    root: Path

    @staticmethod
    def default() -> Sources:
        root = paths.ROOT
        snow = paths.data_root() / "work" / "corpus" / "snow.json"
        reviews = sorted((root / "docs" / "dossiers").glob("*.md"))
        for d in sorted(root.glob("work/referee-*")):
            reviews += sorted(d.glob("*.md"))
        return Sources(
            unified_db=paths.data_path("unified_db"),
            snow=snow,
            library=paths.data_path("library"),
            notes_cache=paths.data_path("notes_cache", quiet=True),
            review_files=reviews,
            wants=root / "work" / "lit" / "missing-wants.tsv",
            meta_cache=paths.data_path("lit_cache", quiet=True) / "missing_meta.json",
            root=root,
        )


# ---------------------------------------------------------------- what we already have
def library_have(lib: Path) -> tuple[set[str], dict[str, str]]:
    """-> (ids with a library folder holding text, library key -> id for display). Names follow `./p lib add` habits."""
    have: set[str] = set()
    names: dict[str, str] = {}
    if not lib.is_dir():
        return have, names
    for d in lib.iterdir():
        if not d.is_dir():
            continue
        n = d.name
        ident: str | None = None
        m = re.fullmatch(r"arxiv-(.+)", n)
        if m:
            loc = m.group(1)
            om = re.fullmatch(
                r"([a-z]+(?:-[a-z]+)*)[-_](\d{7})", loc
            )  # old style: math-0409604 / math_0409604
            ident = canon("arxiv:" + (f"{om.group(1)}/{om.group(2)}" if om else loc))
        m = re.fullmatch(r"oa-(w\d+)", n)
        if m:
            ident = f"openalex:{m.group(1).upper()}"
        m = re.fullmatch(r"oa-doi-(10-\d+)-(.+)", n)
        if re.fullmatch(r"zenodo-(\d+)", n):
            ident = f"zenodo:{n[7:]}"
        if m and m.group(2).startswith("zenodo-"):
            ident = f"zenodo:{m.group(2)[7:]}"
        if not ident:
            continue
        txt = [d / t for t in ("text.txt", "text.layer.txt", "text.ocr.txt")]
        if any(t.exists() and t.stat().st_size > 200 for t in txt):
            have.add(ident)
        names[n] = ident
    return have, names


def _load_records(
    db: sqlite3.Connection, have: set[str]
) -> tuple[dict[str, Cand], dict[str, str], dict[str, str]]:
    """Corpus records without full text -> candidates keyed by their own id; plus id -> record map and surname-year map."""
    cands: dict[str, Cand] = {}
    idmap: dict[str, str] = {}  # canonical id -> record id (any source)
    # our own stubs are not a record we hold: counting them would drop every listed paper on the next run
    for sch, val, rid in db.execute(
        "SELECT scheme, value, rid FROM idmap WHERE scheme IN ('doi','arxiv','zenodo','openalex') AND rid NOT LIKE ?",
        (f"{STUB_SOURCE}:%",),
    ):
        k = canon(f"{sch}:{val}")
        if k:
            idmap.setdefault(k, rid)
    ay: dict[str, str] = {}
    for rid, title, extra, ids in db.execute(
        "SELECT id, title, extra, ids FROM records WHERE source='corpus' AND kind='work'"
    ):
        try:
            ex = json.loads(extra or "{}")
            idd = json.loads(ids or "{}")
        except ValueError:
            continue
        m = re.match(r"(.*?)\((\d{4})\)", title or "")
        if m:
            for sn in re.findall(r"[A-Z][a-z]{2,}(?:-[A-Z][a-z]+)?", m.group(1)):
                ay.setdefault(f"{sn.lower()} {m.group(2)}", rid)
        mine = [
            k for sch in SCHEMES for v in idd.get(sch, []) if (k := canon(f"{sch}:{v}"))
        ]
        if ex.get("has_fulltext") or any(k in have for k in mine):
            continue
        key = mine[0] if mine else rid
        w = ex.get("openalex")
        if w and w.startswith("ax:"):
            key = canon("arxiv:" + w[3:]) or key
        elif w:
            key = f"openalex:{w}"
        cands[rid] = Cand(
            key=key, label=re.sub(r"\s+", " ", title or ""), reason="no full text"
        )
    return cands, idmap, ay


def _dedupe(c: Cand, d: dict[str, Cand], key: str) -> Cand:
    return d.setdefault(key, c)


def collect(src: Sources) -> list[Cand]:
    have, libnames = library_have(src.library)
    db = sqlite3.connect(f"file:{src.unified_db}?mode=ro", uri=True)
    try:
        by_rid, idmap, ay = _load_records(db, have)
        out: dict[str, Cand] = {}  # key -> Cand

        def get(key: str, label: str = "") -> Cand:
            c = out.get(key)
            if c is None:
                c = out[key] = Cand(key=key, label=label)
            elif label and not c.label:
                c.label = label
            return c

        for rid, c in by_rid.items():
            out[c.key] = c
        rid_cand = {rid: out[c.key] for rid, c in by_rid.items()}

        def target(idk: str) -> Cand | None:
            """The candidate for an id when it is missing (no record) or has a record with no full text; else None."""
            if idk in have:
                return None
            rid = idmap.get(idk)
            if rid is None:
                return get(idk)
            return rid_cand.get(rid)

        # 1. citation in-degree: referenced works of our corpus records
        if src.snow.exists():
            nodes = json.loads(src.snow.read_text()).get("nodes", {})
            ext: dict[str, set[str]] = collections.defaultdict(set)
            for w, n in nodes.items():
                for r in n.get("refs") or []:
                    rid = f"corpus:{r}"
                    if rid in rid_cand:
                        rid_cand[rid].cites.add(f"corpus:{w}")
                    elif r not in nodes:
                        ext[r].add(f"corpus:{w}")
            for w, n in nodes.items():
                rid = f"corpus:{w}"
                c = rid_cand.get(rid)
                if c is not None:
                    _oa_from_node(c, n)
            for r, citers in ext.items():
                k = f"openalex:{r}"
                if k in have or k in out or len(citers) >= 1:
                    t = target(k)
                    if t is not None:
                        t.cites |= citers
        # 2. notes that name ids (the index's mentions links)
        for s, dst in db.execute(
            "SELECT src, dst FROM links WHERE rel='mentions' AND src LIKE 'notes:%'"
        ):
            nid = s.split(":", 1)[1]
            dst = dst.removeprefix(f"{STUB_SOURCE}:")  # the last build linked the note to our stub
            t: Cand | None = None
            if dst in rid_cand:
                t = rid_cand[dst]
            elif dst.split(":", 1)[0] in SCHEMES:
                k = canon(dst)
                t = target(k) if k else None
            if t is not None:
                t.notes.add(nid)
        # 3. library summaries and review files that name ids
        for d in sorted(src.library.iterdir()) if src.library.is_dir() else []:
            s = d / "summary.md"
            if s.exists():
                for k in _ids_in(s.read_text(errors="replace")):
                    t = target(k)
                    if t is not None and k not in libnames.values():
                        t.docs.add(f"lib:{d.name}")
        for f in src.review_files:
            try:
                text = f.read_text(errors="replace")
            except OSError:
                continue
            name = (
                str(f.relative_to(src.root)) if f.is_relative_to(src.root) else f.name
            )
            for k in _ids_in(text):
                t = target(k)
                if t is not None:
                    t.review.add(name)
        # 4. pins in notes
        _pins(src, target, ay, by_rid, get, have)
        # 5. wants
        _wants(src, target, get, out)
    finally:
        db.close()
    _apply_meta(src, out)
    _urls(out)
    keep = [
        c
        for c in out.values()
        if c.score() > 0
        and not (
            c.reason == "no record" and _cites_only(c) and len(c.cites) < MIN_CITES_ONLY
        )
    ]
    return sorted(keep, key=lambda c: (-c.score(), c.key))


def _cites_only(c: Cand) -> bool:
    return not (c.notes or c.docs or c.pins or c.review or c.wants)


def _oa_from_node(c: Cand, n: dict[str, Any]) -> None:
    if n.get("is_oa") in (True, "True"):
        c.oa = "open"
    elif n.get("is_oa") in (False, "False"):
        c.oa = "closed"
    c.pdf = n.get("pdf") or ""
    c.url = n.get("oa_url") or ""


def _pins(
    src: Sources,
    target: Callable[[str], Cand | None],
    ay: dict[str, str],
    by_rid: dict[str, Cand],
    get: Callable[..., Cand],
    have: set[str],
) -> None:
    """A note that says secondary-only / paywalled / not seen next to an id or an "Author year" pins that paper."""
    nd = src.notes_cache
    if not nd.is_dir():
        return
    seen: set[tuple[str, str]] = set()
    for f in sorted(nd.rglob("*.md")):
        try:
            text = f.read_text(errors="replace")
        except OSError:
            continue
        if not PIN.search(text):
            continue
        marks = list(ANCHOR.finditer(text))
        for i, m in enumerate(marks):
            seg = text[
                m.end() : marks[i + 1].start() if i + 1 < len(marks) else len(text)
            ]
            for p in PIN.finditer(seg):
                win = seg[max(0, p.start() - 300) : p.end() + 300]
                ids = _ids_in(win)
                hit: Cand | None = None
                for k in ids:
                    hit = target(k)
                    if hit is not None and (m.group(1), hit.key) not in seen:
                        break
                    hit = None
                if hit is None and not ids:
                    cand = None
                    for a in AUTHOR_YEAR.finditer(
                        seg[max(0, p.start() - 300) : p.start()]
                    ):
                        cand = a
                    if cand is not None:
                        rid = ay.get(f"{cand.group(1).lower()} {cand.group(2)}")
                        if rid is None:
                            hit = get(
                                f"ref:{cand.group(1).lower()}-{cand.group(2)}",
                                f"{cand.group(1)} {cand.group(2)}",
                            )
                            hit.reason = "no record"
                        elif rid in by_rid:
                            hit = by_rid[rid]
                if hit is not None and (m.group(1), hit.key) not in seen:
                    seen.add((m.group(1), hit.key))
                    hit.pins.add(m.group(1))


def _wants(
    src: Sources,
    target: Callable[[str], Cand | None],
    get: Callable[..., Cand],
    out: dict[str, Cand],
) -> None:
    """work/lit/missing-wants.tsv: `id-or-ref<TAB>label<TAB>why<TAB>unblocks (comma list)`; `#` lines are comments."""
    if not src.wants.exists():
        return
    for line in src.wants.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        f = (line.split("\t") + ["", "", "", ""])[:4]
        key = canon(f[0]) if f[0].split(":", 1)[0] in SCHEMES else None
        c = (target(key) if key else None) or get(key or f[0], f[1])
        if f[1] and not c.label:
            c.label = f[1]
        c.wants.append(f[2] or "listed in missing-wants.tsv")
        c.unblocks |= {u.strip() for u in f[3].split(",") if u.strip()}


# ---------------------------------------------------------------- metadata (cache, filled by --resolve)
def _load_meta(src: Sources) -> dict[str, dict[str, Any]]:
    try:
        return json.loads(src.meta_cache.read_text())
    except (OSError, ValueError):
        return {}


def _apply_meta(src: Sources, out: dict[str, Cand]) -> None:
    meta = _load_meta(src)
    for k, c in out.items():
        m = meta.get(k)
        if m:
            c.label = c.label or f"{m.get('title') or ''} ({m.get('year') or '?'})"
            if c.oa == "unknown":
                c.oa = "open" if m.get("is_oa") else "closed"
            c.pdf = c.pdf or m.get("pdf") or ""
            c.url = c.url or m.get("url") or ""
        if k.startswith("arxiv:"):
            c.oa = "open"
            c.pdf = c.pdf or f"https://arxiv.org/pdf/{k[6:]}"


def _urls(out: dict[str, Cand]) -> None:
    for k, c in out.items():
        if not c.url:
            d = curie.decode(k) if not k.startswith(("ref:", "corpus:")) else None
            c.url = (curie.url(d) if d else "") or ""
        if not c.label:
            c.label = (
                "(not resolved: run with --resolve)" if c.reason == "no record" else ""
            )


def resolve(
    src: Sources,
    cands: list[Cand],
    get: Callable[[str], dict[str, Any]] = http.get_json,
) -> int:
    """Look the unresolved top rows up in OpenAlex (50 per call, keyless, 0.5 s apart) and cache title/year/oa. -> calls made."""
    meta = _load_meta(src)
    todo = [
        c.key
        for c in cands
        if c.key.split(":")[0] in ("openalex", "doi", "arxiv", "zenodo")
        and c.key not in meta
    ]

    def as_doi(k: str) -> str:
        sch, loc = k.split(":", 1)
        return {
            "arxiv": f"10.48550/arxiv.{loc}",
            "zenodo": f"10.5281/zenodo.{loc}",
        }.get(sch, loc)

    calls = 0
    groups = (
        ("openalex_id", [k for k in todo if k.startswith("openalex:")]),
        ("doi", [k for k in todo if not k.startswith("openalex:")]),
    )
    for flt, keys in groups:
        for i in range(0, len(keys), 50):
            chunk = keys[i : i + 50]
            vals = "|".join(
                k.split(":", 1)[1] if flt == "openalex_id" else as_doi(k) for k in chunk
            )
            q = urllib.parse.urlencode(
                {
                    "filter": f"{flt}:{vals}",
                    "per-page": 50,
                    "select": "id,doi,title,publication_year,open_access,best_oa_location,locations,authorships",
                }
            )
            if calls:
                time.sleep(PAUSE["openalex"])
            calls += 1
            try:
                data = get("https://api.openalex.org/works?" + q)
            except Exception as e:  # noqa: BLE001
                print(f"missing: openalex lookup failed: {e}", file=sys.stderr)
                continue
            wanted = set(chunk)
            for w in data.get("results", []):
                loc = w.get("best_oa_location") or {}
                rec = {
                    "title": w.get("title") or "",
                    "year": w.get("publication_year"),
                    "is_oa": bool((w.get("open_access") or {}).get("is_oa")),
                    "pdf": loc.get("pdf_url") or "",
                    "url": loc.get("landing_page_url") or (w.get("doi") or ""),
                    "authors": [
                        a["author"]["display_name"]
                        for a in (w.get("authorships") or [])[:12]
                        if (a.get("author") or {}).get("display_name")
                    ],
                }
                urls = [w.get("doi") or "", w.get("id") or ""]
                for lc in w.get("locations") or []:
                    urls += [
                        (lc or {}).get("landing_page_url") or "",
                        (lc or {}).get("pdf_url") or "",
                    ]
                names = {k for u in urls if u for k in _ids_in(u)}
                wid = canon("openalex:" + (w.get("id") or "").rsplit("/", 1)[-1])
                if wid:
                    names.add(wid)
                rec["ids"] = sorted(names)
                for k in names:
                    if k in wanted or k == wid:
                        meta[k] = rec
    src.meta_cache.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=src.meta_cache.parent, suffix=".tmp")
    with os.fdopen(fd, "w") as fh:
        json.dump(meta, fh)
    os.replace(tmp, src.meta_cache)
    return calls


# ---------------------------------------------------------------- fetch
def lib_key(c: Cand) -> str | None:
    sch, _, loc = c.key.partition(":")
    if sch == "arxiv":
        return "arxiv-" + loc.replace("/", "_")
    if sch == "openalex":
        return "oa-" + loc.lower()
    if sch == "zenodo":
        return "zenodo-" + loc
    if sch == "doi":
        return "oa-doi-" + re.sub(r"[^a-z0-9]+", "-", loc.lower()).strip("-")
    return None


def pdf_url(c: Cand, get_json: Callable[[str], dict[str, Any]] = http.get_json) -> str:
    """A direct PDF link, or "" when none is known (landing pages are never followed)."""
    if c.key.startswith("zenodo:") and not c.pdf:
        try:
            d = get_json(f"https://zenodo.org/api/records/{c.key[7:]}")
            for f in d.get("files") or []:
                if str(f.get("key", "")).lower().endswith(".pdf"):
                    return (f.get("links") or {}).get("self", "")
        except Exception:  # noqa: BLE001
            return ""
        return ""
    return c.pdf


def fetch_open(
    cands: list[Cand],
    src: Sources,
    max_fetch: int = 5,
    dry_run: bool = False,
    request: Callable[..., Any] = http.request,
    add: Callable[[list[str]], Any] | None = None,
    sleep: Callable[[float], None] = time.sleep,
) -> list[tuple[str, str]]:
    """Add open-access PDFs among `cands` to the library via `lib add`. -> [(key, outcome)]. A refusal or a non-PDF is
    reported and skipped, never retried another way."""
    if add is None:
        from principia import libadd

        add = libadd.main
    results: list[tuple[str, str]] = []
    done = 0
    for c in cands:
        if done >= max_fetch:
            break
        if c.oa != "open":
            continue
        key = lib_key(c)
        if key is None:
            continue
        if (src.library / key).is_dir():
            results.append((c.key, f"skipped: library/{key} exists"))
            continue
        url = pdf_url(c)
        if not url:
            results.append((c.key, "skipped: open access but no direct PDF link"))
            continue
        if dry_run:
            results.append((c.key, f"would fetch {url} as {key}"))
            done += 1
            continue
        sch = c.key.split(":")[0]
        sleep(PAUSE.get(sch, PAUSE["other"]))
        done += 1
        try:
            raw, _ = request(url, headers=UA_ACCEPT, timeout=90)
        except Exception as e:  # noqa: BLE001
            results.append((c.key, f"refused: {str(e)[:100]}"))
            continue
        if raw[:5] != b"%PDF-" or len(raw) > MAX_PDF:
            results.append((c.key, "skipped: not a PDF (landing page or too large)"))
            continue
        with tempfile.TemporaryDirectory() as t:
            p = Path(t) / "paper.pdf"
            p.write_bytes(raw)
            add([key, str(p), f"{c.label} [{c.key}]".strip()])
        results.append((c.key, f"added as {key} ({len(raw)} bytes)"))
    return results


# ---------------------------------------------------------------- stub records for the unified index
STUB_SOURCE = "missing"
PREFER = (
    "openalex",
    "doi",
    "arxiv",
    "zenodo",
)  # which id names a merged stub (corpus records use openalex:W...)


def stubs_file() -> Path:
    return paths.data_path("lit_cache", quiet=True) / "missing" / "stubs.json"


def build_stubs(src: Sources, min_cites: int = MIN_CITES_ONLY) -> list[dict[str, Any]]:
    """Every paper with no record at all and an id we can name (not free-text refs), merged across its id spellings by the
    resolved metadata, as plain dicts: key, ids, title, authors, year, url, oa, cites (citing corpus record ids), notes."""
    meta = _load_meta(src)
    cands = [
        c
        for c in collect(src)
        if c.reason == "no record" and c.key.split(":")[0] in SCHEMES
    ]
    parent = {c.key: c.key for c in cands}

    def find(k: str) -> str:
        while parent[k] != k:
            parent[k] = parent[parent[k]]
            k = parent[k]
        return k

    for c in cands:
        for o in (meta.get(c.key) or {}).get("ids", []):
            if o in parent and o != c.key:
                parent[find(o)] = find(c.key)
    groups: dict[str, list[Cand]] = {}
    for c in cands:
        groups.setdefault(find(c.key), []).append(c)
    out: list[dict[str, Any]] = []
    for members in groups.values():
        ids = sorted(
            {
                k
                for c in members
                for k in [c.key, *(meta.get(c.key) or {}).get("ids", [])]
            }
        )
        key = sorted(ids, key=lambda k: (PREFER.index(k.split(":")[0]), k))[0]
        m = next((meta[k] for k in ids if k in meta), {})
        cites = sorted(set().union(*(c.cites for c in members)))
        notes = set().union(*(c.notes for c in members))
        if (
            len(cites) < min_cites
            and not notes
            and not any(c.pins or c.review or c.docs or c.wants for c in members)
        ):
            continue
        oa = (
            "open"
            if any(c.oa == "open" for c in members)
            else "closed"
            if any(c.oa == "closed" for c in members)
            else "unknown"
        )
        out.append(
            {
                "key": key,
                "ids": ids,
                "title": m.get("title") or "",
                "authors": m.get("authors") or [],
                "year": m.get("year"),
                "url": m.get("url") or next((c.url for c in members if c.url), ""),
                "oa": oa,
                "cites": cites,
                "notes": len(notes),
            }
        )
    return sorted(out, key=lambda d: d["key"])


def write_stubs(src: Sources, do_resolve: bool = False) -> tuple[int, str]:
    """Rank everything (no limit), optionally look the titles up, and write the stub cache the unified index reads."""
    if do_resolve:
        resolve(src, [c for c in collect(src) if c.reason == "no record"])
    stubs = build_stubs(src)
    f = stubs_file()
    f.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=f.parent, suffix=".tmp")
    with os.fdopen(fd, "w") as fh:
        json.dump(
            {"built": time.strftime("%Y-%m-%d"), "stubs": stubs},
            fh,
            separators=(",", ":"),
        )
    os.replace(tmp, f)
    titled = sum(1 for d in stubs if d["title"])
    return len(
        stubs
    ), f"missing: {len(stubs)} stub papers written ({titled} with titles)"


def load_stubs(path: Path | None = None) -> list[dict[str, Any]]:
    try:
        return list(json.loads((path or stubs_file()).read_text()).get("stubs") or [])
    except (OSError, ValueError):
        return []


def stub_record(d: dict[str, Any]) -> dict[str, Any]:
    """One unified-index record: metadata only, `stub` in extra, kind work/paper, status missing / missing-closed."""
    from principia.litsrc.base import record as mk

    ids: dict[str, list[str]] = {}
    for k in d["ids"]:
        sch, _, loc = k.partition(":")
        ids.setdefault(sch, []).append(loc)
    year = d.get("year")
    rec = mk(
        STUB_SOURCE,
        d["key"],
        "work",
        "paper",
        trust="unreviewed",
        status="missing-closed" if d.get("oa") == "closed" else "missing",
        title=d.get("title") or d["key"],
        url=d.get("url") or None,
        date=str(year) if year else None,
        authors=d.get("authors") or [],
        tags=["missing"],
        extra={
            "stub": True,
            "cited_by_corpus": len(d.get("cites") or []),
            "mentioned_by_notes": d.get("notes") or 0,
            "oa": d.get("oa"),
        },
    )
    rec["ids"] = ids
    return rec


def records(
    held: Callable[[str, str], bool] | None = None, path: Path | None = None
) -> Iterator[dict[str, Any]]:
    """Stub records of the cached list. `held(scheme, value)` says a real record already carries that id: the stub then
    yields (the real record has the same cid or an alias of it), so a paper fetched later is never duplicated."""
    for d in load_stubs(path):
        if held and any(held(*k.split(":", 1)) for k in d["ids"]):
            continue
        yield stub_record(d)


def edges(path: Path | None = None) -> list[tuple[str, str]]:
    """(citing corpus record id, stub record id) pairs for the graph (finish_links)."""
    return [
        (c, f"{STUB_SOURCE}:{d['key']}")
        for d in load_stubs(path)
        for c in d.get("cites") or []
    ]


# ---------------------------------------------------------------- CLI
def render(cands: list[Cand]) -> str:
    lines = []
    for i, c in enumerate(cands, 1):
        lines.append(
            f"{i:>3}. {c.key}  score {c.score():.1f}  [{c.oa}]  {c.label}".rstrip()
        )
        lines.append(f"     {c.reason}; why: {c.why()}")
        b = c.blocks()
        if b:
            lines.append(
                "     unblocks: "
                + ", ".join(b[:8])
                + (f" (+{len(b) - 8} more)" if len(b) > 8 else "")
            )
        if c.url:
            lines.append(f"     {c.url}")
    return "\n".join(lines)


def main(argv: list[str] | None = None, src: Sources | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="principia lit missing", description=__doc__.split("\n\n")[0]
    )
    ap.add_argument("--limit", type=int, default=20)
    ap.add_argument("--json", action="store_true")
    ap.add_argument(
        "--resolve",
        action="store_true",
        help="look the unresolved rows up in OpenAlex (network, cached)",
    )
    ap.add_argument(
        "--fetch-open",
        action="store_true",
        help="add the open-access ones to the library (network, paced)",
    )
    ap.add_argument("--max-fetch", type=int, default=5)
    ap.add_argument(
        "--write-stubs",
        action="store_true",
        help="write the stub-paper cache read by the unified index",
    )
    ap.add_argument(
        "--dry-run", action="store_true", help="--fetch-open: say what would be fetched"
    )
    a = ap.parse_args(sys.argv[1:] if argv is None else argv)
    src = src or Sources.default()
    if a.write_stubs:
        _, msg = write_stubs(src, do_resolve=a.resolve)
        print(msg)
        return 0
    cands = collect(src)[: a.limit]
    if a.resolve or a.fetch_open:
        resolve(src, cands)
        cands = collect(src)[: a.limit]
    if a.fetch_open:
        for k, msg in fetch_open(cands, src, a.max_fetch, a.dry_run):
            print(f"{k}: {msg}", file=sys.stderr)
    if a.json:
        print(json.dumps([c.as_dict() for c in cands], indent=1))
    else:
        print(render(cands))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

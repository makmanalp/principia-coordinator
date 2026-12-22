"""Corpus fringe tier (#260): metadata-only neighbours of the Collatz corpus, searchable, ranked below core, never expanded.

  ./p corpus fringe --core [--max N] [--dry-run] [--corpus-dir D]
      papers one hop from core papers that fail the core filter, admitted when they match an adjacent-field term
      (work/corpus/fringe_terms.txt) AND are linked to >= 2 core papers. Links come from what the hops already returned:
      the reference lists stored in snow.json (cited-by-core) and work/corpus/fringe_pool.jsonl (rejected records snow.py
      keeps since 20 Dec, both directions). API calls only for metadata of candidates the pool lacks (50 per call).
  ./p corpus fringe --from <arXiv id|DOI|OpenAlex id>... [--from-file F] [--hops 1] [--max N] [--dry-run]
      references and citing works of the seeds, one hop, capped. Relevance cut: linked to >= 2 seeds, or matching a
      fringe term. Ranked by links, then citation count; --max keeps the top N (default 500).
  ./p corpus fringe --review [--min-core N] [--min-notes M] [--top K]
      promotion candidates: fringe papers linked to >= N core papers (citation links, either direction) or mentioned by
      >= M Principia notes (the unified index's note links). Lists only; nothing moves. The nightly refresh writes the
      top 10 to PRIOR-NEW.md. (No paper PageRank: fringe papers are not in the citation graph.)
  ./p corpus fringe --retag <id>... [--dry-run]    move core records into the fringe (reversible: --untag <id>...)
  ./p corpus fringe --stats                        what the fringe store holds

The tier is said once, here: a record is fringe when it lives in the fringe store (work/corpus/fringe.jsonl, unified
source `fringe`), every other record is core. Fringe records are PUBLIC since 20 Dec (user approval): the snapshot
export ships them as source `fringe` (metadata, ids, the OpenAlex abstract, tier/fringe_of/fringe_reason; the whitelist is
unified_export.FRINGE_EXTRA) and the HF dataset has a `fringe` config. The store itself (fringe.jsonl) and fringe_pool.jsonl
stay gitignored and pubsync-excluded: people get the tier through the snapshot only. build_public (index_public.jsonl,
papers.tsv) reads INDEX.jsonl and never holds them. They carry `fringe_of` (the core papers or seeds they link to) and
`fringe_reason` (REASONS), have no PDF or full text, and the snowball never expands them (they are not snow.json nodes). OpenAlex responses are cached under the lit cache (fringe/); generic User-Agent, no key, no email.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import importlib.util
import json
import os
import re
import shutil
import sqlite3
import sys
import tempfile
import time
import urllib.parse
from collections.abc import Callable, Iterable, Iterator
from pathlib import Path
from typing import Any, TypedDict

from principia import paths
from principia.litkit.idents import norm_arxiv, norm_doi

CORE, FRINGE = "core", "fringe"
TIERS = (CORE, FRINGE)
SOURCE = "fringe"  # the unified-index source that holds fringe records (records of every other source are core)
REASONS = (
    "cited-by-core",
    "cites-core",
    "seed-neighbour",
    "author-catalogue",
    "retagged",
)
# author-catalogue: hook only (name matching needs a judge pass; not built). retagged: a core record moved here by --retag.
MIN_LINKS = 2  # #260: linked to at least this many core papers (or seeds)
MAX_DEFAULT = 500
REVIEW_MIN_CORE = 5  # --review: core papers linked (admission needs only MIN_LINKS)
REVIEW_MIN_NOTES = 3  # --review: distinct Principia notes mentioning the paper
# Search weight of a fringe hit (multiplies the final score in unified._search; PRINCIPIA_UNIFIED_TUNE=FRINGE_W=x for runs).
# Measured 20 Dec on a scratch copy of the real unified index plus 538 fringe records (128 by the core rule, 463 one hop
# from the 27 seeds): over the 143 local/corpus eval queries a fringe hit reaches the top 10 of 24 queries at 1.0 (top 3: 10;
# rank 1 on both Collatz guard rows), 8 at 0.8, 5 at 0.6 (top 3: 3; none on the guard rows), 3 at 0.5. 0.6 keeps Collatz
# queries core while relevant neighbours (the 5x+1 probabilistic model, residue-class-wise affine maps) still show.
FRINGE_W = 0.6
TERMS_FILE = paths.ROOT / "work" / "corpus" / "fringe_terms.txt"
SEEDS_FILE = paths.ROOT / "work" / "corpus" / "fringe_seeds.tsv"
POOL = "fringe_pool.jsonl"
OA = "https://api.openalex.org/works?"
SEL = "id,doi,title,publication_year,type,primary_location,best_oa_location,open_access,authorships,abstract_inverted_index,referenced_works,cited_by_count"
PACE = 0.25  # seconds between OpenAlex requests (keyless polite pool)

Get = Callable[[str], "dict[str, Any] | None"]


# ------------------------------------------------------------------ the tier
def tier_of(rec: dict[str, Any]) -> str:
    """'fringe' for a fringe-store row or a unified record of the fringe source, else 'core'."""
    if (
        rec.get("source") == SOURCE
        or rec.get("tier") == FRINGE
        or (rec.get("extra") or {}).get("tier") == FRINGE
    ):
        return FRINGE
    return CORE


def store_path() -> Path:
    return paths.data_path("fringe", quiet=True)


def corpus_dir() -> Path:
    return paths.data_root() / "work" / "corpus"


def load_store(path: Path | None = None) -> dict[str, dict[str, Any]]:
    p = path or store_path()
    out: dict[str, dict[str, Any]] = {}
    try:
        with open(p, encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    out[r["oa"]] = r
    except OSError:
        pass
    return out


def save_store(rows: dict[str, dict[str, Any]], path: Path | None = None) -> None:
    p = path or store_path()
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name(p.name + ".tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        for k in sorted(rows):
            f.write(json.dumps(rows[k], ensure_ascii=False, sort_keys=True) + "\n")
    os.replace(tmp, p)


def merge(store: dict[str, dict[str, Any]], new: Iterable[dict[str, Any]]) -> int:
    """Add fringe rows to the store; a row already there gains the new fringe_of links. Returns how many were new."""
    n = 0
    for r in new:
        old = store.get(r["oa"])
        if old:
            old["fringe_of"] = sorted(
                set(old.get("fringe_of") or []) | set(r.get("fringe_of") or [])
            )
        else:
            store[r["oa"]] = r
            n += 1
    return n


def fringe_row(
    meta: dict[str, Any], fringe_of: Iterable[str], reason: str, today: str
) -> dict[str, Any]:
    """The stored fringe record: metadata only."""
    assert reason in REASONS, reason
    keep = (
        "oa",
        "title",
        "authors",
        "year",
        "doi",
        "arxiv",
        "abstract",
        "venue",
        "type",
        "cited",
    )
    r = {k: meta.get(k) for k in keep if meta.get(k) not in (None, "", [])}
    r.update(
        tier=FRINGE, fringe_of=sorted(set(fringe_of)), fringe_reason=reason, added=today
    )
    return r


def records(path: Path | None = None) -> Iterator[dict[str, Any]]:
    """Unified-index records of the fringe store (source `fringe`, public: the export ships them, unified_export.FRINGE_EXTRA)."""
    from principia.litsrc.base import record

    core = core_ids((path.parent if path else None) or corpus_dir())
    for oa, r in sorted(load_store(path).items()):
        if in_core(
            oa, r, core
        ):  # the paper has since become a core record: core wins, one record only
            continue
        doi, ax = r.get("doi") or "", r.get("arxiv") or ""
        pre = (
            bool(re.search(r"arxiv|zenodo|preprint|ssrn", r.get("venue") or "", re.I))
            or r.get("type") == "preprint"
        )
        refereed = bool(r.get("venue")) and not pre
        links = [
            ("same_as", f"{k}:{v}")
            for k, v in (("arxiv", ax), ("doi", doi), ("oa", oa))
            if v
        ]
        yield record(
            SOURCE,
            oa,
            "work",
            "paper" if refereed else "preprint",
            trust="refereed" if refereed else "preprint",
            title=r.get("title") or "",
            text=r.get("abstract") or "",
            date=str(r["year"]) if r.get("year") else None,
            url=("https://doi.org/" + doi)
            if doi
            else ("https://arxiv.org/abs/" + ax)
            if ax
            else f"https://openalex.org/{oa}",
            authors=r.get("authors") or [],
            links=links,
            extra={
                "tier": FRINGE,
                "fringe_of": r.get("fringe_of") or [],
                "fringe_reason": r.get("fringe_reason"),
                "doi": doi or None,
                "arxiv": ax or None,
                "openalex": oa,
                "cited_by_count": r.get("cited"),
            },
        )


# ------------------------------------------------------------------ rules
def load_terms(path: Path | None = None) -> re.Pattern[str]:
    lines = []
    for line in (path or TERMS_FILE).read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            lines.append(f"(?:{line})")
    return re.compile("|".join(lines) or r"(?!x)x", re.I)


def _core_rx() -> Callable[[dict[str, Any]], bool]:
    m = _load("corerx")
    return m.rel


def _load(name: str) -> Any:
    p = paths.ROOT / "work" / "corpus" / f"{name}.py"
    spec = importlib.util.spec_from_file_location(f"corpus_{name}_fringe", p)
    assert spec and spec.loader
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def matches(meta: dict[str, Any], terms: re.Pattern[str]) -> bool:
    return bool(
        terms.search((meta.get("title") or "") + " " + (meta.get("abstract") or ""))
    )


def admit(
    cands: dict[str, dict[str, Any]],
    terms: re.Pattern[str],
    core_rel: Callable[[dict[str, Any]], bool],
    mode: str = "core",
    min_links: int = MIN_LINKS,
    cap: int | None = None,
) -> tuple[list[tuple[str, dict[str, Any]]], dict[str, int]]:
    """cands: id -> {"meta": short record or None, "links": {linked id: "cited-by"|"cites"}}.
    mode "core" (#260): links >= min_links AND an adjacent-field term. mode "seed": links >= min_links OR a term.
    A candidate that passes the core filter is not fringe (it belongs in the core: counted as `core-filter`).
    Returns (admitted [(id, cand)] best first, counts by rule)."""
    counts = dict(
        candidates=len(cands),
        admitted=0,
        links=0,
        terms=0,
        relevance=0,
        core_filter=0,
        no_metadata=0,
        capped=0,
    )
    ok = []
    for k, c in cands.items():
        meta, nl = c.get("meta"), len(c.get("links") or {})
        if mode == "core" and nl < min_links:
            counts["links"] += 1
            continue
        if not meta or not meta.get("title"):
            counts["no_metadata"] += 1
            continue
        if core_rel(meta):
            counts["core_filter"] += 1
            continue
        t = matches(meta, terms)
        if mode == "core" and not t:
            counts["terms"] += 1
            continue
        if mode == "seed" and not (t or nl >= min_links):
            counts["relevance"] += 1
            continue
        ok.append((k, c))
    ok.sort(
        key=lambda kc: (
            -len(kc[1]["links"]),
            -((kc[1]["meta"] or {}).get("cited") or 0),
            kc[0],
        )
    )
    if cap is not None and len(ok) > cap:
        counts["capped"] = len(ok) - cap
        ok = ok[:cap]
    counts["admitted"] = len(ok)
    return ok, counts


def reason_of(c: dict[str, Any], mode: str) -> str:
    if mode == "seed":
        return "seed-neighbour"
    return (
        "cited-by-core"
        if "cited-by" in (c.get("links") or {}).values()
        else "cites-core"
    )


# ------------------------------------------------------------------ OpenAlex (cached, paced, keyless)
_last = [0.0]


def cached_get(cache: Path | None = None, offline: bool = False) -> Get:
    """url -> parsed JSON or None. Responses cached under <lit cache>/fringe/<sha1>.json; offline: cache only."""
    d = cache or (paths.data_path("lit_cache", quiet=True) / "fringe")

    def get(url: str) -> dict[str, Any] | None:
        f = d / (hashlib.sha1(url.encode()).hexdigest() + ".json")
        if f.is_file():
            try:
                return json.loads(f.read_text(encoding="utf-8"))
            except ValueError:
                pass
        if offline:
            return None
        from principia import http

        dt = time.time() - _last[0]
        if dt < PACE:
            time.sleep(PACE - dt)
        _last[0] = time.time()
        try:
            body, _h = http.request(url, timeout=40)
            obj = json.loads(body)
        except Exception:  # noqa: BLE001  one failed call is a missing record, not a failed run
            return None
        d.mkdir(parents=True, exist_ok=True)
        f.write_text(json.dumps(obj), encoding="utf-8")
        return obj

    return get


def _short(w: dict[str, Any]) -> dict[str, Any]:
    oa = _load("oa")
    return oa.short(w)


def work_cache() -> Path:
    """Per-work cache of short records (<lit cache>/fringe/works/<W-id>.json), so any later batch reuses them."""
    return paths.data_path("lit_cache", quiet=True) / "fringe" / "works"


def fetch_works(
    ids: list[str], get: Get, cache: Path | None = None
) -> dict[str, dict[str, Any]]:
    """OpenAlex W-ids -> short records: from the per-work cache, the rest from OpenAlex 50 per call (then cached)."""
    out: dict[str, dict[str, Any]] = {}
    wc = cache if cache is not None else work_cache()
    todo = []
    for k in ids:
        f = wc / f"{k}.json"
        try:
            out[k] = json.loads(f.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            todo.append(k)
    for i in range(0, len(todo), 50):
        part = todo[i : i + 50]
        d = get(
            OA
            + urllib.parse.urlencode(
                {
                    "filter": "openalex_id:" + "|".join(part),
                    "per-page": 50,
                    "select": SEL,
                }
            )
        )
        for w in (d or {}).get("results") or []:
            sh = _short(w)
            out[sh["oa"]] = sh
            try:
                wc.mkdir(parents=True, exist_ok=True)
                (wc / f"{sh['oa']}.json").write_text(json.dumps(sh), encoding="utf-8")
            except OSError:
                pass
    return out


def citing(oid: str, get: Get, pages: int = 1) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for p in range(1, pages + 1):
        d = get(
            OA
            + urllib.parse.urlencode(
                {"filter": "cites:" + oid, "per-page": 200, "page": p, "select": SEL}
            )
        )
        rs = (d or {}).get("results") or []
        out += [_short(w) for w in rs]
        if len(rs) < 200:
            break
    return out


def resolve(seed: str, get: Get) -> dict[str, Any] | None:
    """arXiv id / DOI / OpenAlex W-id -> short record (with refs) or None."""
    s = seed.strip()
    m = re.match(r"^(?:https?://openalex\.org/)?(W\d+)$", s, re.I)
    if m:
        got = fetch_works([m.group(1).upper()], get)
        return next(iter(got.values()), None)
    from principia import corpus_seed

    try:
        kind, canon = corpus_seed.classify(s)
    except ValueError:
        return None
    doi = corpus_seed.doi_of(kind, canon)
    d = get(
        OA
        + urllib.parse.urlencode(
            {"filter": "doi:https://doi.org/" + doi, "per-page": 3, "select": SEL}
        )
    )
    rs = (d or {}).get("results") or []
    return _short(rs[0]) if rs else None


# ------------------------------------------------------------------ candidates
def read_snow(cdir: Path) -> dict[str, Any]:
    return json.loads((cdir / "snow.json").read_text(encoding="utf-8"))


def read_pool(cdir: Path) -> list[dict[str, Any]]:
    out = []
    try:
        with open(cdir / POOL, encoding="utf-8") as f:
            out = [json.loads(x) for x in f if x.strip()]
    except OSError:
        pass
    return out


def core_candidates(
    nodes: dict[str, Any], pool: list[dict[str, Any]], known: set[str]
) -> dict[str, dict[str, Any]]:
    """Works one hop from core nodes that are not core: from the core nodes' stored reference lists (cited-by-core, no
    network) and the pool of rejected hop records (either direction, with metadata)."""
    core = {k for k, w in nodes.items() if w.get("tier", CORE) != FRINGE}
    c: dict[str, dict[str, Any]] = {}
    for k in core:
        for r in nodes[k].get("refs") or []:
            if r not in nodes and r not in known:
                c.setdefault(r, {"meta": None, "links": {}})["links"][k] = "cited-by"
    for p in pool:
        o = p.get("oa")
        if not o or o in nodes or o in known or p.get("core") not in core:
            continue
        e = c.setdefault(o, {"meta": None, "links": {}})
        e["links"].setdefault(p["core"], p.get("dir") or "cites")
        e["meta"] = e["meta"] or p.get("meta")
    return c


def fill_meta(
    cands: dict[str, dict[str, Any]], get: Get, need: Callable[[dict[str, Any]], bool]
) -> int:
    """Fetch metadata for the candidates that need it (and lack it). Returns the number of API calls it took (<=)."""
    ids = sorted(
        k
        for k, c in cands.items()
        if not c.get("meta") and need(c) and re.match(r"^W\d+$", k)
    )
    wc = work_cache()
    uncached = [k for k in ids if not (wc / f"{k}.json").is_file()]
    got = fetch_works(ids, get, wc)
    for k, s in got.items():
        if k in cands:
            cands[k]["meta"] = s
    return (len(uncached) + 49) // 50


def core_fringe(
    cdir: Path, get: Get, terms: re.Pattern[str], cap: int | None, known: set[str]
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    snow = read_snow(cdir)
    cands = core_candidates(snow["nodes"], read_pool(cdir), known)
    calls = fill_meta(cands, get, lambda c: len(c["links"]) >= MIN_LINKS)
    ok, counts = admit(cands, terms, _core_rx(), "core", cap=cap)
    counts["api_calls_max"] = calls
    today = datetime.date.today().isoformat()
    return [
        fringe_row(c["meta"], c["links"], reason_of(c, "core"), today) for _, c in ok
    ], counts


def seed_fringe(
    seeds: list[str],
    cdir: Path,
    get: Get,
    terms: re.Pattern[str],
    cap: int | None,
    known: set[str],
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    snow = read_snow(cdir)
    nodes = snow["nodes"]
    calls = 0
    resolved: dict[str, dict[str, Any]] = {}
    unresolved = 0
    for s in seeds:
        r = resolve(s, get)
        calls += 1
        if r:
            resolved[r["oa"]] = r
        else:
            unresolved += 1
            print(f"unresolved seed: {s}", file=sys.stderr)
    cands: dict[str, dict[str, Any]] = {}
    for sid, r in resolved.items():
        for ref in r.get("refs") or []:
            cands.setdefault(ref, {"meta": None, "links": {}})["links"][sid] = (
                "cited-by"
            )
        calls += 1  # one page of 200 citing works per seed
        for w in citing(sid, get):
            e = cands.setdefault(w["oa"], {"meta": None, "links": {}})
            e["links"][sid] = "cites"
            e["meta"] = e["meta"] or w
    for k in list(cands):
        if k in resolved or k in nodes or k in known:
            del cands[k]
    calls += fill_meta(cands, get, lambda c: True)
    ok, counts = admit(cands, terms, _core_rx(), "seed", cap=cap)
    counts.update(
        seeds=len(seeds),
        resolved=len(resolved),
        unresolved=unresolved,
        api_calls_max=calls,
    )
    today = datetime.date.today().isoformat()
    return [
        fringe_row(c["meta"], c["links"], "seed-neighbour", today) for _, c in ok
    ], counts


def read_seeds(path: Path) -> list[str]:
    out = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            out.append(line.split("\t")[0].split()[0])
    return out


# ------------------------------------------------------------------ retag (core -> fringe, reversible)
def _match_keys(
    ids: list[str], index_rows: dict[str, dict[str, Any]], nodes: dict[str, Any]
) -> tuple[dict[str, str], list[str]]:
    from principia import corpus_seed

    known = corpus_seed.known_ids(None, nodes)
    for k, r in index_rows.items():
        i = r.get("ids") or {}
        for v in (k, i.get("doi"), i.get("arxiv"), i.get("oa")):
            if v:
                known.setdefault(v.lower(), (k, "INDEX.jsonl"))
    found, missing = {}, []
    for raw in ids:
        s = raw.strip()
        hit = known.get(s.lower())
        if not hit:
            try:
                kind, canon = corpus_seed.classify(s)
                hit = corpus_seed.lookup(known, kind, canon)
            except ValueError:
                hit = None
        if hit:
            found[raw] = hit[0]
        else:
            missing.append(raw)
    return found, missing


def retag(
    root: Path,
    ids: list[str],
    untag: bool = False,
    dry_run: bool = False,
    run: Callable[..., Any] | None = None,
    build: bool = True,
) -> dict[str, Any]:
    """Move core records (INDEX.jsonl + snow.json) into the fringe store, keeping them whole for --untag; or back.
    Staged like corpus seed: build_public runs on a copy, files are installed only when it succeeds."""
    from principia import corpus_refresh as cr

    cdir = root / "work" / "corpus"
    spath = cdir / "fringe.jsonl"
    store = load_store(spath)
    idx = cr._read_index_keys(cdir / "INDEX.jsonl")
    snow = read_snow(cdir)
    s: dict[str, Any] = {"moved": [], "missing": [], "dry_run": dry_run, "untag": untag}
    if untag:
        byid = {}
        for k, r in store.items():
            for v in (k, r.get("doi"), r.get("arxiv")):
                if v:
                    byid[v.lower()] = k
        keys = {}
        for raw in ids:
            k = byid.get(raw.strip().lower())
            if k and store[k].get("fringe_reason") == "retagged":
                keys[raw] = k
            else:
                s["missing"].append(raw)
    else:
        keys, s["missing"] = _match_keys(ids, idx, snow["nodes"])
    for raw in s["missing"]:
        print(
            f"not found{' among retagged fringe records' if untag else ' in the core corpus'}: {raw}"
        )
    s["moved"] = sorted(set(keys.values()))
    print(
        f"{'untag' if untag else 'retag'}: {len(s['moved'])} record(s){' (dry run, nothing written)' if dry_run else ''}"
    )
    if dry_run or not s["moved"]:
        return s
    stage = Path(tempfile.mkdtemp(prefix="corpus-fringe-"))
    ctx = cr.Ctx(
        root,
        stage,
        datetime.date.today().isoformat(),
        None,
        run or cr.default_run,
        None,
    )
    try:
        cr.stage_dir(ctx)
        sidx = cr._read_index_keys(ctx.cor / "INDEX.jsonl")
        st = read_snow(ctx.cor)
        today = datetime.date.today().isoformat()
        if untag:
            for k in s["moved"]:
                r = store.pop(k)
                if r.get("core_record"):
                    sidx[k] = r["core_record"]
                if r.get("core_node"):
                    st["nodes"][k] = r["core_node"]
        else:
            edges = st.get("edges") or []
            for k in s["moved"]:
                node = st["nodes"].pop(k, None)
                rec = sidx.pop(k, None)
                linked = {
                    b if a == k else a for a, b, *_ in edges if k in (a, b)
                } - set(s["moved"])
                meta = (
                    dict(node or {}, oa=k)
                    if node
                    else {
                        "oa": k,
                        "title": (rec or {}).get("citation"),
                        "year": (rec or {}).get("year"),
                    }
                )
                row = fringe_row(
                    meta,
                    sorted(x for x in linked if x in st["nodes"]),
                    "retagged",
                    today,
                )
                row.update(core_record=rec, core_node=node)
                store[k] = row
        with open(ctx.cor / "INDEX.jsonl", "w", encoding="utf-8") as f:
            for r in sidx.values():
                f.write(json.dumps(r, ensure_ascii=False) + "\n")
        (ctx.cor / "snow.json").write_text(json.dumps(st), encoding="utf-8")
        if not cr.step(ctx, "public", cr.s_public):
            print("not installed: build_public failed, the real files are unchanged")
            s["failed"] = True
            return s
        for n in ("INDEX.jsonl", "snow.json", "papers.tsv", "index_public.jsonl"):
            tmp = cdir / (n + ".stagetmp")
            shutil.copy2(ctx.cor / n, tmp)
            os.replace(tmp, cdir / n)
        save_store(store, spath)
        print(
            f"installed INDEX.jsonl, snow.json, papers.tsv, index_public.jsonl, fringe.jsonl ({len(store)} fringe records)"
        )
        if build:
            cr.step(ctx, "fts", cr.s_fts, hard=False)
            cr.step(ctx, "unified", cr.s_unified, hard=False)
    finally:
        shutil.rmtree(stage, ignore_errors=True)
    return s


# ------------------------------------------------------------------ CLI
def _id_tags(doi: str | None, arxiv: str | None) -> set[str]:
    """'doi:..' / 'arxiv:..' tags of one record; an arXiv DOI counts as the arXiv id."""
    d = norm_doi(doi or "") or ""
    a = norm_arxiv(arxiv or "")
    out = set()
    if d.lower().startswith("10.48550/arxiv."):
        a = a or norm_arxiv(d)
    elif d:
        out.add("doi:" + d.lower())
    if a:
        out.add("arxiv:" + a)
    return out


def in_core(oa: str, row: dict[str, Any], core: set[str]) -> bool:
    """Is this fringe row's paper a core record? By OpenAlex id, or by DOI / arXiv id: the core copy of a work may
    carry another id (a fresh.py hit OpenAlex did not resolve, or a second OpenAlex record). Retagged rows were moved
    out by hand, so only their own id counts (dropping one would lose the record kept for --untag)."""
    if oa in core:
        return True
    if row.get("fringe_reason") == "retagged":
        return False
    return bool(_id_tags(row.get("doi"), row.get("arxiv")) & core)


def core_ids(cdir: Path) -> set[str]:
    """Keys, OpenAlex ids and DOI / arXiv tags of the core index (INDEX.jsonl) in `cdir`."""
    from principia import corpus_refresh as cr

    out: set[str] = set()
    for k, r in cr._read_index_keys(cdir / "INDEX.jsonl").items():
        out.add(k)
        ids = r.get("ids") or {}
        if ids.get("oa"):
            out.add(ids["oa"])
        out |= _id_tags(ids.get("doi"), ids.get("arxiv"))
    return out


def _known(cdir: Path) -> set[str]:
    """OpenAlex ids already in the core index or the fringe store (never re-admitted)."""
    return set(load_store(cdir / "fringe.jsonl")) | core_ids(cdir)


def prune(store: dict[str, dict[str, Any]], core: set[str]) -> list[str]:
    """Drop fringe rows whose paper is now a core record (a later hop or seed admitted it). Returns the ids dropped."""
    gone = sorted(k for k, r in store.items() if in_core(k, r, core))
    for k in gone:
        del store[k]
    return gone


# ------------------------------------------------------------------ retagged papers stay out of the snowball
def drop_retagged(cdir: Path) -> list[str]:
    """Remove from cdir/snow.json the nodes of hand-retagged fringe records (matched by OpenAlex id, DOI or arXiv id),
    so a later search or hop cannot quietly make them core again. Edges stay (--untag needs them; build_index skips
    edges without both ends). Returns the node keys dropped. `corpus seed` adds nodes outside this path."""
    rows = [
        r
        for r in load_store(cdir / "fringe.jsonl").values()
        if r.get("fringe_reason") == "retagged"
    ]
    if not rows:
        return []
    keys = {r["oa"] for r in rows}
    tags: set[str] = set()
    for r in rows:
        node = r.get("core_node") or {}
        tags |= _id_tags(
            r.get("doi") or node.get("doi"), r.get("arxiv") or node.get("arxiv")
        )
    snow = read_snow(cdir)
    gone = sorted(
        k
        for k, w in snow["nodes"].items()
        if k in keys or _id_tags(w.get("doi"), w.get("arxiv")) & tags
    )
    if gone:
        for k in gone:
            del snow["nodes"][k]
        (cdir / "snow.json").write_text(json.dumps(snow), encoding="utf-8")
    return gone


# ------------------------------------------------------------------ promotion review (lists only)
def note_mentions(db: Path, rows: dict[str, dict[str, Any]]) -> dict[str, int] | None:
    """Distinct Principia notes that mention each fringe row (by fringe id, DOI or arXiv id) in the unified index.
    None when there is no index to read."""
    if not db.is_file():
        return None
    by_tag: dict[str, str] = {}
    for k, r in rows.items():
        by_tag[f"fringe:{k}".lower()] = k
        for t in _id_tags(r.get("doi"), r.get("arxiv")):
            by_tag[t.lower()] = k
    seen: dict[str, set[str]] = {}
    try:
        con = sqlite3.connect(f"{db.resolve().as_uri()}?mode=ro", uri=True)
        try:
            # range on src: every id of the source `notes`, served by the links_src index
            q = "SELECT src, dst FROM links WHERE src >= 'notes:' AND src < 'notes;'"
            for src, dst in con.execute(q):
                d = str(dst).lower()
                if d.startswith("doi:10.48550/arxiv."):
                    d = "arxiv:" + (norm_arxiv(d[4:]) or "")
                if d in by_tag:
                    seen.setdefault(by_tag[d], set()).add(src)
        finally:
            con.close()
    except sqlite3.Error:
        return None
    return {k: len(v) for k, v in seen.items()}


class Candidate(TypedDict):
    oa: str
    title: str
    core: int
    notes: int
    cited: int
    why: list[str]


def review(
    cdir: Path,
    min_core: int = REVIEW_MIN_CORE,
    min_notes: int = REVIEW_MIN_NOTES,
    db: Path | None = None,
) -> tuple[list[Candidate], bool]:
    """Fringe rows that look like core: (candidates best first, whether note mentions could be read).
    Retagged rows are left out (a person moved them), as are rows that already have a core record."""
    store = load_store(cdir / "fringe.jsonl")
    core_known = core_ids(cdir)
    rows = {
        k: r
        for k, r in store.items()
        if r.get("fringe_reason") != "retagged" and not in_core(k, r, core_known)
    }
    nodes: dict[str, Any] = {}
    if (cdir / "snow.json").is_file():
        nodes = read_snow(cdir)["nodes"]
    hops = core_candidates(nodes, read_pool(cdir), set())
    mentions = note_mentions(db or cdir / "unified.sqlite", rows)
    out: list[Candidate] = []
    for k, r in rows.items():
        links = {x for x in r.get("fringe_of") or [] if x in nodes}
        links |= set((hops.get(k) or {}).get("links") or {})
        nn = (mentions or {}).get(k, 0)
        why = []
        if len(links) >= min_core:
            why.append(f"core>={min_core}")
        if mentions is not None and nn >= min_notes:
            why.append(f"notes>={min_notes}")
        if why:
            out.append(
                Candidate(
                    oa=k,
                    title=r.get("title") or "",
                    core=len(links),
                    notes=nn,
                    cited=r.get("cited") or 0,
                    why=why,
                )
            )
    out.sort(
        key=lambda c: (
            -len(c["why"]),
            -c["core"],
            -c["notes"],
            -c["cited"],
            c["oa"],
        )
    )
    return out, mentions is not None


def review_line(c: Candidate) -> str:
    return (
        f"{c['oa']}  core {c['core']}, notes {c['notes']}  "
        f"[{' '.join(c['why'])}]  {c['title'][:70]}"
    )


def review_nightly(corpus: Path, today: str, top: int = 10) -> tuple[bool, str]:
    """The top candidates as a section of tonight's PRIOR-NEW.md (local only)."""
    from principia import prior_digest

    if not (corpus / "fringe.jsonl").is_file():
        return True, "no fringe store"
    cands, notes_ok = review(corpus)
    title = "Fringe promotion candidates"
    block = [f"### {title} ({today})", ""]
    block.append(
        f"{len(cands)} fringe papers linked to >= {REVIEW_MIN_CORE} core papers or "
        f"mentioned by >= {REVIEW_MIN_NOTES} notes; nothing moves by itself "
        "(`./p corpus fringe --review`)."
    )
    if not notes_ok:
        block.append("Note mentions unavailable (no unified index).")
    block += [""] + [f"- {review_line(c)}" for c in cands[:top]]
    prior_digest.put_section(corpus / "PRIOR-NEW.md", today, "\n".join(block), title)
    return True, f"{len(cands)} promotion candidate(s)"


def report(counts: dict[str, int], rows: list[dict[str, Any]], show: int = 8) -> None:
    print("counts: " + ", ".join(f"{k} {v}" for k, v in counts.items()))
    for r in rows[:show]:
        print(
            f"  {r['oa']}  links {len(r['fringe_of'])}  {r.get('year')}  {(r.get('title') or '')[:90]}"
        )


def run_step(
    cdir: Path, get: Get | None = None, cap: int | None = MAX_DEFAULT
) -> tuple[bool, str]:
    """The nightly `fringe` step of ./p corpus refresh --fringe: core fringe into the staged fringe.jsonl."""
    rows, counts = core_fringe(
        cdir, get or cached_get(), load_terms(), cap, _known(cdir)
    )
    store = load_store(cdir / "fringe.jsonl")
    core = core_ids(cdir)
    promoted = prune(store, core)
    n = merge(store, (r for r in rows if not in_core(r["oa"], r, core)))
    save_store(store, cdir / "fringe.jsonl")
    return (
        True,
        f"admitted {counts['admitted']} ({n} new), rejected: links {counts['links']}, terms {counts['terms']}, core-filter {counts['core_filter']}, no metadata {counts['no_metadata']}; capped {counts['capped']}; promoted to core {len(promoted)}",
    )


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(
        prog="principia corpus fringe", description=__doc__.split("\n\n")[0]
    )
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--core", action="store_true", help="core fringe by the #260 rule")
    g.add_argument(
        "--from",
        dest="seeds",
        nargs="+",
        metavar="ID",
        help="seed fringe from these ids",
    )
    g.add_argument(
        "--from-file",
        type=Path,
        metavar="F",
        help="seed ids, one per line (first column; '#' comments)",
    )
    g.add_argument(
        "--retag",
        nargs="+",
        metavar="ID",
        help="move core records into the fringe (reversible)",
    )
    g.add_argument(
        "--untag",
        nargs="+",
        metavar="ID",
        help="move retagged fringe records back into the core",
    )
    g.add_argument("--stats", action="store_true")
    g.add_argument("--review", action="store_true", help="list promotion candidates")
    ap.add_argument("--min-core", type=int, default=REVIEW_MIN_CORE)
    ap.add_argument("--min-notes", type=int, default=REVIEW_MIN_NOTES)
    ap.add_argument("--top", type=int, default=30, help="--review: candidates to print")
    ap.add_argument(
        "--hops",
        type=int,
        default=1,
        choices=[1],
        help="only 1 for now (fringe-of-fringe is a later, per-run idea)",
    )
    ap.add_argument(
        "--max",
        type=int,
        default=MAX_DEFAULT,
        help=f"keep the best N admitted (default {MAX_DEFAULT})",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="measure and print sizes; write nothing (API responses are still cached)",
    )
    ap.add_argument(
        "--corpus-dir",
        type=Path,
        help="corpus data dir (default: the data root's work/corpus)",
    )
    ap.add_argument("--show", type=int, default=8, help="admitted records to print")
    a = ap.parse_args(argv)
    cdir = a.corpus_dir or corpus_dir()
    if a.stats:
        st = load_store(cdir / "fringe.jsonl")
        by: dict[str, int] = {}
        for r in st.values():
            by[r.get("fringe_reason") or "?"] = (
                by.get(r.get("fringe_reason") or "?", 0) + 1
            )
        print(
            f"{len(st)} fringe records in {cdir / 'fringe.jsonl'}"
            + "".join(f"; {k} {v}" for k, v in sorted(by.items()))
        )
        return 0
    if a.review:
        cands, notes_ok = review(cdir, a.min_core, a.min_notes)
        if not notes_ok:
            print("note mentions unavailable (no unified index): core links only")
        print(f"{len(cands)} promotion candidate(s); nothing is moved")
        for c in cands[: a.top]:
            print(review_line(c))
        return 0
    if a.retag or a.untag:
        s = retag(
            cdir.parent.parent,
            a.retag or a.untag,
            untag=bool(a.untag),
            dry_run=a.dry_run,
        )
        return 1 if s.get("failed") or s["missing"] else 0
    if not (cdir / "snow.json").is_file():
        print(
            f"refused: {cdir}/snow.json not found (use --corpus-dir or run from the main checkout)"
        )
        return 1
    get = cached_get()
    terms = load_terms()
    known = _known(cdir)
    if a.core:
        rows, counts = core_fringe(cdir, get, terms, a.max, known)
    else:
        seeds = a.seeds or read_seeds(a.from_file)
        rows, counts = seed_fringe(seeds, cdir, get, terms, a.max, known)
    report(counts, rows, a.show)
    if a.dry_run:
        print(f"dry-run: would admit {len(rows)} fringe record(s); nothing written")
        return 0
    store = load_store(cdir / "fringe.jsonl")
    n = merge(store, rows)
    save_store(store, cdir / "fringe.jsonl")
    print(
        f"wrote {cdir / 'fringe.jsonl'}: {n} new, {len(store)} in all. Searchable after ./p lit index --build; public with the next snapshot export."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

"""Full text for prior-sweep candidates: where each paper's text lives on this machine, and a fetch list for the rest.

The sweep's judge compares a note with the paper's statements (docs/PRIOR-SWEEP.md), so every candidate row says where
that text is: columns `text1` / `text2` hold

  work/library/<key>/text.txt   the paper's extracted text (also what `./p lit corpus "<q>" --fulltext` greps and the FTS body index reads)
  index:<unified key>           a non-paper record (pa page, oam manuscript, md, sc, aac, fc, stacks) whose text sits in the unified
                                index: `./p lit local "<title>"` shows it
  none                          nothing usable (no file, or a scan with no extractable text)

Papers whose text is `none` go on a fetch list (log/prior_sweep_fetch.tsv). `fetch_missing` tries the polite automated
route first (open-access PDF through the corpus code path: arXiv, Zenodo, OpenAlex best_oa_location; paced, never around a
403/robots), then lists what is left for the user to download (links and ids). Digest notes of our own sweeps are skipped
(`is_digest_note`): they quote the papers they report on.
"""

import csv
import re
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import Any

from principia import paths

MIN_TEXT_BYTES = 1000  # a text.txt below this is a scan with no extractable text
INDEX_TEXT_SOURCES = (
    "pa",
    "oam",
    "md",
    "sc",
    "aac",
    "fc",
    "stacks",
)  # unified-index records that carry their own text
FETCH_COLS = ["link", "citation", "status", "notes", "detail"]
_DIGEST = re.compile(
    r"^\W*(?:from the @?mali coordinator:\s*)?(?:prior[- ]art\s+(?:sweep|digest|scan|check|run)|prior[- ]sweep)",
    re.I,
)


def fetch_list_path() -> Path:
    return paths.LOG / "prior_sweep_fetch.tsv"


def is_digest_note(author: str | None, title: str | None) -> bool:
    """Our own sweep digest: written by mali, titled 'Prior-art sweep, ...'. It matches the papers it quotes (backlog #604)."""
    return (author or "") == "mali" and bool(_DIGEST.search((title or "").lstrip("# ")))


def library_text(key: str) -> Path | None:
    """The library text file of a key when it holds usable text."""
    from principia import corpus

    p = corpus.library_dir() / key / "text.txt"
    try:
        return p if p.is_file() and p.stat().st_size >= MIN_TEXT_BYTES else None
    except OSError:
        return None


def _norm(scheme: str, value: str) -> str:
    v = (value or "").strip()
    if scheme == "doi":
        return v.lower().removeprefix("https://doi.org/").removeprefix("doi:")
    if scheme == "arxiv":
        return re.sub(r"v\d+$", "", v.removeprefix("arXiv:").removeprefix("arxiv:"))
    return v


def _rec_ids(rec: Any) -> set[tuple[str, str]]:
    """(scheme, value) ids of a record: its DOI, arXiv id and corpus key."""
    ids = rec.get("ids") or {}
    out = {(s, _norm(s, str(ids.get(s) or ""))) for s in ("doi", "arxiv")}
    out.add(("key", str(rec.get("key") or "")))
    return {(s, v) for s, v in out if v}


_ID_RECS: dict[tuple[str, str], list[dict[str, Any]]] = {}
_LINK_RECS: dict[str, dict[str, Any]] = {}
_CITE_RECS: dict[str, dict[str, Any]] = {}


def _corpus_recs() -> list[dict[str, Any]]:
    from principia import corpus

    try:
        return list(corpus.load().recs)
    except Exception:  # noqa: BLE001 (no index: every lookup stays unknown)
        return []


def _index() -> None:
    """Corpus records by every id (DOI, arXiv, key), by link and by citation, built once per process."""
    from principia import corpus

    if _ID_RECS or "\0" in _LINK_RECS:
        return
    _LINK_RECS["\0"] = {}
    for r in _corpus_recs():
        for k in _rec_ids(r):
            _ID_RECS.setdefault(k, []).append(r)
        _LINK_RECS.setdefault(corpus.link(r), r)
        cite = str(r.get("citation") or "")[:140]
        if cite:
            _CITE_RECS.setdefault(cite, r)


def reset_index() -> None:
    """Forget the per-process corpus lookups (tests; after a corpus reload)."""
    _ID_RECS.clear()
    _LINK_RECS.clear()
    _CITE_RECS.clear()
    _REV.clear()


_REV: dict[int, dict[str, list[tuple[str, str]]]] = {}


def _aliases_of(key: str) -> list[tuple[str, str]]:
    """The (scheme, value) ids work/lit/id-aliases.tsv gives corpus key `key`."""
    from principia import id_aliases

    table = id_aliases.load()
    rev = _REV.get(id(table))
    if rev is None:
        rev = {}
        for (s, v), keys in table.items():
            for k in keys:
                rev.setdefault(k, []).append((s, _norm(s, v)))
        _REV.clear()
        _REV[id(table)] = rev
    return rev.get(key, []) if key else []


def twins(rec: Any) -> list[dict[str, Any]]:
    """Corpus records of the same work (#611): records sharing a DOI, arXiv id or key with `rec`, and the records
    work/lit/id-aliases.tsv (OpenAlex doi / ids.arxiv / locations) gives for any of its ids, either way round. An
    arXiv record that carries the journal DOI (arXiv's own DOI link) is found through the shared DOI."""
    from principia import id_aliases

    _index()
    mine = _rec_ids(rec)
    table = id_aliases.load()
    seen: set[int] = {id(rec)}
    out: list[dict[str, Any]] = []
    todo = set(mine) | set(_aliases_of(str(rec.get("key") or "")))
    for s, v in sorted(todo):
        cands = list(_ID_RECS.get((s, v), []))
        if s in ("doi", "arxiv"):
            for k in table.get((s, v), []):
                cands += _ID_RECS.get(("key", k), [])
        for r in cands:
            if id(r) not in seen:
                seen.add(id(r))
                out.append(r)
    return out


def library_keys(rec: Any) -> list[str]:
    """Library folders that may hold this work's text, best first: the record's own key, its arXiv folder, then its
    twins' (#611: a record without the arXiv id, or with a stale library_key, still finds arxiv-<id>/)."""
    from principia import corpus

    out: list[str] = []

    def add(r: Any) -> None:
        for lk in (
            corpus.lib_key(r),
            corpus.lib_key({"key": r.get("key"), "ids": r.get("ids") or {}}),
        ):
            if lk and lk not in out:
                out.append(lk)

    add(rec)
    for s, v in _aliases_of(str(rec.get("key") or "")):
        lk = "arxiv-" + v.replace("/", "_")
        if s == "arxiv" and lk not in out:
            out.append(lk)
    for t in twins(rec):
        add(t)
    return out


def locate(rec: Any) -> str:
    """Where the full text of a matched record is: 'work/library/<key>/text.txt', 'index:<key>' or 'none'."""
    if rec is None:
        return "none"
    key = str(rec.get("key") or "")
    src = key.split(":", 1)[0] if ":" in key else ""
    if src in INDEX_TEXT_SOURCES:
        return "index:" + key
    for lk in library_keys(rec):
        if library_text(lk):
            return f"work/library/{lk}/text.txt"
    return "none"


def record_for_link(link: str) -> Any:
    """The corpus record behind a candidate's link (older TSVs have no record); None when the corpus has none.
    Links are matched by any id of a record (a journal DOI link finds the record stored under its arXiv id, #611);
    a DOI the corpus lacks becomes a bare `doi:` record, so the fetch can still try its open copy."""
    if not link:
        return None
    if link.startswith("arXiv:"):  # the library key follows from the id alone
        return {"key": link, "ids": {"arxiv": link[6:]}}
    _index()
    r = _LINK_RECS.get(link)
    if r is not None:
        return r
    if link.startswith(("https://doi.org/", "http://doi.org/")):
        doi = _norm("doi", link.split("doi.org/", 1)[1])
        hit = _ID_RECS.get(("doi", doi))
        if hit:
            return hit[0]
        from principia import id_aliases

        for k in id_aliases.keys_for("doi", doi, direct=False):
            if _ID_RECS.get(("key", k)):
                return _ID_RECS[("key", k)][0]
        return {"key": "doi:" + doi, "ids": {"doi": doi}}
    if ":" in link and not link.startswith("http"):
        return {"key": link}  # unified id such as pa:... or reservoir:...
    return None


def record_for_citation(cite: str) -> Any:
    """The corpus record whose citation starts with `cite` (the TSV keeps 140 characters), else None. Rows written
    before the text columns existed have a second paper but no second link (#611)."""
    if not cite:
        return None
    _index()
    hit = _CITE_RECS.get(cite[:140])
    if hit is not None:
        return hit
    m = _UNIFIED_CITE.match(cite)
    return _unified_by_title(m.group(1), m.group(2)) if m else None


_UNIFIED_CITE = re.compile(
    r"^\[(\w+) [^\]]*\] (.+)$"
)  # corpus.unified_prior's citation of a non-paper hit


def _unified_by_title(source: str, title: str) -> dict[str, Any] | None:
    """{key: <unified id>} of the one unified-index record of `source` whose title starts with `title`, else None."""
    import sqlite3

    from principia import unified

    try:
        if not unified.available():
            return None
        con = sqlite3.connect(f"file:{unified.db_path()}?mode=ro", uri=True)
        try:
            ids = con.execute(
                "SELECT id FROM records WHERE source = ? AND substr(title, 1, ?) = ? LIMIT 2",
                (source, len(title), title),
            ).fetchall()
        finally:
            con.close()
    except sqlite3.Error:
        return None
    return {"key": ids[0][0]} if len(ids) == 1 else None


def locate_link(link: str) -> str:
    return locate(record_for_link(link))


def split_notes(cell: str) -> list[str]:
    return [x for x in re.split(r"[ ,;]+", cell or "") if x]


def missing_from(rows: Iterable[dict[str, str]]) -> list[dict[str, Any]]:
    """Papers (best or second of a candidate row) with no full text -> [{link, citation, notes}], most-cited-by-notes first."""
    out: dict[str, dict[str, Any]] = {}
    for r in rows:
        for lnk, cite, txt in (
            (r.get("link", ""), r.get("best_paper", ""), r.get("text1", "")),
            (r.get("second_link", ""), r.get("second_paper", ""), r.get("text2", "")),
        ):
            if lnk and txt == "none":
                e = out.setdefault(lnk, {"link": lnk, "citation": cite, "notes": []})
                if r.get("note") and r["note"] not in e["notes"]:
                    e["notes"].append(r["note"])
    return sorted(out.values(), key=lambda e: (-len(e["notes"]), e["link"]))


def arxiv_alias(rec: Any) -> str:
    """An arXiv id of the same work, offline: the record's own, an id-aliases.tsv row, or a twin record's (#611)."""
    own = _norm("arxiv", str((rec.get("ids") or {}).get("arxiv") or ""))
    if own:
        return own
    for s, v in _aliases_of(str(rec.get("key") or "")):
        if s == "arxiv":
            return v
    for t in twins(rec):
        a = _norm("arxiv", str((t.get("ids") or {}).get("arxiv") or ""))
        if a:
            return a
    return ""


def arxiv_of_doi(doi: str) -> str:
    """An arXiv id OpenAlex links to a DOI (its `ids.arxiv` or an arxiv.org location), or ''. One paced call;
    only when exactly one arXiv id comes back (never guess between works)."""
    import urllib.parse

    from principia import id_aliases, lit

    lit.PACE.setdefault("openalex-oa", 1.0)
    try:
        w = lit.fetch_json(
            "https://api.openalex.org/works/doi:"
            + urllib.parse.quote(_norm("doi", doi), safe="/")
            + "?select=id,doi,ids,locations",
            pace="openalex-oa",
        )
    except Exception:  # noqa: BLE001 (404 or network: no alias)
        return ""
    found = {v for s, v in id_aliases.work_ids(w) if s == "arxiv"}
    return _norm("arxiv", found.pop()) if len(found) == 1 else ""


def fetch_target(rec: Any) -> tuple[str, str, dict[str, Any]] | None:
    """(library key, source, papers.tsv-like row) for a corpus paper that may have an open PDF, else None.
    A record without an arXiv id that aliases to one (twin record, id-aliases.tsv) is fetched from arXiv."""
    from principia import corpus, figshare

    if rec is None:
        return None
    key = str(rec.get("key") or "")
    if ":" in key and key.split(":", 1)[0] in (
        "reservoir",
        "ccc",
        "palomar",
        "lts",
        "rst",
        "parts",
        *INDEX_TEXT_SOURCES,
    ):
        return None
    ids = rec.get("ids") or {}
    doi = _norm("doi", str(ids.get("doi") or ""))
    arxiv = arxiv_alias(rec)
    row = dict(
        key=key,
        arxiv=arxiv,
        doi=doi,
        zenodo="",
        citation=rec.get("citation") or "",
    )
    if arxiv:
        src = "arxiv"
        # an alias: the arXiv folder is the work's canonical home
        if not ids.get("arxiv"):
            return "arxiv-" + arxiv.replace("/", "_"), src, row
    elif doi.startswith("10.4064/"):
        src = "impan"
    elif figshare.is_figshare(doi):
        src = "figshare"
    elif doi.startswith("10.5281/zenodo."):
        src, row["zenodo"] = "zenodo", doi
    elif key.startswith("W") or key.startswith("doi:"):
        src = "oa"  # OpenAlex answers works/<W id> and works/doi:<doi>
    else:
        return None
    return corpus.lib_key(rec), src, row


def is_paper_link(link: str) -> bool:
    """A paper's link is a URL or an arXiv id; other records (atlas:..., reservoir:...) carry a unified-index id."""
    return link.startswith(("http://", "https://", "arXiv:"))


def need_lines(missing: list[dict[str, Any]], shown: int = 15) -> list[str]:
    """The sweep's printed list: papers to get by hand, then the records that are no paper on one line."""
    out = [
        f"  need: {it['link']} | {str(it['citation'])[:70]} | {it.get('status', '')} | {' '.join(it['notes'][:4])}"
        for it in missing
        if is_paper_link(it["link"])
    ][:shown]
    other = [it["link"] for it in missing if not is_paper_link(it["link"])]
    if other:
        more = f" (+{len(other) - 8} more)" if len(other) > 8 else ""
        out.append(f"  not papers (no file to fetch): {', '.join(other[:8])}{more}")
    return out


def fetch_missing(
    items: list[dict[str, Any]],
    fetch_one: Callable[[str, str, dict[str, Any]], tuple[bool, str]] | None = None,
    limit: int = 30,
    dry_run: bool = False,
    resolve: Callable[[str], Any] = record_for_link,
    arxiv_of: Callable[[str], str] | None = arxiv_of_doi,
) -> list[dict[str, Any]]:
    """Try the polite automated fetch for each paper without text (at most `limit` per run); set item['status'] to
    fetched | scan | unreachable | no-open-pdf | no-route | non-paper | planned and item['detail']. -> the items.
    A DOI with no offline arXiv alias is asked of OpenAlex once (`arxiv_of`, None skips it): an arXiv copy wins."""
    from principia import corpus

    one = fetch_one or corpus.fetch_paper
    tried = 0
    for it in items:
        tgt = fetch_target(resolve(it["link"]))
        if tgt is None:
            it.update(
                status="no-route" if is_paper_link(it["link"]) else "non-paper",
                detail="no open-access route for this record: find the text by hand",
            )
            continue
        lk, src, row = tgt
        if library_text(lk):
            it.update(status="fetched", detail=f"already at work/library/{lk}/text.txt")
            continue
        if dry_run:
            it.update(
                status="planned", detail=f"would fetch [{src}] into work/library/{lk}"
            )
            continue
        if tried >= limit:
            it.update(
                status="unreachable",
                detail=f"over this run's limit of {limit}; run again",
            )
            continue
        tried += 1
        if src == "oa" and row.get("doi") and arxiv_of:
            ax = arxiv_of(row["doi"])
            if ax:
                lk, src, row = (
                    "arxiv-" + ax.replace("/", "_"),
                    "arxiv",
                    {**row, "arxiv": ax},
                )
                if library_text(lk):
                    it.update(
                        status="fetched",
                        detail=f"already at work/library/{lk}/text.txt (arXiv alias)",
                    )
                    continue
        ok, msg = one(lk, src, row)
        if ok and library_text(lk):
            it.update(status="fetched", detail=f"work/library/{lk}/text.txt")
        elif ok:
            it.update(
                status="scan",
                detail=f"work/library/{lk}: PDF fetched, no extractable text (`./p lib ocr {lk}`)",
            )
        else:
            it.update(
                status="no-open-pdf" if "no open pdf" in msg else "unreachable",
                detail=msg,
            )
    return items


def write_fetch_list(items: list[dict[str, Any]], path: Path | None = None) -> Path:
    """The user's list: every paper still without text, with its link, status and the notes it was matched to."""
    p = path or fetch_list_path()
    with open(p, "w", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(FETCH_COLS)
        for it in items:
            if it.get("status") == "fetched":
                continue
            w.writerow(
                [
                    it["link"],
                    str(it["citation"])[:160],
                    it.get("status", ""),
                    " ".join(it["notes"]),
                    str(it.get("detail", ""))[:160],
                ]
            )
    return p


def fill_text_columns(rows: list[dict[str, Any]]) -> None:
    """Rows from an older TSV (no text columns): resolve both papers from their links."""
    for r in rows:
        r.setdefault("text1", locate_link(r.get("link", "")))
        r.setdefault(
            "text2",
            locate_link(r.get("second_link", "")) if r.get("second_link") else "none",
        )


def read_tsv(path: str | Path) -> list[dict[str, str]]:
    with open(path, newline="") as f:
        return [
            {k: (v or "") for k, v in r.items() if k}
            for r in csv.DictReader(f, delimiter="\t")
        ]


def write_tsv(path: str | Path, rows: list[dict[str, str]]) -> None:
    from principia.prior_sweep import COLS

    clean = lambda v: str(v).replace("\t", " ").replace("\n", " ")  # noqa: E731
    tmp = Path(str(path) + ".tmp")
    with open(tmp, "w") as f:
        f.write("\t".join(COLS) + "\n")
        for r in rows:
            f.write("\t".join(clean(r.get(c, "")) for c in COLS) + "\n")
    tmp.replace(path)


def fulltext_pass(
    tsv_path: str | Path,
    fetch: bool = True,
    dry_run: bool = False,
    limit: int = 30,
    fetch_one: Callable[[str, str, dict[str, Any]], tuple[bool, str]] | None = None,
    resolve: Callable[[str], Any] = record_for_link,
    arxiv_of: Callable[[str], str] | None = arxiv_of_doi,
) -> dict[str, Any]:
    """Fill the text columns of a candidates TSV (also an older one), fetch what the open-access route can get, re-resolve,
    rewrite the TSV and the fetch list. -> {rows, missing: [items still without text], fetched: n}."""
    from principia import corpus

    rows = read_tsv(tsv_path)
    for r in rows:  # older TSVs: derive the second link from the corpus by citation (#611), re-look-up every 'none'
        if r.get("second_paper") and not r.get("second_link"):
            rec = record_for_citation(r["second_paper"])
            if rec is not None:
                r["second_link"] = corpus.link(rec)
        if r.get("text1") in ("", "none", None):
            r["text1"] = locate_link(r.get("link", ""))
        if r.get("text2") in ("", "none", None):
            r["text2"] = (
                locate_link(r["second_link"]) if r.get("second_link") else "none"
            )
    items = missing_from(rows)
    if fetch and items:
        fetch_missing(items, fetch_one, limit, dry_run, resolve, arxiv_of)
    n_fetched = sum(1 for it in items if it.get("status") == "fetched")
    if n_fetched:
        for r in rows:
            for col, lk in (("text1", "link"), ("text2", "second_link")):
                if r.get(col) == "none" and r.get(lk):
                    r[col] = locate_link(r[lk])
    left = [it for it in items if it.get("status") != "fetched"]
    if not dry_run:
        write_tsv(tsv_path, rows)
        write_fetch_list(items)
    return {
        "rows": rows,
        "missing": left,
        "fetched": n_fetched,
        "total_missing": len(items),
    }

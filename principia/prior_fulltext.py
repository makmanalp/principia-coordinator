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


def locate(rec: Any) -> str:
    """Where the full text of a matched record is: 'work/library/<key>/text.txt', 'index:<key>' or 'none'."""
    from principia import corpus

    if rec is None:
        return "none"
    key = str(rec.get("key") or "")
    src = key.split(":", 1)[0] if ":" in key else ""
    if src in INDEX_TEXT_SOURCES:
        return "index:" + key
    lk = corpus.lib_key(rec)
    return f"work/library/{lk}/text.txt" if library_text(lk) else "none"


_LINK_RECS: dict[str, dict[str, Any]] = {}


def record_for_link(link: str) -> Any:
    """The corpus record behind a candidate's link (older TSVs have no record); None when the corpus has none."""
    from principia import corpus

    if not link:
        return None
    if link.startswith("arXiv:"):  # the library key follows from the id alone
        return {"key": link, "ids": {"arxiv": link[6:]}}
    if not _LINK_RECS:
        try:
            for r in corpus.load().recs:
                _LINK_RECS.setdefault(corpus.link(r), r)
        except Exception:  # noqa: BLE001 (no index: every lookup stays unknown)
            _LINK_RECS["\0"] = {}
    r = _LINK_RECS.get(link)
    if r is None and ":" in link and not link.startswith("http"):
        return {"key": link}  # unified id such as pa:... or reservoir:...
    return r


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


def fetch_target(rec: Any) -> tuple[str, str, dict[str, Any]] | None:
    """(library key, source, papers.tsv-like row) for a corpus paper that may have an open PDF, else None."""
    from principia import corpus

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
    row = dict(
        key=key,
        arxiv=ids.get("arxiv") or "",
        doi=ids.get("doi") or "",
        zenodo="",
        citation=rec.get("citation") or "",
    )
    if ids.get("arxiv"):
        src = "arxiv"
    elif (ids.get("doi") or "").lower().startswith("10.4064/"):
        src = "impan"
    elif (ids.get("doi") or "").lower().startswith("10.5281/zenodo."):
        src, row["zenodo"] = "zenodo", ids["doi"]
    elif key.startswith("W"):
        src = "oa"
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
) -> list[dict[str, Any]]:
    """Try the polite automated fetch for each paper without text (at most `limit` per run); set item['status'] to
    fetched | scan | unreachable | no-open-pdf | no-route | non-paper | planned and item['detail']. -> the items."""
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
) -> dict[str, Any]:
    """Fill the text columns of a candidates TSV (also an older one), fetch what the open-access route can get, re-resolve,
    rewrite the TSV and the fetch list. -> {rows, missing: [items still without text], fetched: n}."""
    rows = read_tsv(tsv_path)
    for r in rows:  # older TSVs: derive the second link from the corpus when possible
        r["text1"] = r.get("text1") or locate_link(r.get("link", ""))
        r["text2"] = r.get("text2") or (
            locate_link(r["second_link"]) if r.get("second_link") else "none"
        )
    items = missing_from(rows)
    if fetch and items:
        fetch_missing(items, fetch_one, limit, dry_run, resolve)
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

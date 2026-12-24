"""Zenodo concept/version DOIs and cross-language twins, as links for the works linker (#401, #394).

Zenodo gives every deposit a version DOI and a concept DOI (`conceptdoi`) that always means "all versions". Both turn up in the
corpus as separate records, so one paper is listed twice. This module asks the public Zenodo API (generic User-Agent, 25 ids a
call) and writes `work/lit/zenodo-links.tsv`, which `works.link` reads:

  version      A B   concept DOI and a version DOI (or two versions) of one deposit   -> merged (strong id)
  identical    A B   an explicit related identifier isIdenticalTo / isVariantFormOf / isOriginalFormOf -> merged
  translation_of A B related identifier isTranslationOf, or (note "heuristic") same authors + same day + the abstracts
                     share distinctive numbers but hardly any words (two languages) -> NEVER merged; a `translation` row in the works queue and a link only

Pure parsing and deriving are separate from the network fetch, so tests feed records in directly.
"""

from __future__ import annotations

import html
import re
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import Any

from principia import pacer

API = "https://zenodo.org/api/records"
BATCH = 25  # anonymous page-size limit
PACE = pacer.USERS["zenodo_links"][1]
MERGE_KINDS = ("version", "identical")
LINK_KINDS = ("translation_of",)
HEADER = "# kind\ta\tb\twhy"
IDENTICAL_REL = {"isidenticalto", "isvariantformof", "isoriginalformof"}
TRANSLATION_REL = {"istranslationof", "hastranslation"}
_ZEN = re.compile(r"10\.5281/zenodo\.(\d+)", re.I)
_NUM = re.compile(r"\d+(?:[.,]\d+)*")
_TAG = re.compile(r"<[^>]+>")

Link = tuple[str, str, str, str]  # kind, doi a, doi b, why


def zenodo_id(doi: str) -> str | None:
    m = _ZEN.search(doi or "")
    return m.group(1) if m else None


def _doi(n: str | int) -> str:
    return f"10.5281/zenodo.{n}"


def _pair(a: str, b: str) -> tuple[str, str]:
    a, b = a.lower(), b.lower()
    return (a, b) if a <= b else (b, a)


def distinctive_numbers(text: str) -> set[str]:
    """Numbers that survive translation: decimals (comma or point, normalised) and integers of 4+ digits."""
    t = _TAG.sub(" ", html.unescape(text or ""))
    out = set()
    for tok in _NUM.findall(t):
        tok = tok.replace(",", ".")
        if "." in tok or len(tok) >= 4:
            out.add(tok)
    return out


_WORD = re.compile(r"[^\W\d_]{4,}")


def word_overlap(a: str, b: str) -> float:
    """Jaccard of the 4+ letter words of two texts; near 0 for two languages, high for two papers in one language."""
    wa = set(_WORD.findall(_TAG.sub(" ", html.unescape(a)).lower()))
    wb = set(_WORD.findall(_TAG.sub(" ", html.unescape(b)).lower()))
    return len(wa & wb) / len(wa | wb) if wa and wb else 1.0


def _surnames(rec: dict[str, Any]) -> frozenset[str]:
    names = (
        (c.get("name") or "") for c in (rec.get("metadata") or {}).get("creators", [])
    )
    return frozenset(n.split(",")[0].strip().lower() for n in names if n.strip())


def derive(
    records: Iterable[dict[str, Any]], known: set[str] | None = None
) -> list[Link]:
    """Zenodo API records -> sorted, de-duplicated links. `known` (lowercase DOIs the corpus carries) keeps only links whose
    two ends are both in the corpus, so the file stays small; None keeps all."""
    out: dict[tuple[str, str, str], str] = {}
    recs = [r for r in records if r.get("doi")]

    def add(kind: str, a: str, b: str, why: str) -> None:
        a, b = _pair(a, b)
        if a == b or (known is not None and not (a in known and b in known)):
            return
        out.setdefault((kind, a, b), why)

    for r in recs:
        doi, concept = r["doi"], r.get("conceptdoi")
        if concept and concept.lower() != doi.lower():
            add("version", concept, doi, "zenodo conceptdoi")
        for rel in (r.get("metadata") or {}).get("related_identifiers", []):
            ident, kind = (
                rel.get("identifier") or "",
                (rel.get("relation") or "").lower(),
            )
            tid = zenodo_id(ident)
            if not tid:
                continue
            if kind in IDENTICAL_REL:
                add(
                    "identical",
                    doi,
                    _doi(tid),
                    f"related identifier {rel.get('relation')}",
                )
            elif kind in TRANSLATION_REL:
                add(
                    "translation_of",
                    doi,
                    _doi(tid),
                    f"related identifier {rel.get('relation')}",
                )
    # heuristic twins: same author surnames, same publication date, different concept, shared distinctive numbers
    by_key: dict[tuple[frozenset[str], str], list[dict[str, Any]]] = {}
    for r in recs:
        date = (r.get("metadata") or {}).get("publication_date") or ""
        if date and _surnames(r):
            by_key.setdefault((_surnames(r), date), []).append(r)
    for grp in by_key.values():
        for i, a in enumerate(grp):
            for b in grp[i + 1 :]:
                if (a.get("conceptdoi") or a["doi"]) == (
                    b.get("conceptdoi") or b["doi"]
                ):
                    continue
                na = distinctive_numbers(
                    (a.get("metadata") or {}).get("description", "")
                )
                nb = distinctive_numbers(
                    (b.get("metadata") or {}).get("description", "")
                )
                both = na & nb
                da, db = (
                    (a.get("metadata") or {}).get("description", ""),
                    (b.get("metadata") or {}).get("description", ""),
                )
                # two languages share numbers but hardly any words; two English papers of one series share both
                if (
                    len(both) >= 3
                    and len(both) / len(na | nb) >= 0.6
                    and word_overlap(da, db) < 0.25
                ):
                    add(
                        "translation_of",
                        a["doi"],
                        b["doi"],
                        f"heuristic: same authors and day, {len(both)} shared numbers",
                    )
    return sorted((k, a, b, why) for (k, a, b), why in out.items())


def write_links(path: Path, links: Iterable[Link]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        "\n".join([HEADER] + ["\t".join(x) for x in links]) + "\n", encoding="utf-8"
    )


def read_links(path: Path) -> list[Link]:
    if not path.exists():
        return []
    out: list[Link] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        p = line.split("\t")
        if line.startswith("#") or len(p) < 3:
            continue
        out.append((p[0], p[1].lower(), p[2].lower(), p[3] if len(p) > 3 else ""))
    return out


def fetch_batch(
    ids: list[str],
    field: str = "recid",
    get: Callable[[str], dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    """Records for up to 25 ids (`recid` = those records, `conceptrecid` = every version of those concepts)."""
    import urllib.parse

    from principia import http

    getter = get or http.get_json
    q = urllib.parse.urlencode({"q": f"{field}:({' OR '.join(ids)})", "size": BATCH})
    return list(getter(f"{API}?{q}").get("hits", {}).get("hits", []))


def fetch_all(
    ids: list[str],
    get: Callable[[str], dict[str, Any]] | None = None,
    sleep: float = PACE,
) -> list[dict[str, Any]]:
    """Version records and, for ids that were concepts, all their versions. Paced; ids sorted for a stable run."""
    seen: dict[str, dict[str, Any]] = {}
    ids = sorted(set(ids))
    for i in range(0, len(ids), BATCH):
        chunk = ids[i : i + BATCH]
        for field in ("recid", "conceptrecid"):
            def batch(
                chunk: list[str] = chunk, field: str = field
            ) -> list[dict[str, Any]]:
                return fetch_batch(chunk, field, get)

            for r in pacer.paced("zenodo_links", batch, gap=sleep) if sleep else batch():
                seen[str(r.get("id"))] = r
    return list(seen.values())

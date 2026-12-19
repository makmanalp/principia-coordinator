"""erdosproblems.ai (github.com/plasma-ai/erdos): Collatz-relevant library cards, problem pages and claim pages as unified-index records.

The site is a git repo of markdown. Writing under wiki/, library/ and docs/ is CC-BY-4.0, code Apache-2.0 (README "License"), so
these records may be exported with attribution (docs/DATASET.md). We read markdown only (raw.githubusercontent.com GETs, no
clone, no LFS, never the PDFs); the repo's code is data and is never run.

Walk: seed problem pages (E1135 is the Collatz one; E1134 is the 2x+1/3x+1/6x+1 set, Lagarias 2016) -> their `claims/` pages ->
the library cards they link ("Linked library material", "Bears on") plus EXTRA_LIBRARY (cards found by repo code search for
"Collatz"). One request per file, 0.3 s apart. The store is one JSON file in the local lit cache.
"""

import json
import os
import re
import time
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

RAW = "https://raw.githubusercontent.com/plasma-ai/erdos/HEAD/"
SITE = "https://erdosproblems.ai/wiki/"
LABEL = "erdosproblems.ai (plasma-ai/erdos), CC-BY-4.0"
TEXT_MAX = 12000
SEED_PROBLEMS = (
    "wiki/problems/number_theory/E1135",
    "wiki/problems/integer_sequences/E1134",
)
EXTRA_LIBRARY = (
    "neklyudov_2021_functional_analysis_collatz",
    "barina_2025_improved_verification_limit_convergence_collatz",
    "knight_2026_high_cycles",
    "garcia_tal_1999_official",
    "tao_2019_almost_all_orbits",
    "hercher_2023_no_mcycles_91",
    "lagarias_2010_problem_overview",
    "chamberland_2003_update_survey",
    "bernstein_1994_noniterative_2adic",
    "barina_2020_convergence_verification",
    "lagarias_2003_annotated_bibliography_1",
    "lagarias_2006_annotated_bibliography_2",
    "lagarias_1985_3x1_problem_generalizations",
    "simons_de_weger_2010_mcycles_bounds",
    "halbeisen_hungerbuhler_1997_optimal_rational_cycle_bounds",
    "applegate_lagarias_1995_density_bounds_1",
    "lagarias_2016_erdos_klarner_3x1_problem",
    "guy_2004_unsolved_problems_number_theory",
    "terras_1976_stopping_time_problem",
)
LIB_SUBJECT = "number_theory"

GetText = Callable[[str], str | None]
Page = dict[str, Any]


def _lit() -> Any:
    from principia import lit

    return lit


def store_path() -> Path:
    return _lit().CACHE / "erd" / "collatz.json"


def get_text(path: str) -> str | None:
    """Raw markdown of one repo file, or None on 404."""
    import urllib.error

    try:
        return (
            _lit()
            .fetch(
                RAW + path,
                pace="raw.githubusercontent.com",
                headers={"Accept": "text/plain"},
                timeout=40,
            )
            .decode("utf-8", "replace")
        )
    except urllib.error.HTTPError as e:
        if e.code == 404:
            return None
        raise


# ------------------------------------------------------------------ front matter
def _scalar(v: str) -> Any:
    v = v.strip()
    if v in ("null", "~", ""):
        return None
    if len(v) > 1 and v[0] == v[-1] and v[0] in "'\"":
        return v[1:-1]
    return v


def parse_page(md: str) -> tuple[dict[str, Any], str]:
    """(front matter, body). A small YAML subset: `key: scalar`, `key: |` blocks, `- scalar` lists and `- key: v` dict lists."""
    m = re.match(r"---\n(.*?)\n---\n?(.*)\Z", md, re.S)
    if not m:
        return {}, md
    fm: dict[str, Any] = {}
    key: str | None = None
    block: list[str] | None = None
    for line in m.group(1).split("\n"):
        if block is not None and (line.startswith("  ") or not line.strip()):
            block.append(line.strip())
            continue
        if block is not None and key:
            fm[key] = " ".join(x for x in block if x)
            block = None
        if re.match(r"\s*- ", line) and key:
            item = line.strip()[2:]
            lst = fm.setdefault(key, [])
            if not isinstance(lst, list):
                lst = fm[key] = []
            kv = re.match(r"(\w+):\s*(.*)\Z", item)
            if kv:
                lst.append({kv.group(1): _scalar(kv.group(2))})
            else:
                lst.append(_scalar(item))
        elif (
            re.match(r"\s{2,}\w+:", line)
            and key
            and isinstance(fm.get(key), list)
            and fm[key]
            and isinstance(fm[key][-1], dict)
        ):
            k2, _, v2 = line.strip().partition(":")
            fm[key][-1][k2] = _scalar(v2)
        else:
            kv = re.match(r"(\w+):\s*(.*)\Z", line)
            if kv:
                key = kv.group(1)
                if kv.group(2).strip() == "|":
                    block = []
                elif kv.group(2).strip() == "":
                    fm[key] = []
                else:
                    fm[key] = _scalar(kv.group(2))
    if block is not None and key:
        fm[key] = " ".join(x for x in block if x)
    return fm, m.group(2)


def card_links(body: str) -> list[str]:
    """Library card paths a page links by [[../library/<subject>/<card>/_index|...]] (cards only, de-duplicated, in order)."""
    out: list[str] = []
    for m in re.finditer(r"\[\[(?:\.\./)*(library/[a-z_]+/[a-z0-9_]+)/_index", body):
        if m.group(1) not in out:
            out.append(m.group(1))
    return out


def citation_paragraph(body: str) -> str:
    """The first prose paragraph after the `***` rule: the card's citation line (its own DOI / arXiv id live here)."""
    after = body.split("\n***\n", 1)[-1]
    for para in re.split(r"\n\s*\n", after):
        p = para.strip()
        if p and not p.startswith(("[[", "#")):
            return p
    return ""


def own_ids(body: str) -> dict[str, str]:
    """{'doi': ..., 'arxiv': ...}: the first of each in the citation paragraph, normalised."""
    from principia.litkit import idents

    para = citation_paragraph(body)
    found = idents.find_all(para, ("doi", "arxiv"))
    out = {k: v[0] for k, v in found.items() if v}
    if (
        "doi" not in out
    ):  # a DOI only inside a URL (".../get/doi/10.4064/aa-30-3-241-252")
        m = re.search(r"doi(?:\.org)?/(10\.\d{4,9}/[^\s,;)\]]+)", body)
        d = idents.norm_doi(m.group(1)) if m else None
        if d:
            out["doi"] = d
    return out


# ------------------------------------------------------------------ sync
def load() -> dict[str, Any]:
    try:
        d = json.loads(store_path().read_text())
        if isinstance(d.get("pages"), dict):
            return d
    except (OSError, ValueError, AttributeError):
        pass
    return {"t": 0, "pages": {}}


def save(d: dict[str, Any]) -> None:
    p = store_path()
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = str(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(d, f)
    os.replace(tmp, p)


def _kind_of(path: str) -> str:
    if "/claims/" in path:
        return "claim"
    if path.startswith("wiki/problems/"):
        return "problem"
    return "library"


def _keep(path: str, md: str, now: float) -> Page:
    fm, body = parse_page(md)
    ids = own_ids(body) if _kind_of(path) == "library" else {}
    return {
        "path": path,
        "kind": _kind_of(path),
        "front": fm,
        "body": body[:TEXT_MAX],
        "cards": card_links(body),
        "ids": ids,
        "t": now,
    }


def sync(
    get: GetText = get_text,
    say: Callable[[str], None] = lambda m: None,
    now: float | None = None,
) -> dict[str, Any]:
    """Fetch seed problem pages, their claims and linked/extra library cards. Returns {total, new, changed, calls}."""
    t = now if now is not None else time.time()
    d = load()
    have: dict[str, Page] = d["pages"]
    new: list[str] = []
    changed: list[str] = []
    calls = 0
    todo: list[str] = []
    for prob in SEED_PROBLEMS:
        todo.append(prob + "/_index.md")
    seen: set[str] = set()
    while todo:
        path = todo.pop(0)
        if path in seen:
            continue
        seen.add(path)
        md = get(path)
        calls += 1
        if md is None:
            say(f"erd: {path}: not found")
            continue
        page = _keep(path, md, t)
        old = have.get(path)
        if old is None:
            new.append(path)
        elif (old.get("front"), old.get("body")) != (page["front"], page["body"]):
            changed.append(path)
        have[path] = page
        say(f"erd: {path}")
        if page["kind"] == "problem":
            todo.append(path.rsplit("/", 1)[0] + "/claims/_index.md")
            todo += [c + "/_index.md" for c in page["cards"]]
        elif path.endswith("/claims/_index.md"):
            base = path.rsplit("/", 1)[0]
            todo += [
                f"{base}/{m}.md"
                for m in re.findall(
                    r"\[\[[^\]|]*/claims/(\d{4}_\d\d_\d\d_[a-z0-9_]+)\|", page["body"]
                )
            ]
    for slug in EXTRA_LIBRARY:
        p = f"library/{LIB_SUBJECT}/{slug}/_index.md"
        if p not in seen:
            todo.append(p)
    while todo:
        path = todo.pop(0)
        if path in seen:
            continue
        seen.add(path)
        md = get(path)
        calls += 1
        if md is None:
            continue
        page = _keep(path, md, t)
        if path not in have:
            new.append(path)
        elif (have[path].get("front"), have[path].get("body")) != (
            page["front"],
            page["body"],
        ):
            changed.append(path)
        have[path] = page
        say(f"erd: {path}")
    if not have:
        raise ValueError("erd: nothing fetched; keeping the old store")
    d["t"] = t
    save(d)
    return {"total": len(have), "new": new, "changed": changed, "calls": calls}


def describe(res: dict[str, Any]) -> str:
    return (
        f"{res['total']} pages; {len(res['new'])} new, {len(res['changed'])} changed"
        + (
            ": "
            + ", ".join(p.split("/")[-2] for p in (res["new"] + res["changed"])[:6])
            if res["new"] or res["changed"]
            else ""
        )
    )


# ------------------------------------------------------------------ records
def _slug(path: str) -> str:
    return path.removesuffix("/_index.md").removesuffix(".md")


def _title(page: Page) -> str:
    fm = page["front"]
    if fm.get("title"):
        return str(fm["title"])
    name = str(fm.get("name") or _slug(page["path"]))
    return name.rsplit("/", 1)[-1].replace("_", " ")


def _lib_title(page: Page) -> str:
    """Library cards carry no title: take the italicised work title from the citation line, else the folder name."""
    m = re.search(r"\*([^*]{8,200})\*", citation_paragraph(page["body"]))
    return " ".join(m.group(1).split()) if m else _title(page)


def _year_of(slug: str) -> str | None:
    m = re.search(r"(?:^|_)((?:19|20)\d\d)(?:_|$)", slug.rsplit("/", 1)[-1])
    return m.group(1) if m else None


def records() -> Iterator[dict[str, Any]]:
    """Unified-index records: library cards (work/paper), problem pages (statement/problem), claims (statement/remark)."""
    from principia.litsrc.base import record

    pages = load()["pages"]
    for path in sorted(pages):
        page = pages[path]
        fm = page["front"]
        slug = _slug(path)
        nid = slug.removeprefix("wiki/problems/") if page["kind"] != "library" else slug
        url = SITE + (slug.removeprefix("wiki/") if page["kind"] != "library" else slug)
        updated = str(fm.get("updated") or "")[:10] or None
        if page["kind"] == "library":
            ids = own_ids(page["body"])
            links = [("same_as", f"{s}:{v}") for s, v in ids.items()]
            links += [
                ("bears_on", f"erd:{p}")
                for p in re.findall(
                    r"\[\[\.\./wiki/problems/([a-z_]+/E\d+)/_index", page["body"]
                )
            ]
            title = _lib_title(page)
            yield record(
                "erd",
                nid,
                "work",
                "paper",
                trust="unreviewed",
                title=title,
                text=(str(fm.get("desc") or "") + "\n" + page["body"])[:TEXT_MAX],
                url=url,
                date=_year_of(slug),
                updated=updated,
                tags=["erdosproblems.ai", "library"],
                links=links,
                provenance={"label": LABEL, "license": str(fm.get("license") or "")},
                extra={
                    **ids,
                    "year": _year_of(slug),
                    "card_license": fm.get("license"),
                },
            )
        elif page["kind"] == "problem":
            yield record(
                "erd",
                nid,
                "statement",
                "problem",
                trust="curated",
                status=str(fm.get("status") or "n/a"),
                title=f"{_title(page)} (erdosproblems.ai {nid.rsplit('/', 1)[-1]})",
                text=(str(fm.get("desc") or "") + "\n" + page["body"])[:TEXT_MAX],
                url=url,
                updated=updated,
                tags=[str(x) for x in fm.get("tags") or []] + ["erdosproblems.ai"],
                links=[("cites", f"erd:{c}") for c in page["cards"]],
                provenance={"label": LABEL},
                extra={"claim": fm.get("claim")},
            )
        elif page["kind"] == "claim" and not path.endswith("/_index.md"):
            ev = [str(x) for x in fm.get("evidence") or []]
            problem = path.split("/claims/")[0].removeprefix("wiki/problems/")
            yield record(
                "erd",
                nid,
                "statement",
                "remark",
                trust="refereed" if "refereed" in ev else "unreviewed",
                status=str(fm.get("status") or "n/a"),
                title=str(fm.get("title") or _title(page)),
                text=(str(fm.get("desc") or "") + "\n" + page["body"])[:TEXT_MAX],
                url=url,
                date=str(fm.get("published") or "")[:10] or None,
                updated=updated,
                authors=[str(a) for a in fm.get("authors") or []],
                tags=["erdosproblems.ai", "claim"],
                links=[("part_of", f"erd:{problem}")]
                + [
                    ("formalized_by", str(x["url"]))
                    for x in fm.get("links") or []
                    if isinstance(x, dict)
                    and x.get("kind") == "formalization"
                    and x.get("url")
                ],
                provenance={"label": LABEL},
                extra={
                    "claim": fm.get("claim"),
                    "scope": fm.get("scope"),
                    "evidence": ev,
                    "published": fm.get("published"),
                    "submitted": fm.get("submitted"),
                    "problem": problem,
                },
            )


def main(argv: list[str] | None = None) -> int:
    """python -m principia.erdosai sync | status"""
    import argparse

    ap = argparse.ArgumentParser(prog="erdosai", description=main.__doc__)
    ap.add_argument("cmd", choices=["sync", "status"])
    a = ap.parse_args(argv)
    if a.cmd == "sync":
        print("erd: " + describe(sync(say=print)))
    else:
        d = load()
        kinds: dict[str, int] = {}
        for p in d["pages"].values():
            kinds[p["kind"]] = kinds.get(p["kind"], 0) + 1
        print(f"erd: {len(d['pages'])} pages stored {kinds}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

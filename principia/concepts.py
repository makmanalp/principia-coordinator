"""concepts: the small, sourced table of things the outside literature names (design: work/lit-design/IDS-WORKS-CONCEPTS.md, sec. 2.6).

  work/lit/concepts.jsonl   one concept per line (git-tracked, hand-edited): id `concept:<kebab-slug>` (never reused), label,
                            kind, aliases, status (+ status_note, asof, status_src), canonical/lean/exact_match/broader/related/not
                            (CURIEs), sources (required).
  docs/ROSETTA.md           carries the link: a term cell may hold a line `Concept: <slug>[, <slug>]`. The project terms of a
                            concept are therefore read from ROSETTA, never copied into concepts.jsonl.

  load() -> list[Concept]    the file plus ROSETTA's project terms (`project_terms`, `rosetta`: row ids and grades)
  lint() -> list[str]        problems (every row sourced, status rows dated and sourced, every CURIE decodes, every concept link
                             resolves, every ROSETTA tag names a concept); `warnings()` lists Same rows with no concept yet
  match(query) -> list[...]  concepts whose label or alias is a phrase of the query (folded), longest first
  tables(db)                 create and fill concepts / concept_labels / concept_links in a sqlite connection
  public_rows()              the rows of the public export (`concepts` config): no local-only fields

`./p lit concepts [list|show <id|phrase>|lint]`.
"""

import json
import re
import sqlite3
import sys
from pathlib import Path
from typing import Any

from principia import paths, rosetta
from principia.litkit import curie, textfold

Concept = dict[str, Any]

KINDS = (
    "problem",
    "result",
    "notion",
    "object",
    "constant",
    "tool",
    "collection",
    "project-term",
    "disambiguation",
)
STATUSES = ("open", "proved", "refuted", "conjectured", "")
LINK_FIELDS = {  # field -> relation in concept_links
    "canonical": "canonical_work",
    "status_src": "status_src",
    "lean": "formalized_by",
    "constants": "constant",
    "exact_match": "exact_match",
    "broader": "broader",
    "related": "related",
    "not": "not",
}
CONCEPT_REFS = ("broader", "related", "not")
SLUG = re.compile(r"^concept:[a-z0-9]+(-[a-z0-9]+)*$")
PUBLIC_KEYS = (
    "id",
    "label",
    "kind",
    "aliases",
    "status",
    "status_note",
    "asof",
    "value",
    "canonical",
    "lean",
    "constants",
    "exact_match",
    "broader",
    "related",
    "not",
    "status_src",
    "sources",
    "project_terms",
    "rosetta",
)


def concepts_path() -> Path:
    """This checkout's own file, else the data root's (a sparse worktree may lack work/lit)."""
    own = paths.ROOT / "work" / "lit" / "concepts.jsonl"
    return (
        own if own.exists() else paths.data_root() / "work" / "lit" / "concepts.jsonl"
    )


def read(path: Path | str | None = None) -> list[Concept]:
    p = Path(path) if path else concepts_path()
    if not p.exists():
        return []
    return [
        json.loads(line)
        for line in p.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]


def rosetta_terms(
    rows: list[dict[str, Any]] | None = None,
) -> dict[str, list[dict[str, str]]]:
    """concept id -> [{term, row, grade}] from the `Concept:` lines of ROSETTA's rows."""
    if rows is None:
        try:
            rows = rosetta.load()
        except OSError:
            rows = []
    out: dict[str, list[dict[str, str]]] = {}
    for r in rows:
        for c in r.get("concepts") or []:
            out.setdefault("concept:" + c, []).append(
                {"term": r["term"], "row": str(r["id"]), "grade": r["grade"]}
            )
    return out


def load(
    path: Path | str | None = None, rows: list[dict[str, Any]] | None = None
) -> list[Concept]:
    """The concepts, each with `project_terms` (ROSETTA term cells) and `rosetta` (row id + grade) filled in."""
    terms = rosetta_terms(rows)
    cs = read(path)
    for c in cs:
        t = terms.get(c["id"], [])
        if t:
            c["project_terms"] = [x["term"] for x in t]
            c["rosetta"] = [f"{x['row']}:{x['grade']}" for x in t]
    return cs


def lint(
    cs: list[Concept] | None = None, rows: list[dict[str, Any]] | None = None
) -> list[str]:
    """Problems that fail the lint (empty when the table is sound)."""
    if rows is None:
        try:
            rows = rosetta.load()
        except OSError:
            rows = []
    cs = read() if cs is None else cs
    ids = [c.get("id", "") for c in cs]
    bad: list[str] = []
    for i in sorted({i for i in ids if ids.count(i) > 1}):
        bad.append(f"{i}: duplicate id")
    known = set(ids)
    for c in cs:
        cid = c.get("id", "?")
        if not SLUG.match(cid):
            bad.append(f"{cid}: id is not concept:<kebab-slug>")
        if not c.get("label"):
            bad.append(f"{cid}: no label")
        if c.get("kind") not in KINDS:
            bad.append(f"{cid}: kind {c.get('kind')!r} not in {KINDS}")
        if not c.get("sources"):
            bad.append(f"{cid}: no sources")
        if c.get("status") in ("open", "proved", "refuted"):
            if not c.get("status_src"):
                bad.append(f"{cid}: status without status_src")
            if (
                c.get("kind") in ("problem", "result")
                and c.get("asof") is None
                and c.get("status") == "open"
            ):
                bad.append(f"{cid}: open status without asof")
        for f in (
            "sources",
            "status_src",
            "canonical",
            "lean",
            "constants",
            "exact_match",
            "broader",
            "related",
            "not",
        ):
            for t in c.get(f) or []:
                head = t.split(" ", 1)[0]  # a source may carry a note after the CURIE
                if not curie.decode(head):
                    bad.append(f"{cid}.{f}: {t!r} is not a CURIE")
                elif f in CONCEPT_REFS and head not in known:
                    bad.append(f"{cid}.{f}: {head} is not a concept in the file")
        if c.get("kind") == "constant" and not c.get("value"):
            bad.append(f"{cid}: constant without value")
    for r in rows:
        for t in r.get("concepts") or []:
            if "concept:" + t not in known:
                bad.append(
                    f"ROSETTA row {r['id']} ({r['term'][:40]}): Concept: {t} is not in concepts.jsonl"
                )
    return bad


def warnings(rows: list[dict[str, Any]] | None = None) -> list[str]:
    """ROSETTA rows graded Same or Special case that name no concept yet (not a failure)."""
    if rows is None:
        try:
            rows = rosetta.load()
        except OSError:
            rows = []
    return [
        f"row {r['id']}: {r['term'][:60]}"
        for r in rows
        if r["kind"] == "row"
        and r["grade"] in ("Same", "Special case")
        and not r.get("concepts")
    ]


def labels(c: Concept) -> list[tuple[str, str]]:
    """(label, type) pairs of a concept: pref, alt (aliases) and project (ROSETTA terms that are short phrases)."""
    out = [(c["label"], "pref")] + [(a, "alt") for a in c.get("aliases") or []]
    for t in c.get("project_terms") or []:
        t = re.sub(
            r"\s*\([^()]*\)", "", t
        ).strip()  # "merge clock (two-parameter)" -> "merge clock"
        if 4 <= len(t) <= 60:
            out.append((t, "project"))
    return out


def _fold(s: str) -> str:
    return " ".join(textfold.fold(s).split())


def match(
    query: str, cs: list[Concept] | None = None
) -> list[tuple[Concept, str, str]]:
    """Concepts one of whose labels is a whole-word phrase of the query -> [(concept, label, type)], longest label first.
    Short labels (under 4 letters after folding) never match: they are plain words."""
    cs = load() if cs is None else cs
    q = " " + _fold(query) + " "
    hits: list[tuple[Concept, str, str]] = []
    for c in cs:
        for lab, typ in labels(c):
            n = _fold(lab)
            if len(n) >= 4 and f" {n} " in q:
                hits.append((c, lab, typ))
                break
    return sorted(hits, key=lambda h: -len(h[1]))


def tables(db: sqlite3.Connection, cs: list[Concept] | None = None) -> int:
    """Create and fill concepts / concept_labels / concept_links (design section 2.2) -> number of concepts."""
    cs = load() if cs is None else cs
    db.executescript(
        "DROP TABLE IF EXISTS concepts; DROP TABLE IF EXISTS concept_labels; DROP TABLE IF EXISTS concept_links;"
        "CREATE TABLE concepts(concept TEXT PRIMARY KEY, label TEXT, kind TEXT, status TEXT, status_note TEXT,"
        " asof TEXT, value TEXT, summary TEXT);"
        "CREATE TABLE concept_labels(concept TEXT, label TEXT, norm TEXT, type TEXT);"
        "CREATE TABLE concept_links(concept TEXT, rel TEXT, target TEXT, src TEXT);"
    )
    for c in cs:
        db.execute(
            "INSERT INTO concepts VALUES(?,?,?,?,?,?,?,?)",
            (
                c["id"],
                c["label"],
                c["kind"],
                c.get("status"),
                c.get("status_note"),
                c.get("asof"),
                c.get("value"),
                None,
            ),
        )
        for lab, typ in labels(c):
            db.execute(
                "INSERT INTO concept_labels VALUES(?,?,?,?)",
                (c["id"], lab, _fold(lab), typ),
            )
        src = "; ".join(c.get("sources") or [])
        for f, rel in LINK_FIELDS.items():
            for t in c.get(f) or []:
                db.execute(
                    "INSERT INTO concept_links VALUES(?,?,?,?)", (c["id"], rel, t, src)
                )
        for rid in c.get("rosetta") or []:
            db.execute(
                "INSERT INTO concept_links VALUES(?,?,?,?)",
                (
                    c["id"],
                    "project_term",
                    "rosetta:" + rid.split(":")[0],
                    "docs/ROSETTA.md",
                ),
            )
    db.commit()
    return len(cs)


def public_rows(cs: list[Concept] | None = None) -> list[Concept]:
    """Concepts as exported: only PUBLIC_KEYS, sorted by id, empty values dropped."""
    cs = load() if cs is None else cs
    return [
        {k: c[k] for k in PUBLIC_KEYS if c.get(k) not in (None, "", [], {})}
        for c in sorted(cs, key=lambda c: c["id"])
    ]


def fmt(c: Concept) -> str:
    out = [f"{c['id']}   {c['label']}   [{c['kind']}]"]
    if c.get("status"):
        out.append(
            f"  status: {c['status']}"
            + (f" (asof {c['asof']})" if c.get("asof") else "")
            + (f": {c['status_note']}" if c.get("status_note") else "")
        )
    if c.get("aliases"):
        out.append("  aliases: " + "; ".join(c["aliases"]))
    for f in (
        "canonical",
        "lean",
        "constants",
        "exact_match",
        "broader",
        "related",
        "not",
    ):
        if c.get(f):
            out.append(f"  {f}: " + ", ".join(c[f]))
    for t, r in zip(c.get("project_terms") or [], c.get("rosetta") or []):
        out.append(f"  project term: {t[:70]}   (ROSETTA row {r})")
    out.append("  sources: " + "; ".join(c.get("sources") or []))
    return "\n".join(out)


def main(argv: list[str] | None = None) -> int:
    import argparse

    ap = argparse.ArgumentParser(
        prog="principia lit concepts",
        description="the concepts table (work/lit/concepts.jsonl)",
    )
    ap.add_argument("cmd", nargs="?", default="list", choices=["list", "show", "lint"])
    ap.add_argument("what", nargs="*", help="show: a concept id, slug or phrase")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    cs = load()
    if a.cmd == "lint":
        bad = lint(cs)
        warn = warnings()
        print("\n".join(bad) or f"concepts lint: clean ({len(cs)} concepts)")
        if warn:
            print(
                f"{len(warn)} ROSETTA Same/Special case rows name no concept (warning):",
                file=sys.stderr,
            )
        return 1 if bad else 0
    if a.cmd == "show":
        q = " ".join(a.what)
        slug = (
            q if q.startswith("concept:") else "concept:" + q.replace(" ", "-").lower()
        )
        got = [c for c in cs if c["id"] == slug] or [h[0] for h in match(q, cs)]
        if not got:
            print(f"no concept for {q!r}", file=sys.stderr)
            return 1
        print(
            json.dumps(got, ensure_ascii=False, indent=1)
            if a.json
            else "\n\n".join(fmt(c) for c in got)
        )
        return 0
    if a.json:
        print(json.dumps(public_rows(cs), ensure_ascii=False, indent=1))
    else:
        for c in cs:
            print(
                f"{c['id']:<45} {c['kind']:<14} {len(c.get('aliases') or [])} aliases, {len(c.get('project_terms') or [])} project terms"
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())

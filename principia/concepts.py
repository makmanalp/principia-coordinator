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
  public_rows()              the rows of the public export (`concepts` config): no local-only fields, plus one tombstone row per
                             retired id
  card(query)                the small card shown above search results when the query names a concept (`./p lit` prints it, --json
                             carries it as `concepts`); status_line(id) is the one-line status other code quotes
  resolve(id)                follow a retired id to the concept that replaced it (old ids never die)

Id stability: ids are minted once and never reused. Retiring one (merge, split, rename) keeps a tombstone row in
work/lit/concepts-redirects.tsv (`id <TAB> merged_into|replaced_by|retired <TAB> target <TAB> reason <TAB> date`); every id ever
minted is in work/lit/concepts-ids.txt, and the lint refuses a ledger id that is neither live nor tombstoned.
`./p lit concepts retire <id> ...` does both; `./p lit concepts ledger` records new ids.

`./p lit concepts [list|show <id|phrase>|lint]`.
"""

import json
import re
import sqlite3
import sys
from pathlib import Path
from collections.abc import Callable
from typing import Any

from principia import paths, rosetta
from principia.litkit import curie, textfold

Concept = dict[str, Any]
Tombstone = dict[str, str]  # id, relation, target, reason, asof
RELATIONS = ("merged_into", "replaced_by", "retired")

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


def lit_file(name: str) -> Path:
    """work/lit/<name>: this checkout's own copy, else the data root's (a sparse worktree may lack work/lit)."""
    own = paths.ROOT / "work" / "lit" / name
    return own if own.exists() else paths.data_root() / "work" / "lit" / name


def read_tombstones(path: Path | str | None = None) -> list[Tombstone]:
    """The retired ids: [{id, relation, target, reason, asof}] from concepts-redirects.tsv (`#` lines are comments)."""
    p = Path(path) if path else lit_file("concepts-redirects.tsv")
    out: list[Tombstone] = []
    if p.exists():
        for line in p.read_text(encoding="utf-8").splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            c = (line.split("\t") + [""] * 5)[:5]
            out.append(
                {
                    "id": c[0],
                    "relation": c[1],
                    "target": c[2],
                    "reason": c[3],
                    "asof": c[4],
                }
            )
    return out


def read_ledger(path: Path | str | None = None) -> list[str]:
    """Every concept id ever minted (concepts-ids.txt, one per line)."""
    p = Path(path) if path else lit_file("concepts-ids.txt")
    if not p.exists():
        return []
    return [
        x.strip()
        for x in p.read_text(encoding="utf-8").splitlines()
        if x.strip() and not x.startswith("#")
    ]


def resolve(cid: str, tombs: list[Tombstone] | None = None) -> str:
    """Follow merged_into / replaced_by tombstones to the live id ('' for an id retired without a successor; a loop stops).
    A live or unknown id comes back unchanged."""
    tombs = read_tombstones() if tombs is None else tombs
    by = {t["id"]: t for t in tombs}
    seen: set[str] = set()
    while cid in by and cid not in seen:
        seen.add(cid)
        cid = by[cid]["target"]
        if not cid:
            return ""
    return cid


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
    cs: list[Concept] | None = None,
    rows: list[dict[str, Any]] | None = None,
    tombs: list[Tombstone] | None = None,
    ledger: list[str] | None = None,
) -> list[str]:
    """Problems that fail the lint (empty when the table is sound). With no `cs` the tombstone file and the id ledger are
    read too; with explicit `cs` only what is passed is checked (tests)."""
    if cs is None:
        tombs = read_tombstones() if tombs is None else tombs
        ledger = read_ledger() if ledger is None else ledger
    tombs, ledger = tombs or [], ledger or []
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
    retired = {t["id"] for t in tombs}
    bad += tombstone_problems(tombs, known, ledger, set(ids))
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
                elif f in CONCEPT_REFS and head in retired:
                    bad.append(
                        f"{cid}.{f}: {head} is retired, link {resolve(head, tombs) or 'nothing'} instead"
                    )
                elif f in CONCEPT_REFS and head not in known:
                    bad.append(f"{cid}.{f}: {head} is not a concept in the file")
        if c.get("kind") == "constant" and not c.get("value"):
            bad.append(f"{cid}: constant without value")
    for r in rows:
        for t in r.get("concepts") or []:
            if "concept:" + t in retired:
                bad.append(
                    f"ROSETTA row {r['id']} ({r['term'][:40]}): Concept: {t} is retired, tag {resolve('concept:' + t, tombs) or 'nothing'} instead"
                )
            elif "concept:" + t not in known:
                bad.append(
                    f"ROSETTA row {r['id']} ({r['term'][:40]}): Concept: {t} is not in concepts.jsonl"
                )
    return bad


def tombstone_problems(
    tombs: list[Tombstone], live: set[str], ledger: list[str], ids: set[str]
) -> list[str]:
    """Tombstone rows must be well formed, never name a live id, resolve to a live concept without a loop; every id ever
    minted (the ledger) is live or tombstoned."""
    bad: list[str] = []
    seen: set[str] = set()
    for t in tombs:
        i = t["id"]
        if not SLUG.match(i):
            bad.append(f"redirect {i!r}: id is not concept:<kebab-slug>")
        if i in seen:
            bad.append(f"redirect {i}: duplicate tombstone")
        seen.add(i)
        if i in live:
            bad.append(f"redirect {i}: id is live again (ids are never reused)")
        if t["relation"] not in RELATIONS:
            bad.append(f"redirect {i}: relation {t['relation']!r} not in {RELATIONS}")
        if not t["reason"]:
            bad.append(f"redirect {i}: no reason")
        if not re.fullmatch(r"\d{4}-\d\d-\d\d", t["asof"]):
            bad.append(f"redirect {i}: date {t['asof']!r} is not YYYY-MM-DD")
        if t["relation"] == "retired":
            if t["target"]:
                bad.append(f"redirect {i}: retired has no target")
        elif resolve(i, tombs) not in live:
            bad.append(
                f"redirect {i}: {t['relation']} {t['target']!r} does not resolve to a live concept"
            )
    for i in ledger:
        if i not in live and i not in seen:
            bad.append(
                f"{i}: id was minted but is gone with no tombstone (add a row to concepts-redirects.tsv: ./p lit concepts retire)"
            )
    return bad


def ledger_warnings(cs: list[Concept], ledger: list[str]) -> list[str]:
    """Live ids the ledger does not know yet (a warning: `./p lit concepts ledger` records them)."""
    have = set(ledger)
    return [
        f"{c['id']}: not in concepts-ids.txt yet" for c in cs if c["id"] not in have
    ]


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


CARD_MAX = 2  # cards shown for one query
CARD_CANONICAL = 5  # canonical papers listed on a card


def card_matches(query: str, cs: list[Concept]) -> list[tuple[Concept, str, str]]:
    """The matches that earn a card: alias/label hits, and ROSETTA project terms only when they are several words (a lone
    word like "Sparse" is a plain word in a query, not a reference to the concept)."""
    return [
        h
        for h in match(query, cs)
        if h[2] != "project" or len(_fold(h[1]).split()) >= 2
    ][:CARD_MAX]


def card(
    query: str,
    cs: list[Concept] | None = None,
    title_of: Callable[[str], str] | None = None,
) -> list[dict[str, Any]]:
    """Cards for the concepts a query names -> [{id, label, kind, matched, status, status_note, asof, canonical [{id, title?}],
    lean, project_terms, rosetta_rows, not [{id, label}], note, aliases}] (empty values left out). `title_of(curie)` names a
    canonical paper from the local index when it can ('' = unknown). A retired id is never matched (it is no label)."""
    cs = load() if cs is None else cs
    byid = {c["id"]: c for c in cs}
    out: list[dict[str, Any]] = []
    for c, lab, _ in card_matches(query, cs):
        canon = []
        for x in (c.get("canonical") or [])[:CARD_CANONICAL]:
            t = title_of(x) if title_of else ""
            canon.append({"id": x} | ({"title": t} if t else {}))
        row: dict[str, Any] = {
            "id": c["id"],
            "label": c["label"],
            "kind": c["kind"],
            "matched": lab,
            "status": c.get("status"),
            "status_note": c.get("status_note"),
            "asof": c.get("asof"),
            "note": c.get("note"),
            "canonical": canon,
            "lean": c.get("lean"),
            "project_terms": c.get("project_terms"),
            "rosetta_rows": [r.split(":")[0] for r in c.get("rosetta") or []],
            "not": [
                {"id": n, "label": byid[n]["label"]}
                for n in c.get("not") or []
                if n in byid
            ],
        }
        out.append({k: v for k, v in row.items() if v not in (None, "", [], {})})
    return out


def card_lines(cards: list[dict[str, Any]]) -> list[str]:
    """The text form of `card()`: a few lines per concept, printed above the hits."""
    out: list[str] = []
    for c in cards:
        out.append(f"concept: {c['label']}  [{c['kind']}]  {c['id']}")
        if c.get("status"):
            out.append(
                f"  status: {c['status']}"
                + (f" (asof {c['asof']})" if c.get("asof") else "")
                + (f": {c['status_note']}" if c.get("status_note") else "")
            )
        if c.get("note"):
            out.append(f"  note: {c['note']}")
        for n in c.get("not") or []:
            out.append(f"  not: {n['label']} ({n['id']})")
        for x in c.get("canonical") or []:
            out.append(
                "  canonical: "
                + (f"{x['title'][:80]} [{x['id']}]" if x.get("title") else x["id"])
            )
        if c.get("lean"):
            out.append("  lean: " + ", ".join(c["lean"]))
        if c.get("project_terms"):
            out.append(
                "  project terms: "
                + "; ".join(t[:50] for t in c["project_terms"][:4])
                + (
                    f" (ROSETTA row {', '.join(c['rosetta_rows'][:4])})"
                    if c.get("rosetta_rows")
                    else ""
                )
            )
        out.append(f"  more: ./p lit concepts show {c['id']}")
    return out


def status_line(cid: str, cs: list[Concept] | None = None) -> str:
    """One line from a concept's status: `open (no accepted proof; ...; asof 2026-12-17)`; '' when it has none."""
    cs = read() if cs is None else cs
    for c in cs:
        if c["id"] == cid and c.get("status"):
            note = c.get("status_note") or ""
            asof = f"asof {c['asof']}" if c.get("asof") else ""
            inner = "; ".join(x for x in (note, asof) if x)
            return c["status"] + (f" ({inner})" if inner else "")
    return ""


def tables(
    db: sqlite3.Connection,
    cs: list[Concept] | None = None,
    tombs: list[Tombstone] | None = None,
) -> int:
    """Create and fill concepts / concept_labels / concept_links / concept_redirects (design section 2.2) -> number of concepts."""
    cs = load() if cs is None else cs
    tombs = read_tombstones() if tombs is None else tombs
    db.executescript(
        "DROP TABLE IF EXISTS concepts; DROP TABLE IF EXISTS concept_labels; DROP TABLE IF EXISTS concept_links;"
        "DROP TABLE IF EXISTS concept_redirects;"
        "CREATE TABLE concept_redirects(concept TEXT PRIMARY KEY, relation TEXT, target TEXT, reason TEXT, asof TEXT);"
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
    for t in tombs:
        db.execute(
            "INSERT INTO concept_redirects VALUES(?,?,?,?,?)",
            (t["id"], t["relation"], t["target"], t["reason"], t["asof"]),
        )
    db.commit()
    return len(cs)


def tombstone_rows(tombs: list[Tombstone]) -> list[Concept]:
    """Retired ids as exported: {id, retired: true, merged_into | replaced_by, reason, asof}."""
    out = []
    for t in sorted(tombs, key=lambda t: t["id"]):
        row: Concept = {"id": t["id"], "retired": True, "reason": t["reason"]}
        if t["relation"] != "retired":
            row[t["relation"]] = t["target"]
        row["asof"] = t["asof"]
        out.append(row)
    return out


def public_rows(
    cs: list[Concept] | None = None, tombs: list[Tombstone] | None = None
) -> list[Concept]:
    """Concepts as exported: only PUBLIC_KEYS, sorted by id, empty values dropped; then the tombstone rows (retired ids keep
    answering: a consumer holding `concept:old` finds where it went). `tombs` is read from the file only when `cs` is too."""
    if tombs is None:
        tombs = read_tombstones() if cs is None else []
    cs = load() if cs is None else cs
    rows = [
        {k: c[k] for k in PUBLIC_KEYS if c.get(k) not in (None, "", [], {})}
        for c in sorted(cs, key=lambda c: c["id"])
    ]
    return sorted(rows + tombstone_rows(tombs), key=lambda r: r["id"])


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


def retire(
    cid: str,
    relation: str,
    target: str,
    reason: str,
    asof: str,
    *,
    concepts_file: Path | None = None,
    redirects_file: Path | None = None,
    ledger_file: Path | None = None,
) -> str:
    """Retire `cid`: drop its line from concepts.jsonl, append the tombstone, keep the ledger whole. Returns a summary or
    raises ValueError (unknown id, bad relation, target not live)."""
    cf = concepts_file or lit_file("concepts.jsonl")
    if concepts_file is None and not cf.is_relative_to(paths.ROOT):
        raise ValueError(
            "this checkout has no work/lit/concepts.jsonl of its own (sparse); run it in the main checkout"
        )
    rf = redirects_file or lit_file("concepts-redirects.tsv")
    lf = ledger_file or lit_file("concepts-ids.txt")
    lines = cf.read_text(encoding="utf-8").splitlines()
    ids = [json.loads(x)["id"] if x.strip() else "" for x in lines]
    if cid not in ids:
        raise ValueError(f"{cid} is not a live concept")
    if relation not in RELATIONS:
        raise ValueError(f"relation must be one of {RELATIONS}")
    if relation != "retired" and (target not in ids or target == cid):
        raise ValueError(f"target {target!r} is not another live concept")
    if not reason:
        raise ValueError("a reason is required")
    ledger = read_ledger(lf)
    if cid not in ledger:
        ledger.append(cid)
    keep = [x for x, i in zip(lines, ids) if i != cid]
    cf.write_text("\n".join(keep) + "\n", encoding="utf-8")
    new = rf.read_text(encoding="utf-8") if rf.exists() else _REDIRECT_HEAD
    rf.write_text(
        new.rstrip("\n")
        + f"\n{cid}\t{relation}\t{target if relation != 'retired' else ''}\t{reason}\t{asof}\n",
        encoding="utf-8",
    )
    lf.write_text("\n".join(sorted(ledger)) + "\n", encoding="utf-8")
    return f"retired {cid} ({relation} {target})".replace(" )", ")")


_REDIRECT_HEAD = "# retired concept ids: id<TAB>merged_into|replaced_by|retired<TAB>target<TAB>reason<TAB>date (never reuse an id)\n"


def main(argv: list[str] | None = None) -> int:
    import argparse
    import datetime

    ap = argparse.ArgumentParser(
        prog="principia lit concepts",
        description="the concepts table (work/lit/concepts.jsonl)",
    )
    ap.add_argument(
        "cmd",
        nargs="?",
        default="list",
        choices=["list", "show", "lint", "retire", "ledger"],
    )
    ap.add_argument(
        "what",
        nargs="*",
        help="show: a concept id, slug or phrase; retire: the concept id",
    )
    ap.add_argument("--json", action="store_true")
    ap.add_argument(
        "--merged-into", metavar="ID", help="retire: it is the same thing as ID"
    )
    ap.add_argument(
        "--replaced-by", metavar="ID", help="retire: ID supersedes it (split, rename)"
    )
    ap.add_argument("--reason", help="retire: why (required)")
    a = ap.parse_args(argv)
    cs = load()
    if a.cmd == "retire":
        if len(a.what) != 1 or not a.reason:
            print(
                "retire <concept-id> [--merged-into ID | --replaced-by ID] --reason TEXT",
                file=sys.stderr,
            )
            return 2
        rel, tgt = (
            ("merged_into", a.merged_into)
            if a.merged_into
            else ("replaced_by", a.replaced_by)
            if a.replaced_by
            else ("retired", "")
        )
        try:
            print(
                retire(
                    a.what[0],
                    rel,
                    tgt or "",
                    a.reason,
                    datetime.date.today().isoformat(),
                )
            )
        except ValueError as e:
            print(f"concepts retire: {e}", file=sys.stderr)
            return 1
        return 0
    if a.cmd == "ledger":
        have = read_ledger()
        new = sorted({c["id"] for c in cs} - set(have))
        lf = lit_file("concepts-ids.txt")
        lf.write_text("\n".join(sorted(set(have) | set(new))) + "\n", encoding="utf-8")
        print(f"concepts-ids.txt: {len(have) + len(new)} ids ({len(new)} new)")
        return 0
    if a.cmd == "lint":
        bad = lint(cs)
        warn = warnings()
        led = ledger_warnings(cs, read_ledger()) if read_ledger() else []
        print("\n".join(bad) or f"concepts lint: clean ({len(cs)} concepts)")
        if warn:
            print(
                f"{len(warn)} ROSETTA Same/Special case rows name no concept (warning):",
                file=sys.stderr,
            )
        if led:
            print(
                "\n".join(led) + "\n(warning: run ./p lit concepts ledger)",
                file=sys.stderr,
            )
        return 1 if bad else 0
    if a.cmd == "show":
        q = " ".join(a.what)
        slug = (
            q if q.startswith("concept:") else "concept:" + q.replace(" ", "-").lower()
        )
        live = resolve(slug)
        if live != slug:
            print(
                f"{slug} is retired" + (f"; now {live}" if live else ""),
                file=sys.stderr,
            )
        got = [c for c in cs if c["id"] == (live or slug)] or [
            h[0] for h in match(q, cs)
        ]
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
        print(
            json.dumps(public_rows(cs, read_tombstones()), ensure_ascii=False, indent=1)
        )
    else:
        for c in cs:
            print(
                f"{c['id']:<45} {c['kind']:<14} {len(c.get('aliases') or [])} aliases, {len(c.get('project_terms') or [])} project terms"
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())

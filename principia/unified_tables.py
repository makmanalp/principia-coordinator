"""unified_tables: the `works` and `concepts` tables of the public export (#291, steps 9-11).

The record snapshot (unified_public.jsonl.gz) is unchanged. Two small sidecar files ship next to it, one JSON object per line,
sorted by id, gzip mtime 0 (deterministic), each checked against its schema in docs/dataset/ before it is written:

  unified_public_works.jsonl.gz      one row per work: id (`work:<id>`), title/authors/date of the member that heads it, merged
                                     `ids`, and `members` [{id, cid, role}]. Only members that are public records of the snapshot
                                     are listed (a work with none is left out); how/why a member was linked stays in the ledger.
  unified_public_concepts.jsonl.gz   one row per concept (principia/concepts.py PUBLIC_KEYS): label, aliases, status, links, and the
                                     ROSETTA project terms. No local-only fields.

The manifest lists both under `tables`. The Hugging Face folder carries them as the configs `works` and `concepts`.
"""

import gzip
import json
from pathlib import Path
from typing import Any

from principia import concepts, paths, works
from principia.litkit import curie
from principia.litkit.jsonschema_lite import validate
from principia.litkit.snapshot_db import sha256_file

WORKS_FILE = "unified_public_works.jsonl.gz"
CONCEPTS_FILE = "unified_public_concepts.jsonl.gz"
SCHEMAS = {"works": "works.schema.json", "concepts": "concepts.schema.json"}
Row = dict[str, Any]


def schema(name: str) -> dict[str, Any]:
    return json.loads(
        (paths.ROOT / "docs" / "dataset" / SCHEMAS[name]).read_text(encoding="utf-8")
    )


def merge_ids(ids: list[dict[str, list[str]]]) -> dict[str, list[str]]:
    out: dict[str, set[str]] = {}
    for d in ids:
        for k, v in (d or {}).items():
            out.setdefault(k, set()).update(v if isinstance(v, list) else [v])
    return {k: sorted(v) for k, v in sorted(out.items())}


def works_rows(recs: dict[str, Row], mem: works.Membership | None = None) -> list[Row]:
    """The works of the exported records `recs` (id -> public record dict). A work's title, authors and date come from the
    member that heads it (works.ROLE_RANK order, then id); member order is that same order."""
    mem = works.membership() if mem is None else mem
    by: dict[str, list[str]] = {}
    for rid in recs:
        w = mem.work_of(rid)
        if w:
            by.setdefault(w, []).append(rid)
    rows: list[Row] = []
    for w, rids in sorted(by.items()):
        rids.sort(key=lambda r: (mem.rank(r), r))
        head = recs[rids[0]]
        row: Row = {
            "id": w,
            "title": head.get("title", ""),
            "authors": head.get("authors", []),
            "date": head.get("date", ""),
            "ids": merge_ids([recs[r].get("ids", {}) for r in rids]),
            "members": [
                {"id": r, "cid": recs[r].get("cid", ""), "role": mem.role.get(r, "")}
                for r in rids
            ],
            "n_members": len(rids),
        }
        rows.append({k: v for k, v in row.items() if v not in (None, "", [], {})})
    return rows


CONCEPT_LINKS = ("canonical", "lean", "exact_match", "broader", "related", "not")


def non_canonical(rows: list[Row], name: str) -> list[str]:
    """Ids of a table that are not in canonical CURIE form (curie.encode(curie.decode(x)) != x): the works' member `cid`s and the
    concepts' link lists. A table with such an id would not join with the records or with other datasets."""
    vals: list[tuple[str, str]] = []
    for r in rows:
        if name == "works":
            vals += [(r["id"], m["cid"]) for m in r.get("members", []) if m.get("cid")]
        else:
            for k in CONCEPT_LINKS:
                v = r.get(k) or []
                vals += [
                    (r["id"], x)
                    for x in (v if isinstance(v, list) else [v])
                    if isinstance(x, str)
                ]
    out = []
    for rid, v in vals:
        c = curie.decode(v)
        if not c or curie.encode(c) != v:
            out.append(f"{rid}: {v}")
    return out


def write_table(path: Path, rows: list[Row], name: str) -> dict[str, Any]:
    """Validate `rows` against the table's schema, write them (deterministic gzip JSONL) -> manifest entry."""
    sch = schema(name)
    bad = [f"{r.get('id')}: {e[0]}" for r in rows if (e := validate(r, sch))]
    if bad:
        raise ValueError(
            f"export refused: {len(bad)} {name} rows fail {SCHEMAS[name]}, e.g. {bad[:3]}"
        )
    odd = non_canonical(rows, name)
    if odd:
        raise ValueError(
            f"export refused: {len(odd)} {name} ids are not canonical CURIEs, e.g. {odd[:3]}"
        )
    tmp = path.with_name(path.name + ".tmp")
    with (
        open(tmp, "wb") as raw,
        gzip.GzipFile(
            filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=9
        ) as gz,
    ):
        for r in rows:
            gz.write(
                (
                    json.dumps(
                        r, sort_keys=True, ensure_ascii=False, separators=(",", ":")
                    )
                    + "\n"
                ).encode()
            )
    tmp.replace(path)
    return {
        "file": path.name,
        "records": len(rows),
        "bytes": path.stat().st_size,
        "sha256": sha256_file(str(path)),
    }


def read_table(path: Path) -> list[Row]:
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return [json.loads(line) for line in f if line.strip()]


def export_tables(out: Path, recs: dict[str, Row]) -> dict[str, dict[str, Any]]:
    """Write both sidecar tables next to the snapshot `out` -> {name: manifest entry}. A missing ledger or concepts file
    gives an empty table entry left out (nothing to ship)."""
    res: dict[str, dict[str, Any]] = {}
    ws = works_rows(recs)
    if ws:
        res["works"] = write_table(out.with_name(WORKS_FILE), ws, "works")
    cs = concepts.public_rows()
    if cs:
        res["concepts"] = write_table(out.with_name(CONCEPTS_FILE), cs, "concepts")
    return res

"""Ledger coverage census for the counterexample catalogue (v1, Pandoro425). Stdlib only.

For every locally cached current Lean file (log/lean_cache/index.json + files/<sha>.lean), read each theorem/lemma
statement (text up to ':=') and mark its shape:
  object  : takes a hypothetical counterexample object as hypothesis (non-reaching start, nontrivial periodic
            point, unbounded/divergent orbit), i.e. it states a property of a counterexample;
  equiv   : an iff / implication whose other side is a whole-conjecture statement (Collatz, NoDivergentOrbit,
            NoNontrivialCycle, every n reaches 1) -- a reformulation (a property in contrapositive form);
A file is counterexample-shaped if one of its theorems is object or equiv.  Coverage = the file's stem appears in
the catalogue's text (CATALOGUE.md, V2.md, NOTE*.md, properties.jsonl, v1/TABLE.md if present).
Weights: number of other files using the file (import_rank.json, Dec 22 dependency graph).
Usage: python3 -I census.py [--sample-list FILE]   writes census.json
"""

from __future__ import annotations

import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
CACHE = ROOT / "log/lean_cache"
CAT = ROOT / "work/cx-catalogue"

THM = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(theorem|lemma)\s+(\S+)"
)
NONREACH = re.compile(
    r"¬\s*\(?\s*\w*\.?[Rr]eaches|¬\s*\(?\s*\w*[Cc]onverg|hbad|nonreach|NonReach"
)
CYCLE = re.compile(
    r"\w*[Ss]tep\w*\^\[\s*\w+\s*\]\s*\(?(\w+)\)?\s*=\s*\1\b(?!\s*[+*^])|IsPeriodicPt|cycleRoot w\)\.den = 1|IsCycle"
)
DIVERGENT = re.compile(
    r"\b(Unbounded|DivergentOrbit|IsDivergent|unbounded)\b|Tendsto\s.*atTop\s+atTop"
)
WHOLE = re.compile(
    r"NoDivergentOrbit|NoNontrivialCycle|CollatzConjecture\s*$|\bCollatz\b\s*(?:↔|$)|∀\s*n[^,]*,\s*\w*[Rr]eachesOne|collatz_conjecture|Conjecture\b"
)


def statements(text: str) -> list[tuple[str, str]]:
    lines = text.splitlines()
    out = []
    for i, ln in enumerate(lines):
        m = THM.match(ln)
        if not m:
            continue
        buf = []
        for j in range(i, min(i + 30, len(lines))):
            buf.append(lines[j])
            if ":=" in lines[j]:
                break
        s = " ".join(buf)
        out.append((m.group(2), s.split(":=")[0]))
    return out


OPENSTEP = re.compile(
    r"Remaining|\bTest\b|\bRay\b|AtOld|Complete|Below|ListAt|Purchases|Protected|Source|Live"
)


def shape(stmt: str) -> set[str]:
    sh = set()
    if re.search(r"\(hp : ∀ \w+, P \w+ ↔ P", stmt):
        return sh  # invariant-label transport lemma: machinery, not a property
    hyp, _, concl = stmt.rpartition(") :")
    if WHOLE.search(stmt) and ("↔" in stmt or "→" in stmt or WHOLE.search(concl)):
        sh.add("equiv")
        if OPENSTEP.search(stmt):
            sh.add("openstep")
    if NONREACH.search(hyp or stmt) or CYCLE.search(hyp) or DIVERGENT.search(hyp):
        sh.add("object")
    return sh


def main() -> None:
    idx = json.loads((CACHE / "index.json").read_text())["files"]
    users = {
        r["path"]: r["users"]
        for r in json.loads((Path(__file__).with_name("import_rank.json")).read_text())[
            "files"
        ]
    }
    cited_text = " ".join(
        p.read_text(errors="ignore")
        for p in [*CAT.glob("*.md"), CAT / "properties.jsonl", *CAT.glob("v1/*.md")]
        if p.exists()
    )
    cited_tokens = set(re.findall(r"[A-Z][A-Za-z0-9]{3,}", cited_text))
    stem = lambda p: p.rsplit("/", 1)[-1].removesuffix(".lean")  # noqa: E731
    all_stems = {stem(f["path"]) for f in idx}
    cited = cited_tokens & all_stems
    have = {p.stem for p in (CACHE / "files").glob("*.lean")}
    rows = []
    for f in idx:
        if f["sha"] not in have:
            continue
        txt = (CACHE / "files" / f"{f['sha']}.lean").read_text(errors="ignore")
        st = statements(txt)
        shapes: Counter[str] = Counter()
        ex: dict[str, str] = {}
        for name, s in st:
            for t in shape(s):
                shapes[t] += 1
                ex.setdefault(t, (name + " | " + re.sub(r"\s+", " ", s))[:220])
        rows.append(
            {
                "path": f["path"],
                "stem": stem(f["path"]),
                "theorems": len(st),
                "object": shapes["object"],
                "equiv": shapes["equiv"],
                "openstep": shapes["openstep"],
                "cited": stem(f["path"]) in cited,
                "users": users.get(f["path"], 0),
                "example": ex,
            }
        )
    cx = [r for r in rows if r["object"] or r["equiv"]]
    top = sorted(rows, key=lambda r: -r["users"])[:200]
    summ = {
        "files_in_index": len(idx),
        "files_cached_current": len(rows),
        "theorems_cached": sum(r["theorems"] for r in rows),
        "catalogue_cited_stems_in_index": len(cited),
        "cached_cx_shaped_files": len(cx),
        "cached_cx_shaped_cited": sum(1 for r in cx if r["cited"]),
        "cached_object_files": sum(1 for r in rows if r["object"]),
        "cached_equiv_files": sum(1 for r in rows if r["equiv"]),
        "cached_openstep_files (K17-type reformulations)": sum(
            1 for r in rows if r["openstep"]
        ),
        "cached_cx_shaped_not_openstep": sum(1 for r in cx if not r["openstep"]),
        "cached_cx_shaped_not_openstep_cited": sum(
            1 for r in cx if not r["openstep"] and r["cited"]
        ),
        "top200_by_users": {
            "cx_shaped": sum(1 for r in top if r["object"] or r["equiv"]),
            "cited": sum(1 for r in top if r["cited"]),
            "cx_shaped_and_cited": sum(
                1 for r in top if (r["object"] or r["equiv"]) and r["cited"]
            ),
        },
    }
    out = {"summary": summ, "rows": rows}
    Path(__file__).with_name("census.json").write_text(json.dumps(out, indent=0))
    print(json.dumps(summ, indent=1))


if __name__ == "__main__":
    sys.exit(main())

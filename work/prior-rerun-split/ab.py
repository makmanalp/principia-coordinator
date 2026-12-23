"""A/B of the #523 statement children on today's index: same queries, children off (cfts hidden) vs on.
Usage: uv run python work/prior-rerun-split/ab.py  (from the repo root); writes ab.json next to itself."""
import csv
import json
import re
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from principia import corpus, unified  # noqa: E402

OUT = Path(__file__).with_name("ab.json")
REAL = unified.Index.tables


def mode(on: bool) -> None:
    unified.Index.tables = REAL if on else (lambda self: ("fts",))  # type: ignore[method-assign]
    corpus._CLAIM_CACHE.clear()


def own(h: dict[str, Any]) -> bool:
    """Our own material: not prior art (the sweeps dropped it too)."""
    return (h["source"] == "work" or "collatz-selected-results" in (h["id"] + str(h.get("url")))
            or "mali" in (h.get("authors") or []))


def local(q: str, n: int) -> list[dict[str, Any]]:
    hits = unified.local_search(q, n + 15)[0]
    out = [h for h in hits if not own(h)][:n]
    return [{"id": h["id"], "parent": h.get("parent") or h["id"].split("#")[0], "work": h.get("work"),
             "title": h["title"][:160], "source": h["source"], "date": h.get("date"),
             "also": h.get("also") or []} for h in out]


def prior(text: str) -> list[dict[str, Any]]:
    rows = corpus.unified_prior(text, n=10)[0]
    return [{"id": str(r.get("key")), "parent": str(r.get("key")).split("#")[0], "work": None,
             "title": str(r.get("citation"))[:160], "source": "prior", "date": None,
             "also": [], "why": [w[:200] for w in why[:2]]} for r, s, why in rows]


def entries() -> list[tuple[str, str]]:
    md = (ROOT / "work/results/RESULTS.md").read_text()
    out = []
    for block in re.split(r"(?m)^### ", md)[1:]:
        head = block.split("\n", 1)[0]
        m = re.search(r"\*\*Statement[^*]*\*\*(.*?)(?=\n- \*\*|\n## |\Z)", block, re.S)
        body = m.group(1) if m else block.split("\n", 1)[1][:600]
        out.append((head, " ".join(body.split())))
    return out


def main() -> None:
    sweep = list(csv.DictReader(open(ROOT / "work/hexagon-audit/sweep/statements.tsv"), delimiter="\t"))
    jobs: list[tuple[str, str, str, str, int]] = []  # (set, sid, tool, query, n)
    for r in sweep:
        for k in ("q1", "q2", "q3"):
            jobs.append(("sweep", r["id"], "local", r[k], 15))
        jobs.append(("sweep", r["id"], "prior", r["statement"], 10))
    for head, st in entries():
        sid = head.split()[0]
        jobs.append(("results", sid, "local", st, 15))
        jobs.append(("results", sid, "local", head.split(" ", 1)[1], 15))
        jobs.append(("results", sid, "prior", st, 10))
    for i, line in enumerate((ROOT / "tests/eval/lit_queries.jsonl").read_text().splitlines()):
        if "n-71a7a8fc23" in line or "n-d0ae4bd635" in line:
            jobs.append(("known", f"L{i + 1}", "local", json.loads(line)["query"], 50))
    res = []
    for i, (s, sid, tool, q, n) in enumerate(jobs):
        row: dict[str, Any] = {"set": s, "sid": sid, "tool": tool, "q": q}
        for name, on in (("off", False), ("on", True)):
            mode(on)
            try:
                row[name] = local(q, n) if tool == "local" else prior(q)
            except Exception as e:  # noqa: BLE001
                row[name], row["error"] = [], repr(e)
        res.append(row)
        if i % 20 == 0:
            print(i, len(jobs), flush=True)
            OUT.write_text(json.dumps(res))
    OUT.write_text(json.dumps(res))
    print("done", len(res), sum("error" in r for r in res))


if __name__ == "__main__":
    main()

"""Farmhand's search on a local web build: `./p farmhand search|build`.

The search runs the page's own code (site/engine.js and site/query.js) under node with node:sqlite, through
tools/farmhand_search.mjs, so the lit eval's `web` scope measures exactly what the page ranks. The build is
`./p lit index --export-web` into the registered `web_index` directory (work/corpus/web, gitignored).
"""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

from principia import paths

SCRIPT = paths.ROOT / "tools" / "farmhand_search.mjs"


def web_dir(given: str | None = None) -> Path:
    """The web build to search: --db, else PRINCIPIA_WEB_INDEX, else work/corpus/web under the data root."""
    return (
        Path(given).expanduser() if given else paths.data_path("web_index", quiet=True)
    )


def search(
    query: str, n: int = 10, cats: str = "papers", db: str | None = None
) -> dict[str, Any]:
    """{hits: [{rid, cid, title, who, date, source, trust}], suggest, total, sql}; raises FileNotFoundError without a build."""
    d = web_dir(db)
    sqlite, boot = d / "unified_public.sqlite", d / "bootstrap.json"
    if not (sqlite.exists() and boot.exists()):
        raise FileNotFoundError(f"no web build in {d}: run ./p farmhand build")
    node = shutil.which("node")
    if not node:
        raise FileNotFoundError("node not found (needs node 22.5+ for node:sqlite)")
    r = subprocess.run(
        [
            node,
            "--no-warnings",
            str(SCRIPT),
            str(sqlite),
            str(boot),
            query,
            str(n),
            cats,
        ],
        capture_output=True,
        text=True,
        timeout=120,
    )
    if r.returncode:
        raise RuntimeError(r.stderr.strip()[-400:])
    return json.loads(r.stdout)


def eval_json(res: dict[str, Any]) -> dict[str, Any]:
    """The lit eval's shape: hits with id/title, author suggestions as concept cards `author:<Surname>`."""
    hits = [dict(h, id=h.get("cid") or str(h.get("rid"))) for h in res.get("hits", [])]
    cards = [
        {"id": f"author:{s['word'][:1].upper()}{s['word'][1:]}"}
        for s in res.get("suggest", [])
    ]
    return {"hits": hits, "concepts": cards, "total": res.get("total")}


def main_search(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(
        prog="./p farmhand search",
        description="Farmhand's ranking on a local web build",
    )
    ap.add_argument("query")
    ap.add_argument("--n", type=int, default=10)
    ap.add_argument(
        "--in",
        dest="cats",
        default="papers",
        help="categories, comma-separated (default papers)",
    )
    ap.add_argument("--db", help="web build directory (default work/corpus/web)")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    try:
        res = search(a.query, a.n, a.cats, a.db)
    except (FileNotFoundError, RuntimeError) as e:
        print(f"farmhand search: {e}", file=sys.stderr)
        return 2
    if a.json:
        print(json.dumps(eval_json(res), ensure_ascii=False))
        return 0
    for s in res.get("suggest", []):
        print(f"Did you mean author:{s['word']} ({s['n']} papers)?")
    for i, h in enumerate(res.get("hits", []), 1):
        print(
            f"{i:2}. {str(h.get('date') or '')[:4]:4}  {h.get('title', '')[:80]}  ({h.get('cid')})"
        )
    return 0


def main_build(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(
        prog="./p farmhand build",
        description="build the local web index ./p farmhand search reads",
    )
    ap.add_argument(
        "--from-snapshot",
        help="snapshot to build from (default: export the unified index now)",
    )
    ap.add_argument("--db", help="output directory (default work/corpus/web)")
    a = ap.parse_args(argv)
    cmd = [str(paths.ROOT / "p"), "lit", "index", "--export-web", str(web_dir(a.db))]
    if a.from_snapshot:
        cmd += ["--from-snapshot", a.from_snapshot]
    return subprocess.run(cmd).returncode

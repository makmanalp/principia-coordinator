"""Rank ledger files and theorems by how many OTHER files use them (source-level dependency graph). Stdlib only.

Input: log/lean_cache/deps-*.json (principia/leandeps.py output: nodes = declarations with path, edges = uses).
Output: import_rank.json with, per file, the number of distinct other files that use one of its declarations,
and per theorem/lemma the same count. Usage: python3 -I import_rank.py <deps.json> <out.json>
"""

from __future__ import annotations

import json
import sys
from collections import defaultdict


def main() -> None:
    src, out = sys.argv[1], sys.argv[2]
    with open(src) as f:
        g = json.load(f)
    nodes: dict[str, dict] = g["nodes"]
    path = {q: n["path"] for q, n in nodes.items()}
    kind = {q: n.get("kind", "") for q, n in nodes.items()}
    file_users: dict[str, set[str]] = defaultdict(set)
    decl_users: dict[str, set[str]] = defaultdict(set)
    for user, used in g["edges"].items():
        pu = path.get(user)
        if pu is None:
            continue
        for q in used:
            pq = path.get(q)
            if pq is None or pq == pu:
                continue
            file_users[pq].add(pu)
            decl_users[q].add(pu)
    files = sorted(((len(v), p) for p, v in file_users.items()), reverse=True)
    thms = sorted(
        (
            (len(v), q, path[q])
            for q, v in decl_users.items()
            if kind[q] in ("theorem", "lemma")
        ),
        reverse=True,
    )
    nfiles = len({p for p in path.values()})
    res = {
        "source": src,
        "nfiles_in_graph": nfiles,
        "files_used_by_others": len(files),
        "files": [{"path": p, "users": n} for n, p in files[:1500]],
        "theorems": [{"q": q, "path": p, "users": n} for n, q, p in thms[:1500]],
    }
    with open(out, "w") as f:
        json.dump(res, f, indent=0)
    print(nfiles, len(files), len(thms))


if __name__ == "__main__":
    main()

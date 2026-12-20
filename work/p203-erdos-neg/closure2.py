"""Closure with dot-notation repair: unresolved `v.name` references are resolved to every graph node
`<Namespace>.<Struct>.name` (over-approximation). Writes the same TSV format as closure.py.

Usage: python3 -I closure2.py <deps-json> <index-json> <root-decl> <out-tsv>
"""

import json
import sys
from collections import defaultdict


def main() -> None:
    deps_json, index_json, root, out = sys.argv[1:5]
    g = json.load(open(deps_json))
    nodes: dict = g["nodes"]
    edges: dict = g["edges"]
    unres: dict = g["unresolved"]
    idx = json.load(open(index_json))
    files = idx["files"] if isinstance(idx, dict) and "files" in idx else idx
    sha = {
        f["path"]: f.get("sha", "")
        for f in files
        if isinstance(f, dict) and "path" in f
    }
    bylast: dict[str, list[str]] = defaultdict(list)
    for q in nodes:
        parts = q.split(".")
        if (
            len(parts) >= 2
            and parts[-2].startswith("ND")
            and q.startswith("Erdos1135.")
        ):
            bylast[parts[-1]].append(q)
    seen = {root}
    stack = [root]
    repaired = 0
    while stack:
        d = stack.pop()
        nxt = [e for e in edges.get(d, []) if e in nodes]
        for u in unres.get(d, []):
            if "." in u:
                cands = bylast.get(u.split(".")[-1], [])
                repaired += len(cands)
                nxt.extend(cands)
        for e in nxt:
            if e not in seen:
                seen.add(e)
                stack.append(e)
    with open(out, "w") as fh:
        for q in sorted(seen):
            n = nodes[q]
            fh.write(
                f"{q}\t{n['kind']}\t{n['path']}\t{n['line']}\t{sha.get(n['path'], '')}\n"
            )
    print(
        len(seen),
        "decls;",
        len({nodes[q]["path"] for q in seen}),
        "files; dot-edges added",
        repaired,
    )


if __name__ == "__main__":
    main()

"""Transitive dependency closure of the Erdos1135 positive-density theorem, with file paths and decl bodies.

Usage: python3 -I closure.py <deps-json> <index-json> <root-decl> <out-tsv>
Writes one line per declaration: qualified name, kind, path, line, local cache file.
"""

import json
import sys


def main() -> None:
    deps_json, index_json, root, out = sys.argv[1:5]
    g = json.load(open(deps_json))
    nodes: dict = g["nodes"]
    edges: dict = g["edges"]
    idx = json.load(open(index_json))
    files = idx["files"] if isinstance(idx, dict) and "files" in idx else idx
    sha = {}
    for f in files:
        if isinstance(f, dict) and "path" in f:
            sha[f["path"]] = f.get("sha") or f.get("sha256") or ""
    seen: set[str] = {root}
    stack = [root]
    while stack:
        d = stack.pop()
        for e in edges.get(d, []):
            if e not in seen and e in nodes:
                seen.add(e)
                stack.append(e)
    with open(out, "w") as fh:
        for q in sorted(seen):
            n = nodes[q]
            fh.write(
                f"{q}\t{n['kind']}\t{n['path']}\t{n['line']}\t{sha.get(n['path'], '')}\n"
            )
    print(len(seen), "decls;", len({nodes[q]["path"] for q in seen}), "files")


if __name__ == "__main__":
    main()

"""Closure declarations that reference any primitive matching a regex (direct edges only).

Usage: python3 -I users.py <deps-json> <closure.tsv> <regex>
"""

import json
import re
import sys


def main() -> None:
    g = json.load(open(sys.argv[1]))
    clos = {ln.split("\t")[0] for ln in open(sys.argv[2])}
    rx = re.compile(sys.argv[3])
    prims = {q for q in clos if rx.search(q)}
    print("primitives:", sorted(prims))
    for q in sorted(clos):
        hit = sorted(set(g["edges"].get(q, [])) & prims)
        if hit and q not in prims:
            print(f"{q}\t<- {','.join(h.split('.')[-1] for h in hit)}")


if __name__ == "__main__":
    main()

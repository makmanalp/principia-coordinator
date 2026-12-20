"""Classify each declaration of the closure by whether its source text touches the Collatz map.

Usage: python3 -I touch.py <closure.tsv> <cache-dir> <out.tsv>
A declaration's text runs from its line to the next declaration start in the same file (comments kept).
Tokens: syracuse, collatzStep, Reaches, ordCompl, natCount, PredecessorSet, `3 * x + 1`-shapes, `- 1) / 3`.
"""

import re
import sys
from collections import defaultdict

TOK = {
    "syracuse": re.compile(r"syracuse(?!Mixing)", re.I),
    "collatzStep": re.compile(r"collatzStep"),
    "Reaches": re.compile(r"\bReaches\b"),
    "ordCompl": re.compile(r"ordCompl|padicValNat 2|factorization 2"),
    "count": re.compile(r"natCount|PredecessorSet|Nat\.count"),
    "3x+1": re.compile(r"3 \* [\w\(\)\.]+ \+ 1|\* 3 \+ 1|3 \* \(?[\w\.]+\)? \+ 1"),
    "(.-1)/3": re.compile(r"- 1\) / 3|-1\)/3|\+ 1\) / 3"),
}
START = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec )*(theorem|lemma|def|abbrev|structure|instance|inductive|class)\b"
)


def main() -> None:
    closure, cache, out = sys.argv[1:4]
    rows = [ln.rstrip("\n").split("\t") for ln in open(closure)]
    byfile: dict[str, list[tuple[int, str, str]]] = defaultdict(list)
    for q, kind, path, line, sha in rows:
        byfile[sha].append((int(line), q, kind))
    res = []
    for sha, decls in byfile.items():
        lines = open(f"{cache}/{sha}.lean").read().split("\n")
        starts = sorted(i + 1 for i, ln in enumerate(lines) if START.match(ln))
        for line, q, kind in decls:
            nxt = next((s for s in starts if s > line), len(lines) + 1)
            text = "\n".join(lines[line - 1 : nxt - 1])
            hits = [k for k, rx in TOK.items() if rx.search(text)]
            res.append((q, kind, sha, line, nxt - line, ",".join(hits)))
    with open(out, "w") as fh:
        for r in sorted(res):
            fh.write("\t".join(map(str, r)) + "\n")
    touched = [r for r in res if r[5]]
    print(
        len(res),
        "decls;",
        len(touched),
        "touch a map token;",
        sum(r[4] for r in res),
        "lines total",
    )


if __name__ == "__main__":
    main()

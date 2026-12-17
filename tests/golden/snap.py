#!/usr/bin/env python3
"""Golden outputs for the offline `./p lit` commands (before/after a refactor).

  python3 -I tests/golden/snap.py snap <outdir>        # run every command, write <outdir>/<n>.txt
  python3 -I tests/golden/snap.py diff <dirA> <dirB>   # normalised diff (volatile fields dropped)

Outputs depend on local-only data (corpus index, cards, clones, the lit cache), so they are NOT committed: keep them in a
scratch dir. Set PRINCIPIA_LIT_CACHE to the main checkout's log/lit_cache when running from a worktree.
"""
import difflib
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
QUERIES = ["stopping time density", "proetale proper base change", "cycle length bound", "Terras", "abc conjecture height"]
CMDS = [["sources"]] + [[src, q] + extra for q in QUERIES
                         for src, extra in (("corpus", ["--json"]), ("corpus", ["--brief"]), ("local", []), ("local", ["--json"]),
                                            ("aac", []), ("aac", ["--json"]), ("stacks", []), ("stacks", ["--json"]),
                                            ("fc", ["--brief"]), ("oam", ["--brief"]), ("cache", ["--brief"]))]
VOLATILE = re.compile(r'"(elapsed|age_days|seconds|t)": [0-9.e+-]+|\b\d+(\.\d+)? d \(TTL|\b\d+ s\b')


def norm(text):
    out = []
    for line in text.splitlines():
        if line.startswith("{"):
            try:
                o = json.loads(line)
                for r in o.get("results") or []:
                    r["elapsed"] = None
                    if r.get("stale"):
                        r["stale"].pop("age_days", None)
                for r in o.get("stale") or []:
                    r.pop("age_days", None)
                line = json.dumps(o, sort_keys=True, ensure_ascii=False, indent=0)
            except ValueError:
                pass
        out.append(VOLATILE.sub("<v>", line))
    return "\n".join(out)


def snap(outdir):
    os.makedirs(outdir, exist_ok=True)
    for i, c in enumerate(CMDS):
        r = subprocess.run([os.path.join(ROOT, "p"), "lit", *c], capture_output=True, text=True, cwd=ROOT, timeout=300)
        with open(os.path.join(outdir, f"{i:03d}.txt"), "w") as f:
            f.write(f"$ lit {' '.join(c)}\nrc={r.returncode}\n{r.stdout}")
    print(f"{len(CMDS)} outputs -> {outdir}")


def diff(a, b):
    bad = 0
    for fn in sorted(os.listdir(a)):
        x, y = (norm(open(os.path.join(d, fn)).read()) for d in (a, b))
        if x != y:
            bad += 1
            print(f"--- {fn}")
            print("\n".join(list(difflib.unified_diff(x.splitlines(), y.splitlines(), lineterm="", n=1))[:30]))
    print(f"{bad} of {len(os.listdir(a))} differ")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(snap(sys.argv[2]) if sys.argv[1] == "snap" else diff(sys.argv[2], sys.argv[3]))

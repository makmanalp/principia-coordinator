#!/usr/bin/env python3
"""Add a paper to the shared local library work/library/.

usage: principia lib add <key> <path-to-pdf> ["citation / title"]
  (old path: python3 -I tools/libadd.py <key> <path-to-pdf> ["citation / title"]

Creates work/library/<key>/ holding:
  paper.pdf    a copy of the PDF (gitignored)
  text.txt     the text extracted with tools/pdf2txt.js (gitignored; may be empty for scans)
  summary.md   written by the worker who read it (committed). Started as a stub.
and adds a row to work/library/INDEX.md if the key is new.
Keys: short lowercase slugs such as monks2006-sufficient, lagarias-bib-1963-1999, arxiv-2502.00948.
"""
import os, shutil, subprocess, sys

from principia import paths

ROOT = str(paths.ROOT)
LIB = str(paths.LIBRARY)


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if len(argv) < 2:
        sys.exit(__doc__)
    key, pdf = argv[0], argv[1]
    cite = argv[2] if len(argv) > 2 else ""
    if not key.replace("-", "").replace(".", "").replace("_", "").isalnum():
        sys.exit("bad key")
    d = os.path.join(LIB, key)
    os.makedirs(d, exist_ok=True)
    dst = os.path.join(d, "paper.pdf")
    if not os.path.exists(dst):
        shutil.copyfile(pdf, dst)
    txt = os.path.join(d, "text.txt")
    if not os.path.exists(txt) or os.path.getsize(txt) == 0:
        subprocess.run(["osascript", "-l", "JavaScript",
                        os.path.join(ROOT, "tools", "pdf2txt.js"), dst, txt],
                       capture_output=True, timeout=300)
    n = os.path.getsize(txt) if os.path.exists(txt) else 0
    summ = os.path.join(d, "summary.md")
    if not os.path.exists(summ):
        with open(summ, "w") as f:
            f.write(f"# {key}\n\n{cite}\n\n(stub: no summary yet. Whoever reads it writes the exact "
                    "statements, theorem numbers, what was read (proof or abstract), and "
                    "\"X → how it could attack the open link\" seeds.)\n")
    idx = os.path.join(LIB, "INDEX.md")
    if not os.path.exists(idx):
        with open(idx, "w") as f:
            f.write("# Paper library\n\nOne row per paper. Check here before searching the web. "
                    "Each folder has paper.pdf, text.txt (grep it, read in parts) and summary.md.\n\n"
                    "| key | citation | text | summary |\n|---|---|---|---|\n")
    rows = open(idx).read()
    if f"| {key} |" not in rows:
        with open(idx, "a") as f:
            f.write(f"| {key} | {cite} | {'yes' if n > 200 else 'no (scan?)'} | stub |\n")
    print(f"{key}: text {n} bytes -> {d}")


if __name__ == "__main__":
    main()

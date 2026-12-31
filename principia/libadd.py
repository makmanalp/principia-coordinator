#!/usr/bin/env python3
"""Add a paper to the shared local library work/library/.

usage: principia lib add <key> <path-to-pdf> ["citation / title"]
  (old path: python3 -I tools/libadd.py <key> <path-to-pdf> ["citation / title"]

Creates work/library/<key>/ holding:
  paper.pdf    a copy of the PDF (gitignored)
  text.txt     the text layer (gitignored; may be empty for scans), by the first extractor that works:
               osascript + tools/pdf2txt.js on macOS, else pdftotext (poppler), else pypdf; none = an error
  text.meta.json  which extractor wrote text.txt, and its size (gitignored, like text.txt)
  summary.md   written by the worker who read it (committed). Started as a stub.
and adds a row to work/library/INDEX.md if the key is new.

usage: principia lib ocr <key>
  OCR work/library/<key>/*.pdf with macOS Vision (tools/ocr.swift, compiled on demand with swiftc) and write
  text.ocr.txt next to text.txt (page markers "=== page N ==="). Only reads PDFs inside work/library.
Keys: short lowercase slugs such as monks2006-sufficient, lagarias-bib-1963-1999, arxiv-2502.00948.
"""
import datetime, json, os, shutil, subprocess, sys

from principia import paths, pdftext

ROOT = str(paths.ROOT)
LIB = str(paths.ROOT / "work" / "library")  # `lib add` writes tracked files: this checkout's own library


def ocr(key, run=subprocess.run):
    """OCR every PDF in work/library/<key>/ to text.ocr.txt; returns the output path."""
    d = os.path.realpath(os.path.join(LIB, key))
    if not d.startswith(os.path.realpath(LIB) + os.sep) or not os.path.isdir(d):
        sys.exit(f"lib ocr: no library entry {key!r}")
    pdfs = sorted(f for f in os.listdir(d) if f.lower().endswith(".pdf"))
    if not pdfs:
        sys.exit(f"lib ocr: no PDF in {d}")
    if sys.platform != "darwin":
        sys.exit(f"lib ocr: macOS only (Vision via tools/ocr.swift); not available on {sys.platform}")
    if not shutil.which("swiftc"):
        sys.exit("lib ocr: swiftc not found (install the Xcode command line tools)")
    import tempfile
    with tempfile.TemporaryDirectory() as t:
        exe = os.path.join(t, "ocr")
        r = run(["swiftc", "-O", "-o", exe, os.path.join(ROOT, "tools", "ocr.swift")], capture_output=True, text=True)
        if r.returncode:
            sys.exit("lib ocr: compile failed: " + (r.stderr or "")[-400:])
        out = os.path.join(d, "text.ocr.txt")
        with open(out, "w") as f:
            for p in pdfs:
                r = run([exe, os.path.join(d, p)], capture_output=True, text=True, timeout=1800)
                if r.returncode:
                    sys.exit(f"lib ocr: {p}: {(r.stderr or '')[-300:]}")
                f.write(r.stdout)
    print(f"wrote {out} ({os.path.getsize(out)} bytes)")
    return out


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1] == ["ocr"] and len(argv) == 2:
        ocr(argv[1])
        return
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
    meta = os.path.join(d, "text.meta.json")
    how = None
    if not os.path.exists(txt) or os.path.getsize(txt) == 0:
        try:
            how = pdftext.extract(dst, txt)
        except (pdftext.NoExtractor, pdftext.ExtractFailed) as e:
            sys.exit(f"lib add {key}: {e} (paper.pdf kept in {d}; rerun after installing one)")
    n = os.path.getsize(txt) if os.path.exists(txt) else 0
    if how:
        with open(meta, "w") as f:
            json.dump({"extractor": how, "bytes": n, "date": datetime.date.today().isoformat()}, f)
            f.write("\n")
    elif os.path.exists(meta):
        with open(meta) as f:
            how = json.load(f).get("extractor")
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
    with open(idx) as f:
        rows = f.read()
    if f"| {key} |" not in rows:
        with open(idx, "a") as f:
            f.write(f"| {key} | {cite} | {'yes' if n > 200 else 'no (scan?)'}{f' ({how})' if how else ''} | stub |\n")
    print(f"{key}: text {n} bytes{f' by {how}' if how else ''} -> {d}")
    print("search: after writing summary.md run `./p lit index --build --only library` (nightly refresh does it too)")


if __name__ == "__main__":
    main()

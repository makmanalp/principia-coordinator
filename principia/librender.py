#!/usr/bin/env python3
"""Render pages of a local PDF to PNG, to look at figures, tables and scans with an image-reading tool.

usage: principia lib render <pdf-or-library-key> --pages 3,5-7 [--dpi 150] [--out DIR]
  macOS only. Backends, first that exists: Swift + PDFKit (tools/render.swift, compiled once into a cache
  dir; needs swiftc), else `sips` (first page only, --pages ignored beyond page 1).
  Render only: nothing in the PDF is run or followed. Output never goes next to the PDF: --out, else
  $CLAUDE_SCRATCHPAD/pdf-render/<name>/ if that is set, else a fresh temp dir (use --out to choose).
  Caps: at most 20 pages per call, dpi 36-300, longest side 4000 px. Prints one PNG path per line.
"""
import hashlib, os, re, shutil, subprocess, sys, tempfile

from principia import paths

MAX_PAGES = 20
MAX_PX = 4000
DPI_MIN, DPI_MAX = 36, 300


def parse_pages(spec, max_pages=MAX_PAGES):
    """'3,5-7' -> [3,5,6,7] (1-based, sorted, de-duplicated). Raises ValueError on junk or more than max_pages."""
    out = set()
    for part in (spec or "").split(","):
        part = part.strip()
        m = re.fullmatch(r"(\d+)(?:-(\d+))?", part)
        if not m:
            raise ValueError(f"bad page spec {part!r} (use e.g. 3,5-7)")
        a = int(m.group(1)); b = int(m.group(2) or a)
        if a < 1 or b < a:
            raise ValueError(f"bad page range {part!r}")
        if b - a + 1 > max_pages:
            raise ValueError(f"too many pages (max {max_pages} per call)")
        out.update(range(a, b + 1))
        if len(out) > max_pages:
            raise ValueError(f"too many pages (max {max_pages} per call)")
    return sorted(out)


def clamp_dpi(dpi):
    return max(DPI_MIN, min(DPI_MAX, int(dpi)))


def detect_backend(which=shutil.which, system=sys.platform):
    """'swift', 'sips' or None."""
    if system != "darwin":
        return None
    if which("swiftc"):
        return "swift"
    if which("sips"):
        return "sips"
    return None


def default_out(name):
    # Only an explicitly given scratchpad: guessing "the newest one" by glob could write into another session's.
    pad = os.environ.get("CLAUDE_SCRATCHPAD", "")
    if pad and os.path.isdir(pad):
        d = os.path.join(pad, "pdf-render", name)
        os.makedirs(d, exist_ok=True)
        return d
    return tempfile.mkdtemp(prefix="pdf-render-")


def resolve_pdf(arg):
    if os.path.isfile(arg):
        return os.path.realpath(arg)
    p = os.path.join(str(paths.data_path("library", quiet=True)), arg, "paper.pdf")
    if os.path.isfile(p):
        return p
    sys.exit(f"lib render: no such PDF or library key: {arg!r}")


def _swift_exe(run=subprocess.run):
    src = os.path.join(str(paths.ROOT), "tools", "render.swift")
    with open(src, "rb") as fh:
        h = hashlib.sha1(fh.read()).hexdigest()[:10]
    cache = os.path.join(tempfile.gettempdir(), f"principia-render-{os.getuid()}")
    os.makedirs(cache, exist_ok=True)
    exe = os.path.join(cache, f"render-{h}")
    if not os.path.exists(exe):
        r = run(["swiftc", "-O", "-o", exe, src], capture_output=True, text=True, timeout=600)
        if r.returncode:
            sys.exit("lib render: swift compile failed: " + (r.stderr or "")[-300:])
    return exe


def render(pdf, pages, dpi, out, backend=None, run=subprocess.run):
    """Render to PNGs in out; returns the list of PNG paths."""
    backend = backend or detect_backend()
    if backend is None:
        sys.exit("lib render: no renderer found (needs macOS with swiftc from the Xcode command line tools, or sips)")
    os.makedirs(out, exist_ok=True)
    if backend == "swift":
        r = run([_swift_exe(run), pdf, out, str(dpi), str(MAX_PX), ",".join(map(str, pages))],
                capture_output=True, text=True, timeout=600)
        if r.returncode:
            sys.exit("lib render: " + ((r.stderr or "").strip()[-300:] or f"renderer exit {r.returncode}"))
        return [l for l in r.stdout.splitlines() if l.endswith(".png")]
    dst = os.path.join(out, "page-001.png")
    r = run(["sips", "-s", "format", "png", "--resampleHeightWidthMax", str(MAX_PX), pdf, "--out", dst],
            capture_output=True, text=True, timeout=120)
    if r.returncode or not os.path.exists(dst):
        sys.exit("lib render: sips failed: " + (r.stderr or r.stdout or "")[-300:])
    if pages != [1]:
        print("lib render: sips fallback renders page 1 only", file=sys.stderr)
    return [dst]


def main(argv=None):
    argv = sys.argv[1:] if argv is None else list(argv)
    pdf = pages = out = None
    dpi = 150
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in ("--pages", "--dpi", "--out") and i + 1 < len(argv):
            v = argv[i + 1]
            if a == "--pages": pages = v
            elif a == "--out": out = v
            else:
                try: dpi = int(v)
                except ValueError: sys.exit("lib render: --dpi needs an integer")
            i += 2
        elif a.startswith("-") or pdf:
            sys.exit(__doc__)
        else:
            pdf = a; i += 1
    if not pdf:
        sys.exit(__doc__)
    try:
        plist = parse_pages(pages or "1")
    except ValueError as e:
        sys.exit(f"lib render: {e}")
    path = resolve_pdf(pdf)
    out = out or default_out(re.sub(r"[^A-Za-z0-9._-]", "_", os.path.basename(os.path.dirname(path)) if path.endswith("paper.pdf") else os.path.splitext(os.path.basename(path))[0]))
    if os.path.realpath(out).startswith(os.path.dirname(path) + os.sep) or os.path.realpath(out) == os.path.dirname(path):
        sys.exit("lib render: --out must not be next to the PDF")
    for p in render(path, plist, clamp_dpi(dpi), out):
        print(p)


if __name__ == "__main__":
    main()

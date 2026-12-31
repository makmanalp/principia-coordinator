"""PDF text extraction with a fallback chain (stdlib; pypdf only if it happens to be installed).

extract(pdf, out) -> name   writes the text layer of `pdf` to `out`, returns the extractor used:
                            "osascript" (macOS PDFKit via tools/pdf2txt.js), else "pdftotext" (poppler),
                            else "pypdf". Raises NoExtractor when none is available, ExtractFailed when
                            every available one failed. A scan with no text layer gives an empty file.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
from collections.abc import Callable

from principia import paths

PDF2TXT_JS = paths.ROOT / "tools" / "pdf2txt.js"
INSTALL_HINT = (
    "no PDF text extractor: install poppler-utils (pdftotext) or `uv pip install pypdf`"
)


class NoExtractor(RuntimeError):
    pass


class ExtractFailed(RuntimeError):
    pass


def _have_pypdf() -> bool:
    try:
        import pypdf  # noqa: F401  # ty: ignore[import-not-found]
    except ImportError:
        return False
    return True


def available() -> list[str]:
    """Extractors usable here, in the order they are tried."""
    found = []
    if sys.platform == "darwin" and shutil.which("osascript"):
        found.append("osascript")
    if shutil.which("pdftotext"):
        found.append("pdftotext")
    if _have_pypdf():
        found.append("pypdf")
    return found


def _run(argv: list[str], timeout: int) -> None:
    r = subprocess.run(argv, capture_output=True, text=True, timeout=timeout)
    if r.returncode:
        raise ExtractFailed(
            f"{argv[0]} exit {r.returncode}: {(r.stderr or '').strip()[-300:]}"
        )


def _osascript(pdf: str, out: str) -> None:
    _run(["osascript", "-l", "JavaScript", str(PDF2TXT_JS), pdf, out], 300)


def _pdftotext(pdf: str, out: str) -> None:
    _run(["pdftotext", "-layout", pdf, out], 300)


def _pypdf(pdf: str, out: str) -> None:
    import pypdf  # ty: ignore[import-not-found]

    reader = pypdf.PdfReader(pdf)
    with open(out, "w", encoding="utf-8") as f:
        for page in reader.pages:
            f.write((page.extract_text() or "") + "\n\f")


RUNNERS: dict[str, Callable[[str, str], None]] = {
    "osascript": _osascript,
    "pdftotext": _pdftotext,
    "pypdf": _pypdf,
}


def extract(pdf: str, out: str) -> str:
    """Text of `pdf` into `out` by the first extractor that works; returns its name."""
    names = available()
    if not names:
        raise NoExtractor(INSTALL_HINT)
    errors = []
    for name in names:
        try:
            RUNNERS[name](pdf, out)
        except Exception as e:  # noqa: BLE001  any failure: try the next one
            errors.append(f"{name}: {e}")
            continue
        if os.path.exists(out):
            return name
        errors.append(f"{name}: wrote no output file")
    raise ExtractFailed("every PDF text extractor failed: " + "; ".join(errors))

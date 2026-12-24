"""Write Farmhand's page stubs: site/<page>/index.html for each page path (search/, record/, almanac/, about/).

Each stub is site/index.html with <base href="../">, so a static host (GitHub Pages, no rewrites) answers every page
path with HTTP 200 and the same app; state stays in the query string. The stubs are committed; run this after editing
site/index.html (tests/test_webindex.py fails when they are stale).

    python3 -I tools/farmhand_pages.py [SITE_DIR]
"""

from __future__ import annotations

import sys
from pathlib import Path

PAGES: dict[str, str] = {
    "search": "Search",
    "record": "Record",
    "almanac": "The Farmhand's Almanac",
    "about": "About",
}
SITE = Path(__file__).resolve().parent.parent / "site"
BASE = '<base href="./">'
TITLE = "<title>Farmhand: a Collatz literature index</title>"


def stub(shell: str, page: str) -> str:
    """The shell as served at <page>/: links and scripts resolve from the site root."""
    if shell.count(BASE) != 1 or shell.count(TITLE) != 1:
        raise ValueError(
            'site/index.html: expected one <base href="./"> and the usual <title>'
        )
    out = shell.replace(BASE, '<base href="../">')
    out = out.replace(TITLE, f"<title>{PAGES[page]} · Farmhand</title>")
    return out.replace(
        '<html lang="en">',
        '<html lang="en">\n<!-- Generated from site/index.html by tools/farmhand_pages.py: edit that file and rerun. -->',
        1,
    )


def write(site: Path = SITE) -> list[Path]:
    shell = (site / "index.html").read_text(encoding="utf-8")
    written = []
    for page in PAGES:
        path = site / page / "index.html"
        path.parent.mkdir(exist_ok=True)
        text = stub(shell, page)
        if not path.is_file() or path.read_text(encoding="utf-8") != text:
            path.write_text(text, encoding="utf-8")
        written.append(path)
    return written


if __name__ == "__main__":
    for p in write(Path(sys.argv[1]) if len(sys.argv) > 1 else SITE):
        print(p)

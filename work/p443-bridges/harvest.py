"""Harvest distinctive decimal constants from the local Principia notes cache.

Scans log/notes_cache/*.md (pages; notes start at `<a id="n-..."></a>`), extracts decimals with >= MIN_SIG
significant digits, and ranks values by how many distinct notes cite them. Output: TSV (value, notes, authors, first
note id, context snippet). Stdlib only.
"""

import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT / "log" / "notes_cache"
NOTE_RE = re.compile(r'<a id="(n-[0-9a-f]{10})"></a>\*[^·]*·\s*@([\w.-]+)')
NUM_RE = re.compile(r"(?<![\w.])(\d{1,3}\.\d{4,})(?![\d])")
MIN_SIG = 5


def sig_digits(s: str) -> int:
    return len(s.replace(".", "").lstrip("0"))


def scan() -> dict[str, dict[str, object]]:
    hits: dict[str, dict[str, object]] = defaultdict(
        lambda: {"notes": set(), "authors": set(), "ctx": ""}
    )
    seen_note_val: set[tuple[str, str]] = set()
    for f in sorted(CACHE.glob("*.md")):
        note, author = "?", "?"
        for line in f.read_text(errors="replace").splitlines():
            m = NOTE_RE.search(line)
            if m:
                note, author = m.group(1), m.group(2)
            for v in NUM_RE.findall(line):
                if sig_digits(v) < MIN_SIG:
                    continue
                h = hits[v]
                if (note, v) in seen_note_val:
                    continue
                seen_note_val.add((note, v))
                h["notes"].add(note)  # type: ignore[union-attr]
                h["authors"].add(author)  # type: ignore[union-attr]
                if not h["ctx"]:
                    i = line.find(v)
                    h["ctx"] = f"{note} " + line[max(0, i - 90) : i + 50].replace(
                        "\t", " "
                    )
    return hits


def main() -> int:
    out = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else ROOT / "work" / "p443-bridges" / "harvest.tsv"
    )
    hits = scan()
    rows = sorted(hits.items(), key=lambda kv: -len(kv[1]["notes"]))  # type: ignore[arg-type]
    with out.open("w") as fh:
        for v, h in rows:
            fh.write(f"{v}\t{len(h['notes'])}\t{len(h['authors'])}\t{h['ctx']}\n")  # type: ignore[arg-type]
    print(f"{len(rows)} distinct values -> {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

"""Per-statement child records for documents that are otherwise one record each (backlog #523): notes, oam manuscripts,
work/ Lean files and memos. LOCAL ONLY (principia/unified_export.py never ships them). A child's id is `<parent id>#<label>`,
it takes its parent's trust, authors and date, and its `part_of` link names the parent, so search collapses it into the
parent's work while a theorem in the middle of a long document can still be found by its own words.

Splitting reuses the existing ones: the heading regex of work/corpus/extract.py for markdown and plain text,
latex_stmts.parse_tex for TeX; Lean files are split at their theorem/lemma declarations (name, docstring, statement)."""

from __future__ import annotations

import os
import re
from collections.abc import Iterator
from pathlib import Path
from typing import Any

from principia import ghdocs, latex_stmts, parsememo
from principia.litsrc.base import record

SOURCES = ("notes", "oam", "work")  # the sources whose children are cut here
TEXT_CAP = 1500  # characters of one child's statement
MAX_PER_DOC = 60  # children of one markdown/TeX document
MAX_PER_LEAN = 300
MIN_BODY = 25  # an in-text "Theorem 3." is shorter than this
MAX_DOC = 400_000

Piece = tuple[str, str, str]  # (label, kind, text)

_HEADING = re.compile(r"(?m)^#{1,6}\s")
_extract: Any = None


def _head() -> tuple[re.Pattern[str], Any]:
    """(statement heading regex, extract module): the head part of the corpus splitter's STM, without its body."""
    global _extract
    if _extract is None:
        ex = ghdocs._extractor()
        head = re.compile(
            r"(?m)^[\s\*#_]*" + ex.KIND + r"(?:\s+" + ex.NUMP + r"|(?=\s*[.:(]))"
        )
        _extract = (head, ex)
    return _extract


def md_pieces(text: str) -> list[Piece]:
    """(label, kind, text) of the numbered or named statements of a markdown / plain-text document: each runs from its
    heading to the next statement or markdown heading. A repeated heading (a summary heading and the statement
    proper) is one child holding both."""
    head, ex = _head()
    t = ex.SPLIT.sub(ex._join, ghdocs.NUMBERED_RE.sub(r"\1", text[:MAX_DOC]))
    heads = list(head.finditer(t))
    stops = sorted(
        {m.start() for m in heads} | {m.start() for m in _HEADING.finditer(t)}
    )
    out: dict[tuple[str, str], str] = {}
    j = 0
    for m in heads:
        while j < len(stops) and stops[j] <= m.end():
            j += 1
        end = stops[j] if j < len(stops) else len(t)
        kind = ex.CANON[m.group(1).lower()]
        num = m.group(2) or ""
        if num == "l":
            num = "1"
        body = " ".join(t[m.end() : min(end, m.end() + 2 * TEXT_CAP)].split())
        body = body.lstrip(" .:()-—*_")
        if len(body) < MIN_BODY:
            continue
        key = (kind, num or body[:40])
        if key not in out and len(out) >= MAX_PER_DOC:
            break
        old = out.get(key, "")
        out[key] = (old + " " + body).strip()[:TEXT_CAP]
    return [
        (f"{k}-{n}" if n[:1].isalnum() and len(n) <= 12 else f"{k}-u{i}", k, b)
        for i, ((k, n), b) in enumerate(out.items())
    ]


def tex_pieces(files: dict[str, str]) -> list[Piece]:
    """(label, kind, text) of the theorem environments of a TeX document (latex_stmts.parse_tex), numbered in order."""
    counts: dict[str, int] = {}
    out: list[Piece] = []
    for s in latex_stmts.parse_tex(files):
        kind = str(s["kind"])
        counts[kind] = counts.get(kind, 0) + 1
        name = str(s.get("name") or "")
        text = (f"({name}) " if name else "") + str(s.get("text") or "")
        out.append((f"{kind}-{counts[kind]}", kind, text[:TEXT_CAP]))
        if len(out) >= MAX_PER_DOC:
            break
    return out


_COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)
_DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec)[ \t]+)*"
    r"(theorem|lemma)[ \t]+([^\s({\[:]+)"
)
_END = re.compile(
    r":=|\bwhere\b|(?m:^(?:theorem|lemma|def|structure|inductive|end|namespace)\b)"
)
_DOC = re.compile(r"/--((?:(?!-/).)*)-/\s*(?:@\[[^\]\n]*\]\s*)*$", re.S)


def lean_pieces(text: str) -> list[Piece]:
    """(name, "theorem"|"lemma", docstring + statement) of each declaration of a Lean file."""
    text = text[:MAX_DOC]
    # comments blanked in place, so positions stay those of `text` and a "theorem" inside one is not a declaration
    bare = _COMMENT.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), text)
    out: list[Piece] = []
    used: set[str] = set()
    prev = 0
    for m in _DECL.finditer(bare):
        name = m.group(2)
        e = _END.search(bare, m.end())
        stop = min(e.start() if e else len(bare), m.start() + TEXT_CAP)
        statement = " ".join(text[m.start() : stop].split())
        d = _DOC.search(text, prev, m.start())
        doc = " ".join(d.group(1).split()) if d else ""
        prev = m.end()
        label = name
        n = 2
        while label in used:
            label, n = f"{name}-{n}", n + 1
        used.add(label)
        out.append((label, m.group(1), (doc + " " + statement).strip()[:TEXT_CAP]))
        if len(out) >= MAX_PER_LEAN:
            break
    return out


def _words(name: str) -> str:
    from principia import unified

    return unified.lean_extra(name.split(".")[-1]) + " " + name.replace("_", " ")


def make(
    parent: dict[str, Any], pieces: list[Piece], lean: bool = False
) -> Iterator[dict[str, Any]]:
    """Child records of the unified-index record `parent` for `pieces`."""
    source = parent["source"]
    native = parent["id"].split(":", 1)[1]
    keep = {
        k: v
        for k, v in (parent.get("extra") or {}).items()
        if k in ("channel", "dt")  # what the date / channel filters read
    }
    for label, kind, text in pieces:
        sub = kind.lower()
        title = label if lean else " ".join(label.split("-", 1))
        rec = record(
            source,
            f"{native}#{label}",
            "statement",
            sub
            if sub in ("theorem", "lemma", "proposition", "definition", "conjecture")
            else "theorem",
            trust=parent.get("trust") or "",
            title=title,
            text=text,
            url=parent.get("url"),
            date=parent.get("date"),
            authors=parent.get("authors") or (),
            tags=parent.get("tags") or (),
            links=[("part_of", parent["id"])],
            local_only=True,
            extra=dict(keep, label=label, statement_type=kind),
        )
        rec["cid"] = f"{parent['cid']}#{label}" if parent.get("cid") else None
        if lean:
            rec["_fts_tags"] = _words(label)
        yield rec


def oam_pieces(unit_dir: str | os.PathLike[str]) -> list[Piece]:
    """Statements of one openai/math manuscript folder: its TeX (theorem environments), else its markdown."""
    tex: dict[str, str] = {}
    md: list[str] = []
    root = Path(unit_dir)
    build = (
        root / "build"
    )  # the manuscripts keep their TeX there; \input paths are relative to it
    for p in sorted(root.rglob("*")):
        if p.suffix not in (".tex", ".md") or not p.is_file():
            continue
        try:
            t = p.read_text(encoding="utf-8", errors="replace")[:MAX_DOC]
        except OSError:
            continue
        if p.suffix == ".tex":
            tex[str(p.relative_to(build if p.is_relative_to(build) else root))] = t
        else:
            md.append(t)
    parts = [x for kv in tex.items() for x in kv] if tex else md
    found = parsememo.get(
        "oam-tex" if tex else "oam-md",
        parts,
        lambda: tex_pieces(tex) if tex else md_pieces("\n\n".join(md)),
    )
    return [(a, b, c) for a, b, c in found]


def file_pieces(path: str, text: str) -> list[Piece]:
    """Statements of one work/ file, by its extension."""
    if (
        "lean-stubs" in Path(path).parts
    ):  # sorry'd restatements of papers' theorems: not ours to find twice
        return []
    if path.endswith(".lean"):
        return lean_pieces(text)
    if path.endswith(".tex"):
        return tex_pieces({"main.tex": text[:MAX_DOC]})
    return md_pieces(text)

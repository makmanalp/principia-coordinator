"""Render step for ghdocs override repos (#539): what a resync stores for a repo whose rule has `render`.

`render: {"author": "Plasma AI", "claims": "<glob>", "contents": "<paper's \\input list>"}` (all of it in ghdocs-overrides.json)
- claim files (front matter with `id` and `statement`): the statement alone, titled "<author> claim L7 [open, tier -]"
  (tier from the rule's claim table);
- paper .tex files: each theorem-like environment gets its number in the compiled paper, `[<author> Lemma 18.2: ...]`,
  so "Cor 18.14" finds it, and the file is titled "<author> paper: <first section>".
Without this a resync would replace the labelled, statement-only copy with raw upstream files. Repo text is data.
"""

from __future__ import annotations

import posixpath
import re
from collections.abc import Callable
from typing import Any

_ENVS = (
    "theorem|proposition|lemma|corollary|conjecture|definition|example|question|remark"
)
_EVENT = re.compile(
    r"^[ \t]*(?:\\(?P<appendix>appendix)\b"
    r"|\\input\{(?P<input>[^}]*)\}"
    r"|\\section\{(?P<section>(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}"
    rf"|\\begin\{{(?P<env>maintheorem|{_ENVS})\}}(?:\[(?P<title>(?:[^\[\]]|\[[^\]]*\])*)\])?)",
    re.M,
)
_LABEL = re.compile(r"\s*(\\label\b)")


def _letter(n: int) -> str:
    return chr(ord("A") + n - 1)


def label_paper(
    contents: str, texts: dict[str, str], root: str, author: str
) -> dict[str, str]:
    """{path: text with numbered labels}. `contents` \\inputs the files in paper order, relative to `root` (the main .tex folder, one above it); sections are
    numbered across them (letters after \\appendix), theorem-like environments share one counter per section."""
    section = count = main = 0
    appendix = False
    out: dict[str, str] = {}

    def walk(path: str) -> None:
        nonlocal section, count, main
        text = texts.get(path)
        if text is None:
            return
        pieces, last = [], 0
        for m in _EVENT.finditer(text):
            if m["section"] is not None:
                section, count = section + 1, 0
                continue
            if m["env"] is None:
                continue
            if m["env"] == "maintheorem":
                main += 1
                head = f"Theorem {_letter(main)}"
            else:
                count += 1
                num = _letter(section) if appendix else str(section)
                head = f"{m['env'].capitalize()} {num}.{count}"
            title = f": {m['title']}" if m["title"] else ""
            label = _LABEL.match(text, m.end())  # the number sits before the \\label
            at = label.start(1) if label else m.end()
            pieces += [text[last:at], f"\\textbf{{[{author} {head}{title}]}} "]
            last = at
        out[path] = "".join(pieces) + text[last:]

    for m in _EVENT.finditer(contents):
        if m["appendix"]:
            appendix, section = True, 0
        elif m["input"]:
            name = m["input"] if m["input"].endswith(".tex") else m["input"] + ".tex"
            walk(posixpath.join(root, name))
    return out


def front_matter(text: str) -> dict[str, str]:
    """The top-level `key: value` and `key: |` block entries of a file's --- front matter; {} without one."""
    m = re.match(r"---\n(.*?)\n---\n", text, re.S)
    out: dict[str, str] = {}
    key = ""
    for line in m.group(1).split("\n") if m else []:
        head = re.match(r"(\w+):[ \t]*(.*)$", line)
        if head:
            key = head[1]
            out[key] = "" if head[2][:1] in ("|", ">") else head[2].strip().strip('"')
        elif key and (line.startswith("  ") or not line):
            out[key] += line[2:] + "\n"
    return {k: v.strip() for k, v in out.items()}


def tiers(table: str) -> dict[str, str]:
    """{claim id: tier} of a markdown table with columns id | ... | tier."""
    head: list[str] = []
    out: dict[str, str] = {}
    for line in table.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if not head:
            if {"id", "tier"} <= set(cells):
                head = cells
            continue
        row = dict(zip(head, cells))
        if row.get("tier"):
            out[row.get("id", "")] = row["tier"]
    return out


def claim(text: str, author: str, tier: dict[str, str]) -> tuple[str, str] | None:
    """(title, statement-only text) of a claim file; None when the file is not one."""
    fm = front_matter(text)
    cid = fm.get("id", "")
    paragraphs = re.split(r"\n[ \t]*\n", fm.get("statement", ""))
    statement = "\n\n".join(" ".join(p.split()) for p in paragraphs).strip()
    if not cid or not statement:
        return None
    status, t = fm.get("status", "-"), tier.get(cid, "-")
    body = f"# {cid} ({author} claim, status {status}, tier {t})\n\n{statement}\n"
    return f"{author} claim {cid} [{status}, tier {t}]", body


def render(
    spec: dict[str, Any],
    texts: list[tuple[str, str]],
    contents: str,
    table: str,
    matches: Callable[[str, str], bool],
    title_of: Callable[[str, str], str],
) -> tuple[list[tuple[str, str]], dict[str, str]]:
    """-> (texts to store, {path: title} for the ones whose title is not the file's own first heading).
    `matches(glob, path)` and `title_of(text, path)` are ghdocs' own."""
    author = str(spec.get("author") or "")
    titles: dict[str, str] = {}
    by_path = dict(texts)
    if contents:
        root = posixpath.dirname(posixpath.dirname(str(spec["contents"])))
        for path, text in label_paper(contents, by_path, root, author).items():
            by_path[path] = text
        parts = posixpath.dirname(str(spec["contents"])) + "/"
        for path, text in texts:
            if path.startswith(parts) and path.endswith(".tex"):
                titles[path] = f"{author} paper: {title_of(text, path)}"
    tier = tiers(table)
    for path, text in texts:
        if spec.get("claims") and matches(spec["claims"], path):
            if done := claim(text, author, tier):
                titles[path], by_path[path] = done
    return [(p, by_path[p]) for p, _ in texts], titles

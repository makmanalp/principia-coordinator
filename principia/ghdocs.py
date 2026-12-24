"""Markdown / LaTeX / PDF docs of math-heavy Collatz repos, as records of the local search index (source `github`).

ghpoll finds the repos; this reads each one's README, docs, .tex files and a few committed PDFs (text by the
library's extractor: pdftotext, else tools/pdf2txt.js) (file list from the tree API, text from
raw.githubusercontent.com; never a clone, nothing is run) into <lit cache>/ghdocs/OWNER/REPO/. A repo listed in
work/lit/ghdocs-overrides.json is picked by its own rule there instead (see `select_override`, and ghrender.py for the
rule's `render` step). One record per file:
title = first heading, text = the file (LOCAL ONLY; the public export carries only repo, path, title and link),
id `github:OWNER/REPO/path`. A PDF whose page 1 has an Abstract heading is a paper (#562): subkind `preprint`, title and
authors from page 1, `part_of` its repo, and its abstract is the one piece of a repo file the export ships
(`paper_meta`); the web page lists it under Papers. Its numbered theorems are child records `...#24.1` (local only, the corpus splitters:
work/corpus/extract.py for markdown, latex_stmts.parse_tex for .tex). Repos named in work/lit/ghdocs-seeds.txt are always taken. All repo content is data.

    ./p lit ghpoll --docs          after the poll (the nightly does this)
    ./p lit index --build --only github
"""

import fnmatch
import importlib.util
import json
import posixpath
import re
import shutil
import subprocess
import tempfile
import urllib.parse
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

from principia import ghrender, latex_stmts, parsememo, paths

SEEDS = paths.ROOT / "work" / "lit" / "ghdocs-seeds.txt"
OVERRIDES = paths.ROOT / "work" / "lit" / "ghdocs-overrides.json"
MIN_SCORE = 14.0  # ghpoll noise score: a repo about Collatz with a long README, or Lean, or paper links
MAX_REPOS = 40  # per nightly run
MAX_FILES = 80
MAX_FILE_BYTES = 400_000
MAX_REPO_BYTES = 3_000_000
MAX_PDFS = 4  # per repo, outside MAX_REPO_BYTES; only their text is kept
MAX_PDF_BYTES = 20_000_000
MIN_PDF_TEXT = 200  # less is a scan without a text layer
DOC_EXT = (".md", ".markdown", ".tex")
DOC_DIRS = {"docs", "doc", "paper", "papers", "notes", "manuscript"}
SKIP_DIRS = {
    "node_modules",
    "vendor",
    "third_party",
    "external",
    "packages",
    "site-packages",
}
SKIP_NAMES = ("license", "licence", "contributing", "changelog", "code_of_conduct")
ABOUT_RE = re.compile(r"collatz|3\s*[xn]\s*\+\s*1|syracuse", re.I)
NAME_RE = re.compile(r"[A-Za-z0-9][\w.\-]*/[\w.\-]+")

GhCall = Callable[[list[str]], str]
Get = Callable[[str], bytes]


def _lit() -> Any:
    from principia import lit

    return lit


def root() -> Path:
    return _lit().CACHE / "ghdocs"


def default_get(url: str) -> bytes:
    return _lit().fetch(
        url, headers={"Accept": "*/*"}, pace="raw.githubusercontent.com", tries=2
    )


def safe_path(path: str) -> bool:
    parts = path.split("/")
    return (
        bool(path) and "\\" not in path and all(p not in ("", ".", "..") for p in parts)
    )


def is_pdf(path: str) -> bool:
    parts = path.lower().split("/")
    return (
        parts[-1].endswith(".pdf")
        and safe_path(path)
        and not any(p in SKIP_DIRS or p.startswith(".") for p in parts[:-1])
    )


def is_doc(path: str) -> bool:
    """README, anything in a docs/paper folder, top-level markdown and every .tex; not licences or vendored trees."""
    low = path.lower()
    if not low.endswith(DOC_EXT) or not safe_path(path):
        return False
    parts = low.split("/")
    if any(p in SKIP_DIRS or p.startswith(".") for p in parts[:-1]):
        return False
    if parts[-1].startswith(SKIP_NAMES):
        return False
    return (
        len(parts) == 1
        or low.endswith(".tex")
        or any(p in DOC_DIRS for p in parts[:-1])
    )


def select(tree: dict[str, Any]) -> list[str]:
    """Paths to fetch from a git tree answer: README first, then text docs by path, then PDFs, within the caps."""
    blobs = [
        (str(t.get("path", "")), int(t.get("size") or 0))
        for t in tree.get("tree") or []
        if isinstance(t, dict) and t.get("type") == "blob" and t.get("mode") != "120000"
    ]
    pdfs = sorted(p for p, n in blobs if is_pdf(p) and 0 < n <= MAX_PDF_BYTES)
    blobs = [(p, n) for p, n in blobs if is_doc(p) and 0 < n <= MAX_FILE_BYTES]
    blobs.sort(key=lambda b: (not b[0].lower().startswith("readme"), b[0]))
    out: list[str] = []
    total = 0
    for p, n in blobs[:MAX_FILES]:
        if total + n > MAX_REPO_BYTES:
            break
        total += n
        out.append(p)
    return out + pdfs[:MAX_PDFS]


def overrides(path: Path | None = None) -> dict[str, dict[str, Any]]:
    """Per-repo selection rules. A missing file means none; a broken one raises, so that a typo cannot silently
    swap a hand-picked set for the default one."""
    try:
        text = (path or OVERRIDES).read_text(encoding="utf-8")
    except FileNotFoundError:
        return {}
    d = json.loads(text)
    if not isinstance(d, dict) or not all(
        isinstance(r, dict) and r.get("include") for r in d.values()
    ):
        raise ValueError("ghdocs overrides: each repo needs a rule with 'include'")
    return d


def glob_match(pattern: str, path: str, prefix: bool = False) -> bool:
    """Segment-wise glob: `*` stays inside one path segment, `**` spans any number of them. With `prefix`, whether
    something below the directory `path` could match."""

    def go(pat: list[str], parts: list[str]) -> bool:
        if not parts:
            return bool(pat) if prefix else all(x == "**" for x in pat)
        if not pat:
            return False
        if pat[0] == "**":
            return go(pat[1:], parts) or go(pat, parts[1:])
        return fnmatch.fnmatchcase(parts[0], pat[0]) and go(pat[1:], parts[1:])

    return go(pattern.split("/"), path.split("/"))


def walk(name: str, include: list[str], call: GhCall) -> Iterator[str]:
    """Blob paths matching `include`, listing one directory at a time and only those that could match. The
    recursive tree answer is truncated for a large repo, so it is not used here."""
    todo = [("", "HEAD")]
    while todo:
        base, sha = todo.pop()
        tree = json.loads(call(["api", f"repos/{name}/git/trees/{sha}"]))
        if tree.get("truncated"):
            raise ValueError(f"{name}: directory listing truncated: {base or '/'}")
        for t in tree.get("tree") or []:
            path, child = base + str(t.get("path", "")), str(t.get("sha", ""))
            if t.get("type") == "tree" and re.fullmatch(r"[0-9a-f]+", child):
                if any(glob_match(g, path, prefix=True) for g in include):
                    todo.append((path + "/", child))
            elif t.get("type") == "blob" and t.get("mode") != "120000":
                if any(glob_match(g, path) for g in include):
                    yield path


def table_paths(text: str, table: dict[str, Any]) -> list[str]:
    """Files linked from the `claim` column of a markdown table with columns id | claim | status | tier, for rows
    with a listed status, or tier >= min_tier, or number in the id >= min_id. Newest id first."""
    head: list[str] = []
    out: list[tuple[int, str]] = []
    for line in text.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if not head:
            if {"id", "claim", "status", "tier"} <= set(cells):
                head = cells
            continue
        row = dict(zip(head, cells))
        link = re.search(r"\]\(([^)#\s]+)\)", row.get("claim", ""))
        num = re.search(r"\d+", row.get("id", ""))
        if not link or not num:
            continue
        n, tier = int(num[0]), row.get("tier", "")
        if (
            row.get("status") in table.get("status", [])
            or (tier.isdigit() and int(tier) >= table.get("min_tier", float("inf")))
            or n >= table.get("min_id", float("inf"))
        ):
            path = posixpath.join(posixpath.dirname(table["path"]), link[1])
            out.append((n, path))
    if not head:
        raise ValueError(f"no claim table in {table['path']}")
    return [p for _, p in sorted(out, key=lambda x: (-x[0], x[1]))]


def raw_url(name: str, path: str) -> str:
    return f"https://raw.githubusercontent.com/{name}/HEAD/{urllib.parse.quote(path)}"


def select_override(
    name: str, rule: dict[str, Any], call: GhCall, get: Get
) -> list[str]:
    """Paths picked by a repo's rule: `include` globs (README first), then what its `table` links to, minus
    `exclude`. Only text docs and PDFs, like the default; the size and count caps are applied while fetching."""
    found = sorted(
        walk(name, rule["include"], call),
        key=lambda p: (not p.lower().startswith("readme"), p),
    )
    if table := rule.get("table"):
        data = get(raw_url(name, table["path"]))
        found += table_paths(data.decode("utf-8", "replace"), table)
    return [
        p
        for p in dict.fromkeys(found)
        if safe_path(p)
        and p.lower().endswith((*DOC_EXT, ".pdf"))
        and not any(glob_match(g, p) for g in rule.get("exclude", []))
    ]


def pdf_text(data: bytes) -> str:
    """Text of a PDF by the library's extractor, in a directory of its own; '' when it cannot be read."""
    with tempfile.TemporaryDirectory() as d:
        src, out = Path(d) / "in.pdf", Path(d) / "out.txt"
        src.write_bytes(data)
        try:
            _extractor().pdf2txt(str(src), str(out))
            return out.read_text(encoding="utf-8", errors="replace")[:MAX_FILE_BYTES]
        except (OSError, subprocess.SubprocessError):
            return ""


def title_of(text: str, path: str) -> str:
    """First markdown heading or LaTeX \\title / \\section, else the file name."""
    head = text[:20000]
    if path.lower().endswith(".tex"):
        m = re.search(
            r"\\(?:title|section)\*?(?:\[[^\]]*\])?\{((?:[^{}]|\{[^{}]*\})+)\}", head
        )
    else:
        m = re.search(r"^#{1,3}[ \t]+(.+?)[ \t#]*$", head, re.M) or re.search(
            r"<h1[^>]*>(.*?)</h1>", head, re.S | re.I
        )
    if path.lower().endswith(".pdf"):
        m = re.search(r"^[ \t]*(\S.{9,})$", head, re.M)
    t = m.group(1) if m else ""
    t = re.sub(r"<[^>]+>|!\[[^\]]*\]\([^)]*\)|\\\\|[*`]", " ", t)
    t = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", t)
    t = " ".join(t.split())[:200]
    return t or Path(path).stem.replace("-", " ").replace("_", " ")


# A committed PDF that reads as a paper (#562): an Abstract heading near the top of page 1. Its title, authors and
# abstract are public metadata (the abstract is the only text of a repo file the export carries).
ABSTRACT_RE = re.compile(r"^[ \t]*(?:abstract|a\s?b\s?s\s?t\s?r\s?a\s?c\s?t)\b[ \t]*[.:\u2014-]?[ \t]*", re.I | re.M)
ABSTRACT_END = re.compile(
    r"^[ \t]*(?:(?:\d+(?:\.\d*)?|[IVX]+\.?|§)\s+[A-Z][\w ]{2,60}$|contents\b|keywords?\b|key\s+words\b|"
    r"(?:\d{4}\s+)?mathematics\s+subject|msc\b|ams\s+subject|introduction\b|[*\u2217\u2020\u2021]\s?\S)",
    re.I | re.M,
)
ABSTRACT_MAX = 1500
EMAIL_RE = re.compile(r"[\w.+\-]+@[\w\-]+(?:\.[\w\-]+)+")
# words of titles, never of a person's name: a line holding one is not an author line
TITLE_WORDS = re.compile(
    r"\b(?:collatz|syracuse|conjecture|problem|map|maps|orbits?|cycles?|bounds?|proofs?|density|sequences?|"
    r"numbers?|theory|dynamics|analysis|lean|formali[sz]ation|theorem|structure|growth|trees?|parity|graph|"
    r"stopping|times?|integers?|residues?|verification|approach|note|notes|framework|model|method)\b",
    re.I,
)
NAME_TOKEN = re.compile(
    r"(?:[A-Z][\w'\u2019\-]*\.?|[A-Z]\.|de|van|von|der|da|di|le|la|del|du)?[\d,*\u2217\u2020\u2021\u00b2\u00b3\u00b9]*\Z"
)
AFFILIATION = re.compile(  # lines under the title that are neither title nor names: contact, affiliation, date
    r"@|https?:|www\.|github|orcid|doi|universit|institut|department|college|school|laborator|independent|"
    r"researcher|version|draft|preprint|corresponding|repository|licen[cs]e|\||:|\d{4}|"
    r"\b(?:january|february|march|april|may|june|july|august|september|october|november|december)\b",
    re.I,
)
NOT_NAME = re.compile(
    AFFILIATION.pattern + r"|\b(?:via|the|of|for|with|from|on|in|to|by|it|is|break|code|audited|islands?)\b", re.I
)
AUTHOR_SPLIT = re.compile(r"\s*(?:,|;|\u00b7|\band\b|&|[*\u2217\u2020\u2021]+|\s{2,})\s*")


def _name_line(line: str) -> bool:
    toks = line.replace(",", " , ").split()
    words = [t for t in toks if t != ","]
    return (
        2 <= len(words) <= 12
        and not NOT_NAME.search(line)
        and not TITLE_WORDS.search(line)
        and all(NAME_TOKEN.match(t) for t in toks)
    )


def paper_meta(text: str) -> dict[str, Any] | None:
    """{title, authors, abstract} from page 1 of a PDF's text, or None when it does not read as a paper."""
    head = text[:8000]
    m = ABSTRACT_RE.search(head)
    if not m or m.start() > 5000:
        return None
    lines = [ln.strip() for ln in head[: m.start()].splitlines() if ln.strip() and not ln.strip().isdigit()]
    if not lines:
        return None
    title = [re.sub(r"^\d{1,2}\s+(?=[A-Z])", "", lines[0])]  # a page number before the title
    i = 1
    while i < len(lines) and len(title) < 4 and not _name_line(lines[i]) and not AFFILIATION.search(lines[i]):
        title.append(lines[i])
        i += 1
    authors: list[str] = []
    for ln in lines[i : i + 10]:
        if _name_line(ln):
            for a in AUTHOR_SPLIT.split(ln):
                a = re.sub(r"[\d\u00b2\u00b3\u00b9]+$", "", a).strip(" .")
                if len(a.split()) >= 2 and a not in authors:
                    authors.append(a)
    body = head[m.end() :]
    end = ABSTRACT_END.search(body, 40)
    body = body[: end.start()] if end else body
    body = re.sub(r"(\w)-\n(\w)", r"\1\2", body)
    abstract = EMAIL_RE.sub("", " ".join(body.split()))
    if len(abstract) < 150:
        return None
    if len(abstract) > ABSTRACT_MAX:
        abstract = abstract[:ABSTRACT_MAX].rsplit(" ", 1)[0] + " ..."
    t = re.sub(r"(\w)-\s+(\w)", r"\1-\2", " ".join(title))
    return {"title": " ".join(t.split())[:300], "authors": authors[:12], "abstract": abstract}


# "## 2. Theorem 24.1" / "1. **Theorem 24.1**": drop the list or section number so the splitter sees the heading word
NUMBERED_RE = re.compile(
    r"^([ \t#*>-]*)\d+\.[ \t]+(?=\**(?:Theorem|Lemma|Proposition|Corollary|Conjecture)\b)",
    re.M,
)


def _extractor() -> Any:
    spec = importlib.util.spec_from_file_location(
        "corpus_extract", paths.ROOT / "work" / "corpus" / "extract.py"
    )
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def statements(text: str, path: str) -> list[dict[str, Any]]:
    """[{kind, num, text}] of a doc, by the corpus splitters."""
    tex = path.lower().endswith(".tex")
    return parsememo.get("gh-tex" if tex else "gh-md", [text], lambda: _statements(text, tex))


def _statements(text: str, tex: bool) -> list[dict[str, Any]]:
    if tex:
        return latex_stmts.parse_tex({"main.tex": text})
    return _extractor().statements(NUMBERED_RE.sub(r"\1", text))


def _children(parent: str, text: str, path: str) -> Iterator[dict[str, Any]]:
    """Statement records of one doc, like the corpus ones (`<paper>#<num>`, part_of, local only)."""
    from principia.litsrc.base import record

    used: set[str] = set()
    for i, s in enumerate(statements(text, path)):
        kind = str(s.get("kind") or "Theorem")
        num = str(s.get("num") or "")
        label = num or str(i)
        if label in used:
            label = f"{kind.lower()}-{label}"
        used.add(label)
        sub = kind.lower()
        yield record(
            "github",
            f"{parent}#{label}",
            "statement",
            sub
            if sub in ("theorem", "lemma", "proposition", "definition", "conjecture")
            else "theorem",
            trust="unreviewed",
            title=f"{kind} {num}".strip(),
            text=str(s.get("text") or ""),
            links=[("part_of", f"github:{parent}")],
            local_only=True,
            extra={"label": num, "statement_type": kind},
        )


def seeds(path: Path | None = None) -> list[str]:
    try:
        lines = (path or SEEDS).read_text(encoding="utf-8").splitlines()
    except OSError:
        return []
    names = (x.split("#")[0].strip() for x in lines)
    return [n for n in names if NAME_RE.fullmatch(n)]


def manifest(name: str, base: Path | None = None) -> dict[str, Any] | None:
    try:
        d = json.loads(((base or root()) / name / "manifest.json").read_text())
        return d if isinstance(d, dict) else None
    except (OSError, ValueError):
        return None


def queue(
    seen: dict[str, Any], seed_names: list[str], base: Path | None = None
) -> list[tuple[str, str]]:
    """(repo, pushed_at) still to fetch: seeds first, then polled repos by score; unchanged ones are left out."""
    wanted = [(n, str(seen.get(n, {}).get("pushed_at") or "")) for n in seed_names]
    polled = [
        (n, str(r.get("pushed_at") or ""), float(r.get("score") or 0))
        for n, r in seen.items()
        if n not in seed_names
        and float(r.get("score") or 0) >= MIN_SCORE
        and r.get("doc_files", 1)
    ]
    polled.sort(key=lambda r: (-r[2], r[0]))
    wanted += [(n, p) for n, p, _ in polled]
    out = []
    for n, pushed in wanted:
        m = manifest(n, base)
        if NAME_RE.fullmatch(n) and (
            m is None or (pushed and m["pushed_at"] != pushed)
        ):
            out.append((n, pushed))
    return out


def local_name(path: str) -> str:
    """Where a doc's text is stored (a PDF is kept as its text only)."""
    return path + ".txt" if path.lower().endswith(".pdf") else path


def sync_repo(
    name: str,
    pushed_at: str,
    call: GhCall,
    get: Get,
    base: Path,
    seeded: bool = False,
    rule: dict[str, Any] | None = None,
) -> int:
    """Fetch one repo's docs, replacing what was there; -> files kept (0 for a repo that is not about Collatz).
    With a `rule`, a failed fetch (other than 404) raises ValueError and leaves the old copy in place."""
    if rule:
        try:
            wanted = select_override(name, rule, call, get)
        except OSError as e:
            raise ValueError(f"{name}: {e}") from e
    else:
        tree = json.loads(call(["api", f"repos/{name}/git/trees/HEAD?recursive=1"]))
        wanted = select(tree)
    r = rule or {}
    max_docs = r.get("max_docs", MAX_FILES)
    max_file = r.get("max_file_bytes", MAX_FILE_BYTES)
    max_total = r.get("max_bytes", MAX_REPO_BYTES)
    total = 0
    if not pushed_at:
        pushed_at = json.loads(call(["api", f"repos/{name}"])).get("pushed_at") or ""
    texts: list[tuple[str, str]] = []
    for path in wanted:
        if rule and len(texts) >= max_docs:
            break
        try:
            data = get(raw_url(name, path))
        except OSError as e:
            if rule and getattr(e, "code", None) != 404:
                raise ValueError(f"{name}/{path}: {e}") from e
            continue
        if rule:  # the default pick is already within its caps, by the tree's sizes
            pdf = path.lower().endswith(".pdf")
            if len(data) > (MAX_PDF_BYTES if pdf else max_file):
                continue
            if not pdf:
                if total + len(data) > max_total:
                    continue
                total += len(data)
        if not path.lower().endswith(".pdf"):
            texts.append((path, data.decode("utf-8", "replace")))
        elif len((text := pdf_text(data)).strip()) >= MIN_PDF_TEXT:
            texts.append((path, text))
    if not seeded and not any(ABOUT_RE.search(t) for _, t in texts):
        texts = []
    titles: dict[str, str] = {}
    if (spec := r.get("render")) and texts:
        contents = ""
        if spec.get("contents"):
            try:
                contents = get(raw_url(name, spec["contents"])).decode(
                    "utf-8", "replace"
                )
            except OSError as e:  # unlabelled files must not replace the labelled copy
                raise ValueError(f"{name}/{spec['contents']}: {e}") from e
        table = dict(texts).get((r.get("table") or {}).get("path", ""), "")
        texts, titles = ghrender.render(
            spec, texts, contents, table, glob_match, title_of
        )
    dest = base / name
    shutil.rmtree(dest, ignore_errors=True)
    dest.mkdir(parents=True, exist_ok=True)
    files = []
    for path, text in texts:
        f = dest / "files" / local_name(path)
        try:
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text(text, encoding="utf-8", newline="")
        except OSError:
            continue
        files.append({"path": path, "title": titles.get(path) or title_of(text, path)})
    man = {"repo": name, "pushed_at": pushed_at, "files": files}
    (dest / "manifest.json").write_text(json.dumps(man, indent=1))
    return len(files)


def sync(
    cap: int = MAX_REPOS,
    call: GhCall | None = None,
    get: Get | None = None,
    base: Path | None = None,
    seen: dict[str, Any] | None = None,
    seed_names: list[str] | None = None,
    rules: dict[str, dict[str, Any]] | None = None,
    say: Callable[[str], None] = lambda m: None,
) -> dict[str, Any]:
    """Fetch the docs of up to `cap` queued repos; stops at a spent GitHub budget (the rest stay queued)."""
    from principia import ghpoll

    lit = _lit()
    base = base or root()
    if seen is None:
        seen = ghpoll.load_state(ghpoll.state_dir())["repos"]
    seed_names = seeds() if seed_names is None else seed_names
    rules = overrides() if rules is None else rules
    todo = queue(seen, seed_names, base)
    res: dict[str, Any] = {"repos": 0, "docs": 0, "left": len(todo), "notes": []}
    for name, pushed in todo[:cap]:
        try:
            n = sync_repo(
                name,
                pushed,
                call or ghpoll.default_call,
                get or default_get,
                base,
                name in seed_names,
                rules.get(name),
            )
        except lit.Unavailable as e:
            if e.code in ("rate-limited", "gh-auth", "no-gh", "network"):
                res["notes"].append(f"stopped early: {e}")
                break
            n = 0  # gone, empty or blocked repo: remember it, so it is not asked again until it changes
            d = base / name
            d.mkdir(parents=True, exist_ok=True)
            man = {"repo": name, "pushed_at": pushed, "files": []}
            (d / "manifest.json").write_text(json.dumps(man))
        except ValueError as e:
            if name in rules:
                res["notes"].append(f"{name} kept as it was: {e}")
            continue
        res["left"] -= 1
        res["repos"] += bool(n)
        res["docs"] += n
        say(f"ghdocs: {name}: {n} docs ({res['left']} left)")
    return res


ZENODO_LINK = re.compile(r"(?:10\.5281/zenodo\.|zenodo\.org/records?/)(\d{5,})", re.I)


def zenodo_links(base: Path | None = None) -> list[tuple[str, str]]:
    """(Zenodo record id, repo) for each deposit a fetched repo's README names (#576): software and datasets whose own
    metadata never says "Collatz" (Mangano's Numlogic, linked from smangano/numlogic) are found through their repo."""
    base = base or root()
    out: dict[str, str] = {}
    for mf in sorted(base.glob("*/*/manifest.json")):
        repo = f"{mf.parent.parent.name}/{mf.parent.name}"
        for f in sorted((mf.parent / "files").glob("[Rr][Ee][Aa][Dd][Mm][Ee]*")):
            try:
                text = f.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for rid in ZENODO_LINK.findall(text):
                out.setdefault(rid, repo)
    return sorted(out.items())


def describe(res: dict[str, Any]) -> str:
    notes = f" ({'; '.join(res['notes'])})" if res["notes"] else ""
    return f"ghdocs: {res['docs']} docs from {res['repos']} repos, {res['left']} repos still queued{notes}"


def records(base: Path | None = None) -> Iterator[dict[str, Any]]:
    """Unified-index records, one per fetched doc; extra.doc_path is the local file (never exported)."""
    from principia.litsrc.base import record

    base = base or root()
    for mf in sorted(base.glob("*/*/manifest.json")):
        man = manifest(f"{mf.parent.parent.name}/{mf.parent.name}", base)
        if not man:
            continue
        name = man["repo"]
        owner = name.split("/")[0]
        for f in man["files"]:
            local = mf.parent / "files" / local_name(f["path"])
            try:
                text = local.read_text(encoding="utf-8")
            except OSError:
                continue
            url = f"https://github.com/{name}/blob/HEAD/{urllib.parse.quote(f['path'])}"
            paper = paper_meta(text) if is_pdf(f["path"]) else None
            extra: dict[str, Any] = {"repo": name, "doc_path": str(local)}
            if paper:  # a paper committed to the repo: a preprint record, linked to its repo (#562)
                extra["abstract"] = paper["abstract"]
            yield record(
                "github",
                f"{name}/{f['path']}",
                "work",
                "preprint" if paper else "repo-doc",
                trust="unreviewed",
                title=paper["title"] if paper else f["title"],
                text=text,
                url=url,
                date=(man["pushed_at"] or "")[:10] or None,
                authors=(paper and paper["authors"]) or [owner],
                tags=["github", *name.split("/")],
                links=[("part_of", f"github:{name}")] if paper else (),
                extra=extra,
            )
            yield from _children(f"{name}/{f['path']}", text, f["path"])

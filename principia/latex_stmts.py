"""Statements and constants of arXiv papers from their LaTeX (backlog #301 step 1). Local only, never exported.

Two readers feed one sidecar store, `work/corpus/latex_statements.jsonl` (next to INDEX.jsonl; one record per paper:
key, arxiv, source, statements, constants). Statements carry their provenance in `src`:

  latex-src  theorem-like environments read from the paper's own LaTeX source archive (`import`, below)
  ar5iv      the same environments read from arXiv Labs' LaTeXML rendering of that source (ar5iv.labs.arxiv.org/html/<id>);
             math keeps its original TeX (the `alttext`), so `tex` is the author's formula, `text` its plain rendering
  pdf-regex  what the old regex extractor (work/corpus/extract.py) found in the PDF text; every record without a sidecar
             entry keeps those, tagged at load time

Why ar5iv and not arxiv.org/src: arxiv.org/robots.txt disallows /src and /e-print (and export.arxiv.org disallows everything),
while /html (ar5iv) is allowed. Source archives are therefore only read when someone hands one over (`import`), the same way
HAND-DOWNLOAD.md works; the bulk route arXiv offers for sources is its requester-pays S3 bucket, which needs an account decision.
Fetching is paced (>= 3.1 s, arXiv's API terms), generic User-Agent through principia/http.py, raw pages cached under
work/corpus/latex_cache/ (local only).

Archives are untrusted: `unpack` copies only .tex/.ltx files out of a tar/gzip into a new directory, never extracts links,
absolute or '..' names, and caps member count and sizes. Nothing from an archive is ever run.

Merge: `overlay(records, path)` replaces a paper's regex statements with the LaTeX ones (corpus.load and corpus_fts do this).
"""

from __future__ import annotations

import gzip
import io
import json
import os
import re
import tarfile
from html.parser import HTMLParser
from pathlib import Path
from typing import Any, Iterable, Iterator

from principia import pacer

KINDS = (
    "theorem",
    "lemma",
    "proposition",
    "corollary",
    "conjecture",
    "definition",
    "claim",
    "problem",
    "question",
    "hypothesis",
)
DEFAULT_ENVS = {
    "theorem": "Theorem", "thm": "Theorem", "lemma": "Lemma", "lem": "Lemma", "proposition": "Proposition",
    "prop": "Proposition", "corollary": "Corollary", "cor": "Corollary", "conjecture": "Conjecture",
    "conj": "Conjecture", "definition": "Definition", "defn": "Definition", "claim": "Claim",
}  # fmt: skip
MAX_FILES, MAX_FILE, MAX_TOTAL = 2000, 8 << 20, 80 << 20
PACE = pacer.USERS["latex_stmts"][1]  # seconds between requests
AR5IV = "https://ar5iv.labs.arxiv.org/html/"
STMT_TEXT_MAX = 1200
MAX_STMTS = (
    150  # per paper (a catalogue paper has 500; the regex extractor stops at 60)
)

Stmt = dict[str, Any]


# ---------------------------------------------------------------- paths


def store_path(index_path: str | os.PathLike[str] | None = None) -> Path | None:
    """The sidecar next to the index in use ($PRINCIPIA_LATEX_STATEMENTS overrides; '' or '0' turns it off)."""
    from principia import flags

    e = flags.get("PRINCIPIA_LATEX_STATEMENTS")
    if e is not None and e != "":
        return None if e == "0" else Path(e).expanduser()
    if index_path is None:
        from principia import paths

        index_path = paths.data_path("index", quiet=True)
    return Path(index_path).parent / "latex_statements.jsonl"


def cache_dir(index_path: str | os.PathLike[str] | None = None) -> Path:
    p = store_path(index_path)
    return (p.parent if p else Path(".")) / "latex_cache"


# ---------------------------------------------------------------- TeX to plain text

_SYM = {
    r"\leq": "<=", r"\le": "<=", r"\geq": ">=", r"\ge": ">=", r"\neq": "!=", r"\ne": "!=", r"\cdot": "*", r"\times": "x",
    r"\infty": "infinity", r"\to": "->", r"\rightarrow": "->", r"\mapsto": "->", r"\in": " in ", r"\equiv": " == ",
    r"\pmod": " mod ", r"\bmod": " mod ", r"\mod": " mod ", r"\log": "log", r"\ldots": "...", r"\dots": "...", r"\cdots": "...",
    r"\pm": "+-", r"\sum": "sum", r"\prod": "prod", r"\ell": "l", r"\alpha": "alpha", r"\beta": "beta", r"\gamma": "gamma",
    r"\delta": "delta", r"\epsilon": "epsilon", r"\varepsilon": "epsilon", r"\lambda": "lambda", r"\mu": "mu", r"\sigma": "sigma",
    r"\theta": "theta", r"\pi": "pi", r"\omega": "omega", r"\phi": "phi", r"\varphi": "phi", r"\ln": "ln", r"\sim": "sim",
    r"\approx": "approx", r"\mid": "|", r"\quad": " ", r"\qquad": " ", r"\,": " ", r"\;": " ", r"\!": "", r"\ ": " ",
    r"\lfloor": "floor(", r"\rfloor": ")", r"\lceil": "ceil(", r"\rceil": ")", r"\left": "", r"\right": "", r"\big": "",
    r"\Big": "", r"\bigl": "", r"\bigr": "", r"\Bigl": "", r"\Bigr": "", r"\setminus": "\\", r"\subset": "subset",
    r"\subseteq": "subseteq", r"\forall": "for all", r"\exists": "exists", r"\emptyset": "empty set", r"\Rightarrow": "=>",
    r"\implies": "=>", r"\iff": "<=>", r"\leftrightarrow": "<->", r"\lt": "<", r"\gt": ">", r"\ll": "<<", r"\gg": ">>",
    r"\&": "&", r"\%": "%", r"\$": "$", r"\{": "{", r"\}": "}", r"\_": "_",
}  # fmt: skip
_SYM_RE = re.compile(
    "|".join(
        re.escape(k) + r"(?![A-Za-z])" if k[-1].isalpha() else re.escape(k)
        for k in sorted(_SYM, key=len, reverse=True)
    )
)
_GREEK = {
    "sigma",
    "gamma",
    "delta",
    "theta",
    "lambda",
    "omega",
    "phi",
    "psi",
    "xi",
    "zeta",
    "eta",
    "kappa",
    "rho",
    "tau",
    "chi",
    "nu",
    "mu",
    "pi",
    "alpha",
    "beta",
    "epsilon",
}
_WRAP = re.compile(
    r"\\(?:mathbb|mathbf|mathrm|mathcal|mathfrak|mathit|mathsf|textbf|textit|textrm|textsf|texttt|text|emph|operatorname|boldsymbol|bm|mbox|underline|overline|hat|tilde|bar|vec)\s*\{([^{}]*)\}"
)
_FRAC = re.compile(r"\\[dt]?frac\s*\{([^{}]*)\}\s*\{([^{}]*)\}")
_SQRT = re.compile(r"\\sqrt\s*(?:\[([^\]]*)\])?\s*\{([^{}]*)\}")
_ENVS = re.compile(r"\\(?:begin|end)\s*\{[^{}]*\}(?:\[[^\]]*\])?")
_CITE = re.compile(
    r"\\(?:cite[a-z]*|ref|eqref|cref|Cref|autoref|label|footnote|thanks)\s*(?:\[[^\]]*\])?\s*\{[^{}]*\}"
)


def plain(tex: str) -> str:
    """A plain-text rendering of LaTeX text with inline math, good enough for full-text search (not a TeX engine)."""
    s = re.sub(r"(?<!\\)%.*", "", tex)
    s = _CITE.sub("", s)
    s = _ENVS.sub(" ", s)
    s = s.replace("$$", " ").replace("$", " ")
    s = re.sub(r"\\[\[\]()]", " ", s)
    s = _SYM_RE.sub(lambda m: _SYM.get(m.group(0), " "), s)
    for _ in range(4):  # nested wrappers and fractions: peel a few layers
        n = _WRAP.sub(r"\1", s)
        n = _FRAC.sub(r"(\1)/(\2)", n)
        n = _SQRT.sub(
            lambda m: (
                f"root{m.group(1)}({m.group(2)})"
                if m.group(1)
                else f"sqrt({m.group(2)})"
            ),
            n,
        )
        if n == s:
            break
        s = n
    # any other command: drop the name (Greek letters keep it), keep its arguments
    s = re.sub(
        r"\\([a-zA-Z]+)\*?",
        lambda m: m.group(1) if m.group(1).lower() in _GREEK else " ",
        s,
    )
    s = re.sub(r"\^\s*\{([^{}]*)\}", r"^\1", s)
    s = re.sub(r"_\s*\{([^{}]*)\}", r"_\1", s)
    s = (
        s.replace("{", "")
        .replace("}", "")
        .replace("~", " ")
        .replace("\\\\", " ")
        .replace("\\", "")
    )
    return " ".join(s.split())


# ---------------------------------------------------------------- constants

_DEC = re.compile(r"(?<![\w.^])\d+\.\d+(?![\w.])")
_POW = re.compile(r"(?<![\w.])(\d+)\s*\^\s*\{?\s*(-?\d+(?:\.\d+)?)\s*\}?")
_BIG = re.compile(
    r"(?<![\w.^])\d{1,3}(?:,\d{3})+(?![\w^])|(?<![\w.^,])\d{5,}(?![\w.^])"
)
_EXPNUM = re.compile(
    r"(\d+(?:\.\d+)?)\s*(?:\\times|\\cdot|x|\*)\s*10\s*\^\s*\{?\s*(-?\d+)\s*\}?"
)


def constants_of(*texts: str, maxn: int = 60) -> list[str]:
    """Numeric constants: decimal literals (0.6309), powers (2^68, 10^{20}), a x 10^b, and integers of 5+ digits.
    Years (1900-2099) are skipped. Order of first appearance, no repeats."""
    out: list[str] = []
    seen: set[str] = set()
    for t in texts:
        found: list[tuple[int, str]] = []
        for m in _EXPNUM.finditer(t):
            found.append((m.start(), f"{m.group(1)}e{m.group(2)}"))
        for m in _POW.finditer(t):
            found.append((m.start(), f"{m.group(1)}^{m.group(2)}"))
        for m in _DEC.finditer(t):
            found.append((m.start(), m.group(0)))
        for m in _BIG.finditer(t):
            s = m.group(0).replace(",", "")
            if not re.fullmatch(r"(19|20)\d\d", s):
                found.append((m.start(), s))
        for _, c in sorted(found):
            if c not in seen:
                seen.add(c)
                out.append(c)
    return out[:maxn]


# ---------------------------------------------------------------- safe unpacking


_SKIPPED = [0]  # members the last unpack() left out


class Unsafe(ValueError):
    pass


def _safe_name(name: str) -> str | None:
    n = name.replace("\\", "/")
    if n.startswith("/") or re.match(r"^[A-Za-z]:", n) or "\x00" in n:
        return None
    parts = [p for p in n.split("/") if p not in ("", ".")]
    if not parts or ".." in parts:
        return None
    return "__".join(parts)  # flat: no directories are created from archive names


def unpack(data: bytes, dest: str | os.PathLike[str]) -> list[Path]:
    """Copy the TeX files of a tar(.gz) or gzip-ed single file into `dest` (created new; must not exist or be empty).
    Refuses nothing silently that matters: links, devices, absolute or '..' names, oversize and surplus members are skipped
    and counted in the returned notes (see `unpack_notes`); returns the written paths."""
    d = Path(dest)
    d.mkdir(parents=True, exist_ok=True)
    if any(d.iterdir()):
        raise Unsafe(f"{d} is not empty")
    written: list[Path] = []
    total = 0
    skipped = 0

    def put(name: str, blob: bytes) -> None:
        nonlocal total
        total += len(blob)
        if total > MAX_TOTAL:
            raise Unsafe("archive too large when unpacked")
        p = d / name
        p.write_bytes(blob)
        written.append(p)

    try:
        tf = tarfile.open(fileobj=io.BytesIO(data), mode="r:*")
    except tarfile.TarError:
        tf = None
    if tf is not None:
        with tf:
            for i, m in enumerate(tf):
                if i >= MAX_FILES:
                    raise Unsafe("too many members")
                if not m.isreg() or m.size > MAX_FILE:
                    skipped += 1
                    continue
                n = _safe_name(m.name)
                if n is None or not n.lower().endswith((".tex", ".ltx")):
                    skipped += 1
                    continue
                f = tf.extractfile(m)
                if f is not None:
                    put(n, f.read(MAX_FILE + 1)[:MAX_FILE])
    else:
        try:
            with gzip.GzipFile(fileobj=io.BytesIO(data)) as g:
                blob = g.read(MAX_FILE + 1)
        except (OSError, EOFError):
            raise Unsafe("not a tar or gzip archive") from None
        if len(blob) > MAX_FILE:
            raise Unsafe("single file too large")
        if blob[:4] == b"%PDF":
            raise Unsafe("pdf only")
        put("main.tex", blob)
    _SKIPPED[0] = skipped
    return written


def unpack_notes() -> int:
    return _SKIPPED[0]


# ---------------------------------------------------------------- reading TeX


def _uncomment(s: str) -> str:
    return re.sub(r"(?<!\\)%[^\n]*", "", s)


def _inline_inputs(
    name: str, files: dict[str, str], depth: int = 0, seen: set[str] | None = None
) -> str:
    seen = seen if seen is not None else set()
    src = _uncomment(files.get(name, ""))
    seen.add(name)
    if depth > 5:
        return src

    def sub(m: re.Match[str]) -> str:
        for cand in (m.group(1), m.group(1) + ".tex"):
            for k in files:
                if (k == cand or k.endswith("__" + cand)) and k not in seen:
                    return _inline_inputs(k, files, depth + 1, seen)
        return ""

    return re.sub(r"\\(?:input|include)\s*\{([^{}]+)\}", sub, src)


def main_tex(files: dict[str, str]) -> str:
    """The document text: the file with \\documentclass (the longest, if several) with \\input/\\include inlined; else all files."""
    mains = sorted(
        (n for n, t in files.items() if r"\documentclass" in t),
        key=lambda n: -len(files[n]),
    )
    if mains:
        return _inline_inputs(mains[0], files)
    return "\n".join(_uncomment(t) for t in files.values())


def theorem_envs(doc: str) -> dict[str, str]:
    """env name -> kind, from \\newtheorem{name}[counter]{Title}[within] / \\newtheorem*{...}; plain defaults for the usual names."""
    envs: dict[str, str] = {}
    for m in re.finditer(
        r"\\newtheorem\*?\s*\{([^{}]+)\}\s*(?:\[[^\]]*\])?\s*\{([^{}]+)\}", doc
    ):
        title = plain(m.group(2)).lower()
        for k in KINDS:
            if title.startswith(k):
                envs[m.group(1).strip()] = k.capitalize()
                break
    for m in re.finditer(
        r"\\newtheorem\*?\s*\{([^{}]+)\}\s*\[([^\]]+)\]", doc
    ):  # shares a counter: kind of that counter's env
        if m.group(1).strip() not in envs and m.group(2).strip() in envs:
            envs[m.group(1).strip()] = envs[m.group(2).strip()]
    for n, k in DEFAULT_ENVS.items():
        if n not in envs and not re.search(
            r"\\newtheorem\*?\s*\{" + re.escape(n) + r"\}", doc
        ):
            envs[n] = k
    return envs


def parse_tex(files: dict[str, str]) -> list[Stmt]:
    """Theorem-like environments of a document: kind, label(s), optional name, original `tex`, plain `text`."""
    doc = main_tex(files)
    envs = theorem_envs(doc)
    if not envs:
        return []
    names = "|".join(re.escape(n) for n in sorted(envs, key=len, reverse=True))
    pat = re.compile(
        r"\\begin\s*\{(" + names + r")(\*?)\}\s*(\[[^\]]*\])?(.*?)\\end\s*\{\1\2\}",
        re.S,
    )
    out: list[Stmt] = []
    for m in pat.finditer(doc):
        body = m.group(4)
        labels = re.findall(r"\\label\s*\{([^{}]+)\}", body)
        tex = " ".join(re.sub(r"\\label\s*\{[^{}]*\}", "", body).split())
        if len(plain(tex)) < 10:
            continue
        name = plain(m.group(3)[1:-1]) if m.group(3) else ""
        st: Stmt = {
            "kind": envs[m.group(1)],
            "num": "",
            "label": labels[0] if labels else "",
            "tex": tex,
            "src": "latex-src",
        }
        if name:
            st["name"] = name
        st["text"] = plain(tex)[:STMT_TEXT_MAX]
        out.append(st)
    return out


# ---------------------------------------------------------------- reading ar5iv HTML


class _Ar5iv(HTMLParser):
    """Collects `div.ltx_theorem_<kind>` blocks. Math contributes its TeX (`alttext`) to `tex` and its plain form to `text`."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.out: list[Stmt] = []
        self.cur: dict[str, Any] | None = None
        self.depth = 0
        self.skip_math = 0
        self.in_title = False
        self.title: list[str] = []
        self.tex: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        a = {k: v or "" for k, v in attrs}
        cls = a.get("class", "").split()
        if self.cur is not None:
            if tag == "div":
                self.depth += 1
            if tag == "math":
                self.skip_math += 1
                t = a.get("alttext", "")
                if self.skip_math == 1 and t:
                    disp = a.get("display") == "block"
                    self.tex.append(f" \\[{t}\\] " if disp else f"${t}$")
            elif self.skip_math == 0 and "ltx_title_theorem" in cls:
                self.in_title = True
                self.title = []
            return
        if tag == "div" and "ltx_theorem" in cls:
            kind = next(
                (c[len("ltx_theorem_") :] for c in cls if c.startswith("ltx_theorem_")),
                "",
            )
            self.cur = {"kind": kind, "label": a.get("id", "")}
            self.depth = 1
            self.tex = []
            self.title = []

    def handle_endtag(self, tag: str) -> None:
        if self.cur is None:
            return
        if tag == "math" and self.skip_math:
            self.skip_math -= 1
        elif tag == "div":
            self.depth -= 1
            if self.depth == 0:
                self._finish()
        elif self.in_title and tag in ("h1", "h2", "h3", "h4", "h5", "h6"):
            self.in_title = False

    def handle_data(self, data: str) -> None:
        if self.cur is None or self.skip_math:
            return
        if self.in_title:
            self.title.append(data)
        else:
            self.tex.append(data)

    def _finish(self) -> None:
        c = self.cur or {}
        self.cur = None
        head = " ".join("".join(self.title).split())
        m = re.match(
            r"^([A-Za-z]+)\s*([A-Z]?\.?[\dIVX]+(?:\.\d+)*[a-z]?)?\s*(?:\(([^)]*)\))?\s*\.?\s*$",
            head,
        )
        num = (m.group(2) or "").rstrip(".") if m else ""
        name = (m.group(3) or "") if m else ""
        tex = " ".join("".join(self.tex).split())
        if len(plain(tex)) < 10:
            return
        # the class carries the author's environment name (lem, defn, r1): the heading's own word is the kind
        word = (m.group(1) if m else (head.split() or [""])[0]).lower()
        kind = word if word in KINDS else DEFAULT_ENVS.get(c["kind"], "").lower()
        if kind not in KINDS:
            return
        kind = kind.capitalize()
        st: Stmt = {
            "kind": kind,
            "num": num,
            "label": c["label"],
            "tex": tex,
            "src": "ar5iv",
        }
        if name:
            st["name"] = name
        st["text"] = plain(tex)[:STMT_TEXT_MAX]
        self.out.append(st)


def parse_ar5iv(page: str) -> list[Stmt]:
    p = _Ar5iv()
    p.feed(page)
    p.close()
    return p.out


# ---------------------------------------------------------------- the store


def record_of(key: str, arxiv: str, source: str, stmts: list[Stmt]) -> dict[str, Any]:
    return {
        "key": key, "arxiv": arxiv, "source": source, "n": len(stmts), "statements": stmts,
        "constants": constants_of(*[s["tex"] for s in stmts], *[s["text"] for s in stmts]),
    }  # fmt: skip


def read_store(path: str | os.PathLike[str] | None) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    if not path or not Path(path).is_file():
        return out
    with open(path, encoding="utf-8") as f:
        for line in f:
            try:
                r = json.loads(line)
            except ValueError:
                continue
            if r.get("key"):
                out[r["key"]] = r
    return out


def tag_regex(r: dict[str, Any]) -> dict[str, Any]:
    for s in r.get("statements") or []:
        s.setdefault("src", "pdf-regex")
    return r


def overlay(
    records: Iterable[dict[str, Any]], path: str | os.PathLike[str] | None
) -> Iterator[dict[str, Any]]:
    """Records with the sidecar applied: a paper with LaTeX statements gets those instead of the regex ones; every
    remaining statement is tagged src=pdf-regex. No sidecar: only the tag."""
    store = read_store(path)
    for r in records:
        e = store.get(r.get("key") or "")
        if e and e.get("statements"):
            r = dict(r, statements=[dict(s) for s in e["statements"]])
        yield tag_regex(r)


# ---------------------------------------------------------------- fetching and running


def arxiv_id(rec: dict[str, Any]) -> str:
    return re.sub(r"v\d+$", "", ((rec.get("ids") or {}).get("arxiv") or "").strip())


def fetch_page(aid: str, cache: Path, wait: float = PACE) -> tuple[str, bool]:
    """The ar5iv page of one paper -> (html or '', fetched_now). Cached; pages that answer 404 are cached as empty."""
    from principia import http

    p = cache / (aid.replace("/", "_") + ".html")
    if p.is_file():
        return p.read_text(encoding="utf-8", errors="replace"), False
    cache.mkdir(parents=True, exist_ok=True)
    try:
        body, _ = pacer.paced(
            "latex_stmts",
            lambda: http.request(
                AR5IV + aid, headers={"Accept": "text/html"}, timeout=90
            ),
            gap=wait,
        )
        page = body.decode("utf-8", errors="replace")
    except Exception as e:  # noqa: BLE001
        code = getattr(e, "code", 0)
        if code == 404:
            p.write_text("", encoding="utf-8")
            return "", True
        raise
    if len(page) > 30_000_000:
        page = ""
    p.write_text(page, encoding="utf-8")
    return page, True


def run(
    index_path: str,
    out: str,
    limit: int = 0,
    keys: list[str] | None = None,
    wait: float = PACE,
    log: Any = print,
) -> dict[str, int]:
    """Fetch and parse every arXiv record of the index that is not in the store yet (resumable: appends one line per paper)."""
    outp = Path(out)
    done = read_store(outp)
    cache = outp.parent / "latex_cache"
    stats = {
        "papers": 0,
        "fetched": 0,
        "with_statements": 0,
        "statements": 0,
        "constants": 0,
        "no_page": 0,
        "errors": 0,
    }
    todo: list[dict[str, Any]] = []
    with open(index_path, encoding="utf-8") as f:
        for line in f:
            try:
                r = json.loads(line)
            except ValueError:
                continue
            if arxiv_id(r) and r["key"] not in done and (not keys or r["key"] in keys):
                todo.append(r)
    if limit:
        todo = todo[:limit]
    log(f"latex: {len(done)} done, {len(todo)} to do")
    outp.parent.mkdir(parents=True, exist_ok=True)
    with open(outp, "a", encoding="utf-8") as w:
        for i, r in enumerate(todo, 1):
            aid = arxiv_id(r)
            try:
                page, now = fetch_page(aid, cache, wait)
            except Exception as e:  # noqa: BLE001
                stats["errors"] += 1
                log(f"latex: {aid}: {type(e).__name__} {e}")
                continue
            stats["fetched"] += now
            # ar5iv answers with arXiv's abstract page when it has no rendering (PDF-only submissions): no statements to read
            rendered = "ltx_document" in page
            stmts = parse_ar5iv(page)[:MAX_STMTS] if rendered else []
            rec = record_of(
                r["key"],
                aid,
                "ar5iv" if rendered else ("no-html" if page else "none"),
                stmts,
            )
            w.write(json.dumps(rec, ensure_ascii=False) + "\n")
            w.flush()
            stats["papers"] += 1
            stats["no_page"] += not rendered
            stats["with_statements"] += bool(stmts)
            stats["statements"] += len(stmts)
            stats["constants"] += len(rec["constants"])
            if i % 25 == 0:
                log(f"latex: {i}/{len(todo)} {stats}")
    return stats


def import_archive(index_path: str, out: str, aid: str, archive: str) -> int:
    """Read a source archive someone downloaded by hand for arXiv id `aid`; replaces that paper's store entry."""
    key = None
    with open(index_path, encoding="utf-8") as f:
        for line in f:
            r = json.loads(line)
            if arxiv_id(r) == re.sub(r"v\d+$", "", aid):
                key = r["key"]
                break
    if key is None:
        raise SystemExit(f"latex: {aid} is not in the index")
    dest = Path(out).parent / "latex_cache" / ("src_" + aid.replace("/", "_"))
    n = 0
    while dest.exists():
        n += 1
        dest = dest.with_name(dest.name + f"_{n}")
    paths = unpack(Path(archive).read_bytes(), dest)
    files = {p.name: p.read_text(encoding="utf-8", errors="replace") for p in paths}
    stmts = parse_tex(files)
    store = read_store(out)
    store[key] = record_of(key, aid, "latex-src", stmts)
    tmp = Path(str(out) + ".tmp")
    tmp.write_text(
        "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in store.values()),
        encoding="utf-8",
    )
    os.replace(tmp, out)
    print(f"latex: {aid}: {len(stmts)} statements from {len(paths)} files")
    return 0


def main(argv: list[str]) -> int:
    import argparse

    ap = argparse.ArgumentParser(
        prog="./p corpus latex", description=__doc__.split("\n")[0] if __doc__ else ""
    )
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser(
        "run",
        help="fetch ar5iv pages of the arXiv records not in the store yet, parse, append (resumable)",
    )
    r.add_argument("--index", default=None)
    r.add_argument(
        "--out",
        default=None,
        help="store file (default: next to the index; for a long run, a scratch path)",
    )
    r.add_argument("--limit", type=int, default=0)
    r.add_argument("--keys", default="", help="comma list of index keys")
    r.add_argument("--wait", type=float, default=PACE)
    i = sub.add_parser(
        "import",
        help="read a source archive downloaded by hand: import <arxiv id> <archive>",
    )
    i.add_argument("aid")
    i.add_argument("archive")
    i.add_argument("--index", default=None)
    i.add_argument("--out", default=None)
    s = sub.add_parser("status", help="coverage of the store")
    s.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    from principia import paths

    index = getattr(a, "index", None) or str(paths.data_path("index"))
    out = a.out or str(store_path(index) or "")
    if a.cmd == "status":
        st = read_store(out)
        ns = sum(len(r["statements"]) for r in st.values())
        print(
            f"{out}: {len(st)} papers, {sum(1 for r in st.values() if r['statements'])} with statements, {ns} statements"
        )
        return 0
    if a.cmd == "import":
        return import_archive(index, out, a.aid, a.archive)
    stats = run(
        index, out, a.limit, [k for k in a.keys.split(",") if k], max(a.wait, PACE)
    )
    print(f"latex: done {stats}")
    return 0

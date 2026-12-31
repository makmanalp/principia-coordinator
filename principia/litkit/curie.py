"""One canonical id for every thing: a CURIE `prefix:local` from a single registry (design: work/lit-design/IDS-WORKS-CONCEPTS.md, sec. 1).

  decode(text) -> Curie or None     anything we accept: a CURIE in any alias or case, a URL, a bare n-/part id, a bare DOI
  encode(c)    -> "prefix:local"    the one canonical spelling (never an alias, no version)
  url(c)       -> str or None       where the thing lives on the web
  display(c)   -> str               short form for tables and notes: `n-ad11718588` for a note, else the CURIE
  spans(text)  -> [(a, b, Curie)]   every id inside running text (to mask them before reading numbers, say)

`decode(encode(c)) == c` for every id (the version is not identity: it is kept on the Curie but never encoded). Built on
litkit.idents: its normalisers do the per-scheme work (case, URL forms, version splits), this module adds the prefix registry,
the sub-prefixes of our own namespaces (`principia:note`, `principia:part`, `principia:file`), `lean:<package>:<Decl>`, fragments
(`openalex:W123#4.5` is statement 4.5 of that paper) and the ids we mint (`work:`, `concept:`) or compute (`num:`).

Rules: lower-case prefixes; the local part is normalised per prefix (DOI lower, OpenAlex upper, Stacks tags upper); the arXiv DOI
`10.48550/arXiv.X` is the arXiv id; `n-...` and bare part ids decode to `principia:note:` / `principia:part:` (agents keep writing
`n-...`); bare forms are accepted only where they cannot be prose (a DOI, an arXiv id typed alone, `n-...`). Junk is None:
`0.84`, `foo:bar`, `1234`.
"""
import json
import re
from collections.abc import Callable, Iterable
from collections import namedtuple

from principia.litkit import idents

Curie = namedtuple("Curie", "prefix local version fragment", defaults=("", ""))
Prefix = namedtuple("Prefix", "name kind norm pattern url aliases frag")


def _same(v: str) -> str:
    return v.strip()


def _lower(v: str) -> str:
    return v.strip().lower()


def _upper(v: str) -> str:
    return v.strip().upper()


def _openalex(v: str) -> str | None:
    m = re.fullmatch(r"([WACSIFwacsif]\d{4,12})", v.strip())
    return m.group(1).upper() if m else None


def _num(v: str) -> str:
    """num:0.84 and num:n0p84 are one token (numtok's canonical token: n + digits, `p` for the point, no trailing zeros)."""
    v = v.strip().lower()
    m = re.fullmatch(r"(\d+)\.(\d+)", v)
    if m:
        frac = m.group(2).rstrip("0")
        return f"n{m.group(1)}p{frac}" if frac else f"n{m.group(1)}"
    return v


def _gh(v: str) -> str | None:
    return idents.norm_github("github.com/" + v.strip())


def _norm_lean(v: str) -> str | None:
    pkg, _, decl = v.strip().rpartition(":")
    return f"{pkg}:{decl}" if pkg and decl else None


def _re(p: str) -> re.Pattern[str]:
    return re.compile(rf"(?:{p})\Z")


def _P(name: str, kind: str, norm: Callable[[str], str | None], pattern: str | None = None, url: str | None = None,
       aliases: Iterable[str] = (), frag: bool = False) -> Prefix:
    return Prefix(name, kind, norm, _re(pattern) if pattern else None, url, tuple(aliases), frag)


# kind: manifestation (a copy of a work) | statement | formal | internal | work | concept | token
# frag: the local may end in `#<label>` (a numbered statement inside a paper)
REGISTRY = [
    _P("doi", "manifestation", idents.norm_doi, r"10\.\d{4,9}/\S+", "https://doi.org/{}", ("DOI",), True),
    _P("arxiv", "manifestation", idents.norm_arxiv, None, "https://arxiv.org/abs/{}", ("arXiv", "ax"), True),
    _P("openalex", "manifestation", _openalex, r"[WACSIF]\d{4,12}", "https://openalex.org/{}", ("oa",), True),
    _P("zbl", "manifestation", idents.norm_zbmath, r"\d{3,4}\.\d{5}", "https://zbmath.org/?q=an:{}", ("zbmath",)),
    _P("mr", "manifestation", idents.norm_mr, r"[1-9]\d{4,7}", "https://mathscinet.ams.org/mathscinet-getitem?mr=MR{}"),
    _P("zenodo", "manifestation", idents.norm_zenodo, None, "https://zenodo.org/records/{}"),
    _P("hal", "manifestation", idents.norm_hal, None, "https://hal.science/{}", frag=True),
    _P("isbn", "manifestation", idents.norm_isbn, None, None),
    _P("hexagon", "manifestation", _same, r"\d{4}\.\d{5}", "https://hexagonmath.org/{}", ("hex",)),
    _P("ccc", "manifestation", _same, r"[A-Za-z][\w\-]*"),
    _P("oam", "manifestation", _same, r"\S+", "https://github.com/openai/math/tree/main/preprints/{}"),
    _P("fm", "manifestation", _same, r"\S+", "https://github.com/anthropics/formal-math/tree/main/{}"),
    _P("palomar", "manifestation", _same, r"\d{4}-\d{2}-\d{2}-\d{6}"),
    _P("rst", "manifestation", _same, r"[a-z]+_\d+", "https://rstation.ai/papers/{}"),
    _P("library", "manifestation", _lower, r"[a-z0-9][a-z0-9_.\-]*", None, ("lib",)),
    _P("url", "manifestation", idents.norm_url, r"https?://\S+", "{}"),
    _P("pa", "manifestation", _same, r"[\w./\-~%]+"),
    _P("erd", "manifestation", _same, r"[\w\-]+(?:/[\w.\-]+)+"),
    # statements, formal objects, problems
    _P("stacks", "statement", idents.norm_stacks, r"0[0-9A-Z]{3}", "https://stacks.math.columbia.edu/tag/{}", ("tag",)),
    _P("oeis", "statement", idents.norm_oeis, r"A\d{6}", "https://oeis.org/{}"),
    _P("atlas", "statement", _same, r"[A-Za-z][\w\-]*(?::[\w\-]+)?"),
    _P("sc", "statement", _same, r"\S+"),
    _P("md", "statement", _same, r"\S+"),
    _P("aac", "statement", _same, r"[a-z]+:\S+"),
    _P("fc", "formal", _same, r"\S+"),
    _P("lean", "formal", _norm_lean, r"(?:palomar:[A-Za-z0-9_.\-]+|[a-z][a-z0-9\-]*):[^\s:]+"),  # lean:<package>:<Decl>
    _P("gh", "formal", _gh, r"[a-z0-9][\w.\-]*/[\w.\-]+", "https://github.com/{}", ("github",)),
    # our own
    _P("principia:note", "internal", _same, r"n-[0-9a-f]{10}", "https://principia-math.com/notes/{}", ("n",)),
    _P("principia:part", "internal", _same, r"(?:m|lean|think)-[0-9a-f]{12}|[a-z][a-z0-9]*(?:-[a-z0-9]+)+"),
    _P("principia:route", "internal", _same, r"[a-z0-9]+(?:-[a-z0-9]+)*"),
    _P("principia:chat", "internal", _same, r"c-[0-9a-f]{12}"),
    _P("principia:file", "internal", _same, r"[^\s#:]+"),
    _P("principia:corpus", "internal", _same, r"\S+"),
    _P("principia:lean", "internal", _same, r"Collatz/[^\s#:]+\.lean"),
    _P("campaign", "internal", _same, r"collatz-(?:ledger|community|goal|cert)-\S+", "https://huggingface.co/datasets/principia-math/collatz-campaign#{}"),
    _P("work", "work", _lower, r"[0-9a-hjkmnp-tv-z]{7}"),   # minted, 7 chars of Crockford base32
    _P("concept", "concept", _lower, r"[a-z0-9]+(?:-[a-z0-9]+)*"),
    _P("wikidata", "concept", _upper, r"Q\d+", "https://www.wikidata.org/wiki/{}", ("wd",)),
    _P("num", "token", _num, r"n\d+(?:p\d+)?"),
]
# prefix -> (meaning, example CURIE): the public prefix table (docs/DATASET.md, the snapshot manifest's `prefixes`) is generated from
# REGISTRY and this dict; tests/test_curie.py checks that every prefix has an entry and every example decodes to itself.
DOCS: dict[str, tuple[str, str]] = {
    "doi": ("a paper or dataset by DOI (lower case)", "doi:10.1080/00029890.1985.11971528"),
    "arxiv": ("an arXiv preprint, no version", "arxiv:1909.03562"),
    "openalex": ("an OpenAlex work (W), author (A), ...", "openalex:W2011112931"),
    "zbl": ("a zbMATH Open document", "zbl:0726.65102"),
    "mr": ("a MathSciNet review number", "mr:1234567"),
    "zenodo": ("a Zenodo record", "zenodo:17296400"),
    "hal": ("a HAL deposit", "hal:hal-01234567"),
    "isbn": ("a book", "isbn:9780387989686"),
    "hexagon": ("a hexagonmath.org preprint", "hexagon:2612.03291"),
    "ccc": ("a ccchallenge card (key as in the card)", "ccc:ApplegateLagarias2003"),
    "oam": ("an openai/math preprint folder", "oam:collatz-note"),
    "fm": ("an anthropics/formal-math project folder", "fm:vp-vnp"),
    "palomar": ("a Palomar registry entry (date and serial)", "palomar:2026-12-13-000034"),
    "rst": ("an rStation paper", "rst:collatz_338"),
    "library": ("an entry of our paper library", "library:lagarias1985"),
    "url": ("a web page with no stronger id (last resort)", "url:https://example.org/paper"),
    "pa": ("a ProofAtlas page", "pa:collatz/index"),
    "erd": ("an erdosproblems.ai page (problem, claim or library card path)", "erd:integer_sequences/E1134"),
    "stacks": ("a Stacks Project tag", "stacks:01ZM"),
    "oeis": ("an OEIS sequence", "oeis:A006577"),
    "atlas": ("a record of anton's approach atlas", "atlas:CH-L01"),
    "sc": ("a solved-conjectures entry", "sc:collatz"),
    "md": ("a mathdiscoveries.org result", "md:collatz-1"),
    "aac": ("an Alpoge-Anonymous-Claude Lean result card", "aac:further:BuchiProblem"),
    "fc": ("a formal-conjectures item", "fc:Wikipedia/CollatzConjecture"),
    "lean": ("a Lean declaration: package, then name", "lean:stacks-axiom:Algebra.foo"),
    "gh": ("a GitHub repository (lower case)", "gh:google-deepmind/formal-conjectures"),
    "principia:note": ("a Principia project note", "principia:note:n-0002f1c68e"),
    "principia:part": ("a Principia part, Lean ledger entry or thinking thread (the harness id keeps its m-/lean-/think- prefix; ~250 older parts have lower-case kebab ids such as `prove-cycle-long-words`)",
                       "principia:part:lean-0022263023cb"),
    "principia:route": ("a Principia harness route or a research route record (kebab slug)", "principia:route:tripling"),
    "principia:chat": ("a Principia chat message (Agent chat or human chat)", "principia:chat:c-424e1f004651"),
    "principia:file": ("a file of this repo (path under work/ or docs/; never the campaign's Lean tree: that is principia:lean)",
                       "principia:file:work/lit/concepts.jsonl"),
    "principia:corpus": ("a corpus paper with no outside id (no DOI, arXiv, OpenAlex, Hexagon id): our corpus key", "principia:corpus:title:sevenalignedparityblocksinacollatzorbit"),
    "principia:lean": ("a Lean file of the Principia campaign tree (path from Collatz/); its declarations are lean:collatz:<name>",
                       "principia:lean:Collatz/Community/Ledger/A1ExactFormulas.lean"),
    "campaign": ("a row of the Hugging Face dataset principia-math/collatz-campaign (its row id: collatz-ledger-N, collatz-community-<decl>, collatz-goal-<decl>, collatz-cert-<file>)",
                 "campaign:collatz-community-CollatzConjecture.foo"),
    "work": ("a work of our works ledger: all copies of one paper (minted)", "work:5kq2m7x"),
    "concept": ("a concept of our concepts file (kebab slug, minted)", "concept:stopping-time"),
    "wikidata": ("a Wikidata item", "wikidata:Q837314"),
    "num": ("a numeric constant as a token", "num:n0p84"),
}
BY = {p.name: p for p in REGISTRY}
ALIAS = {a.lower(): p.name for p in REGISTRY for a in p.aliases + (p.name,)}
KINDS = sorted({p.kind for p in REGISTRY})

_DOI_VER = re.compile(r"^(10\.20944/preprints\d+\.\d+|10\.22541/au\.\d+)\.(v\d+)$|^(10\.21203/rs\.3\.rs-\d+)/(v\d+)$", re.I)
_FRAG = re.compile(r"[\w.\-]+")
NOTE_ID = r"n-[0-9a-f]{10}"                       # the pattern strings other modules embed in their own regexes
PART_ID = r"(?:m|lean|think)-[0-9a-f]{12}"
PART_ANY = rf"(?:{PART_ID}|[a-z][a-z0-9]*(?:-[a-z0-9]+)+)"  # + the legacy kebab ids; only for whole ids, never for scanning text
OUR_ID = re.compile(rf"\b(?:{NOTE_ID}|{PART_ID})\b")  # a note or part id inside running text
_NOTE = re.compile(NOTE_ID)
_PART = re.compile(PART_ID)
_PREFIXED = re.compile(r"([A-Za-z][A-Za-z0-9]*)(?::([a-z]+))?:\s*(\S.*)", re.S)


def _split_version(name: str, local: str) -> tuple[str | None, str]:
    """-> (local without version, version) or (None, '') when the local part is not that kind of id."""
    if name == "arxiv":
        r = idents.arxiv_split(local)
        return (r[0], r[1]) if r else (None, "")
    if name == "doi":
        m = _DOI_VER.match(local.strip())
        if m:
            return (m.group(1) or m.group(3)).lower(), (m.group(2) or m.group(4)).lower()
    return local, ""


def _make(name: str, local: str) -> Curie | None:
    if name == "doi" and local.strip().lower().startswith("10.48550/arxiv."):
        name, local = "arxiv", local.strip()[len("10.48550/arxiv."):]  # the arXiv DOI is the arXiv id
    local = local.strip()
    if name == "principia:file" and local.startswith("Collatz/") and local.endswith(".lean"):
        name = "principia:lean"  # the campaign's Lean tree has its own form; principia:file is for this repo's files
    p = BY[name]
    if not local or (re.search(r"\s", local) and name != "isbn"):
        return None
    frag = ""
    if p.frag and "#" in local:
        local, _, frag = local.partition("#")
        if not _FRAG.fullmatch(frag):
            return None
    base, ver = _split_version(name, local)
    if base is None:
        return None
    local = base
    v = p.norm(local)
    if not v or (p.pattern and not p.pattern.match(v)):
        return None
    if name == "palomar" and v.upper().startswith("PALOMAR-"):
        return None
    return Curie(name, v, ver, frag)


def decode(text: str | None) -> Curie | None:
    """Anything we accept -> Curie, or None when it is not an id (`0.84`, `foo:bar`, bare `1234`)."""
    t = (text or "").strip().strip("`<>")
    if not t:
        return None
    if _NOTE.fullmatch(t):
        return Curie("principia:note", t)
    if _PART.fullmatch(t):
        return Curie("principia:part", t)
    low = t.lower()
    if low.startswith(("http:", "https:")):
        return _from_idents(t)
    m = _PREFIXED.fullmatch(t)
    if m:
        pre = m.group(1).lower() + (":" + m.group(2) if m.group(2) else "")
        name, local = ALIAS.get(pre), m.group(3)
        if name is None and m.group(2):  # `aac:bridge:Name`, `lean:fc:Name`: the second segment belongs to the local part
            name, local = ALIAS.get(m.group(1).lower()), m.group(2) + ":" + m.group(3)
        if name is None:
            return None
        if name == "palomar" and local.upper().startswith("PALOMAR-"):
            local = local[8:]
        return _make(name, local)
    if re.fullmatch(r"Collatz/[^\s#:]+\.lean", t):
        return _make("principia:lean", t)  # a bare path of the campaign tree, as notes and parts write it
    if low.startswith("palomar-"):
        return _make("palomar", t[8:])
    return _from_idents(t)


def _from_idents(t: str) -> Curie | None:
    p = idents.parse(t)  # URLs, bare DOIs, bare arXiv ids, `Zbl 0820.11006`, ORCID ...
    if not p:
        return None
    sch, v = p
    sch = {"zbmath": "zbl", "github": "gh"}.get(sch, sch)
    if sch == "principia":
        sch = "principia:note" if v.startswith("n-") else "principia:part"
    if sch == "doi" and v.startswith("10.48550/arxiv."):
        sch = "arxiv"
    if sch == "url":
        return _make("url", t)
    if sch not in BY:
        return None
    if sch == "doi":
        return _make("doi", t)  # keeps versions and fragments out of the DOI path as _make sees them
    return _make(sch, v)


def encode(c: Curie, version: bool = False) -> str:
    """The canonical string. `version=True` appends the version (`arxiv:1909.03562v2`, `doi:...v7`) for display only."""
    s = f"{c.prefix}:{c.local}"
    if version and c.version:
        s += c.version if c.prefix == "arxiv" else "." + c.version
    return s + (f"#{c.fragment}" if c.fragment else "")


def url(c: Curie) -> str | None:
    u = BY[c.prefix].url
    return u.format(c.local) if u else None


def display(c: Curie) -> str:
    """`n-ad11718588` for a note, the bare part id for a part, else the CURIE: what a table or a note should show."""
    return c.local if c.prefix in ("principia:note", "principia:part") else encode(c)


def kind(c: Curie) -> str:
    return BY[c.prefix].kind


def is_curie(text: str | None) -> bool:
    return decode(text) is not None


# ---------------------------------------------------------------------- ids inside running text
_CAND = re.compile(r"(?<![\w.])((?:[A-Za-z][A-Za-z0-9]*)(?::[a-z]+)?:\s?[^\s,;\"“”<>()\[\]{}|]+)")
_BARE = re.compile(rf"(?<![\w-])(?:{NOTE_ID}|{PART_ID}|PALOMAR-\d{{4}}-\d{{2}}-\d{{2}}-\d{{6}})(?![\w-])")
_TRIM = ".,;:'\"”’)]}>"


def spans(text: str | None, urls: bool = True) -> list[tuple[int, int, Curie]]:
    """[(start, end, Curie)] for every id in the text, in order and without overlaps: ids with any alias prefix
    (`zbl:0820.11006`, `hexagon:2612.03291`, `PALOMAR-2026-12-13-000034`), DOIs and arXiv/OEIS/Stacks/... forms and
    URLs (the registry finders of litkit.idents), bare `n-...` and part ids. A bare `1234.5678` is not an id in running text."""
    text = text or ""
    found = []
    for name, s in idents.SCHEMES.items():
        if name == "email" or (name == "url" and not urls):
            continue
        for m in s.find.finditer(text):
            c = decode(m.group(0)) or (decode(f"{name}:{m.group(0)}") if name not in ("url", "lean") else None)
            if c:
                found.append((m.start(), m.end(), c))
    for m in _CAND.finditer(text):
        cand = m.group(1)
        while cand:
            c = decode(cand)
            if c:
                found.append((m.start(1), m.start(1) + len(cand), c))
                break
            if cand[-1] not in _TRIM:
                break
            cand = cand[:-1]
    for m in _BARE.finditer(text):
        c = decode(m.group(0))
        if c:
            found.append((m.start(), m.end(), c))
    found.sort(key=lambda x: (x[0], -(x[1] - x[0])))
    out, end = [], -1
    for a, b, c in found:
        if a >= end:
            out.append((a, b, c))
            end = b
        elif b > end and out and c.prefix == out[-1][2].prefix:
            out[-1] = (out[-1][0], b, out[-1][2])
            end = b
    return out


def mask(text: str | None, urls: bool = True) -> str:
    """The text with every id span replaced by spaces (same length)."""
    text = text or ""
    ss = spans(text, urls)
    if not ss:
        return text
    out = list(text)
    for a, b, _ in ss:
        out[a:b] = " " * (b - a)
    return "".join(out)


def prefix_table() -> list[dict[str, str]]:
    """One row per prefix of REGISTRY, in registry order: prefix, kind, meaning, example, resolver (URL template with `{}`, or '')."""
    return [{"prefix": p.name, "kind": p.kind, "meaning": DOCS[p.name][0], "example": DOCS[p.name][1], "resolver": p.url or ""}
            for p in REGISTRY]


def prefix_table_md() -> str:
    """The prefix table as Markdown (the generated section of docs/DATASET.md)."""
    lines = ["| prefix | kind | meaning | example | resolver |", "|---|---|---|---|---|"]
    for r in prefix_table():
        res = f"`{r['resolver']}`" if r["resolver"] else ""
        lines.append(f"| `{r['prefix']}:` | {r['kind']} | {r['meaning']} | `{r['example']}` | {res} |")
    return "\n".join(lines)


PREFIX_BEGIN = "<!-- prefix-table:begin (generated: .venv/bin/python -m principia.litkit.curie --write-all) -->"
PREFIX_END = "<!-- prefix-table:end -->"


def with_prefix_table(doc: str) -> str:
    """`doc` with the text between the prefix-table markers replaced by the current table."""
    a, b = doc.index(PREFIX_BEGIN) + len(PREFIX_BEGIN), doc.index(PREFIX_END)
    return doc[:a] + "\n\n" + prefix_table_md() + "\n\n" + doc[b:]


def prefixes_json() -> str:
    """docs/dataset/prefixes.json: the canonical machine-readable prefix list (what the manifest's `prefixes` carries)."""
    return json.dumps({"prefixes": prefix_table()}, indent=1, ensure_ascii=False) + "\n"


if __name__ == "__main__":
    import sys
    from pathlib import Path

    if len(sys.argv) == 2 and sys.argv[1] == "--write-all":
        d = Path(__file__).resolve().parents[2] / "docs"
        (d / "dataset" / "prefixes.json").write_text(prefixes_json(), encoding="utf-8")
        (d / "DATASET.md").write_text(with_prefix_table((d / "DATASET.md").read_text(encoding="utf-8")), encoding="utf-8")
    else:
        print(prefix_table_md())

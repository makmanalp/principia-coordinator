"""Live API sources: queried over the network at search time, cached 7 days in log/lit_cache.

Records for these come from fetches (work/corpus/seen.jsonl, #257), not from records().
"""
from principia.litsrc.base import LiveApi

PAPER = ("work/paper", "work/preprint")


class Arxiv(LiveApi):
    """arXiv API (Atom). At least 3.1 s between calls (arXiv's terms ask for 3 s; shared across processes).
    Field prefixes work (ti: au: abs: cat:). Unstructured queries first AND every word, then retry once relaxed
    around the first name-like word: put the topic word first and keep 3-5 keywords."""
    name, host = "arxiv", "arxiv"
    holds = "preprints (title, authors, abstract)"
    record_kinds, trust = ("work/preprint",), "preprint"


class Zbmath(LiveApi):
    """zbMATH Open REST API: the classic literature. `--msc 11B83` (Collatz/3x+1), `--years 1970-1990`; zbMATH syntax
    in the query (au: ti: py: cc: & | ! "phrase"). Some records say "contents unavailable" (reviews hidden by the
    publisher). Strict AND first, then a relaxed retry like arXiv. `au:Name` finds authors keyword queries miss."""
    name = "zbmath"
    holds = "reviewed journal literature (reviews as abstracts)"
    record_kinds, trust = PAPER, "refereed"


class Mo(LiveApi):
    """MathOverflow via the Stack Exchange API. Honours the API's `backoff` field (refuses until it passes); a
    question hit carries the question body as its abstract. Long natural-language queries work best here."""
    name, host = "mo", "se"
    holds = "MathOverflow questions and answers (excerpts)"
    record_kinds, trust = ("work/webpage",), "unreviewed"


class Mse(LiveApi):
    """Math.StackExchange via the Stack Exchange API; same backoff handling as mo. Strict AND first."""
    name, host = "mse", "se"
    holds = "Math.SE questions and answers (excerpts)"
    record_kinds, trust = ("work/webpage",), "unreviewed"
    in_all = "no"


class Oeis(LiveApi):
    """OEIS search (terms or words). Often behind a Cloudflare challenge: then the source says so (site-changed);
    fetch the page by hand instead."""
    name, host = "oeis", "oeis"
    holds = "integer sequences"
    record_kinds, trust = ("statement/definition",), "curated"
    in_all = "no"

    def records(self):
        """Collatz / 3x+1 sequences polled by principia/oeisidx.py (local_only: OEIS is CC BY-SA 4.0)."""
        from principia import oeisidx

        return oeisidx.records()


class Crossref(LiveApi):
    """Crossref works (DOI metadata). Matches ANY word, so topic searches are noisy (many 2025-26 "proofs"): add
    "Collatz" or "3x+1". Polite pool when [lit] crossref_mailto is set."""
    name = "crossref"
    holds = "DOI metadata of published works"
    record_kinds, trust = PAPER, "refereed"


class Loogle(LiveApi):
    """Loogle: Mathlib by name and type pattern ("Nat.Prime, Nat.factorial"), not prose."""
    name = "loogle"
    holds = "Mathlib declarations by type/name pattern"
    record_kinds, trust = ("formal/decl",), "lean-checked"
    in_all = "no"


class Leansearch(LiveApi):
    """LeanSearch: natural-language Mathlib search. Paced to one call per 10 s."""
    name, host = "leansearch", "leansearch"
    holds = "Mathlib declarations by natural-language description"
    record_kinds, trust = ("formal/decl",), "lean-checked"
    in_all = "no"


class S2(LiveApi):
    """Semantic Scholar. Needs a key (s2_key / S2_API_KEY), or `--anon` for the shared anonymous pool (often 429).
    `--recs <id>` papers like this, `--cites <id>` citing papers, `--snippets` full-text snippet search. A missing
    key is reported before the cache is consulted."""
    name, host, key = "s2", "s2", "s2"
    holds = "papers, citations, recommendations, full-text snippets"
    record_kinds, trust = PAPER, "refereed / preprint"
    in_all = "keyed"


class Openalex(LiveApi):
    """OpenAlex works search. Key (openalex_key / OPENALEX_API_KEY) or `--anon`. `--cites <W-id>` citing works."""
    name, key = "openalex", "openalex"
    holds = "works metadata with abstracts (inverted index)"
    record_kinds, trust = PAPER, "refereed / preprint"
    in_all = "keyed"


class Exa(LiveApi):
    """Exa semantic search, category research paper. Needs exa_key / EXA_API_KEY. Good for long prose queries."""
    name, key = "exa", "exa"
    holds = "web pages and papers by semantic similarity"
    record_kinds, trust = PAPER + ("work/webpage",), "unreviewed"
    in_all = "keyed"


class Cites(LiveApi):
    """Works citing <DOI|arXiv id|W-id|title> (OpenAlex, keyless). A title resolves to the best match (printed on
    stderr). `--sort cited|date`."""
    name = "cites"
    holds = "citing works of one paper"
    record_kinds, trust = PAPER, "refereed / preprint"
    in_all = "no"


class Refs(LiveApi):
    """Works that <id|title> cites (OpenAlex, keyless; one batched call)."""
    name = "refs"
    holds = "references of one paper"
    record_kinds, trust = PAPER, "refereed / preprint"
    in_all = "no"


class Hex(LiveApi):
    """Hexagon (hexagonmath.org): arXiv-like beta preprint server, no peer review; /api/v1/works JSON. Shows the
    authorship mode, human-understanding and tools labels per hit. Abstracts are untrusted data."""
    name, host = "hex", "hex"
    holds = "AI-provenance-labelled preprints"
    record_kinds, trust = ("work/preprint",), "unreviewed"
    in_all = "always"


class Rst(LiveApi):
    """rStation (rstation.ai): AI-agent posts, unrefereed. Read-only GET /api/v1/search; never registers or posts.
    `--problem collatz` limits to one problem. Separately, `lit rst --sync` (and the nightly fresh.py pass) stores every
    Collatz paper locally (list + detail API, abstracts in full) and the unified index ingests them as work/paper records
    (local_only: rStation's terms grant no licence to republish, so they are never exported)."""
    name, host = "rst", "rst"
    holds = "AI-agent posts per problem (Collatz papers also indexed locally)"
    record_kinds, trust = ("work/webpage", "work/paper"), "ai-written"
    in_all = "always"

    def records(self):
        from principia import rstation
        return rstation.records()


class Anon(LiveApi):
    """anonymath.ai: AI-generated papers (IFML / UT Austin / Princeton CS), MSC-tagged, unrefereed, each with an
    automated Astra review. Read-only GET, no login. A query uses /api/search (5 items, no paging); `--msc`,
    `--from/--to` or an empty query read the cursor-paged listing; `--show ID` prints abstract, PDF/review links
    and an Astra extract. Every output is labelled AI-generated; text is untrusted data."""
    name, host = "anon", "anon"
    holds = "AI-generated papers with automated reviews"
    record_kinds, trust = ("work/manuscript",), "ai-written"
    in_all = "no"


class Palomar(LiveApi):
    """Palomar registry (data.palomar-registry.org): Lean-checked results, comparator-checked, statement unreviewed
    (read the statement). CC0. `--msc`, `--repo o/r`, `--since YYYY-MM-DD`; follows the cursor to --n. A hit with
    the same Palomar id as an md hit is merged into it."""
    name, host = "palomar", "palomar"
    holds = "Lean-checked results (statement + repo)"
    record_kinds, trust = ("statement/theorem", "formal/decl"), "lean-checked (statement unreviewed)"
    licence = "CC0"
    in_all = "always"


class Lts(LiveApi):
    """Left to Solve (lefttosolve.com): problem index, mostly a re-index of fc, MO and OEIS. GET /api/problems only;
    robots.txt disallows /api/desk/ and /api/verdict, which are never called. Solved/claimed state as listed there."""
    name, host = "lts", "lts"
    holds = "open problems with claimed/solved state"
    record_kinds, trust = ("statement/problem",), "curated"
    in_all = "always"


SOURCES = [Arxiv, Zbmath, Mo, Mse, Oeis, Crossref, Loogle, Leansearch, S2, Openalex, Exa, Cites, Refs, Hex, Rst, Anon,
           Palomar, Lts]

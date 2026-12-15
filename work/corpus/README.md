# Collatz prior-art corpus (Sorbet64, backlog #192, 2026-12-14)

Local corpus of Collatz / 3x+1 / Syracuse / generalised-Collatz literature built by citation snowball
from everything the project has cited. Answer "is this already known?" from disk first:

    rg -i 'coalescen' work/corpus/INDEX.jsonl | head          # abstracts, statements
    python3 -I -c "import json;[print(r['year'],r['citation'][:90]) for r in map(json.loads,open('work/corpus/INDEX.jsonl')) if 'stopping time' in r['abstract'].lower()]"
    rg -n -i 'pattern' work/library/*/text.txt                # full texts (gitignored, local only)

## Files
- `seed.tsv`  116 rows: 99 seeds resolved in OpenAlex (key = OpenAlex W-id) + 17 library-only items with no OpenAlex match
  (key `lib:<library key>`). Columns: key, title, year, ids, have_pdf, where_cited. Sources scanned: work/library/INDEX.md and
  summaries, docs/*.md (ROSETTA etc.), docs/dossiers, every work/lit*/ memo, 1076 cached notes in log/notes_cache
  (arXiv ids only), plus DOIs in all of these. Free-text citations without an id (e.g. "Everett 1977" in a memo) were NOT
  resolved: gap.
- `graph.tsv`  3802 edges `from  to  cites` (OpenAlex W-ids), restricted to kept nodes.
- `INDEX.jsonl`  878 papers (98 seeds, 580 hop-1, 200 hop-2). Fields: key (OpenAlex id), citation, year,
  refereed (y = has a journal/venue, preprint = arXiv/Zenodo/dataset, n = no venue), ids {arxiv,doi,oa}, hop, seed,
  cited_by_count, seeds_citing_or_cited (degree inside the kept graph), abstract, fulltext (y/n), access (how it was fetched or why not),
  library_key, statements [{kind,num,text<=300 chars}] (Theorem/Proposition/Lemma/Corollary/Conjecture/Claim/Problem),
  constants (decimal numbers with >=4 digits, deduped, <=40, years dropped).
- `gaps.tsv`  the 326 abstract-only papers with the reason (no-oa-link = no open copy known to OpenAlex; 403/401 = publisher refused,
  not retried or routed around; `-pdf`/`not-pdf` = link led to a landing page, not a PDF; 404; 0 = timeout).
- Scripts (stdlib): `extract.py` (statements/constants; `--pdf` makes text via pdftotext or tools/pdf2txt.js), `oa.py`, `seed_resolve.py`,
  `seed_build.py`, `snow.py` (rule below), `fetch.py` (open-access only), `ingest.py` (`./p lib add`), `build_index.py`.

## Counts
- seeds 117 (99 resolved + 17 library-only), snowballed new 780 (580 hop-1 + 200 hop-2), total in index 878 (2 off-topic "Collatz-Wielandt" papers dropped).
- full text 552 (arXiv 206, Zenodo 52, other open-access PDFs 294); all added to the library (`work/library/arxiv-<id>` or `oa-w<id>`, stub summaries tagged "corpus snowball, abstract-level only").
- abstract-only 326. 160 of the 552 full texts yielded no numbered statements (scans, unusual numbering, non-math papers): the regex needs `Theorem 3.2`-style headings at line start.

## Relevance rule (title or abstract, case-insensitive)
`collatz | 3x+1 | 3n+1 | 3x(n)+-1 | syracuse (conjecture|problem|map|function|sequence|random) | hailstone | terras | wirsching | 3x+k | qx+r | ulam problem | kakutani`.
Excluded afterwards: titles with Wielandt/Perron/nonlocal dispersal (Lothar Collatz's other work). The rule is loose: some hits
are only passing mentions (e.g. an abstract that says "like the Collatz problem"); the many 2026 AI-assisted Zenodo items are
included and UNREFEREED. Not reviewed paper by paper; the abstracts in INDEX are the source's own.

## Snowball method and its limits
References and citing works via OpenAlex (keyless, generic UA, 0.35 s pacing). Hop 1: all 99 seeds. Hop 2: hop-1 items from 2015 or
with >=2 kept-graph links, 400 of 533 candidates done: **OpenAlex's keyless daily credit ran out (HTTP 429, retry after ~22 h)**, so
133 hop-2 candidates were not expanded, and Semantic Scholar/arXiv were not used as a fallback. Rerun `snow.py hop2` (resumable from
state; state file lives in the session scratchpad, so re-derive it with `seed_resolve.py`/`snow.py hop1` if needed) after the quota resets or with a key.
Citing-work lists were capped at 600 (hop 1) and 400 (hop 2) per paper. Coverage of pre-2000 items is thin (OpenAlex abstracts/links missing).

## Gaps and cautions
- Paywalled/403 and no-link items: see gaps.tsv; only the abstract is indexed. Nothing was fetched around a block.
- Library-only seeds without an OpenAlex match (belaga1998, cadogan2000, monks-3xp1, ellison1971, leen2026-*, banthia, internal write-ups…) are in seed.tsv but not in INDEX.jsonl; use `./p lit local` for them.
- Statement snippets come from PDF text extraction, which drops super/subscripts (see docs/LIT-SEARCH.md); check LaTeX source for notation.
- Authorship/venue come from OpenAlex and can be wrong; `refereed` is a heuristic.

## What is public
Only bibliographic metadata and our scripts go to the public repo: seed.tsv, graph.tsv, gaps.tsv, the *.py files and this README.
INDEX.jsonl (abstracts and extracted statement snippets) and snow.json stay local, and so do all PDFs and text.txt files
(gitignored). "Open access" doesn't always mean a licence to redistribute (arXiv's default licence covers arXiv only),
so text from papers is a local cache only.

# Collatz prior-art corpus (Sorbet64, extended by Sorbet68; backlog #192, 2026-12-14/15)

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
- `graph.tsv`  edges (7.3k raw, restricted to kept nodes; 4 hop-3/4 fresh nodes have no edges) `from  to  cites` (OpenAlex W-ids), restricted to kept nodes.
- `INDEX.jsonl`  1166 papers (98 seeds, 580 hop-1, 227 hop-2, 8 hop-3, 253 hop-4 = found by direct arXiv/Zenodo/HAL search, not by citation). Fields: key (OpenAlex id), citation, year,
  refereed (y = has a journal/venue, preprint = arXiv/Zenodo/dataset, n = no venue), ids {arxiv,doi,oa}, hop, seed,
  cited_by_count, seeds_citing_or_cited (degree inside the kept graph), abstract, fulltext (y/n), access (how it was fetched or why not),
  library_key, statements [{kind,num,text<=300 chars}] (Theorem/Proposition/Lemma/Corollary/Conjecture/Claim/Problem),
  constants (decimal numbers with >=4 digits, deduped, <=40, years dropped).
- `gaps.tsv`  the 421 abstract-only papers with the reason (no-oa-link = no open copy known to OpenAlex; 403/401 = publisher refused,
  not retried or routed around; `-pdf`/`not-pdf` = link led to a landing page, not a PDF; 404; 0 = timeout).
- Scripts (stdlib): `extract.py` (statements/constants; `--pdf` makes text via pdftotext or tools/pdf2txt.js), `oa.py`, `seed_resolve.py`,
  `seed_build.py`, `snow.py` (rule below), `fetch.py` (open-access only), `ingest.py` (`./p lib add`), `build_index.py` (4th arg = output prefix), `fresh.py` (arXiv/Zenodo/HAL search for 2025+ items), `merge_fresh.py` (adds fresh.py hits to snow.json as hop 4). `snow.py hop3` = one more hop from every 2025-26 node. `oa.py` uses the principia tool's OpenAlex key via its own loader when configured (never printed).

## Counts (after Sorbet68's run, 2026-12-15)
- total in index 1166: 646 from 2024 or earlier, 138 from 2025, 382 from 2026 (before: 622 / 87 / 169).
- hop 2 finished (all 574 candidates expanded; +27 nodes). Hop 3: one more hop from every 2025-26 node (56 expanded, +8 nodes, converged: a second pass found nothing). Fresh search (hop 4): 253 items from 2025-26 not linked by any indexed citation (Zenodo ~220, arXiv ~27, HAL ~6); 21 were resolved to OpenAlex ids, the rest carry synthetic keys (`doi:...`, `ax:...`, `hal:...`) with the source's own metadata and no refs.
- full text 745 (the 193 new ones: Zenodo 155, arXiv 32, other OA 6), all in the library; abstract-only 421 (gaps.tsv).
- The many fresh 2026 Zenodo items are AI-assisted and UNREFEREED; Zenodo's per-version DOIs were deduplicated by title only, so near-duplicate versions may remain.

## Relevance rule (title or abstract, case-insensitive)
`collatz | 3x+1 | 3n+1 | 3x(n)+-1 | syracuse (conjecture|problem|map|function|sequence|random) | hailstone | terras | wirsching | 3x+k | qx+r | ulam problem | kakutani`.
Excluded afterwards: titles with Wielandt/Perron/nonlocal dispersal (Lothar Collatz's other work). The rule is loose: some hits
are only passing mentions (e.g. an abstract that says "like the Collatz problem"); the many 2026 AI-assisted Zenodo items are
included and UNREFEREED. Not reviewed paper by paper; the abstracts in INDEX are the source's own.

## Snowball method and its limits
References and citing works via OpenAlex (generic UA, 0.35 s pacing; the keyless daily quota ran out at the first run, the second run used the tool's configured key). Hop 1: all 99 seeds. Hop 2: hop-1 items from 2015 or with >=2 kept-graph links (574 candidates, all done). Hop 3: every 2025-26 node. Citing-work lists capped at 600 (hop 1), 400 (hop 2/3) per paper. Hop-4 fresh nodes were not themselves snowballed (no refs/cites pulled) and Crossref/Semantic Scholar were not needed. Coverage of pre-2000 items is thin (OpenAlex abstracts/links missing). snow.json (local copy in this folder) resumes the state; scripts read/write it in the session scratchpad (`SP` in snow.py).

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

## Public tables (in the public repo)
- `index_public.jsonl`: the same papers with abstracts and links (one JSON object per line); load it to query the graph without rebuilding.
- `papers.tsv`: all corpus papers, ranked by PageRank over the in-corpus citation graph. Columns: ids (OpenAlex key, DOI, arXiv, Zenodo), citation, year, refereed, access kind, snowball hop, seed flag, OpenAlex cited-by count, links to seeds, in-corpus cited-by / cites, PageRank. Rebuild: `python3 -I work/corpus/build_public.py`.
- `graph.tsv`: the citation edges (OpenAlex ids). `seed.tsv`, `gaps.tsv`: seeds and known gaps. `AUTHORS.md`: the author-hop ranking.
- Not public (local cache only): theorem statements extracted from full text (`INDEX.jsonl`), full text (`work/library/*/text.txt`), `snow.json`, `fts.sqlite`, PDFs.
- The project-side graph (notes, Lean files, parts, contributors, directions) is `work/kg/data.json`.

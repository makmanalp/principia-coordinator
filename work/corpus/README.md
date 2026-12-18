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
- `INDEX.jsonl`  2649 papers (98 seeds, 580 hop-1, 227 hop-2, 25 hop-3, 1662 hop-4 = found by direct arXiv/Zenodo/HAL search, not by citation). Fields: key (OpenAlex id), citation, year,
  refereed (y = has a journal/venue, preprint = arXiv/Zenodo/dataset, n = no venue), ids {arxiv,doi,oa}, hop, seed,
  cited_by_count, seeds_citing_or_cited (degree inside the kept graph), abstract, fulltext (y/n), access (how it was fetched or why not),
  library_key, statements [{kind,num,text<=300 chars}] (Theorem/Proposition/Lemma/Corollary/Conjecture/Claim/Problem),
  constants (decimal numbers with >=4 digits, deduped, <=40, years dropped).
- `gaps.tsv`  the 1670 abstract-only papers with the reason (no-oa-link = no open copy known to OpenAlex; 403/401 = publisher refused,
  not retried or routed around; `-pdf`/`not-pdf` = link led to a landing page, not a PDF; 404; 0 = timeout).
- Scripts (stdlib): `library_link.py` (dry-run by default; `link` ties unlinked work/library folders to records by DOI/arXiv id/title, `statements` fills missing statements, `abstracts` fills from OpenAlex/Crossref only, `extras` adds metadata-only classics; `--apply` writes, `--skip` holds back folders or record keys), `extract.py` (statements/constants; `--pdf` makes text via pdftotext or tools/pdf2txt.js), `oa.py`, `seed_resolve.py`,
  `seed_build.py`, `snow.py` (rule below), `fetch.py` (open-access only), `ingest.py` (`./p lib add`), `build_index.py` (4th arg = output prefix), `fresh.py` (daily pull, see "Fresh pull"), `merge_fresh.py` (adds fresh.py hits to snow.json as hop 4). `snow.py hop3` = one more hop from every 2025-26 node. `oa.py` uses the principia tool's OpenAlex key via its own loader when configured (never printed).

## Counts (after Sorbet107's refresh, 2026-12-15/16)
- total in index 2649 (was 1166): 665 from 2024 or earlier, 292 from 2025, 1692 from 2026 (before: 646 / 138 / 382). By hop: 98 seeds, 580 hop-1, 227 hop-2, 25 hop-3, 1662 hop-4 (direct search, not by citation), 57 hop-5 (author hop, Sorbet80).
- full text 979 (was 745), all in the library; abstract-only 1670, see gaps.tsv. The access column says why: `not-attempted-budget` 591 (Zenodo/other items with an OpenAlex file link that were not fetched because Zenodo serves ~6 files/min; fetch priority was Collatz-in-title first), `zenodo-no-oa-link` 541 (Zenodo records with no file link in OpenAlex: not tried, the Zenodo API per record would have been slow), `zenodo-no-pdf` 159 (record has no PDF), `no-oa-link` 262, `oa-403` 62 (publisher refused, not retried), `oa-not-pdf` 33, 404/timeouts 19. Never routed around a block.
- What the 16 Dec run did: (1) `fresh.py` found 209 candidates (Zenodo 208, arXiv 1), 204 after dedupe; (2) a new OpenAlex pass (`title_and_abstract.search` for collatz / "3x+1" / "3n+1" / syracuse / hailstone since 2025, plus the 38 ranked authors' works since 2025) added ~1360 more items (1134 of them Zenodo): Zenodo's own search API only lists latest versions and under-counts the 2025-26 flood, OpenAlex indexes far more of it. Filter applied: Collatz-type term in the title or twice in the abstract; then a strict second regex dropped chemistry hits ("O3n+1" in Ruddlesden-Popper formulas), Collatz-Wielandt eigenvalue papers and the biologist Jana Collatz; (3) `snow.py hop3` from every 2025-26 OpenAlex node (1334 expanded, 3 passes, converged; +15 relevant nodes); (4) the author refresh (all `authors.tsv` ids, works since 2025) found nothing beyond what OpenAlex search already gave.
- Caution: the 2026 additions are overwhelmingly unrefereed (Zenodo, Figshare, OSF, SSRN, Preprints.org), many AI-assisted or crank "proofs"; about 1350 of the ~1480 new items are preprint/dataset deposits (about 1250 of them Zenodo). In-corpus PageRank of these is tiny and meaningless (they mostly cite each other or nothing); do not read rank as quality. Zenodo version DOIs were deduplicated by title only, so near-duplicate versions remain.
- Tool changes: `snow.py hop3` only expands OpenAlex W-ids (synthetic `doi:`/`ax:`/`hal:` nodes have no id to cite from); `fetch.py` takes a Zenodo file link straight from OpenAlex (no API call per record) when there is one; `ingest.py` skips fetch rows for nodes no longer in the snowball.

## Fresh pull and "new this week" (Sorbet123, backlog #269)
- `python3 -I work/corpus/fresh.py <out.json> [--since YYYY-MM-DD] [--sources arxiv,zenodo,hal,openalex] [--max-calls N] [--no-record]`, then `merge_fresh.py <out.json> snow.json` as before. Sources: arXiv, Zenodo, HAL, and an OpenAlex `title_and_abstract.search` since-date pass (collatz / "3x+1" / "3n+1" / syracuse / hailstone; the one that carries the Zenodo flood). Each source retries with backoff and prints a status line (`ok` / `timeout` / `error` / `budget`, new hits, calls); the run says INCOMPLETE if any source failed.
- Filter: a Collatz-type term in the title or at least twice in the abstract, then the strict exclusions (Wielandt/Perron, chemistry "O3n+1" unless Collatz/Syracuse/hailstone also appears, the biologist Jana Collatz). Dedupe against papers.tsv and snow.json (DOI, arXiv id, normalized title); `--index INDEX.jsonl` adds that too.
- `--since` defaults to `last_ok` minus 3 days from `fresh_state.json` (else 14 days ago). `last_ok` only advances when every source answered, so a timeout cannot silently lose a window. `fresh_state.json` also keeps last per-source status; `added.tsv` (key, first-seen date) feeds NEW.md. Generic UA, no email; an OpenAlex key (if configured) is read by `oa.py`'s loader and never printed.
- `new_digest.py` rewrites `NEW.md`: one section per week (newest first), per paper title, authors, year, link, first sentence of the abstract (no LLM), evidence tier, and a **core** marker if it cites or is cited by a seed paper in graph.tsv. `./p lit new [--weeks N] [--all]` regenerates and prints the newest week. Dates are first-seen dates, not publication dates; papers before 16 Dec are undated (`--backfill-git` filled 106 rows from the git history of papers.tsv, skipping bulk imports). Public: titles, abstracts, links only. Tests: `tests/test_fresh_digest.py` (offline).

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
- `papers.tsv`: all corpus papers, ranked by PageRank over the in-corpus citation graph. Columns: ids (OpenAlex key, DOI, arXiv, Zenodo), citation, year, refereed, access kind, snowball hop, seed flag, OpenAlex cited-by count, links to seeds, in-corpus cited-by / cites / cited-by-others, tier (A refereed, B preprint with Lean/Coq/Isabelle in title or abstract, C other, D claims a full proof or disproof; D overrides), machine_checked, claims_full_proof, `pagerank` (quality-weighted: self-citation edges between papers sharing an author are dropped, each paper passes TIER_WEIGHT of its mass along citations, teleport weighted by tier), `pagerank_plain` (old). Rebuild: `python3 -I work/corpus/build_public.py`.
- `graph.tsv`: the citation edges (OpenAlex ids). `seed.tsv`, `gaps.tsv`: seeds and known gaps. `AUTHORS.md`: the author-hop ranking.
- Not public (local cache only): theorem statements extracted from full text (`INDEX.jsonl`), full text (`work/library/*/text.txt`), `snow.json`, `fts.sqlite`, PDFs.
- The project-side graph (notes, Lean files, parts, contributors, directions) is `work/kg/data.json`.

`snow.py hop3 --since YYYY-MM-DD [--dry-run]`: hop only from nodes first seen on/after that date (added.tsv, written by fresh.py), any year.

## Nightly free refresh + triage (backlog #284)
`./p corpus refresh [--dry-run] [--since D]` (principia/corpus_refresh.py) chains the free steps, no LLM: `fresh.py` (since `last_ok` minus 3 days) -> `merge_fresh.py` -> `snow.py hop3 --since` the same date -> author refresh (no script yet: reported as skipped) -> `fetch.py` + `ingest.py` for nodes not yet in INDEX.jsonl (open access only) -> `build_index.py` -> `build_public.py` -> `new_digest.py` -> `./p lit corpus --build-fts` -> `./p lit index --build`. It always works on the main checkout's data, inside a temp staging copy: a failed step never half-writes the real files; index and public tables are installed together or not at all. fetch/ingest failures are warnings (records stay abstract-only); a failing earlier step stops the dependent ones and exits 1. Refuses below 1 GB free disk. Existing INDEX.jsonl records are kept verbatim (the fetch status and library map are rebuilt from them, since the originals are not kept); only new records come from the rebuild. One status line per step, a final `summary:` line (new papers, new edges, PDFs fetched, records indexed), log in `log/corpus_refresh/<date>.json`.
Triage: new records are written to `work/corpus/triage.json` (local only, not in the public repo) as `{state: untriaged, first_seen}`. The unified index puts `signals.triage = "untriaged"` on them, prints `~ untriaged` beside the hit and takes 0.05 off quality (`unified.TRIAGE_PENALTY`). `./p corpus triage --list [--json] [--limit N]` lists them (id, title, year, source, abstract first line); `--mark <id...> --as done|offtopic|claims-proof [--note T]` stores the decision (`offtopic` -> red flag "triaged off-topic", `claims-proof` -> the claims-full-proof flag, `done` -> plain). Nothing is dropped.

`./p corpus seed <id>...` (principia/corpus_seed.py, #298): adds known papers by arXiv id, DOI or Zenodo record id/DOI. Metadata from OpenAlex (arXiv ids via 10.48550/arxiv.<id>), falling back to the arXiv/Zenodo/Crossref API; the node enters snow.json as hop 4, triage.json as `untriaged`; OA PDF fetch + ingest as in refresh; citation edges (its references and citing works, kept when the other end is already in snow.json) via OpenAlex; then the same staged build/install (all or nothing: if index/public fail the real files stay unchanged). An id already in INDEX.jsonl/snow.json is reported and nothing changes. `--dry-run` resolves and reports only. Tests: tests/test_corpus_seed.py (no network).

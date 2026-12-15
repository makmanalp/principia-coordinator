# CHANGES-3 (#226, Sorbet85): corpus autobuild, public fallback, PageRank, local hops

- principia/corpus.py: `index_path()`/`library_dir()`/`corpus_file()` resolve the main checkout in a worktree (git common dir; `PRINCIPIA_CORPUS_INDEX` wins). `_fts()` autobuilds fts.sqlite when missing/older than INDEX.jsonl (stderr notice once; `PRINCIPIA_CORPUS_AUTOBUILD=0` off). No INDEX.jsonl: searches index_public.jsonl with a notice (no autobuild there).
- Ranking: OpenAlex cited_by_count tie-break replaced by PageRank from papers.tsv; boost `score*(1+0.1*sqrt(pr/max_pr))`; `pr=` in `lit corpus` and `prior` lines (`pr` field in --json hits).
- `lit corpus --refs|--cited-by <key|doi|arxiv|zenodo> [--sort pagerank|date] [--n N]` from graph.tsv, no network.
- `lit corpus --rebuild [--dry-run] [--limit N]`: refetch OA full text (pdf:oa/arxiv/zenodo rows lacking work/library/<key>/text.txt) via lit.fetch pacing + `./p lib add`, then build FTS. Only --dry-run is tested; the live fetch path is unexercised.
- corpus_fts.build gets an `enrich` hook (library_key for public records). tests/conftest.py disables autobuild by default; new tests in tests/test_lit_corpus.py.
- Docs: docs/LIT-SEARCH.md corpus paragraph, skills/principia-cli/SKILL.md.

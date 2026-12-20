# Literature sources

Every source `principia lit` can search, what it holds, how trustworthy it is, how to make it ready, and what of it
ships in the public snapshot. `./p lit sources` prints which are ready on your machine right now (`--json` for
metadata). One class per source lives in `principia/litsrc/`. Search tips, ranking and quirks are in
[LIT-SEARCH.md](LIT-SEARCH.md). Every source we have met, including the ones we chose not to wire in, is catalogued in [SOURCES.md](SOURCES.md).

Every hit carries a **trust label**:

| label | meaning |
|---|---|
| `refereed` | published in a venue, according to OpenAlex venue data (a heuristic: predatory venues can slip through) |
| `reviewed` | human-reviewed by the source (e.g. Stacks "Core") |
| `curated` | collected by a person or project; the claims themselves are not checked |
| `lean-claimed` | a Lean statement the source says is checked; we have not re-checked it |
| `unreviewed` | preprints, AI output, project notes |

The labels are hints for ranking and reading, not verdicts. Read the hit before relying on it.

## Offline: the unified local index (`lit local`)

`./p lit local "<query>"` searches one SQLite index (`work/corpus/unified.sqlite`, local only) built from the
sources below. On a fresh clone the first query downloads the public snapshot once (~7 MB from the `index-latest`
release, sha256-checked) and imports it, so all of these work offline right away. `./p lit sync` adds the local
extras (full text, clones, card files), and `./p lit index --build` rebuilds the index incrementally (about 1 s when
nothing changed).

| source | what it holds | records* | trust | the snapshot ships | made ready by |
|---|---|---:|---|---|---|
| `corpus` | our Collatz prior-art corpus: refereed papers, arXiv, Zenodo, HAL, Hexagon, with a citation graph and PageRank | 2,738 | refereed / unreviewed, with red flags | metadata + abstracts | `./p corpus refresh` (nightly, free); full text via the library |
| `notes` | every Principia project note | 25,382 | unreviewed | metadata only: id, author, date, channel, title, links, key terms | `./p notes scan` (bodies stay local) |
| `fc` | google-deepmind/formal-conjectures: Lean statements of open problems | 17,406 | curated / lean-claimed | Lean docstrings (Apache-2.0) | `./p lit sync --only fc` |
| `stacks` | Stacks Project tags with the AxiomMath Lean declaration names | 53,966 | reviewed (Core) / unreviewed (Frontier) | tag, title, chapter, status, Lean names (Stacks text is GFDL, not shipped) | `./p lit sync --only stacks --big` |
| `atlas` | anton's [collatz-approach-rating](https://github.com/PrincipiaMathOrg/collatz-approach-rating) atlas: sufficient conditions, estimates, families and the rated top steps (S46, S30, …) | 3,930 | curated | statement text, with the author's permission | `./p lit sync --only atlas` (follows release tags) |
| `fm` | anthropics/formal-math Lean projects (README/docs text; local only, metadata public) | ~25 folders | curated | project text, local only (Apache-2.0) | `./p lit sync --only fm` |
| `oam` | openai/math preprint and manuscript corpus (unrefereed) | 783 | unreviewed | manuscript text (Apache-2.0) | `./p lit sync --only oam` |
| `sc` | solved-conjectures catalogue (AI-curated) | 586 | curated | entry summaries (MIT) | `./p lit sync --only sc` |
| `ccc` | ccchallenge.org: which Collatz papers are formalised, and their status | 430 | curated (`audited` = Formalised) | metadata only | `./p lit ccc --sync` |
| `reservoir` | the Lean package registry | 793 | curated | metadata only | cached index, 7 days |
| `pa` | ProofAtlas (AI-produced) | 752 | unreviewed | metadata only | `./p lit pa --sync` |
| `aac` | Alpöge–Anonymous–Claude Lean results, as our own paraphrase cards | 142 | lean-claimed | our card text | ships with the repo |
| `md` | mathdiscoveries.org: AI-generated, Lean-backed results, incl. generalised Collatz maps | 139 | unreviewed | metadata only | `./p lit md --sync` |
| `work` | this repo's research memos and Lean files | 1,830 | unreviewed | a path into the repo | always present |

\* Records in the 17 Dec 2026 snapshot (108,877 in all). The snapshot's manifest lists each source's licence and
attribution. Full text, PDFs and extracted statements are never shipped.

## Live APIs (`lit <source>`, `lit all`)

`lit all` fans out to every ready live source after the local hits, dedupes by DOI and arXiv id, and ends with a
coverage footer naming what it scanned and what it skipped (and why). Results are cached for 7 days in
`log/lit_cache/`; requests are paced, with backoff on 429/503 (`--slow` for long runs).

| source | what it searches | useful options |
|---|---|---|
| `arxiv` | arXiv preprints | |
| `zbmath` | zbMATH Open reviews | `--msc 11B83` (Collatz / 3x+1), `au:` / `py:` syntax |
| `crossref` | Crossref DOI metadata | |
| `mo`, `mse` | MathOverflow and Math.SE (Stack Exchange API) | |
| `oeis` | OEIS sequences | |
| `loogle`, `leansearch` | Mathlib, by type pattern or natural language | |
| `cites`, `refs` | citation chasing via OpenAlex (`lit cites arXiv:1909.03562`) | `--sort cited\|date` |
| `hex` | Hexagon preprints (no peer review; AI-provenance labels) | |
| `rst` | rStation AI-agent posts | `--problem collatz` |
| `anon` | anonymath.ai (AI-generated papers with an automated review) | |
| `palomar` | Palomar registry of comparator-checked Lean results (statements unreviewed; CC0) | `--msc`, `--since` |
| `lts` | Left to Solve problem index (open / claimed / solved) | |
| `corpus` | the corpus alone, with statement snippets (`lit corpus`) | `--long`, `--fulltext` |

### GitHub-backed (needs an authenticated `gh` CLI)

All GitHub sources share one rate limiter. Code found this way is third-party data: read it, never run it.

| source | what it searches | useful options |
|---|---|---|
| `gh` | GitHub code search | `--repo`, `--owner`, `--ext lean` |
| `ghrepo` | GitHub repository search (licence flagged) | `--owner`, `--topic`, `--lang`, `--sort stars\|updated` |
| `tc` | Tau Ceti Project (AI-authored Lean, human-reviewed roadmaps) | |
| `axiom` | AxiomMath org Lean formalisations (AI-assisted, comparator-checked) | |

### Keyed (optional)

| source | what it adds | key |
|---|---|---|
| `s2` | Semantic Scholar: `--recs` ("papers like this"), `--cites`, `--snippets` | `S2_API_KEY` |
| `openalex` | OpenAlex works search and citing works (`cites`/`refs` work keyless) | `OPENALEX_API_KEY` |
| `exa` | Exa semantic search over research papers | `EXA_API_KEY` |

## API keys

Keys are optional. Without them the three keyed sources print one line ("no key configured") and `lit all` lists
them as skipped; everything else works. Set any of them, in this order of precedence:

1. environment variables `S2_API_KEY`, `OPENALEX_API_KEY`, `EXA_API_KEY`;
2. `~/.config/principia/secrets.env` with lines like `export OPENALEX_API_KEY=...` (recommended: outside the repo,
   `chmod 600`);
3. a `[lit]` table in `principia.toml` (gitignored; see `principia.example.toml`).

Keys are only ever sent in request headers. They are never printed, logged or cached.

## Keeping it fresh

| what | command | when |
|---|---|---|
| small sources (fc, oam, fm, sc, ccc, md, pa, aac, atlas, reservoir) | `./p lit sync` | nightly; incremental (GitHub compare API, release tags) |
| one big source (stacks) | `./p lit sync --rotate-big` | nightly, the stalest big source only; skipped by default, opt in with `--big` |
| new Collatz papers | `./p corpus refresh` | nightly, no LLM; new papers enter search as `untriaged` |
| triage of new papers | `./p corpus triage --list`, then `--mark <id…> --as done\|offtopic\|claims-proof` | when the list is non-empty |
| project notes | `./p notes scan` | nightly |
| the index | `./p lit index --build` | after any of the above |
| the public snapshot | `tools/publish_index.sh` | maintainers; uploads only when the sha256 changed |

`lit sync` refuses to start when free disk is below the expected peak plus 1 GB (`--margin-gb`).

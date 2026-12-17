# Unified index records: draft schema (17 Dec)

This is a draft for #279 (the lit refactor, `Source.records()`) and #276 (the unified typed index). The refactor worker should survey the real data in each source and then finalize it. Change it where the data disagrees.

## Principle: orthogonal axes, not one big enum

A record is classified along four independent axes, each with its own filter. One enum such as "lean-paper-card" would mix them together.

| axis | values (initial) | filter |
|---|---|---|
| **kind**: what the thing is | `work` (a document), `statement` (one theorem, lemma, definition, conjecture or problem), `formal` (Lean declaration, file, package or repo), `internal` (our notes, parts, ledger) | `--kind` |
| **subkind** | work: `paper`, `preprint`, `manuscript`, `thesis`, `book`, `webpage` · statement: `theorem`, `lemma`, `proposition`, `definition`, `conjecture`, `problem`, `remark`, `section`, atlas: `sufficient-condition`, `estimate`, `family`, `rated-step` · formal: `decl`, `file`, `package`, `repo` · internal: `note`, `part`, `ledger-decl` | `--type` |
| **trust**: who vouches | `refereed`, `preprint`, `ai-written`, `lean-checked` (built with standard axioms), `lean-claimed` (claimed, not built by us), `reviewed` (human review, e.g. Stacks Core), `unreviewed` (e.g. Stacks Frontier), `curated` | `--trust` |
| **status** (statements) | `open`, `proved`, `disproved`, `claimed`, `conditional`, `n/a` | `--status` |

A separate flag, **local_only** (licence or full text), is never exported or pushed. It replaces ad-hoc exclusions such as the GFDL Stacks statements, paper bodies and extracted statements.

## Core fields (every record)

`id` (`<source>:<native id>`, stable) · `source` · `kind` · `subkind` · `trust` · `status` · `title` · `text` (the searchable body, which may be shallow at first) · `url` · `alt_urls` (blob, blame, PDF, explorer) · `date` (published or first added) · `updated` · `authors` · `tags` (field, topic and project tags) · `links` (see below) · `local_only` · `provenance` (sync time, upstream commit or version) · `extra` (JSON, per subkind).

## Links: one shape, typed relations

`links: [{rel, target}]`, where `target` is another record id or an external id (`doi:`, `arxiv:`, `openalex:`, `stacks:`).

| rel | example |
|---|---|
| `part_of` | statement → its paper, Stacks tag → chapter, aac further → proof project |
| `formalized_by` / `formalizes` | Stacks tag ↔ AxiomMath declaration; fc conjecture ↔ its Lean file; paper statement ↔ our ledger theorem (work/paper-lean-map) |
| `cites` / `cited_by` | corpus citation graph |
| `same_as` | the same paper from arXiv, Zenodo and OpenAlex; the same theorem stated in two sources (Rosetta rows) |
| `bridges` | aac bridge cards (further theorem ↔ formal-conjectures declaration) |
| `uses` | aac proof → framework structure |
| `solves` / `claims` | sc and pa entries → conjecture |

Links turn the index into a graph. Questions like "show the Lean for this paper's lemma" or "which of these is formalized" become link lookups.

## `extra` per subkind (initial)

- **paper/preprint**: doi, arxiv, openalex, zenodo, venue, tier (A–D), pagerank, has_fulltext, n_statements
- **manuscript** (openai-math, anonymath, hexagon): model or lab, review verdict if any
- **statement**: number/label, statement_type, parent, formal_status (none, Core, Frontier, ledger)
- **decl/file**: lean_name, module, repo, commit, toolchain, axioms_clean, has_sorry, core_or_frontier
- **package/repo**: stars, license (NO LICENSE flagged), updated, topics
- **problem**: origin (fc, MO, OEIS, Erdős), status, prize

## Sources → (kind, subkind, trust): first pass

| source | kind / subkind | trust | depth at first |
|---|---|---|---|
| corpus | work/paper·preprint (+ statement/* for extracted statements, local_only) | refereed / preprint | full text where we have it |
| aac | statement/theorem (statements, further), formal/decl (structures), links (bridges) | lean-claimed (Sutherland-verified), fidelity unsettled | cards |
| stacks | statement/* per tag + formal/decl per AxiomMath declaration, linked `formalized_by` | Stacks text: reviewed; Lean: reviewed (Core) or unreviewed (Frontier) | cards; statements local_only |
| fc | statement/conjecture + formal/file | curated; status from the file | docstrings plus names |
| oam | work/manuscript (+ section records later) | ai-written | title plus abstract or first section |
| sc, pa | statement/conjecture with `claims` links | ai-written / curated | entry summaries |
| palomar | statement/theorem + formal/decl | lean-checked (comparator), statement unreviewed | metadata |
| lts | statement/problem | curated | title, origin, status |
| reservoir, ghrepo | formal/package·repo | — | description, topics |
| Principia notes, ledger | internal/note·ledger-decl | internal / lean-checked | already searchable via notes and lean grep; index later |

Live-only sources (arXiv, zbMATH, Crossref, S2, OpenAlex, Exa, MO) produce records only when fetched. Those records are logged as `seen` (#257) and enter the corpus at the next refresh.

## Survey of the real data (17 Dec, #279)

`Source.records()` (principia/litsrc/local.py) now yields these core-field records with a shallow `text`. Counts are from the main checkout on 17 Dec.

| source | records | kind/subkind | notes for #276 |
|---|---|---|---|
| corpus | 2.6k papers + ~8k statements | work/paper (refereed=y) or work/preprint; statement/theorem·lemma·proposition·definition·… (local_only) | No clean title field: `title` is the citation string "Author (year) Title. Venue". Statement `kind` comes from the extractor; OCR noise in `text`. Ids `corpus:<key>`, statements `corpus:<key>#<num>`. |
| stacks | 20k tags + 34k Lean decls | statement/* by tag type; formal/decl `stacks:lean:<name>` (deduped) | Tag types outside the subkind list (equation 441, example 354, situation, item, exercise, remarks) map to `remark`: consider adding `example`. Statements are local_only (GFDL); decls are Apache and could be public. Links `formalized_by`/`formalizes`. |
| aac | 142 | statement/theorem (statements, further), formal/decl (structures), formal/file (bridges) | Bridges link `bridges` → `aac:further:<name>`; `part_of` → `aac-project:<project>` (no project records yet). |
| fc | 17k | formal/decl | No open/solved status in the grep units (it lives in attributes, e.g. `@[category research open]`): parse that next. Includes test files (`FormalConjecturesTest/`): filter. Many decls have no docstring (`text` empty). |
| oam | 783 | work/manuscript | Title and date from the folder slug only; `text` empty (first section of the md would be cheap). |
| sc | 586 | statement/conjecture | status `claimed` for verdict solved/partial (AI-curated), else n/a; verdict and Lean column in `extra`. |
| md | 136 | statement/theorem | status `claimed`; `formalized_by` the Lean repo, `same_as` palomar id. |
| ccc | 420 | work/paper | `same_as` doi/arxiv links make it joinable with corpus; formalisation status in `extra`. |
| pa | 752 | work/webpage | Title from the URL slug; `text` empty unless the page was crawled (log/lit_cache/_pa_pages could fill it). |
| reservoir | 793 | formal/package | stars, keywords as tags. |

Live sources raise NotImplementedError in records(); their papers reach the index through `work/corpus/seen.jsonl` (#257).

## Credibility signals (user, 17 Dec): a weight, not a cutoff

Each record gets a `signals` object, separate from `trust`. `trust` says who vouches for a record; `signals` says how much the evidence suggests it is worth reading. Fill in what we already compute and leave room for more. Search uses the signals as a soft ranking weight, with an optional `--min-quality`; nothing is hard-dropped by default.

| signal | already computed? | where |
|---|---|---|
| `tier` A/B/C/D (refereed / machine-checked preprint / other / claims a full proof or disproof) | yes | work/corpus/build_public.py `tier_of` |
| `pagerank` (evidence-weighted, self-citations dropped) and `pagerank_plain` | yes | build_public.py |
| `cited_by_others` (in-corpus citers who share no author) and the raw `cited_by` / `cites` | yes | build_public.py |
| `machine_checked` (Lean, Coq or Isabelle artifact mentioned) | yes | build_public.py |
| `claims_full_proof` (red flag) | yes | build_public.py |
| `self_cite_ratio` (share of a paper's out-edges going to papers that share an author) | derivable from the edges already used | build_public.py |
| `author_isolation` (author is cited only by themself across the corpus) | derivable once identifiers resolve people | needs the person ids below |
| `red_flags` list (e.g. "claims full proof", "self-citer cited by no one else", "no references", "no abstract") | partly | new: a small rules list |
| `review` (Astra verdict for anonymath, Stacks Core/Frontier, aac fidelity unsettled) | per source | source records |

A combined `quality` weight in [0, 1] is derived from these signals by a documented formula, and the weights are tuned with tools/lit_eval.py. Show the red flags in the output next to the hit; don't hide the hit.

**Later, low priority:** for filter impact, after a filtered search report "relaxing X adds N results" for the most limiting filter. Do it cheaply: rerun once per active filter with that filter removed and compare counts. Only worth it once the typed filters exist.

## Identifiers: a registry of understood ids (user, 17 Dec)

`extra` keeps fields specific to one subkind, but identifiers are first-class. Every record has `ids: {scheme: [values]}`, normalized, and people have their own id lists. One module (say `principia/idents.py`) owns, for each scheme, a regex to find it in raw text, a normalizer (case, prefixes, URL forms → canonical form) and a URL template. Everything uses it: sync parsers, the full-text extractors, seen.jsonl and dedupe.

| scheme | canonical form | parse from |
|---|---|---|
| doi | `10.xxxx/...` lowercased, trailing punctuation stripped | `doi:`, doi.org URLs, bare `10.` |
| arxiv | `2611.30820` (no version suffix; version kept separately) / `math/0612345` | `arXiv:`, abs/pdf URLs |
| zenodo | record number (and its DOI `10.5281/zenodo.N`, linked as same_as) | zenodo URLs and DOIs |
| openalex | `W…` (works), `A…` (authors) | openalex URLs |
| s2 | paper id / corpus id | S2 URLs |
| zbmath / mr | Zbl an, MR number | zbMATH and MathSciNet refs |
| hal, ssrn, isbn | standard forms | URLs, text |
| orcid | `0000-0000-0000-000X` (checksum validated) | orcid.org URLs, PDFs, OpenAlex |
| oeis | `A000000` | text |
| stacks | 4-character tag | `stacks TAG` attributes, tag URLs |
| lean | fully qualified declaration name (+ repo) | Lean files |
| github | `owner/repo` | URLs |
| principia | `n-…` note, `m-…` / `lean-…` / `think-…` part | text |
| url | normalized URL (scheme, host, no tracking params), as a last-resort id | anything |
| email | **local_only, never exported**: used only to merge people within our local cache | PDFs |

Dedupe: two records are `same_as` when they share any strong id (doi, arxiv, zenodo, openalex W, isbn). Title and year similarity is only a fallback, flagged as weaker. People: merge on orcid or openalex A first, then on the locally held email, then on the normalized "surname initial" plus a shared coauthor. This also fixes the author-name normalization question from the knowledge-graph author filter.

**Privacy:** emails (and anything else personal from PDFs) stay in the local cache. The public export carries orcid and openalex author ids only.

## What was built (#276, 17 Dec): `principia/unified.py`, `principia/idents.py`

- **DB** `work/corpus/unified.sqlite` (local only; gitignored and pubsync-excluded): `records` (core fields + `ids` +
  `signals` + `quality` + `parent` + `grp`/`grp_weak`), `links`, `idmap` (scheme, value, record), contentless FTS5 `fts`
  (title / text / statements / tags) and `body` (chunks; text read back from the file by offset), `files`, `srcsig`.
  ~110k records, ~49k chunks, ~280 MB, ~55 s cold; per-source digests and per-file signatures make refreshes incremental.
- **Sources**: every local `Source.records()` plus `notes` (internal/note, trust unreviewed, local_only; from the notes
  cache via `internal_prior.iter_notes`) and `work` (internal/memo, internal/lean-file; work/ minus data, library, kg/raw).
  Subkinds added beyond the draft: internal `memo`, `lean-file`. Corpus statements fold into their paper and Stacks Lean
  decls into their tag in results unless a kind filter is given.
- **ids** come from each record's own fields (extra doi/arxiv/openalex/lean_name, `same_as` links, Stacks tags, repo URLs).
  Ids mined from note/memo text become `mentions` links, not ids, so a note citing a paper never joins its same_as group.
- **signals**: corpus papers carry tier, pagerank (+plain, +norm), cited_by_others, cited_by, cites, cited_by_count,
  machine_checked, claims_full_proof, on_topic, off_sense; aac/stacks/sc/md carry `review`. `red_flags` rules: claims full
  proof; other sense (Collatz-Wielandt); cited only by its own authors; tier C/D with no citation links. `quality` formula:
  docs/LIT-SEARCH.md. Not yet: self_cite_ratio and author_isolation (need person ids), filter-impact ("relaxing X adds N").
- **Dedupe**: union-find over strong ids of work records; title+year+first-author fallback flagged `grp_weak`.
- **Notes and `./p prior`** (done 17 Dec): `./p prior <n-id>` and `--internal-sweep` run on the unified index
  (`internal_prior.earlier_u`; `--engine old` keeps internal.sqlite for one release). Notes are ingested per cached
  page (tables `notepages`, `notepage_ids`; a changed page only touches its own notes, full pages replace fetched single
  notes) and indexed up to 60k characters. `extra` holds channel, `dt` (minutes), page, `consts` (corpus.constants_of,
  decimals of >= 5 digits) and `key_terms`. Filters `not_author` and `before` (strict, on `dt`) exist for every query
  (`lit local --not-author --before`). Ranking is the old one: bm25 over the note's rarest terms (df from the fts
  vocabulary), + 5..9 per shared decimal, + 0.4 per shared rare trigram, `cited`. Bodies (trigrams) are read from the cache pages.
- **key_terms (for #282)**: a bag of <= 8 terms per note, no LLM: up to 3 Lean names, 2 long decimals, then the
  highest tf*idf words (df from the fts vocabulary). Exportable with title, authors, date, channel and links
  (`unified.exportable_note`); the body stays local_only.

## Plan: term dictionary (stretch, not built)

Mine phrases once per build and store them in a `terms(phrase, token, variants, source)` table: (1) principia/jargon.py
and docs/ROSETTA.md rows; (2) Lean declaration names split at CamelCase/dots; (3) high-PMI bigrams/trigrams over notes +
corpus titles/abstracts (count >= 5, PMI above a cutoff, stopword-free). At index time, append a compound token
(`stoppingtime`, `parityvector`) after each occurrence of a phrase (the parts stay, so recall is unchanged and the
compound adds precision); at query time, add the compound when the query contains the phrase and expand jargon to its
outside variants (OR group). Judge on tools/lit_eval.py halves; the risk is over-weighting frequent project phrases.

## Public snapshot (#282, 17 Dec): `principia/unified_export.py`

`./p lit index --export-public F` writes the public part of the index as one deterministic gzip JSONL (sorted by id,
sorted keys, gzip mtime 0) + `unified_public.manifest.json` (format, built_at, per-source counts and licences, sha256).
Record shape: the core fields above minus `local_only`, `provenance`, `alt_urls` (not stored in the index); `text` only
for sources in `TEXT_OK` (corpus abstracts, fc, oam, sc, aac); `extra` through a whitelist; notes keep `key_terms`.
Out: corpus statements, body chunks, Stacks statement text, note bodies, pubsync-private memos, emails (`scan()`).
Import adds a `from_snapshot` column (ALTER, no schema bump) and inserts the records with that flag; work records get
their text from the clone's own file, indexed as body chunks (FTS5 bm25 normalises by whole-row length, and most
snapshot rows are metadata only). `Builder.clear_source` deletes a source's snapshot records only for ids the local
source now has. Real data, 17 Dec: 104,281 records, 7.2 MB gz, export 14 s, import into an empty DB 10–14 s (146 MB).

## Ranking round 3 (17 Dec)

- Second candidate pool: every BM25 match among the high-quality papers (`HQ_SQL`: corpus, tier A, on topic,
  cited_by_others >= 1; ~280 records) joins the top-300 pool before reranking. Neutral on every tracked eval row; its
  visible effect is on broad queries (`Collatz conjecture`). Status pins kept (without them the crank group drops to 0).
- `prior`: `--json`, a `prior` eval scope, twins of corpus papers (ccc/oam rows in the same same_as group) count as the
  corpus paper, free text without claim markers is searched by sentence, claim searches use `PRIOR_QW` 2.5.
- `build_public.py` tiers use `credibility.claims_full_proof` and `venue_class` (papers.tsv tier = index tier on all
  2,740 papers) and export a `venue_flag` column; `credibility.title_notice` strips "RETRACTED ARTICLE:" / "Erratum to"
  before the weak title match and keeps `retracted` / `erratum` as signals (SIGNALS_VERSION s5).
- Not shipped: synonym expansion for the old names (Syracuse, Kakutani, Hasse, Ulam): the old-name eval queries already
  hit, and appending `3x+1 Collatz` helped one of the two tuning queries and hurt the other.

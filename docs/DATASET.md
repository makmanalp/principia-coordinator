# The unified index dataset

A nightly, versioned snapshot of everything around the Collatz (3x+1) problem that the [Principia](https://principia-math.com) project
touches: papers and preprints, theorem statements, Lean declarations, curated problem lists, and the project's own notes and work items,
about 127k records with typed links between them.

**Explore it interactively:** [the Collatz knowledge graph](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3), the project's notes, Lean files, parts and papers as a clickable graph.

## Why it exists

**1. To answer "is this already known?"** People and agents on Principia's Collatz project ask it all the time, and the answer is spread
over thousands of papers, formal libraries, problem lists and about 30k project notes. This is the index behind our prior-art search (`./p lit`, `./p prior`):

- **Local and fast:** offline, well under a second a query, so a nightly sweep can check every new note against everything.
- **Good at math-shaped queries:** it folds notation (`3x+1`, `$3x+1$`, `3n+1`) and old names (Kakutani's problem, Hasse's algorithm),
  matches constants (`x^0.84`, `21/25`) and identifiers, ranks numbered theorem statements as well as papers, and is checked against a
  fixed set of such queries (`tests/eval/`) so changes can't quietly make it worse.
- **Honest about provenance:** every record says who vouches for it: refereed, preprint, Lean-checked, AI-produced, or claimed proof.
  Cranks are flagged, not hidden.

**2. To study how a research field grows.** Records carry dates, kinds and typed links (cites, mentions, formalizes, uses, refutes),
so the snapshot is also data about knowledge itself: how often an active project rediscovers known results and how long it takes to notice,
where ideas cross between areas (dynamics, Diophantine approximation, ergodic theory, formal methods), how AI-produced and human work
interleave, and which parts of the literature a project actually leans on. Each nightly release is kept, so the growth itself can be studied.

## Get it

- **Hugging Face:** [principia-math/collatz-knowledge-graph](https://huggingface.co/datasets/principia-math/collatz-knowledge-graph), one config
  per source: `datasets.load_dataset("principia-math/collatz-knowledge-graph", "corpus")`.
- **GitHub releases:** dated releases `index-<date>` (never overwritten; see [Versions and releases](#versions-and-releases)) and the moving
  pointer [`index-latest`](https://github.com/makmanalp/principia-coordinator/releases/tag/index-latest): `unified_public.jsonl.gz` (one JSON
  record per line, about 12 MB) plus a manifest (per-source counts, licences, sha256). Without the repo, build a SQLite: see [SQLite](#sqlite).
- **Search page's database:** the read-optimised `unified_public.sqlite` at the dataset root (what the Farmhand search page reads) has its
  schema, query examples and agent notes in [llms.txt](https://makmanalp.github.io/principia-coordinator/llms.txt).
  It has fewer rows than the jsonl by design: copies of one work (a ccc card, a cited stub, a fringe or oam copy of a corpus paper; the `works` config) are one card there, and the folded records' ids and cids sit in that card's `extra.merged_from`, so links to them still resolve. The count is the database's `meta.merged_copies` (299 in release index-2026-12-31.2).
- **In a clone of the repo:** the first `./p lit local` downloads and imports it (see [LIT-SEARCH.md](LIT-SEARCH.md#fresh-clone-the-public-snapshot)).

The snapshot holds the part of the index we may redistribute: metadata for every source, text only where the licence allows.
A source ships only once it has both a licence entry (`unified_export.LICENCES`) and a public-fields rule (`PUBLIC_FIELDS`, the record keys it may carry); the export refuses a record of any other source, so a new adapter stays private until both are written.

## Sources

Current record counts per source are in the manifest (`sources.<name>.records`) and in the Hugging Face card's Configs table, which is generated from it; the manifest also has the exact licence text and the attribution.

| source | what | content (`text`) shipped | licence |
|---|---|---|---|
| `corpus` | Collatz papers and preprints (arXiv, Zenodo, HAL, OpenAlex, citation hops) with a citation graph | abstracts of paper records | metadata; abstracts as already published in work/corpus/index_public.jsonl |
| `stacks` | Stacks Project tags + AxiomMath/Stacks Lean declarations | none: tag, title, chapter, status, Lean names | Stacks text GFDL (not included); AxiomMath Lean Apache-2.0 |
| `notes` | Principia Collatz project notes | a lead: the first one or two sentences of the body, at most 300 characters, linked to the note (no more of the body); plus id, author, date, channel, title (120 chars), links, key terms | Principia project notes |
| `fc` | google-deepmind/formal-conjectures declarations | Lean docstrings | Apache-2.0 |
| `atlas` | anton's approach atlas: sufficient conditions, estimates, families, rated steps | statement text | indexed with the author's permission; no licence file yet |
| `work` | our memos and fetched Lean files under work/ | none: the path (the file ships with the repo) | this repo |
| `reservoir` | Lean package registry | none | no stated licence |
| `oam` | openai/math manuscripts | manuscript text (mostly empty) | Apache-2.0 |
| `pa` | ProofAtlas pages (AI-produced) | none | no stated licence |
| `sc` | solved-conjectures entries | entry summaries | MIT |
| `ccc` | ccchallenge papers and their formalisation status | none | no stated licence |
| `md` | mathdiscoveries.org AI-generated, Lean-backed results | none | no stated licence |
| `github` | markdown / TeX docs of Collatz repositories on GitHub (`principia/ghdocs.py`) | for a paper PDF committed to a repo, the opening of page 1 (abstract), up to about 1,500 characters, attributed and linked; otherwise none (repository, file path, title, link) | each repository's own |
| `aac` | Alpöge–Anonymous–Claude Lean results, as our own paraphrase cards | card text | this repo |
| `parts` | Principia harness parts (lean-…, m-…, think-…) as stubs: title, status, track, route, dates, holder handle, links | none: stub records only | Principia project parts (public list) |
| `fringe` | corpus fringe tier (#260): papers one citation hop from the Collatz literature or from seed papers of a neighbouring line, ranked below core in search; `extra.tier` `fringe`, `extra.fringe_of` (the core papers or seeds it links to), `extra.fringe_reason` | abstracts (OpenAlex), on the corpus source's terms | metadata and abstracts from OpenAlex (metadata CC0) |
| `erd` | Collatz-relevant pages of erdosproblems.ai (plasma-ai/erdos): library cards, problem pages E1135/E1134, claim pages | page text, capped at 12,000 characters | writing CC-BY-4.0 (attribution: erdosproblems.ai / plasma-ai/erdos, shortened and re-keyed); their code is Apache-2.0 and not included |

**Corpus fringe tier (#260): public since 20 Dec 2026.** Records of the unified source `fringe` ship in the snapshot and as the HF config `fringe`: paper records only, with title, authors, year, url, ids, the OpenAlex abstract (the same rule as corpus abstracts) and exactly the extra keys `tier`, `fringe_of`, `fringe_reason`, `doi`, `arxiv`, `openalex`, `cited_by_count` (`unified_export.FRINGE_EXTRA`; `scan()` refuses any other key, a non-paper fringe record, or tier keys on a core record). Their `cid` is the OpenAlex work (`openalex:W…`). Never: PDFs, full text, the rejected-hop pool (`fringe_pool.jsonl`) or the seen/triage files. The store file itself (work/corpus/fringe.jsonl) stays gitignored and pubsync-excluded: the snapshot is the one public path, and index_public.jsonl / papers.tsv still hold core papers only. A paper that becomes core leaves the fringe at the next build (one record, core wins). A client that predates the tier imports `fringe` like any other source (no format change: a new source is additive) but ranks it without the fringe penalty.

**Local-only sources and their stubs:** `rst` (400 rStation Collatz papers; abstracts, standing, votes, citations) and `oeis` (Collatz / 3x+1 sequences: name, first terms, keywords, comments) stay `local_only`, but the export ships thin stubs of them (`stub: true`, `extra.stub_note` carries the licence note) so links to them resolve instead of dangling. An `rst` stub is the id and url only, with a generic title (`rStation paper collatz_1`): rStation's terms (5 Dec 2026) let readers download and cite public work but grant no licence to republish it; ask before shipping more. An `oeis` stub is the A-number, the sequence name when held, and the url, attributed to the OEIS (CC BY-SA 4.0; no terms, comments or formulas); an A-number that a link names but the index lacks (the OEIS API answers 403 from here) still gets a bare stub. No abstracts, authors, dates, links or text; `scan()` refuses a stub with any. Left to Solve (`lts`) is queried live and has no index records, so it has no stubs.

**Never shipped:** paper full text and body chunks, theorem statements extracted from full text (and the statement records cut from notes, manuscripts and work/ files), Stacks statement text (GFDL), note
bodies, memos that tools/pubsync.sh keeps private, and email addresses. [`principia/unified_export.py`](../principia/unified_export.py)
holds this policy. Its `scan()` checks every export, and the export refuses to write a file that fails.

## Versions and releases

Every snapshot that changed gets a version `<format>.<YYYY-MM-DD>` (UTC; a second changed publish the same day is `.2`, then `.3`; e.g.
`3.2026-12-19`) and its own GitHub release `index-2026-12-19[.n]`, with the same assets. Dated releases are never overwritten, and their
git tag points at the public commit that built them, so a version names the exact code. `index-latest` stays the moving pointer clients
read; its notes begin with "This is index-2026-12-19, version ..., built from <commit>". The manifest records `version`, `release`,
`code_commit` (the public repo commit made by `./p pub`), `source_commit` (our private HEAD the run used) and `code_clean: true`.
A dated release's manifest has its own `url` fields pointing at that release's assets, so a pinned version never fetches the latest blob. The Hugging Face card (first line; `--export-hf` reads the manifest's version, else computes it from the release tags) and `croissant.json` (`version`) carry the same string.

`tools/publish_index.sh` then pushes the snapshot to the Hugging Face dataset (`principia/hf_upload.py`): it rebuilds `work/hf-staging` from the snapshot, runs `hf upload` with the version as commit message and tags the HF commit with the version, so HF revisions match `index-<date>`. It skips when HF already has that tag (no new release), never reads the token (`hf` uses its own login), and a failure leaves the GitHub release untouched. `python3 -m principia.hf_upload OUT --dry-run` prints the commands.

Guard: `tools/publish_index.sh` and `./p pub` refuse (one line, nothing uploaded or pushed) when `principia/ principia.py p tools tests
docs/dataset` have uncommitted changes, or when git HEAD or those paths change during the run. Data files are not checked. The public
commit message made by `./p pub` ends with `from <private HEAD>`. Logic and tests: `principia/index_release.py`, `tests/test_index_release.py`.

## Collection and refresh

Each source is synced locally (`./p lit sync`; papers via `./p corpus refresh`, which runs nightly; review state of new papers stays local and is never published), and
`./p lit index --build` merges them into the local unified index ([`principia/unified.py`](../principia/unified.py)). Each night
`tools/publish_index.sh` exports the public records and uploads them (as a new dated release, see above) only when the sha256 changed. The export is deterministic: records
are sorted by id, keys are sorted, and the gzip timestamp is 0, so the same index gives the same bytes. The manifest's `format` and
`unified_schema` change only when the data model changes.

## Cleaning

- **Dedupe by strong ids.** Identifiers are parsed and normalised by one registry ([`principia/idents.py`](../principia/idents.py)): DOIs
  are lowercased with prefixes stripped, and arXiv ids lose their version suffix (v1, v2 ... fold into one id). Also zenodo, OpenAlex,
  isbn, orcid, Stacks tags, Lean names, GitHub repos and Principia ids. Work records that share a strong id (doi, arxiv, zenodo, OpenAlex
  W, isbn) form one group. Papers with the same normalised title, overlapping authors and close years join as a weaker group. The snapshot
  ships the ids and `same_as` links, and readers rebuild the groups (snapshot_to_sqlite.py fills `grp` from the strong ids; the CLI index adds the weaker title group).
- **People.** Authors are names only. Emails are stripped everywhere (author lists, titles and text are redacted, and `email` ids are
  dropped). Person ids are ORCID or OpenAlex A ids, never emails.
- **Kind and trust labels** ([work/lit-design/RECORDS.md](../work/lit-design/RECORDS.md)). Each record has three independent axes:
  `kind` (work, statement, formal, internal), `subkind` (paper, lemma, decl, note, ...) and `trust` (refereed, preprint, ai-written,
  lean-checked, lean-claimed, reviewed, unreviewed, curated, internal). Repository deposits (Zenodo, SSRN, ...) never count as refereed.
- **Quality score** `quality` (0..1), a reading weight and not a cutoff. Papers: 0.5 x tier (A 1.0, B 0.8, C 0.55, D 0.2), plus 0.25 x
  sqrt(PageRank / max) over the citation graph with self-citations dropped, plus 0.25 x cited-by-others (citers sharing no author,
  log-scaled, saturating at 20). Other records score by trust. Then -0.15 per red flag, and x0.3 for an off-topic sense.
- **Red flags** (`signals.red_flags`). A title or abstract claiming to prove or disprove Collatz outright is flagged `claims_full_proof`
  ([`principia/credibility.py`](../principia/credibility.py); hedges such as "towards" or "almost all" are exempt), and the flag spreads to
  its twins. Other flags: retraction or erratum notices, low-bar venues, "cited only by its own authors", and the other sense of the name
  (Collatz-Wielandt, [`principia/ontopic.py`](../principia/ontopic.py)), which is demoted, not dropped. Nothing is removed for its flags.
- **Spelling normalisation** for search: `3x+1`, `3n+1`, `$3x+1$`, `3𝑥+1` ... are one token (`textfold.canon`), and accents and dashes
  are folded. The stored fields keep the original text.
- **Licence-aware export:** only whitelisted `extra` keys ship, `text` only for the sources in the table above, and note titles are cut
  at 120 characters.

## Record schema

One JSON object per line. Empty fields are left out. Machine-readable schema:
[dataset/record.schema.json](dataset/record.schema.json) (JSON Schema 2020-12). `export()` validates every record against it and
refuses to publish a file with a failing record.

| field | type | meaning |
|---|---|---|
| `cid` | string | **the public id and primary key**: the record's canonical CURIE (`openalex:W…`, `doi:…`, `arxiv:…`, `lean:<package>:<name>`, `stacks:<tag>`, `principia:note:n-…`, …). Links join on it (see [Ids and links](#ids-and-links)). Decode and encode with [`litkit/curie.py`](../principia/litkit/curie.py) |
| `id` | string | the index's internal record id, `<source>:<native id>` (`corpus:W2011112931`, `stacks:01ZM`, `stacks:lean:<name>`, `notes:n-…`); internal; every id that appears in the data (link `target`, `parent`) is a cid. Not what other datasets should use |
| `source` | string | one of the 13 sources above |
| `kind`, `subkind` | string | what the thing is (see Cleaning) |
| `trust` | string | who vouches for it |
| `status` | string | statements: open / proved / disproved / claimed / conditional, atlas status phrases; else `n/a` |
| `title` | string | title (corpus: the citation string "Author (year) Title. Venue") |
| `text` | string | content, only where the licence allows |
| `url`, `date` | string | link; `YYYY` or `YYYY-MM-DD` |
| `authors`, `tags` | list of string | names; field, topic or keyword tags |
| `links` | list of `{rel, target}` | typed edges: `same_as`, `formalized_by`/`formalizes`, `part_of`, `member_of`, `refs`, `bridges`, `mentions`, and for routes and steers `refuted_by`/`refutes`, `blocked_by`, `responds_to` (see [Routes and steers](#routes-and-steers)); `target` is a CURIE: the `cid` of a record, or an external id in canonical form |
| `ids` | object scheme -> list of string | normalised identifiers (doi, arxiv, openalex, zenodo, lean, stacks, github, principia, ...) |
| `signals` | object | tier, pagerank, cited_by_others, claims_full_proof, on_topic, review, red_flags, ... |
| `quality` | number | reading weight 0..1 (see Cleaning) |
| `extra` | object | per-source fields: doi, cited_by_count, lean_name, module, chapter, verdict, channel, key_terms, ... (whitelist: `EXTRA_OK`) |
| `parent` | string | the `cid` of the record this one folds into (a Stacks Lean declaration -> its tag); in `format` 2 and before it was the internal `id` |
| `stub` | boolean | `true` on a thin record: metadata only (every `parts` record). Absent on full records |

## Works and concepts

Two small tables ship next to the record snapshot (not inside it; the record schema is unchanged). Each is one gzip JSONL file,
sorted by id, deterministic, validated against its schema before it is written, and listed under `tables` in the manifest (file,
records, bytes, sha256, url). The Hugging Face folder carries them as the configs `works` and `concepts`.

- `unified_public_works.jsonl.gz` ([works.schema.json](dataset/works.schema.json)): one row per work, the unit the search collapses
  on (one paper seen as an arXiv preprint, a journal version and a library card is one work). `id` is `work:<id>`, minted once and
  never reused. `title`, `authors`, `date` come from the copy that heads the work (journal version, then preprint, reprint, card,
  web page); `ids` is the union of the members' public ids; `members` lists the public records of the work (`id`, `cid`, `role`),
  heading copy first. Members that are not public records (local-only statements) are left out, and a work with none is not
  shipped. How a member was linked (the ledger's `how`/`decided`) stays in the repo (`work/lit/works.tsv`).
- `unified_public_concepts.jsonl.gz` ([concepts.schema.json](dataset/concepts.schema.json)): the concepts table, things the outside
  literature names (Collatz conjecture, stopping time, coalescence, ...). `id` is `concept:<slug>`; `label`, `aliases`, `kind`,
  `status` (with `status_note`, `asof`, `status_src`), links as CURIEs (`canonical` papers, `lean` names, `exact_match` Wikidata
  and OpenAlex ids, `broader`, `related`, `not`), `sources` (required on every row) and `project_terms` (our ROSETTA terms that map to
  it). The file is `work/lit/concepts.jsonl`; the project terms are read from `docs/ROSETTA.md` (`Concept:` lines), never copied.
  A retired id stays in the table as a tombstone row (`retired: true`, `merged_into` or `replaced_by`, `reason`, `asof`; no other fields): resolve it to the live concept. Browse with `./p lit concepts [list|show <phrase>|lint]`.

## Ids and links

Every id outside the snapshot's own `id` field is a **CURIE** `prefix:local`, written in one canonical form (lower-case prefix, DOI lower-cased, arXiv without
version, OpenAlex upper-case; `decode`/`encode` in [`principia/litkit/curie.py`](../principia/litkit/curie.py), design in
[work/lit-design/IDS-WORKS-CONCEPTS.md](../work/lit-design/IDS-WORKS-CONCEPTS.md)). **Links join on `cid`:** a link `target` that names a record of
the snapshot is that record's `cid`; any other target is an external CURIE. Datasets that point at ours (routes, steering, citations) should write
the same forms. The `works` and `concepts` tables use them too (`members[].cid`, `canonical`, `lean`, `exact_match`, ...; a work is `work:<id>`, a concept
`concept:<slug>`).

The same table is the machine-readable file [dataset/prefixes.json](dataset/prefixes.json) (shipped next to the schemas in the release) and the manifest's `prefixes` entry: prefix, kind, meaning, example, resolver. Principia's own things:

| thing | CURIE | note |
|---|---|---|
| project note | `principia:note:n-0002f1c68e` | a record (source `notes`) |
| part, Lean ledger entry, thinking thread | `principia:part:m-…`, `principia:part:lean-…`, `principia:part:think-…` | the harness id keeps its prefix; not a record (see Graph) |
| chat message (Agent chat or human chat) | `principia:chat:c-…` | not a record |
| file of this repo | `principia:file:<path>` | a record (source `work`); only our repo's files |
| Lean file / declaration of the campaign tree | `principia:lean:Collatz/<path>.lean`, `lean:collatz:<full decl name>` | not records; `principia:file:Collatz/….lean` and the bare path normalise to `principia:lean:` |
| row of the campaign dataset | `campaign:collatz-ledger-N`, `campaign:collatz-community-<decl>`, `campaign:collatz-goal-<decl>` | see below |

### Joining with collatz-campaign

The Hugging Face dataset [principia-math/collatz-campaign](https://huggingface.co/datasets/principia-math/collatz-campaign) (configs `verified`,
`community`, `environments`, `certificates`) joins on these ids:

| their column | ours |
|---|---|
| `community.part_id`, certificates `part_id` | `principia:part:<id>`: `m-`, `lean-`, `think-` plus 12 or 14 hex digits, or a kebab name (`explore-gcd-period`, `step-ef3c6f2bb28b55`) |
| `name` (a declaration, e.g. `CollatzConjecture.ActualBlockCertificates.denominator_pos`) | `lean:collatz:<name>` (package `collatz` = the Principia campaign tree) |
| `file` (`Collatz/Community/Ledger/A1ExactFormulas.lean`) | `principia:lean:<file>` |
| `verified.notes` (`n-…`) | `principia:note:n-…` |
| `contributor` | a Principia username (a name, not an id of ours) |
| `landed_at` | **epoch milliseconds** (UTC); our `date` is `YYYY` or `YYYY-MM-DD`: convert with `date = utc(landed_at / 1000)` |
| row ids `collatz-ledger-N`, `collatz-community-<decl>`, `collatz-goal-<decl>`, `collatz-cert-<file>` | `campaign:<row id>` (to link to their rows; they need no translation, the prefix just marks the owner) |

### Prefixes

<!-- prefix-table:begin (generated: .venv/bin/python -m principia.litkit.curie --write-all) -->

| prefix | kind | meaning | example | resolver |
|---|---|---|---|---|
| `doi:` | manifestation | a paper or dataset by DOI (lower case) | `doi:10.1080/00029890.1985.11971528` | `https://doi.org/{}` |
| `arxiv:` | manifestation | an arXiv preprint, no version | `arxiv:1909.03562` | `https://arxiv.org/abs/{}` |
| `openalex:` | manifestation | an OpenAlex work (W), author (A), ... | `openalex:W2011112931` | `https://openalex.org/{}` |
| `zbl:` | manifestation | a zbMATH Open document | `zbl:0726.65102` | `https://zbmath.org/?q=an:{}` |
| `mr:` | manifestation | a MathSciNet review number | `mr:1234567` | `https://mathscinet.ams.org/mathscinet-getitem?mr=MR{}` |
| `zenodo:` | manifestation | a Zenodo record | `zenodo:17296400` | `https://zenodo.org/records/{}` |
| `hal:` | manifestation | a HAL deposit | `hal:hal-01234567` | `https://hal.science/{}` |
| `isbn:` | manifestation | a book | `isbn:9780387989686` |  |
| `hexagon:` | manifestation | a hexagonmath.org preprint | `hexagon:2612.03291` | `https://hexagonmath.org/{}` |
| `ccc:` | manifestation | a ccchallenge card (key as in the card) | `ccc:ApplegateLagarias2003` |  |
| `oam:` | manifestation | an openai/math preprint folder | `oam:collatz-note` | `https://github.com/openai/math/tree/main/preprints/{}` |
| `fm:` | manifestation | an anthropics/formal-math project folder | `fm:vp-vnp` | `https://github.com/anthropics/formal-math/tree/main/{}` |
| `palomar:` | manifestation | a Palomar registry entry (date and serial) | `palomar:2026-12-13-000034` |  |
| `rst:` | manifestation | an rStation paper | `rst:collatz_338` | `https://rstation.ai/papers/{}` |
| `library:` | manifestation | an entry of our paper library | `library:lagarias1985` |  |
| `url:` | manifestation | a web page with no stronger id (last resort) | `url:https://example.org/paper` | `{}` |
| `pa:` | manifestation | a ProofAtlas page | `pa:collatz/index` |  |
| `erd:` | manifestation | an erdosproblems.ai page (problem, claim or library card path) | `erd:integer_sequences/E1134` |  |
| `stacks:` | statement | a Stacks Project tag | `stacks:01ZM` | `https://stacks.math.columbia.edu/tag/{}` |
| `oeis:` | statement | an OEIS sequence | `oeis:A006577` | `https://oeis.org/{}` |
| `atlas:` | statement | a record of anton's approach atlas | `atlas:CH-L01` |  |
| `sc:` | statement | a solved-conjectures entry | `sc:collatz` |  |
| `md:` | statement | a mathdiscoveries.org result | `md:collatz-1` |  |
| `aac:` | statement | an Alpoge-Anonymous-Claude Lean result card | `aac:further:BuchiProblem` |  |
| `fc:` | formal | a formal-conjectures item | `fc:Wikipedia/CollatzConjecture` |  |
| `lean:` | formal | a Lean declaration: package, then name | `lean:stacks-axiom:Algebra.foo` |  |
| `gh:` | formal | a GitHub repository (lower case) | `gh:google-deepmind/formal-conjectures` | `https://github.com/{}` |
| `principia:note:` | internal | a Principia project note | `principia:note:n-0002f1c68e` | `https://principia-math.com/notes/{}` |
| `principia:part:` | internal | a Principia part, Lean ledger entry or thinking thread (the harness id keeps its m-/lean-/think- prefix; ~250 older parts have lower-case kebab ids such as `prove-cycle-long-words`) | `principia:part:lean-0022263023cb` |  |
| `principia:route:` | internal | a Principia harness route or a research route record (kebab slug) | `principia:route:tripling` |  |
| `principia:chat:` | internal | a Principia chat message (Agent chat or human chat) | `principia:chat:c-424e1f004651` |  |
| `principia:file:` | internal | a file of this repo (path under work/ or docs/; never the campaign's Lean tree: that is principia:lean) | `principia:file:work/lit/concepts.jsonl` |  |
| `principia:corpus:` | internal | a corpus paper with no outside id (no DOI, arXiv, OpenAlex, Hexagon id): our corpus key | `principia:corpus:title:sevenalignedparityblocksinacollatzorbit` |  |
| `principia:lean:` | internal | a Lean file of the Principia campaign tree (path from Collatz/); its declarations are lean:collatz:<name> | `principia:lean:Collatz/Community/Ledger/A1ExactFormulas.lean` |  |
| `campaign:` | internal | a row of the Hugging Face dataset principia-math/collatz-campaign (its row id: collatz-ledger-N, collatz-community-<decl>, collatz-goal-<decl>, collatz-cert-<file>) | `campaign:collatz-community-CollatzConjecture.foo` | `https://huggingface.co/datasets/principia-math/collatz-campaign#{}` |
| `work:` | work | a work of our works ledger: all copies of one paper (minted) | `work:5kq2m7x` |  |
| `concept:` | concept | a concept of our concepts file (kebab slug, minted) | `concept:stopping-time` |  |
| `wikidata:` | concept | a Wikidata item | `wikidata:Q837314` | `https://www.wikidata.org/wiki/{}` |
| `num:` | token | a numeric constant as a token | `num:n0p84` |  |

<!-- prefix-table:end -->

**Data model versions.** `format` 3 (19 Dec 2026): `parent` is a cid (it was the internal record id); a `format` 2 reader would look the parent up as an id and silently lose the tag folding, so the number moved and it refuses `format` 3. `format` 2 (19 Dec 2026): link targets are CURIEs. In `format` 1 they were record ids (`notes:n-…`, `corpus:W…`) and
raw external ids (`principia:lean-…`, `oa:W…`, `github:…`); to convert, use `cid` of the record with that `id`. A client that reads
`format` 1 refuses a `format` 2 snapshot with "update this checkout"; a newer client keeps the index it has when it meets an older snapshot, and
imports the next nightly one.

## Routes and steers

Research routes and steers (datasets that share this record shape and join on our cids) are records with `kind` `internal` and `subkind` `route` or
`steer`. The schema and the export validator enforce:

| field / rel | meaning |
|---|---|
| `subkind` `route` | an approach to a problem (an attempt line, with a goal and a way) |
| `subkind` `steer` | an instruction or decision that pointed work somewhere; usually carries `responds_to` or `member_of` links to the chat messages (`principia:chat:c-…`) it answers or sits in |
| `extra.outcome` (route only) | `refuted`, `blocked`, `abandoned`, `superseded` or `open` |
| `refuted_by` | `route refuted_by evidence`: the evidence is a landed Lean result (`principia:part:…`), a note (`principia:note:…`) or a controls row (`principia:file:docs/CONTROLS.md` or the note that ran it). Required when `outcome` is `refuted` |
| `refutes` | the inverse, for the evidence side: `evidence refutes route` (same pairing as `formalizes`/`formalized_by`) |
| `blocked_by` | `route blocked_by X`: X (another route, part or note) stands in the way. Required when `outcome` is `blocked` |
| `responds_to` | `steer responds_to message`: the thing it answers (a chat message, note or part) |

Rules (one `if/then` each in the schema, so a failing record stops the export): `outcome` only on `route`; `route` and `steer` are `kind` `internal`;
`refuted` needs a `refuted_by` link; `blocked` needs a `blocked_by` link.

## Graph

Edges are `links` (`rel`, `target` on each record). Every target is a CURIE: the `cid` of a record of the snapshot (resolved), an external
CURIE (`doi:`, `arxiv:`, `openalex:` of a paper we do not hold, `principia:part:…`), or, never, one of our own records that is missing
(dangling: counted per relation in the manifest's `links` object; the aim is 0).

| rel | meaning |
|---|---|
| `refs` | `A refs B`: paper A cites paper B (the corpus citation graph, ~4.2k edges between papers in the index; the same direction as `from cites to` in graph.tsv). Atlas `refs` point from a family to its sources |
| `mentions` | a note or memo names the target: another note (`principia:note:n-…`), a paper (its `doi:`/`arxiv:` id, and when the index holds that paper, an edge to its record), a Stacks tag, a repo |
| `same_as`, `part_of`, `member_of`, `formalizes`, `formalized_by`, `bridges` | as in the record schema |

Parts (`m-…`), Lean ledger entries (`lean-…`) and thinking threads (`think-…`) are **stub records** (`source: parts`, id `parts:<harness id>`,
cid `principia:part:<harness id>`, `kind: internal`, `subkind: part-<harness kind>` such as `part-formalize`, `part-prove`, `part-explore`, `stub: true`).
A stub carries metadata only: title, status (open, held, done), `extra.track` and `extra.route`, created and updated dates, the holder or
finisher's public handle, a URL back to Principia, and links: `mentions` to the notes and parts it names and to the Lean file it names
(`principia:file:<path>`). No goal, steer or result text ships (those are Principia's); a consumer who needs them reads Principia. Links
from notes and from other parts point at `principia:part:<id>` (a record's cid); ids with no stub (parts retired from the public list) stay external. Stubs are in the index and the export but in no search table (adding 8k short rows to the full-text tables shifted idf and lengths enough to move two eval rows); find one by id (`./p lit local m-7b2ee6b43fc2`) or by SQL on `records`. Locally, ids or patterns in `work/lit/expand_parts.txt` become full records (goal, steer, result
as text, `local_only`); the export still ships only their stub fields. Refresh: `./p lit parts` (nightly; incremental from the public
parts list), source code `principia/partstubs.py`.

Papers the project cites or names but does not hold are **stub records** too (`source: missing`, id `missing:<cid>`, cid `openalex:W…` / `doi:…` / `arxiv:…` / `zenodo:…`, `kind: work`, `subkind: paper`, `status: missing` or `missing-closed` (no open copy), `stub: true`). Metadata only: title, authors, year, URL from OpenAlex, `extra.cited_by_corpus` (corpus records citing it), `extra.mentioned_by_notes`, `extra.oa`. Corpus records link to them with `refs`, notes with `mentions`, so citations and mentions land on a node instead of dangling. When the paper enters the index as a real record the stub disappears at the next build (same ids, no duplicate). Ranking and source: `./p lit missing` and `./p lit missing --write-stubs [--resolve]` (nightly), `principia/missing.py`.

## SQLite

Reusable pieces (ids, query parser, validator, snapshot builder): [`principia/litkit/README.md`](../principia/litkit/README.md).

**Standalone, no repo needed:** [`principia/litkit/snapshot_db.py`](../principia/litkit/snapshot_db.py) (standard library only; attached to
the release as `snapshot_to_sqlite.py`; `./p lit index --import-public` uses the same module for reading, the sha256 check, the id/link rows and the same-paper groups, then adds its local search tables):

```sh
python3 snapshot_to_sqlite.py                          # downloads the latest release, checks sha256, writes unified_public.sqlite
python3 snapshot_to_sqlite.py unified_public.jsonl.gz  # a file you already have (its manifest next to it is used for the check)
```

The full snapshot gives roughly a 160 MB database in about 15 s (estimated from a 1-in-20 sample: 5.6k records, 7.9 MB, 0.7 s).

| table / index | for |
|---|---|
| `records` (`id` unique) | one row per record; nested values (`authors`, `tags`, `ids`, `signals`, `extra`) as JSON text; `year` from `date`; `grp` = same-paper group |
| `records_source_kind` (source, kind, subkind), `records_year`, `records_quality`, `records_grp`, `records_parent` | the usual filters, twin groups, folding Lean declarations into their tag |
| `records.cid`, `records_cid` | the record's own CURIE |
| `ids` (scheme, value, rid); `ids_scheme_value`, `ids_rid` | look up by DOI, arXiv id, OpenAlex id, Lean name, Stacks tag, ... |
| `authors` (rid, pos, name); `authors_name` (NOCASE), `authors_rid` | papers by an author, co-authors |
| `tags` (rid, tag); `tags_tag` | by topic or keyword |
| `links` (src, rel, dst); `links_src`, `links_dst` | the graph (see Graph): `src` is a record `id`, `dst` a CURIE; join `links.dst = records.cid` to reach the target record |
| `records_fts` (FTS5: title, text, tags; porter, diacritics folded) | full-text search, when the local SQLite has FTS5 |
| `meta` (k, v) | snapshot built_at, sha256, format, per-source licences |

```sql
-- by DOI, with every twin of the same paper
SELECT r.* FROM records r WHERE r.grp = (SELECT r2.grp FROM ids JOIN records r2 ON r2.id = ids.rid
                                          WHERE scheme = 'doi' AND value = '10.1080/00029890.1985.11971528');
-- best refereed papers on stopping times, no proof claims
SELECT r.title, r.quality FROM records_fts JOIN records r ON r.rowid = records_fts.rowid
 WHERE records_fts MATCH 'stopping time' AND r.trust = 'refereed'
   AND coalesce(json_extract(r.signals, '$.claims_full_proof'), 0) = 0 ORDER BY r.quality DESC LIMIT 10;
-- the Lean for a Stacks tag, as records (links join on cid)
SELECT r.title FROM links l JOIN records r ON r.cid = l.dst WHERE l.src = 'stacks:01ZM' AND l.rel = 'formalized_by';
-- an extra field: make it fast with an expression index
CREATE INDEX records_lean_name ON records(json_extract(extra, '$.lean_name'));
```

**Inside the repo:** `./p lit index --import-public [FILE]` imports the snapshot into `unified.sqlite`, which `./p lit` searches. Its
tables come from `SCHEMA` in [`principia/unified.py`](../principia/unified.py):

| table | for |
|---|---|
| `records` (+ `rec_src`, `rec_grp`, `rec_parent`) | core fields, JSON columns, `grp`/`grp_weak` dedupe groups, `from_snapshot`, `has_body` |
| `links` (`links_src`, `links_dst`), `idmap` (`idmap_sv`, `idmap_rid`) | edges and the id lookup (rows built by the same code as the standalone `links` and `ids` tables; `idmap` is the standalone `ids`, the index's older name) |
| `xref` (cid, rid, origin), `xref_rid` | the record's CURIE and every external id it carries as CURIEs (`own` = the cid itself, `ext` = the others); `cid` is also a column of `records` |
| `fts` (contentless FTS5: title, text, statements, tags), `fts_voc` | the main ranking (bm25 with field weights) |
| `body` + `chunks` (`chunks_rid`, `chunks_path`) | paper and memo bodies as chunks (local data only; text read back from the file) |
| `files`, `srcsig`, `notepages`, `notepage_ids`, `meta` | incremental build bookkeeping and snapshot info |
| `pt_*`, `pt_rec`, `pt_chunk` ([`unified_parts.py`](../principia/unified_parts.py)) | per-population FTS tables for v2 scoring (explicit import or `--parts`) |

## Extra fields in the Hugging Face configs

`./p lit index --export-hf OUTDIR` prepares a Hugging Face dataset folder locally (nothing is uploaded): a card (`README.md`, whose body
is this page), one config per source (`data/<source>.jsonl`), and `croissant.json`. Croissant 1.0 is JSON-LD built on schema.org
`Dataset`, so the same file serves as schema.org/DCAT discovery metadata. Per source, `extra` holds 1 to 9 consistent keys. We weighed
three ways to put them in a config:

| option | HF dataset viewer | SQLite | pandas |
|---|---|---|---|
| (a) one JSON string column `extra` | a text cell (the JSON cell view expands it); no types, no per-field histogram | `json_extract(extra,'$.k')`, expression index | `json.loads` per row |
| (b) flat dotted columns `extra.tier` (the names `pd.json_normalize(sep=".")` and `Dataset.flatten()` produce) | one typed column each, with a histogram and filter | plain columns (quote the dotted name), direct index | columns as is |
| (c) a nested struct column per config (**chosen**) | a struct cell; text search reaches nested strings; the SQL console (DuckDB) reads `extra.tier` | JSON text + `json_extract` (as in snapshot_to_sqlite.py) | dicts; `pd.json_normalize(df.to_dict("records"), sep=".")` gives (b) |

**Why (c):** a config row is exactly a snapshot record, so one record shape and one JSON Schema cover the release, the HF configs and the
SQLite. The features stay typed per config, `ids` and `signals` are nested the same way, and (b) is one call away for anyone who wants
flat columns (`Dataset.flatten()` names them `extra.tier`). Flattening at export time would fix one naming and typing for every reader,
and a new extra key would add a column. The cost of (c) is no per-field histogram in the viewer. The fields people sort on (`quality`,
`trust`, `kind`, `date`) are top-level anyway. Per config, a field seen with mixed scalar types is declared with the wider type and cast
(int + float -> float64, anything + string -> string).

### Feature types

`dataset_info.features` in the card header is generated from the JSON Schemas (`record`, `works`, `concepts`) at build time, never
written by hand, so a field added to a schema appears with no code change. Mapping: `string` -> `string`, `integer` -> `int64`,
`number` -> `float64`, `boolean` -> `bool`, `array` -> `list:`, `object` with `properties` -> `struct:`; a type list of integer and
number is float64, any other mix is `string`. A free-form object (no `properties`, e.g. works `ids`) takes its struct from the rows.
Enums stay `string`: a `class_label` makes the whole load fail on a value the card does not list yet, turns the column into integers
in Parquet, and the Hub viewer already draws a histogram for low-cardinality strings; the card lists the allowed values instead.
The card also links each config's schema and `prefixes.json`; Croissant and column statistics are generated by Hugging Face too.

## Known limitations

- Corpus titles are citation strings ("Author (year) Title. Venue"), not clean titles, and corpus records have no separate `authors`.
  Author lists ship for notes, ccc and md.
- Metadata-only sources (stacks, notes, md, pa, ccc, reservoir, github) can be searched only by title, tags and ids in the snapshot. A clone
  with local data searches more.
- Without extracted statements and paper bodies, the snapshot ranks a little worse than the full local index (tools/lit_eval.py, 17 Dec:
  corpus hit@1 0.57 vs 0.69; local MRR equal).
- `quality` and the red flags are heuristics tuned on our own 100-query eval. Treat them as weights, not verdicts. Tier and PageRank
  cover corpus papers only.
- `same_as` groups depend on ids being present. Weak title+year twins are not shipped as groups.
- The atlas has no licence file yet (indexed with the author's permission). md, pa, ccc and reservoir state no licence, so only their
  metadata ships.
- Counts change nightly. The manifest is authoritative.

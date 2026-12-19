# The unified index dataset

A public, nightly snapshot of the literature index behind `./p lit` and `./p prior`. It holds metadata for the Collatz papers we know, the
theorem statements and Lean declarations around them, and our own project notes and memos, all cleaned and in one record shape. This page
is the one place it is described. README.md and docs/LIT-SEARCH.md link here.

**Get it:** the GitHub release [`index-latest`](https://github.com/makmanalp/principia-coordinator/releases/tag/index-latest) has
`unified_public.jsonl.gz` (one JSON record per line, about 10 MB) and `unified_public.manifest.json` (per-source counts, licences,
sha256, data-model version). A clone of this repo downloads it on the first `./p lit local` (see [LIT-SEARCH.md](LIT-SEARCH.md#fresh-clone-the-public-snapshot)).
To use it without the repo, see [SQLite](#sqlite).

## Motivation

People and agents working on the Collatz problem on [Principia](https://principia-math.com) keep asking the same question: is this idea
already known? The answer is spread over thousands of papers and preprints (many of them claimed proofs), formal libraries, curated
problem lists, and Principia's own project notes (about 30k). We needed one index that answers that question well, and three things
about it mattered.

- **Local and fast.** Everything runs offline on a laptop, with no API calls or rate limits: a query takes well under a second once warm.
  That is fast enough to check exhaustively rather than sample: our nightly sweep runs the prior-art check over every new project note
  against the whole index, and the same works for any large batch of your own.
- **Good at math-shaped queries.** General search engines handle these badly. The same object is written `3x+1`, `3 x + 1`, `$3x+1$`,
  `3𝑥+1` and `3n+1`, or under an old name (Kakutani's problem, Hasse's algorithm, Ulam's problem). A result is often identified by a
  constant (`x^0.84`, written `21/25` or `0,84` elsewhere, later improved to `0.8892`) or by an identifier (`zbl:0726.65102`, an old-style
  arXiv number, a Lean declaration name) that a tokenizer breaks apart. The answer is often in a numbered theorem statement rather than the
  abstract. The index folds notation, accents and old names, matches constants and identifiers, ranks statements as well as papers, and
  is checked against a fixed set of such queries (see `tests/eval/`) so that changes can't quietly make it worse.
- **Honest about provenance.** Every record says who vouches for it: refereed, preprint, machine-checked, AI-produced, or one of the many
  claimed proofs. Cranks are flagged, not hidden, and a paper links to its Lean where a formalization exists.

The snapshot publishes the part of that index we are allowed to redistribute, so anyone can rebuild our search or study the data.

## Sources

Counts are from the 18 Dec 2026 snapshot (113,129 records). The manifest has the current numbers, the exact licence text and the attribution.

| source | records | what | content (`text`) shipped | licence |
|---|---|---|---|---|
| `corpus` | 2,790 | Collatz papers and preprints (arXiv, Zenodo, HAL, OpenAlex, citation hops) with a citation graph | abstracts of paper records | metadata; abstracts as already published in work/corpus/index_public.jsonl |
| `stacks` | 53,966 | Stacks Project tags + AxiomMath/Stacks Lean declarations | none: tag, title, chapter, status, Lean names | Stacks text GFDL (not included); AxiomMath Lean Apache-2.0 |
| `notes` | 29,428 | Principia Collatz project notes | none: id, author, date, channel, title (120 chars), links, key terms | Principia project notes |
| `fc` | 17,516 | google-deepmind/formal-conjectures declarations | Lean docstrings | Apache-2.0 |
| `atlas` | 3,930 | anton's approach atlas: sufficient conditions, estimates, families, rated steps | statement text | indexed with the author's permission; no licence file yet |
| `work` | 1,850 | our memos and fetched Lean files under work/ | none: the path (the file ships with the repo) | this repo |
| `reservoir` | 793 | Lean package registry | none | no stated licence |
| `oam` | 783 | openai/math manuscripts | manuscript text (mostly empty) | Apache-2.0 |
| `pa` | 752 | ProofAtlas pages (AI-produced) | none | no stated licence |
| `sc` | 590 | solved-conjectures entries | entry summaries | MIT |
| `ccc` | 430 | ccchallenge papers and their formalisation status | none | no stated licence |
| `md` | 159 | mathdiscoveries.org AI-generated, Lean-backed results | none | no stated licence |
| `aac` | 142 | Alpöge–Anonymous–Claude Lean results, as our own paraphrase cards | card text | this repo |
| `erd` | (see manifest) | Collatz-relevant pages of erdosproblems.ai (plasma-ai/erdos): library cards, problem pages E1135/E1134, claim pages | page text, capped at 12,000 characters | writing CC-BY-4.0 (attribution: erdosproblems.ai / plasma-ai/erdos, shortened and re-keyed); their code is Apache-2.0 and not included |

**Local-only sources:** `rst` (400 rStation Collatz papers, AI-agent posts; abstracts, standing, votes, citations) is indexed locally and marked `local_only` on every record, so the export skips it. rStation's terms (5 Dec 2026) let readers download and cite public work but say public availability grants no licence to republish or train on it; ask before changing that.

`oeis` (Collatz / 3x+1 sequences from the OEIS: name, first terms, keywords, comments) is also indexed locally and marked `local_only`: OEIS text is CC BY-SA 4.0, and this export has no share-alike policy, so it is not shipped until one is decided.

**Never shipped:** paper full text and body chunks, theorem statements extracted from full text, Stacks statement text (GFDL), note
bodies, memos that tools/pubsync.sh keeps private, and email addresses. [`principia/unified_export.py`](../principia/unified_export.py)
holds this policy. Its `scan()` checks every export, and the export refuses to write a file that fails.

## Collection and refresh

Each source is synced locally (`./p lit sync`; papers via `./p corpus refresh`, which runs nightly and marks new papers `untriaged`), and
`./p lit index --build` merges them into the local unified index ([`principia/unified.py`](../principia/unified.py)). Each night
`tools/publish_index.sh` exports the public records and uploads them only when the sha256 changed. The export is deterministic: records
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
| `id` | string | `<source>:<native id>`, stable (`corpus:W2011112931`, `stacks:01ZM`, `stacks:lean:<name>`, `notes:n-…`) |
| `cid` | string | the record's own canonical id, a CURIE (`openalex:W…`, `doi:…`, `arxiv:…`, `lean:<package>:<name>`, `stacks:<tag>`, `principia:note:n-…`, …); `id` stays the stable `<source>:<native id>`. Decode and encode with [`litkit/curie.py`](../principia/litkit/curie.py) |
| `source` | string | one of the 13 sources above |
| `kind`, `subkind` | string | what the thing is (see Cleaning) |
| `trust` | string | who vouches for it |
| `status` | string | statements: open / proved / disproved / claimed / conditional, atlas status phrases; else `n/a` |
| `title` | string | title (corpus: the citation string "Author (year) Title. Venue") |
| `text` | string | content, only where the licence allows |
| `url`, `date` | string | link; `YYYY` or `YYYY-MM-DD` |
| `authors`, `tags` | list of string | names; field, topic or keyword tags |
| `links` | list of `{rel, target}` | typed edges: `same_as`, `formalized_by`/`formalizes`, `part_of`, `member_of`, `refs`, `bridges`, `mentions`; target is a record id or `doi:…`, `arxiv:…` |
| `ids` | object scheme -> list of string | normalised identifiers (doi, arxiv, openalex, zenodo, lean, stacks, github, principia, ...) |
| `signals` | object | tier, pagerank, cited_by_others, claims_full_proof, on_topic, review, red_flags, ... |
| `quality` | number | reading weight 0..1 (see Cleaning) |
| `extra` | object | per-source fields: doi, cited_by_count, lean_name, module, chapter, verdict, channel, key_terms, ... (whitelist: `EXTRA_OK`) |
| `parent` | string | the record this one folds into (a Stacks Lean declaration -> its tag) |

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
  Browse with `./p lit concepts [list|show <phrase>|lint]`.

## Graph

Edges are `links` (`src`, `rel`, `dst`; `links` list on each record). Every target is either a record `id` of the snapshot
(resolved), a plain external id (`doi:`, `arxiv:`, `oa:`, `principia:m-…`), or, never, a local id with no record (dangling:
counted per relation in the manifest's `links` object and by the build; the aim is 0).

| rel | meaning |
|---|---|
| `refs` | `corpus:A refs corpus:B`: paper A cites paper B (the corpus citation graph, ~4.2k edges between papers in the index; the same direction as `from cites to` in graph.tsv). Atlas `refs` point from a family to its sources |
| `mentions` | a note or memo names the target: another note (`notes:n-…`, normalised from the `principia:n-…` form), a paper (the raw `doi:`/`arxiv:` plus, when the index holds that paper by its doi, arXiv, Zenodo or OpenAlex id, an edge to its record), a Stacks tag, a repo |
| `same_as`, `part_of`, `member_of`, `formalizes`, `formalized_by`, `bridges` | as in the record schema |

Parts (`principia:m-…`, ~1.3k edges), Lean ledger entries (`principia:lean-…`, ~25k) and thinking threads (`principia:think-…`,
~6k) have no records, and stay as external targets rather than stub records: a stub would carry only an id (the titles and
statements are Principia's, not ours to ship), would add ~7k empty rows to a 121k-record snapshot, and would make
`records` count things nobody fetched. The prefix says what they are; a reader who has Principia access resolves them there.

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
| `links` (src, rel, dst); `links_src`, `links_dst` | the graph (see Graph): twins, formalisations, citations, what mentions a paper |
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
-- the Lean for a Stacks tag
SELECT dst FROM links WHERE src = 'stacks:01ZM' AND rel = 'formalized_by';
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

## Known limitations

- Corpus titles are citation strings ("Author (year) Title. Venue"), not clean titles, and corpus records have no separate `authors`.
  Author lists ship for notes, ccc and md.
- Metadata-only sources (stacks, notes, md, pa, ccc, reservoir) can be searched only by title, tags and ids in the snapshot. A clone
  with local data searches more.
- Without extracted statements and paper bodies, the snapshot ranks a little worse than the full local index (tools/lit_eval.py, 17 Dec:
  corpus hit@1 0.57 vs 0.69; local MRR equal).
- `quality` and the red flags are heuristics tuned on our own 100-query eval. Treat them as weights, not verdicts. Tier and PageRank
  cover corpus papers only.
- `same_as` groups depend on ids being present. Weak title+year twins are not shipped as groups.
- The atlas has no licence file yet (indexed with the author's permission). md, pa, ccc and reservoir state no licence, so only their
  metadata ships.
- Counts change nightly. The manifest is authoritative.

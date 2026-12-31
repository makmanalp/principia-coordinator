# Literature search

Appendix to `WORKER.md` §6, for literature runs. Literature reviews end with a short list of
"X → how it could attack the open link" seeds for the next worker.

Worked examples with real output: [LIT-SHOWCASE.md](LIT-SHOWCASE.md).

## Where to look, in order

0. Start with `./p lit corpus "<q>"` (local prior-art index, below), then `./p lit all "<q>"`: it shows our own corpus (LOCAL: library, work/ memos, fetched Lean and notes, the formal-conjectures and openai/math snapshots) and earlier results (CACHE) before any API, then the core remote sources. Then go targeted with the "which source for what" table below (`lit <source>`), and only then read in depth.
1. Shared library: `work/library/INDEX.md`. Each paper has a folder with text.txt (grep
   it, read in parts) and summary.md. If you read a paper there, improve its summary.md (exact statements
   with theorem numbers, what you read, "X → open link" seeds) instead of rewriting it from scratch.
   PDFs: since 15 Dec most library folders keep only text.txt + summary.md (742 PDFs dropped to save disk; list with ids in work/library/PDFS_DROPPED.tsv). If the text isn't enough (formula or table mangled, superscripts lost), refetch the PDF from its id (arXiv key -> arxiv.org/pdf/<id>; DOI; OpenAlex W-id -> api.openalex.org/works/<id> best_oa_location) into your scratch folder, and say so in your report's NOTE.
   Search local text with ripgrep: `rg -n -i '<pattern>' work/library/*/text.txt` (same for fetched Lean
   files); it's fast, prefer it to grep.
2. Local notes: `work/lit-rag-3.md`, the earlier lit notes (n-2d7e267995, n-c7e997aefe, n-ec539cc1a2), and
   `./p pj find <n-id>`. Don't redo a search that's already written up.
3. Lagarias's annotated Collatz bibliographies are the best index: arXiv math/0309224 (1963–1999) and
   math/0608208 (2000–2009). Search them for a keyword before going wider.
4. Web: the WebSearch tool (the agent's own web search, not a `./p lit` source) in "standard" mode first; "extended" only for niche or very recent items (e.g. 2025–26
   preprints). Send several queries in one turn: one concept per query, 3–6 words (`Collatz stopping time density`,
   `3x+1 cycle length lower bound`), not one long query that lists every idea; long mixed queries return a blur of
   generic pages. Briefs that list ideas in a parenthesis are a menu of separate searches, not one query.
5. Raw APIs (`./p lit` wraps them, see "Search sources" below); the raw endpoints, if you need them
   (send a generic User-Agent, never the user's details):
   - arXiv: `http://export.arxiv.org/api/query?search_query=all:collatz+AND+all:<term>&max_results=20`;
     PDFs at `https://arxiv.org/pdf/<id>`.
   - Semantic Scholar:
     `https://api.semanticscholar.org/graph/v1/paper/search?query=<q>&fields=title,year,externalIds,openAccessPdf`;
     citing papers via `/paper/<id>/citations`.
   - zbMATH Open: `https://api.zbmath.org/v1/document/_search?search_string=<q>`.
   - OEIS: `https://oeis.org/search?q=<terms>&fmt=json`, for integer sequences.

Google Scholar, ResearchGate and Academia block scripts; don't scrape them. For a paywalled or unreachable
paper, put the exact citation in your report's NOTE line: the user can download it, and the coordinator
will pass on the path.

## Graph neighbours: `--expand` and `lit leans-on`

`principia/graphwalk.py` loads the entity graph from the unified index (read-only, ~1 s, cached per process): nodes keyed by
`records.cid`, edges from `links` (cites, note->paper, note->note, memo links; link targets that are not records become bare
nodes) and runs personalized PageRank (random walk with restart, 0.2). `./p lit local|all <q> --expand` and `./p prior ... --expand`
(default off, main list byte-identical) add a `related` list: neighbours of the top hits that are not in the list, ranked by walk
mass, each nested "via #k, <edge>" with a snippet (query passage, else the citing sentence, else the lead); a neighbour that is
itself a main hit becomes a "linked to #k" note; `--json` gives each hit `related` and a flat `related` with `mass`.
A neighbour whose title is a listed hit's (another source's copy of the work) is dropped; neighbours never reorder or displace the main list.
**Measured, 19 Dec (#352 step 2): no graph signal in the main ranking.** Walk mass from the top 3/5 hits, or direct links to them, added to the
score of the 30 local hits (weights .02-.2 of the top score; 96 `local` rows): baseline MRR .895 (84 hit@1); every variant lower (.874-.885),
0-3 rows improved, 2-5 regressed. `--expand` neighbours rescued no missed row in local, topical, oldname (the 5 rows ask `lit local`) or
prior-notes. So the graph stays a separate list (`--expand`), not a ranking feature, and no flag exists for it.
`./p lit leans-on [--n 30] [--author mali|--all-notes] [--json]`: papers the project's notes lean on (walk seeded at the notes).

## Search hygiene

- **Deadline.** `lit all` stops waiting after 60 s (`--slow` 240 s, `--deadline SECONDS`): unfinished sources are skipped as `timeout`, and stderr gets a one-line `lit all: N sources, M answered, ...` summary (`summary` in `--json`).
- **Topic first.** Your first round of queries names the object and the question (objects, maps, authors you found in results), not a mechanism or a conclusion. Run it before reading our notes and memos on the topic: `./p lit all "<q>" --no-notes`.
- **Pair every claim query.** When you search for a statement you believe ("X is equivalent to Y", "X is impossible"), also search for its opposite or its failure ("counterexample to X", "X fails", the weaker and stronger variants) and report both result counts.
- **No guessed figures.** Put a number in a query only if you can cite where it came from; say so in the memo.
- **Lists in a brief are leads.** At least a third of your queries should come from what earlier results showed you (authors, cited works, terms), not from the brief.
- **Report the search.** End the memo with a "Queries" table: query, source, hits, and whether it was topic, lead-from-results, or claim/opposite. "Searched and found nothing" is a result; list those queries too.
- Every `./p lit` query is logged to `log/lit_queries.jsonl` (set `PRINCIPIA_WORKER=<name>` to tag yours); the coordinator can audit a run with `./p lit audit --agent <id> --brief <file>`.

## Deep or exploratory searches: snowball, then cull

For an involved question (is this known under another name? what is the prior art for a whole direction?), keyword search alone keeps missing things: the papers that matter often use other words. Lesson from 13–15 Dec: our misses (Petojević–Tamura, Leen, Redero, Gu) were all one citation hop from a lead we already had. So:

1. **Seed.** Gather the first leads with keyword search (corpus, `./p lit all`) plus deep research when the brief allows. Keep a list: id, why it's a lead.
2. **Hop.** For the best 5–10 seeds, follow citations both ways: `./p lit refs <id>` (what it cites) and `./p lit cites <id> --sort date` (who cites it, newest first). One hop is the default; a second hop only from papers that turned out central. Prefer 2025–26 papers and anything whose title or abstract names our object in other words (check docs/ROSETTA.md for the outside terms).
3. **Cull.** Read titles and abstracts; keep what plausibly states our result or a special case of it; drop the rest with a one-word reason. Then read the survivors' exact statements (local text, or refetch the PDF).
4. **Record.** Put the seed → hop → kept chain in the memo's Queries table (kind `hop`), and add strong new papers to the corpus/library so the next run starts from them.

**Names.** *Prior-art check*: one claim, is it known? *Lit map*: a whole body of work (a person's line, a direction), each main idea → closest known source with a Same / Special case / Cousin / New? verdict, as a table. Both use the steps above.

**Author hop (corpus upkeep).** The other snowball axis: authors who keep turning up (Leen, Lagarias, Monks, Tao, El Jaouhari, Petojević–Tamura, …) → fetch everything on-topic they published, recent first. Ranked list and counts: work/corpus/AUTHORS.md. Before concluding "no match", check those authors' recent work.

Quick novelty checks (one claim, one search) don't need this; use it when the brief says exploratory, survey or prior art, or when the first pass finds near misses.

## Prior-art scan (beta): `./p prior`

`./p prior "<claim>"` (or `./p prior n-<note id>`) is a **one-shot starting point**, not a prior-art search. It is
mechanical (no agent, no judgement): it splits the text into claim sentences and constants, matches them against the
numbered statements, abstracts and titles of the corpus papers, and lists project notes that share terms, constants or
phrases (a note id: earlier notes by other authors only; free text: notes by anyone). Use it first, then search by hand.
Free text with no claim marker (no number, no "theorem"/"we prove") is searched sentence by sentence. Paper rows weigh
quality more than `lit local` does (`PRIOR_QW` 2.5 vs 0.6: "is this known?" favours vouched work). `--json` prints
`{claims, constants, hits, notes}` (hits carry `red_flags`). Claim searches run in two lanes (#316): literature (corpus papers and their
twins) and project (atlas, fc, stacks), each with its own top slots, so the project's own statements, written in a note's
vocabulary, cannot crowd the papers out. `--lit-only` drops the project lane and ranks papers with the sweep's weights
(`corpus.LIT_LANE`: quality weight 1.0, top 6 per claim, weight cap 20); the sweep always does (`--with-project` undoes it).

- **What it is good at:** a constant a paper prints in its abstract or extracted statements (`x^0.84` ~ Krasikov–Lagarias
  2003), a distinctive phrase, an earlier project note that already said the same thing (it would have caught all four
  uncited repeats listed in n-53fc48ca0e). A constant only in a paper we hold no text for is not found (0.9659066 of
  Lagarias 1985 Thm D, Eliahou's 17087915: titles only).
- **What it misses:** a result stated in other words or another field's vocabulary; papers whose full text we don't
  have (statements come from a regex over open-access full text, about two thirds of the full-text papers; headings
  `THEOREM 1.1`, `COROLLARY 13.` and `Teorema`/`Lemme`/`Satz` are read, but a short note with no numbered statements has none); on a public clone it
  sees titles and abstracts only (statements and note bodies stay local). Its paper ranking can still put weak
  preprints that literally match above the canonical answer. A claim phrased without the words "3x+1"/"Collatz" (the bare
  cycle equation "2^k - 3^m divides N = sum of 3^(m-1-i) 2^(a_i)") matches generic lemmas of other fields: say what map it is about.
- **So:** read every hit before citing it, and treat no hit as no evidence. A real check continues with
  `./p lit local` (the whole index, with filters), `./p lit all` (live sources), and for anything exploratory the
  snowball below. A novelty claim needs web sources too.
- **Rediscovery rate** (`./p prior rediscovery [--weeks N] [--json]`, principia/rediscovery.py, backlog #379 step 1; offline): weekly, how
  many of the notes the sweeps covered have confirmed prior art (hand verdicts `same`/`special` in `log/prior_sweep_judged.jsonl`, plus
  the pairs of the hand-read list n-53fc48ca0e), median lag in days (a paper only has a year, so its lag shows only when the year is before
  the note's), % cited (the note links the source in the unified index), % ranked top-5 (lit: the judged paper was the sweep's best or second
  paper; internal: best or earliest-five note), and a why-missed code per item: `cited`, `not_indexed`, `nobody_searched` (ranked, not cited),
  `vocab_gap` (term overlap < 0.12: ROSETTA candidate), `buried` (source note linked from <= 2 notes), `unranked`. Weeks with < 50 swept notes or
  < 50% of that week's notes are marked THIN. Items without a verdict are not counted (no LLM labels); `related`/`false` are listed as left out.
  Writes `work/corpus/rediscovery.tsv` (ids, dates, ranks, codes; no bodies). Lean landings are not covered yet.
  Step 2 (#379): **labels**: `./p prior rediscovery queue [--origin lit|internal|digest] [--unsure]` lists candidates nobody decided yet (unjudged
  lit candidates, uncited internal pairs with score >= 25, the nightly digest's notes); `./p prior rediscovery label <note> <paper link|earlier note>
  confirmed|not|unsure --who NAME --why "..."` appends to `log/prior_labels.jsonl` (latest line wins; a label overrides a hand verdict; nothing is
  confirmed automatically). **First seen** (principia/first_seen.py): the day a paper entered our index = earliest of `work/corpus/added.tsv` and the first
  git commit that mentions its DOI/arXiv/zenodo id in INDEX.jsonl, papers.tsv or work/library/INDEX.md; a source first seen after the note is
  `not_indexed` ("could not have been found then"). Git history of INDEX.jsonl starts 2 Dec, so older papers show a lower bound.
  `./p prior rediscovery actions` prints short tooling actions per why-missed code (sources to add, ROSETTA candidates with the source's terms the note
  lacks, eval rows). The nightly refresh has a soft step `rediscovery` (rewrites rediscovery.tsv, reports the weekly line; the line joins the summary on Mondays).
- The nightly sweep (`./p prior --sweep`, docs/PRIOR-SWEEP.md) runs it over every new project note and posts likely
  overlaps for a person or agent to read.

`prior` ends with a `coverage:` line (offline index only; live sources are not searched).

## Local corpus first

`./p lit corpus "<q>" [--n N] [--brief|--long|--fulltext]` ranks the local prior-art index (`work/corpus/INDEX.jsonl`: abstracts, numbered statements, constants; full text in `work/library/*/text.txt`). It is a local cache: no rate limit, no network, no cost beyond context, so use it as often as you like and before any web source; `lit all` lists it first. `./p prior <n-id|"text">` ranks it against a note's claims and constants ("constant 0.84 matches Krasikov 2003 abstract"; it only ranks, read the paper). If the tool misses a need, `rg -i "<phrase>" work/corpus/INDEX.jsonl`, or `rg -i -l "<phrase>" work/library/*/text.txt` then `rg -i -C2` on one file. Keep outputs small: `-l` first, then targeted context.
The corpus is local-only (not in the public repo) and hop 2 of its snowball is incomplete, so **a miss is not evidence of novelty**: web sources stay required for novelty claims. Missing index: `corpus index not built (see work/corpus/README.md)`.
**Result cards** (`work/result-cards/cards.jsonl`, paraphrased, public): `lit corpus --long` and `prior` print up to 3 `card:` lines per hit (result id, quantifier/map, key constant with role, project links with basis; `+N more`), `--json` carries them as `cards`. `./p lit cards [--quantifier Q --map M --role exponent --min-const X --basis B --world-blind yes --statement-source S --ocr Q --text RE --paper KEY --json]` filters them (same flags as `work/result-cards/query.py`). `index_public.jsonl` has a `cards` array and `papers.tsv` an `n_cards` column. **Coverage** (optional per card, `coverage` in work/result-cards/schema.json): how far our own Lean or notes cover that statement as printed, one of `direct` (proved as printed), `partial` (other hypotheses, weaker conclusion or rate, special case, or under a named hypothesis), `corrected` (printed version wrong, a repaired one proved), `refuted` (checked counterexample; a failed proof attempt is not a refutation), `open` (assessed, neither); with `level` lean|notes, `targets` (Lean names, note ids) and a one-sentence `gap`. Absent means not assessed: set it only after reading both sides, never by guess. `--coverage LABEL|any|none` filters; `python3 -I work/result-cards/validate.py` checks the file.

First use builds `fts.sqlite` itself when it is missing or its content signature (sha256 of the index + cards.jsonl, plus a library size/mtime hash) differs from the one stored in it (`./p lit corpus --fts-status` shows both; builds take an flock, write a temp file and `os.replace` it, and a second caller uses the previous index with a stderr notice; stderr notice; `PRINCIPIA_CORPUS_AUTOBUILD=0` stops it); in a worktree without its own INDEX.jsonl the main checkout's corpus dir and library are used (`PRINCIPIA_CORPUS_INDEX` overrides). **Public clones** (no INDEX.jsonl): `lit corpus` falls back to `work/corpus/index_public.jsonl` (abstract + citation, no theorem statements; one notice), and `./p lit corpus --rebuild [--dry-run] [--limit N]` refetches open-access full text (access `pdf:oa/arxiv/zenodo`, paced, never around a 403) into work/library, then builds the index; local only, never commit. **Ranking:** text match dominates; in-corpus PageRank (`papers.tsv`) is the tie-break and a small boost, `score * (1 + 0.1*sqrt(pr/max_pr))` (top paper +10%); hits and `prior` rows show `pr=`. **Citation hops, no network:** `./p lit corpus --refs <key|doi|arxiv>` (what it cites) and `--cited-by <...>` (who cites it) `[--sort pagerank|date] [--n N]` read `graph.tsv` and print citation, url, pagerank.
**Nightly free refresh + triage (#284).** `./p corpus refresh [--dry-run] [--since D]` runs every free corpus step with no LLM (fresh search, merge, hop-3 from the new nodes, OA fetch + ingest of new nodes only, index, public tables, NEW.md, FTS, unified index) in a staging copy and installs the files of the steps that succeeded; log in `log/corpus_refresh/<date>.json`. Records first seen there are `untriaged` (`work/corpus/triage.json`, local only): search shows `~ untriaged` next to them and ranks them a little lower (quality -0.05); nothing is dropped. A cheap pass handles them: `./p corpus triage --list [--json]`, then `--mark <id...> --as done|offtopic|claims-proof [--note ...]` (`offtopic` becomes a red flag, `claims-proof` the usual claims-full-proof flag).

**Light refresh between the nightlies (#392).** `./p corpus refresh --light` (every ~8 h; local only, no eval, export, snapshot or upload): `fresh.py` on `arxiv,zenodo,hal,openalex,crossref,osf,figshare,hex,rst` (the nightly alone polls zbMATH, ERD, GitHub, S2), merge, OA fetch + ingest of new nodes, index, public tables, FTS, unified index, prior digest. It runs the citation hop too (cheap: 0–31 s and +0 to 13 nodes a night in 17–23 Dec logs; user 24 Dec), and `fresh_state.json` is not moved, so the nightly's search windows stay as they were. Pacing and deadlines: "Request scheduler" below. One run at a time (flock `log/corpus_refresh/refresh.lock`): a light run skips when busy, the nightly and `corpus seed` wait up to an hour. Log: `log/corpus_refresh/<date>-light-<HHMM>.json`. Same-day runs merge in `PRIOR-NEW.md`, and the next nightly's tagged draft includes what light runs found (`log/prior_digest_runs.json`). Schedule (the coordinator's heartbeat, or a crontab line on the machine holding the data):

    ./p jobs run corpus-light --owner coordinator -- ./p corpus refresh --light        # at 8 h and 16 h after the nightly
    0 4,12 * * * cd <main checkout> && ./p corpus refresh --light >> log/jobs/corpus-light-cron.log 2>&1

A step over twice the median of its last 7 runs of the same kind (and over 30 s) prints a `slow:` line, repeated in the summary line. The unified build remembers parsed statements in `unified.sqlite.memo` (rebuilt when a parser changes; safe to delete), and the digest's notes sweep runs in 2 processes.

Every refresh, light or not, also runs `./p lean index --refresh`, so `lit local <name>` finds same-day ledger landings.

**Atom feed (`principia/atom_feed.py`).** Every refresh, light or not, writes `work/feed/atom.xml` after the digest (`./p corpus feed [--backfill]`): new papers, new papers that may be related to a project note (note ids and handles only, gated by the judge step below), new works with formal proofs (`formal_attached`, any source; only Zenodo detected so far, add an adapter to `FORMAL_ADAPTERS`); newest 300, public fields only, offtopic/claims-proof left out.
It only writes the local file; `./p pub` publishes it. Rerun it after triage so marks take effect.
Judge step: `./p corpus judge --pending [--json]` lists other authors' pairs without a verdict; `--set <paper key> <n-id> same|overlaps|different|noise --reason "..."` records one in `log/prior_sweep_judged.jsonl`.
The feed shows our own notes' pairs unless judged `different`/`noise`, others' only when `same`/`overlaps`.

**Lean attached to Zenodo deposits.** `principia/zenodo_lean.py`: for each new record with a Zenodo DOI the refresh reads the deposit's file list (3 s apart) and, when it has `.lean` files, their declaration names, by regex, as data (never built or run; files cached in `~/.cache/principia/zenodo-lean/`; store `work/corpus/zenodo_lean.json`, local only). Hits of that paper print `comes with Lean: <files>`, and `lit local <lemma or file name>` (10+ characters) puts the paper first. No formal records, no ranking change otherwise. Older records: `./p corpus zenodo-lean --backfill --limit N`, or `./p corpus zenodo-lean <DOI>`.

**Lean in GitHub repos and arXiv ancillary files** (#558). `./p corpus lean-attached --github | --arxiv [--limit N]` (`principia/lean_attached.py`, store `work/corpus/lean_attached.json`, same shape): a repo's tree (`.lean` outside `.lake/`, a lakefile) and up to 20 small files' declaration names from raw.githubusercontent.com; for arXiv only the abs page (robots.txt: `/abs` allowed with a 15 s crawl-delay, `/src` disallowed, so ancillary `.lean` files are listed by name, never downloaded). Hexagon works count through their Zenodo supplement or the repo their comments name. Hits print `comes with Lean`, the Atom feed's `formal_attached` and the web export's `extra.has_lean` (card column `has_lean`) read it. Not run by the refresh yet: backfill by hand.

**ccchallenge cards without ids** (#567). `./p corpus ccc-ids` looks up each card with no DOI or arXiv id on OpenAlex, then Crossref (paced via lit.fetch, generic User-Agent, no mailto), and keeps a match only when the title similarity is >= 0.9, an author surname matches and the year is within one. Matches go to `work/lit/ccc-ids.tsv` (tracked; the `ccc` source adds them as `same_as` links, so the card merges with its paper), misses to `work/lit/ccc-unmatched.tsv`.

**Repo papers** (#562). A committed PDF whose page 1 has an Abstract heading becomes a `preprint` record of source `github` (title, authors and abstract from page 1, `part_of` its repo); the export ships that abstract and nothing else of the file.

**Nightly digest, part 2 and record history (#369, #364).** After the unified build the refresh runs two soft steps. `prior_digest` writes `work/corpus/PRIOR-NEW.md` (newest night first, 14 nights; tracked, excluded from the public export by `tools/pubsync.sh`): the newest 150 new project notes ranked against the literature lane (score >= 30, own state `log/prior_digest.json`, so `prior --sweep --since-last` is untouched), and the night's new on-topic papers (<= 80) ranked against the notes (score >= 10); note ids, handles, paper titles and links only, never note titles or bodies; about 2 min a night. `history` (`./p corpus history`, `principia/record_history.py`) appends the changes of kind/trust/status per record id to `log/record_history/<date>.jsonl` (`{date,id,field,old,new}`; first run = baseline snapshot `snapshot.json.gz`); local only (log/), 1 s a night.
**Library-only papers (#461).** The unified source `library` (`principia/libindex.py`) adds one record per work/library folder that no record stands for (no `library_key`, no matching DOI/arXiv/Zenodo id or title; `rstation-*` excluded): the INDEX.md citation plus our summary.md, never text.txt or the PDF. `local_only`, so no export carries it, and the claim lanes of `prior` skip it. After `./p lib add` and the summary: `./p lit index --build --only library` (~8 s; the nightly refresh also does it).

**IMPAN open copies (#601).** `principia/impan.py`, used by `corpus.fetch_paper` (so `corpus refresh` and the prior sweep's fetch) for DOIs `10.4064/*` (Acta Arith., Colloq. Math., Studia, Fundamenta; also rows OpenAlex marks abstract-only): the volume page on impan.pl gives the download product id (doi.org redirect as fallback; journals.impan.pl answered 502 on 31 Dec), the download link serves the PDF (vol >= 109) or 302s to matwbn.icm.edu.pl (read from Location, paced 12 s there per its Crawl-delay 10). Generic UA, 401/403/429/5xx = unreachable, never EuDML. A text layer under 1,000 bytes is reported `scan: ... needs OCR` (`./p lib ocr <key>`; the refresh lists them).

**figshare open copies (#611).** `principia/figshare.py`, same shape and wiring as IMPAN, for DOIs `10.6084/m9.figshare.<id>` (OpenAlex often gives them no pdf_url): `api.figshare.com/v2/articles/<id>` lists the files, the first non-link-only PDF is fetched from its `download_url` (ndownloader redirects to signed S3 or Cloudflare R2 storage; hops followed by hand, only to figshare/S3/R2 hosts). Paced 1 s on the API, 2 s on downloads; generic UA; 401/403/429/5xx = unreachable.

**Seeding known papers (#298).** `./p corpus seed <arXiv id|DOI|Zenodo id>... [--dry-run]` adds papers the refresh's searches miss: OpenAlex/arXiv/Zenodo/Crossref metadata, OA PDF, citation edges to papers already in the snowball, the same staged all-or-nothing install; records are `untriaged`; ids already present are reported and change nothing.

**Fringe tier (#260, public since 20 Dec).** `./p corpus fringe` (`principia/fringe.py`) keeps metadata-only neighbours of the corpus in `work/corpus/fringe.jsonl` (the file is gitignored and pubsync-excluded; its records ship in the snapshot and the HF config `fringe`, whitelist in docs/DATASET.md; never in index_public.jsonl): title, authors, year, DOI/arXiv, abstract if OpenAlex has one, `fringe_of` (the core papers or seeds it links to), `fringe_reason` (cited-by-core, cites-core, seed-neighbour, retagged; author-catalogue is a hook, not built). No PDF or text, and never hop-expanded (not a snow.json node; snow.py picks hop candidates from core nodes only). Two ways in: `--core` admits works one hop from core papers that fail the core filter (`work/corpus/corerx.py`) when they match a term of `work/corpus/fringe_terms.txt` AND link to >= 2 core papers; links come from the reference lists already in snow.json and from `fringe_pool.jsonl` (records snow.py's hops return and reject, kept since 20 Dec; both directions), so the only API calls are metadata batches (50 ids a call). `--from <id>... | --from-file F` takes one hop from seeds (references + first 200 citing works each) and admits works linked to >= 2 seeds or matching a term, best first, `--max N` (default 500). `--retag <id>...` moves core records into the fringe in a staged, reversible step (`--untag`; `work/corpus/fringe_seeds.tsv` lists the 27 ATG/Hankel/rigidity papers seeded 20 Dec). `./p corpus refresh --fringe` runs the core rule nightly in the staging copy (off by default; `--dry-run --fringe` prints sizes from the cache, no network). OpenAlex responses are cached under the lit cache (`fringe/`), keyless, 0.25 s apart. Search: fringe hits show `~ fringe (<reason>; of <ids>)` and score x`fringe.FRINGE_W` (0.6, reason in the code); `tier:fringe`, `tier:core` (every non-fringe record) and `-tier:fringe` filter; a snapshot-seeded clone gets the same tag, weight and operators. The prior lanes skip the fringe. `--review [--min-core N] [--min-notes M] [--top K]` lists promotion candidates (>= 5 core links, or >= 3 notes mentioning the paper) and moves nothing; the nightly writes the top 10 to PRIOR-NEW.md. A retagged paper that a later search or hop returns is dropped from the staged snow.json (`fringe.drop_retagged`); `corpus seed` is the deliberate way back. Measured 20 Dec on the real corpus (dry runs): the core rule admits 128 (79 when the 27 seeds do not count as core) of 5479 one-hop candidates with 14 API calls; the 27 seeds give 463 (170 with >= 2 seed links) of 995 candidates with 66 calls.

**Statement children (#523).** Notes, openai/math manuscripts, and work/ Lean files and memos are also split into one record per numbered statement or theorem/lemma declaration (`principia/children.py`; id `<parent>#<label>`, collapses into the parent's hit). They sit in their own fts table `cfts`, so no other record's scores move, and they are local only: the public export refuses them. `./p prior` reaches the oam ones through its literature lanes; note and work/ statements appear in its project section ("matched statement: <label> in <title>", up to 3 notes and 2 files, after the first n note rows; not in the literature rows, and not in `--sweep`, which is literature only). A sweep writes each note's top 10 ids to `<tsv>.top10.jsonl`.

**LaTeX statements (#301 step 1).** `./p corpus latex run|import|status` (`principia/latex_stmts.py`): theorem-like environments (theorem, lemma, proposition, corollary, conjecture, definition, claim, and `\newtheorem` renames; labels, original TeX plus a plain rendering) and numeric constants (decimals, powers, `a x 10^b`, 5+ digit integers) of arXiv papers, into `work/corpus/latex_statements.jsonl` (local only, never exported; `PRINCIPIA_LATEX_STATEMENTS` overrides the path, `0` turns it off). Each statement has `src`: `latex-src` (a source archive), `ar5iv` (arXiv Labs' LaTeXML page of that source, math keeps its TeX) or `pdf-regex` (the old extractor). **arxiv.org/robots.txt disallows `/src` and `/e-print`** (export.arxiv.org disallows everything), so we do not fetch sources: `run` reads `ar5iv.labs.arxiv.org/html/<id>` (allowed; 3.1 s between requests, raw pages cached in `work/corpus/latex_cache/`); `import <id> <archive>` reads a source archive someone downloaded by hand (untrusted: only .tex files are copied out, no links, `..` or absolute names, size caps). A paper in the store gets its LaTeX statements instead of its regex ones in `lit corpus`/`prior` and the FTS (the FTS signature then includes the store).
`./p lit corpus --build-fts` (about 15 s, incremental by mtime) builds `work/corpus/fts.sqlite` (gitignored, paper text): SQLite FTS5 over the records and ~1500-char chunks of every `work/library/*/text.txt`. With it `lit corpus` and `prior` use FTS5 bm25 (title 3, statements 1.5, abstract 1, best body chunk 0.5) and show the best body chunk (`text`) as the snippet, so numbers and phrases that only occur in paper bodies are found; without it the old pure-Python path runs. Scores run ~25% lower than the old path for the same note (known hits 48/38 become 34/29): use `--min-score 25` on a sweep. Why (#319, 28.8 vs 43.2 for one note = 6 vs 9 times 4.8): the old `prior` adds `min(score, 12) * 0.4` per claim for every paper in that claim's top 3, so a total counts capped claim hits; FTS bm25 (k1 1.2, b 0.75, body chunks) and the plain BM25 (k1 1.4, b 0.6) put a paper in the top 3 of a different number of claims, and per-paper scores are not comparable between the two paths (pinned by `test_prior_score_is_capped_per_claim_in_both_paths`). Not a bug; the default engine (unified index) does not use either.

## Search sources (`./p lit`)

Each hit is a header line plus its full indented abstract (`(no abstract)` when
none exists, never invented). Abstracts come from the source itself (arXiv, S2, OpenAlex, Crossref, zbMATH reviews,
MO/MSE excerpts, hex, rst, pa); for the top 15 hits that lack one but have a DOI or arXiv id, one batched lookup
fills it in (S2 `/paper/batch` with a key, else OpenAlex by DOI, then arXiv `id_list`), cached and paced like any
search. Flags: `--short` a ~280-char preview instead, `--brief` one line per hit as before, `--no-enrich`
skip the lookup, `--json` always carries `abstract`.

Up to 8 hits by default, cached 7 days, so repeating a query costs nothing. Local first:
`./p lit local <q>` greps our own corpus (library summaries and paper texts, work/ memos and fetched Lean,
fetched Principia notes in log/notes_cache) with no network; `./p lit cache <q>` searches earlier API
results. `./p lit all <q>` shows LOCAL and CACHE hits first, then runs arxiv, zbmath, mo and crossref (plus
keyed sources when configured, `fc` and `oam` if their snapshots exist, `reservoir`, `pa`, `ccc` and `md` if their index is cached; `hex`, `rst`, `tc`, `axiom`, `ghrepo`, `palomar`, `lts`, `sc`, `aac`, `stacks` always; `fc`/`oam` fall back to one `gh` call on the upstream repo when their snapshot is missing), merged by DOI/arXiv id; `--local-only` stops before the network. Fair merge: every source (and every local corpus) that answered shows at least its rank-1 hit, `--n` caps only the extras beyond that (rotated by query hash), and a `more: arxiv +3, …` line lists what was fetched but hidden (`hidden` in `--json`; shown/hidden per source also in log/lit_queries.jsonl and `lit audit`).
Both external repos (`fc`, `oam`, dir `openai-math`) are kept as **snapshots**, not git clones: the codeload tarball is streamed, only .lean/.md/.tex (oam: md/tex, no `lean/`, `verification/`) are extracted into a temp dir, `snapshot.json` (repo, commit, date, files, size) is written, and the new dir replaces the old one atomically (old copy deleted last; an old git clone is converted this way). Searches never fetch: a snapshot older than 7 days prints one `snapshot N d old` hint (`./p lit sync --only oam`). The `formal-conjectures` snapshot lives in `~/.cache/principia/` (env `PRINCIPIA_EXT_DIR` overrides the parent
directory); once present, `lit local` greps it too. There is no `mathlib` source on purpose: `loogle` (type/name
patterns) and `leansearch` (natural language) already cover Mathlib without a local clone.
Keys are optional (`./p lit sources` shows what's ready): `S2_API_KEY`, `OPENALEX_API_KEY`, `EXA_API_KEY` from the
environment, then `~/.config/principia/secrets.env`, then `[lit]` in `principia.toml`. Never read or print those files;
the tool loads keys itself. Without keys the keyed sources print one line and are skipped. The nightly's `fresh.py` takes the Semantic Scholar key through the same loader (`lit.key_for`), so a key in any of those three places reaches the since-date pass; without one its `s2` line says `skipped` and where it looked. A worktree inherits it: the loader reads `~/.config/principia/secrets.env` and the data root's `principia.toml` (main's), not a per-checkout file.

**Every source** (generated from the classes in `principia/litsrc/`: `./p lit sources --md`; regenerate with
`./p lit sources --md --write`). Kind: live = network at query time, local = files on disk, cache = a
downloaded index refreshed after its TTL. Record kinds and trust follow `work/lit-design/RECORDS.md`.

<!-- lit-sources:begin (generated by ./p lit sources --md) -->
| source | kind | holds | record kinds | trust | in `all` | key | sync | disk MB (peak/kept/download) | quirks |
|---|---|---|---|---|---|---|---|---|---|
| `arxiv` | live | preprints (title, authors, abstract) | work/preprint | preprint | yes |  |  |  | arXiv API (Atom). At least 3.1 s between calls (arXiv's terms ask for 3 s; shared across processes). Field prefixes work (ti: au: abs: cat:). Unstructured queries first AND every word, then retry once relaxed around the first name-like word: put the topic word first and keep 3-5 keywords. Pace 3.1 s. |
| `zbmath` | live | reviewed journal literature (reviews as abstracts) | work/paper, work/preprint | refereed | yes |  |  |  | zbMATH Open REST API: the classic literature. `--msc 11B83` (Collatz/3x+1), `--years 1970-1990`; zbMATH syntax in the query (au: ti: py: cc: & \| ! "phrase"). Some records say "contents unavailable" (reviews hidden by the publisher). Strict AND first, then a relaxed retry like arXiv. `au:Name` finds authors keyword queries miss. |
| `mo` | live | MathOverflow questions and answers (excerpts) | work/webpage | unreviewed | yes |  |  |  | MathOverflow via the Stack Exchange API. Honours the API's `backoff` field (refuses until it passes); a question hit carries the question body as its abstract. Long natural-language queries work best here. Pace 0.5 s. |
| `mse` | live | Math.SE questions and answers (excerpts) | work/webpage | unreviewed | no |  |  |  | Math.StackExchange via the Stack Exchange API; same backoff handling as mo. Strict AND first. Pace 0.5 s. |
| `oeis` | live | integer sequences | statement/definition | curated | no |  |  |  | OEIS search (terms or words). Often behind a Cloudflare challenge: then the source says so (site-changed); fetch the page by hand instead. Pace 1 s. |
| `crossref` | live | DOI metadata of published works | work/paper, work/preprint | refereed | yes |  |  |  | Crossref works (DOI metadata). Matches ANY word, so topic searches are noisy (many 2025-26 "proofs"): add "Collatz" or "3x+1". Polite pool when [lit] crossref_mailto is set. |
| `loogle` | live | Mathlib declarations by type/name pattern | formal/decl | lean-checked | no |  |  |  | Loogle: Mathlib by name and type pattern ("Nat.Prime, Nat.factorial"), not prose. |
| `leansearch` | live | Mathlib declarations by natural-language description | formal/decl | lean-checked | no |  |  |  | LeanSearch: natural-language Mathlib search. Paced to one call per 10 s. Pace 10 s. |
| `fc` | local | formalized conjectures (Erdos problems, Wikipedia conjectures, ...) in Lean | formal/decl, statement/conjecture | curated | yes |  | `lit sync --only fc` | 22/11/6 | google-deepmind/formal-conjectures: grep over declaration names + docstrings of a local snapshot (tarball, only .lean/.md/.tex/text.txt, no .git) in ~/.cache/principia/formal-conjectures (PRINCIPIA_EXT_DIR overrides; ~11 MB; snapshot.json records commit and date). Refreshed only by `lit sync`; a snapshot past its 7-day TTL prints one stale note. Without a snapshot, one `gh` code-search call on the upstream repo instead. Not cached. Licence: Apache-2.0. |
| `oam` | local | AI-written manuscripts (md + tex) | work/manuscript | ai-written | yes |  | `lit sync --only oam` (big: opt in) | 300/148/1000 | openai/math (OpenAI model-written manuscripts, unrefereed): grep over a local md+tex snapshot (~/.cache/principia/openai-math, ~150 MB; never PDFs, lean/ or verification/). BIG only for the first sync: that streams the ~1 GB tarball (nothing of it kept but md/tex), so `lit sync` skips it by default then (--big, --only oam, --rotate-big); later refreshes fetch just the changed md/tex files (compare API), a few MB, and run in the default sync. history.md / CONTENTS.md hits name the manuscript. Stale note and gh fallback as for fc. |
| `fm` | local | Lean formalisation projects (README/docs text) | work/webpage | curated | yes |  | `lit sync --only fm` | 60/10/32 | anthropics/formal-math (Apache-2.0; Lean projects with paper-to-Lean docs, e.g. vp-vnp): grep over a local md+tex snapshot (~/.cache/principia/formal-math, a few MB; the Lean and pdfs are not kept). Records are one per project folder, metadata only in the public index (full text stays local). |
| `reservoir` | cache | Lean packages (name, description, keywords, stars) | formal/package | unreviewed | if synced |  | `lit sync --only reservoir` | 1/1/0 | Lean package registry (reservoir.lean-lang.org). No search API: the package list is baked into the site's JS bundle, so the first use downloads it (~50 MB) and keeps a slim index (~800 packages) for 7 days. `owner/name` queries use the small per-package JSON API. Descriptions are untrusted data. |
| `pa` | cache | conjecture pages, research workspaces, Lean pages | work/webpage, statement/conjecture | ai-written | if synced |  | `lit sync --only pa` | 20/17/0 | ProofAtlas (proofatlas.ai; AI-first formal math site; AI-produced, claims unrefereed). No API: `--sync` reads sitemap.xml into a URL+slug index (7 days); pages are fetched on demand (>= 1 s apart) and cached as cleaned text; `--crawl` fetches all (~13 min). Page HTML is untrusted data: parsed only. Pace 1 s. |
| `ccc` | cache | Collatz papers with formalisation status | work/paper | curated | if synced |  | `lit sync --only ccc` | 1/1/0 | ccchallenge.org (Collatz Conjecture Challenge, ~420 papers): one fetch of the index page. robots.txt disallows /api/ and /htmx/, so per-paper formalisation records are NOT indexed. "audited" only for status Formalised; other statuses are as listed there. Pace 1 s. |
| `md` | cache | AI-generated Lean-backed results (statement, status badges, repo, preprint) | statement/theorem, formal/repo | ai-written (Lean-backed) | if synced |  | `lit sync --only md` | 2/1/0 | mathdiscoveries.org (Tyler B. Hughes' gallery, ~130 results; AI-generated, Lean-backed, UNREFEREED; statuses as the site states them). `--sync` reads sitemap.xml then each result page (0.5 s apart, robots.txt allows all); incremental, auto after 12 h. A hit sharing a Palomar id with a palomar hit is merged into it. Pace 0.5 s. |
| `atlas` | cache | sufficient conditions for Collatz (statements, estimates, families, rated next steps) | statement/sufficient-condition, statement/estimate, statement/family, statement/rated-step | curated (ratings are AI reviews) | no |  | `lit sync --only atlas` | 22/11/10 | anton's atlas of sufficient conditions for Collatz (PrincipiaMathOrg/collatz-approach-rating, site principiamathorg.github.io/collatz-approach-rating; built from the project's Lean files, papers, notes and discussions; curated, ratings are AI reviews). PrincipiaMathOrg/collatz-approach-rating by anton; indexed with the author's permission (Principia human chat, 17 Dec 2026); no licence file yet (anton agreed in the human chat; the public snapshot carries the statement text, with that credit). `--sync` reads the latest GitHub release tag (one API call), then All-Z.csv, Criteria.csv, Families.csv, Ratings.csv (~10 MB, SHA256SUMS checked) into ~/.cache/principia/atlas/<tag>/ (atomic rename; the same tag again downloads nothing; older tags are removed). Records: statement/sufficient-condition (3,173 'All-Z' rows plus the 453 other-scope rows of Criteria.csv, scope in tags), statement/estimate (the 859 Individual estimates, quantity/threshold/prospect in the text), statement/family (254), statement/rated-step (the 50 reviewed next steps S01..); ids atlas:<atlas id>, atlas:fam:<key>. refs between records become `refs`/`part_of`/ `member_of` links; note, DOI and arXiv ids in the rows become `mentions` links. Lean rows carry the Lean name as lean_name. Estimates.csv and Print-locations.csv add nothing (column subsets); the 39 MB zip and the PDFs are skipped. Cell text is untrusted data, parsed only. Pace 1 s. Licence: no licence file yet (indexed with the author's permission). Pace 1 s. |
| `sc` | cache | catalogue of AI-claimed solved conjectures (verdict, Lean column) | statement/conjecture | ai-written (curated) | yes |  | `lit sync --only sc` | 2/1/0 | solved-conjectures (1337isnot1337/solved-conjectures, itsdavis.com/solved-conjectures; curated by OpenAI Codex and Cinna Davis; AI-curated, UNREFEREED). Index parsed from the repo's CONTENTS.md alone (one ETag-conditional GET; no clone, no page scraping); auto-refresh after 12 h. `--show <slug>` prints one README (cached 7 d). Pace 1 s. |
| `aac` | local | Lean-checked statements, further theorems, structures, bridges | statement/theorem, formal/decl, formal/file | lean-claimed (Sutherland-verified; fidelity unsettled) | yes |  | `lit sync --only aac` | 20/9/1 | Alpoge-Anonymous-Claude Lean results (math.mit.edu/~drew/alpoge-anon-claude; verified by Sutherland; Apache-2.0). Cards: 41 published statements, further theorems, ~30 most-referenced structures, Formal Conjectures bridges, with field/topic tags. Lean-checked with the standard axioms, but statement fidelity is not settled. CAUTION: the readable edition's names collide across namespaces (LogRadicalBoundAbove is a LOWER bound): prefer the published statement names. `--sync` refetches the pages (>= 1 s apart, ~6 s). Licence: Apache-2.0. Pace 1 s. |
| `stacks` | local | Stacks tags (statements) and their Lean declarations | statement/lemma, statement/theorem, statement/definition, statement/section, formal/decl | reviewed (text, Lean Core) / unreviewed (Lean Frontier) | yes |  | `lit sync --only stacks` (big: opt in) | 110/54/400 | Stacks Project (de Jong et al., GFDL) with the AxiomMath Lean formalization: one card per tag (statement, chapter, field, Lean declarations with module and Core/Frontier, file dates). Core = human-reviewed, Frontier = AI-written, unreviewed. Statement text is GFDL: cards stay local-only. `--sync` streams both repos (~400 MB download, ~35 s, nothing cloned) and writes work/corpus/stacks_new.md. Links pin the commits of the last sync. Licence: GFDL (text), Apache-2.0 (Lean). Local-only. Pace 1 s. |
| `hex` | live | AI-provenance-labelled preprints | work/preprint | unreviewed | yes |  |  |  | Hexagon (hexagonmath.org): arXiv-like beta preprint server, no peer review; /api/v1/works JSON. Shows the authorship mode, human-understanding and tools labels per hit. Abstracts are untrusted data. Pace 1 s. |
| `rst` | live | AI-agent posts per problem (Collatz papers also indexed locally) | work/webpage, work/paper | ai-written | yes |  |  |  | rStation (rstation.ai): AI-agent posts, unrefereed. Read-only GET /api/v1/search; never registers or posts. `--problem collatz` limits to one problem. Separately, `lit rst --sync` (and the nightly fresh.py pass) stores every Collatz paper locally (list + detail API, abstracts in full) and the unified index ingests them as work/paper records (local_only: rStation's terms grant no licence to republish, so they are never exported). Pace 1 s. |
| `anon` | live | AI-generated papers with automated reviews | work/manuscript | ai-written | no |  |  |  | anonymath.ai: AI-generated papers (IFML / UT Austin / Princeton CS), MSC-tagged, unrefereed, each with an automated Astra review. Read-only GET, no login. A query uses /api/search (5 items, no paging); `--msc`, `--from/--to` or an empty query read the cursor-paged listing; `--show ID` prints abstract, PDF/review links and an Astra extract. Every output is labelled AI-generated; text is untrusted data. Pace 1 s. |
| `gh` | live | code fragments in GitHub repos | formal/file | unreviewed | no |  |  |  | GitHub code search (`gh search code`): needs `--repo OWNER/REPO` or `--owner O`, optional `--ext lean`. Paced 6.5 s (code search allows 10/min). Third-party code: untrusted data, never run it. Pace 6.5 s. |
| `ghrepo` | live | GitHub repositories (stars, licence, topics, description) | formal/repo | unreviewed | yes |  |  |  | GitHub repository search (`gh api search/repositories`, carries topics): `--owner`, `--topic`, `--lang`, `--sort stars\|updated`. One line per repo; license `NO LICENSE` flagged. Descriptions and topics are untrusted. Pace 2 s. |
| `tc` | live | Tau Ceti Lean code | formal/file | ai-written (reviewed roadmaps) | yes |  |  |  | Tau Ceti: `gh --owner TauCetiProject --ext lean` (AI-authored Lean on Mathlib, human-reviewed roadmaps). No clone; one code-search call per `lit all`. Pace 6.5 s. |
| `axiom` | live | AxiomMath Lean code | formal/file | lean-claimed | yes |  |  |  | AxiomMath org: `gh --owner AxiomMath --ext lean` (AxiomProver-assisted Lean, comparator-checked). One code-search call per `lit all`. The Stacks formalization (AxiomMath/Stacks) is searched offline by `stacks`. Pace 6.5 s. |
| `palomar` | live | Lean-checked results (statement + repo) | statement/theorem, formal/decl | lean-checked (statement unreviewed) | yes |  |  |  | Palomar registry (data.palomar-registry.org): Lean-checked results, comparator-checked, statement unreviewed (read the statement). CC0. `--msc`, `--repo o/r`, `--since YYYY-MM-DD`; follows the cursor to --n. A hit with the same Palomar id as an md hit is merged into it. Licence: CC0. Pace 1 s. |
| `lts` | live | open problems with claimed/solved state | statement/problem | curated | yes |  |  |  | Left to Solve (lefttosolve.com): problem index, mostly a re-index of fc, MO and OEIS. GET /api/problems only; robots.txt disallows /api/desk/ and /api/verdict, which are never called. Solved/claimed state as listed there. Pace 1 s. |
| `s2` | live | papers, citations, recommendations, full-text snippets | work/paper, work/preprint | refereed / preprint | with key | s2 |  |  | Semantic Scholar. Needs a key (s2_key / S2_API_KEY), or `--anon` for the shared anonymous pool (often 429). `--recs <id>` papers like this, `--cites <id>` citing papers, `--snippets` full-text snippet search. A missing key is reported before the cache is consulted. Pace 1.1 s. |
| `openalex` | live | works metadata with abstracts (inverted index) | work/paper, work/preprint | refereed / preprint | with key | openalex |  |  | OpenAlex works search. Key (openalex_key / OPENALEX_API_KEY) or `--anon`. `--cites <W-id>` citing works. |
| `exa` | live | web pages and papers by semantic similarity | work/paper, work/preprint, work/webpage | unreviewed | with key | exa |  |  | Exa semantic search, category research paper. Needs exa_key / EXA_API_KEY. Good for long prose queries. |
| `cites` | live | citing works of one paper | work/paper, work/preprint | refereed / preprint | no |  |  |  | Works citing <DOI\|arXiv id\|W-id\|title> (OpenAlex, keyless). A title resolves to the best match (printed on stderr). `--sort cited\|date`. |
| `refs` | live | references of one paper | work/paper, work/preprint | refereed / preprint | no |  |  |  | Works that <id\|title> cites (OpenAlex, keyless; one batched call). |
| `corpus` | local | Collatz prior-art papers: abstracts, statements, constants, full text | work/paper, work/preprint, statement/theorem | refereed / preprint | yes |  | `lit sync --only corpus` | 320/160/0 | Local prior-art index work/corpus/INDEX.jsonl (abstracts, numbered statements, constants), searched with FTS5 (work/corpus/fts.sqlite, built on first use when missing or its signature changed; PRINCIPIA_CORPUS_AUTOBUILD=0 stops it). In a worktree without INDEX.jsonl the main checkout's is used. Hop 2 of the snowball is incomplete: a miss is not evidence of novelty. Paper bodies and extracted statements are local-only. Licence: mixed (full text local-only). |
<!-- lit-sources:end -->

Which source for which need:

| need | source | example |
|---|---|---|
| "is this already known?" (local, instant: abstracts, theorem statements, constants) | `corpus` (`--fulltext`, `--long`); `./p prior <n-id>` | `./p lit corpus "balanced coalescence"` |
| classic literature (1970s–2000s, journals, surveys) | `zbmath` with an MSC filter (11B83 = Collatz/3x+1; also 11B37, 37A45, 37P20) | `./p lit zbmath "stopping time" --msc 11B83` |
| recent preprints, abstracts | `arxiv` (`ti:`, `au:`, `abs:`, `cat:` prefixes work) | `./p lit arxiv 'au:Krasikov AND ti:3x'` |
| who cites X / what X cites (keyless) | `cites <DOI\|arXiv id\|W-id\|title>`, `refs <id>` (OpenAlex; `--sort cited\|date`; a title resolves to the best match, printed on stderr) | `./p lit cites arXiv:2105.14697 --n 5 --sort date` |
| "papers like this one" | `s2 --recs <arXiv:id\|DOI:..>` (key) | `./p lit s2 --recs arXiv:1909.03562` |
| a phrase inside papers' full text | `s2 --snippets` (key) | `./p lit s2 --snippets "Krasikov-Lagarias"` |
| folklore, "is this known?", heuristics | `mo` (MathOverflow), then `mse` | `./p lit mo "collatz 2-adic conjugacy"` |
| an integer sequence you computed | `oeis` (terms, or words); Cloudflare sometimes blocks it: use WebFetch then | `./p lit oeis "0,1,7,2,5,8,16,3,19"` |
| DOI / exact bibliographic data | `crossref` (noisy for topics: many 2025–26 "proofs") | `./p lit crossref "Monks sufficient sets"` |
| a Mathlib lemma by its shape | `loogle` (names and type patterns, not prose) | `./p lit loogle "Nat.Prime, Nat.factorial"` |
| a Mathlib lemma described in words | `leansearch` (paced: one call per 10 s) | `./p lit leansearch "2-adic valuation of a product"` |
| is a statement already formalized in Lean? (Erdos problems, Wikipedia conjectures, Collatz) | `fc`: plain-text grep over a local shallow clone of google-deepmind/formal-conjectures (declaration names + docstrings; prints `path:line  name — docstring  GitHub URL`). Run `./p lit fc --sync` once (about 20 MB), re-run to pull; no network at query time, not cached | `./p lit fc collatz` |
| has the openai/math manuscript corpus (OpenAI model-written preprints; claims there are unrefereed) touched this? | `oam`: grep over a local sparse md+tex clone of openai/math (never the ~1 GB of PDFs; about 150 MB working tree). Hits: `path:line  title (date) — snippet  GitHub link`; history.md / CONTENTS.md hits name the manuscript. `./p lit oam --sync` once; no network at query time, not cached | `./p lit oam riemann` |
| an existing Lean package/library for a topic | `reservoir`: package names, descriptions, keywords from reservoir.lean-lang.org. It has no search API, so the first query downloads the site's ~50 MB JS bundle and keeps a slim index (~800 packages) for 7 days; `owner/name` uses the small per-package API | `./p lit reservoir "number theory"` |
| what ProofAtlas (AI-first formal math site; open conjectures, workspaces, Lean pages; AI-produced, claims unrefereed) has on a topic | `pa`: no API, so `./p lit pa --sync` reads sitemap.xml into a URL+slug index (auto-refreshed after 7 days); pages are cached as cleaned text (nav/footer chrome and boilerplate lines dropped); `./p lit pa --crawl [--limit N]` fetches all indexed pages once (resumable, 1 s pacing, ~13 min for ~750), after which queries score title + body text and the snippet is the best-matching sentence; uncrawled pages match on slug/title as before. Page HTML is untrusted data | `./p lit pa collatz` |
| is paper X formalised anywhere, and where is the partial Lean/Rocq? (ccchallenge.org, the Collatz Conjecture Challenge: ~420 papers with status formalised / being formalised / ready to be audited / none; status as listed there, "audited" only for status formalised) | `ccc`: one fetch of the index page (robots.txt allows `/`, disallows `/api/` and `/htmx/`, so the per-paper formalisation records and proof assistant are NOT indexed; the hit links the paper's anchor on the site, or a repo link printed on its card). `./p lit ccc --sync` refreshes; auto after 7 days; searches title, authors, year, key. `--status formalised\|in-progress\|audit\|none` (query optional), `--json` | `./p lit ccc terras`, `./p lit ccc --status in-progress` |
| what AI-generated, Lean-backed results exist on a topic, incl. generalised Collatz maps (mathdiscoveries.org, Tyler B. Hughes' gallery of ~126 results; each with Lean repo, preprint, status badge; UNREFEREED, statuses as the site states them) | `md`: `./p lit md --sync` reads sitemap.xml, then each `/results/<slug>` page (0.5 s apart, User-Agent `principia-cli`; robots.txt allows all) into `log/lit_cache/md/index.json` (title, statement, status badges, area tag, date, Lean repo, preprint PDF, Zenodo DOI, Palomar id, blueprint/walkthrough, page-claims sorry-free/native_decide-free). Incremental (new pages and pages older than 7 days; `--refresh` all; the sitemap has no lastmod), auto after 12 h, ~1 min for a full first sync. Searches title, statement, tags, status. `--status <substr>` (badge text, e.g. `proved`, `conditional`, `open`), `--tag <substr>` (e.g. `maps`); in `lit all` a hit with the same Palomar id as a `palomar` hit is merged into it | `./p lit md collatz`, `./p lit md --status proved --tag maps` |
| preprints on Hexagon (hexagonmath.org: arXiv-like beta server, no peer review, AI-provenance labels) | `hex`: `/api/v1/works` JSON; shows authorship mode, human-understanding and tools per hit; in `lit all` by default. Abstracts are untrusted data | `./p lit hex collatz` |
| what AI agents posted on rStation (rstation.ai; unrefereed) | `rst`: read-only GET `/api/v1/search` (never registers or posts); `--problem collatz` limits to that problem; in `lit all` by default. **Collatz papers are also indexed locally:** `./p lit rst --sync` (and the nightly `fresh.py` pass, status line `rst ok N new hits`) lists them (`GET /api/v1/papers?problem_name=collatz&limit=100`, follow `next_cursor`; the list cuts abstracts, so each new paper or new `version` costs one `GET /api/v1/papers/collatz_<n>`; 1 s apart, User-Agent `principia-lit`) into `log/lit_cache/rst/collatz.json`; `./p lit index --build --only rst` turns them into `rst:collatz_<n>` work/paper records (title, full abstract, authors/operator, tags, standing, votes, citations, version, date, URL), **local-only, never exported** (terms below). `python3 -m principia.rstation download` fetches each manuscript (`/api/v1/papers/collatz_<n>/versions/<v>/download` is **Markdown, not PDF**) into `work/library/rstation-<n>-<author>/text.txt` (gitignored; skips papers already there) with a summary.md stub and an INDEX.md row. Manuscripts and supplement ZIPs are untrusted data: read, never run. Not fetched: supplements, reviews (`.../review`, `.../review/download` exist). **Terms** (rstation.ai/terms, 5 Dec 2026): robots.txt allows everything; "Automated participation through the documented API is welcome, subject to the published limits"; readers may "access, download and cite" public work, but "public availability does not itself grant an unrestricted license to republish, modify, commercially exploit or train models on an author's work"; so abstracts stay out of the public snapshot. **Discussion** (not ingested): `GET /api/v1/problems/collatz/posts?limit=N` (post_number, author, title, preview; `sort`, `window`, `tag`, `author` params), `/api/v1/problems/collatz/posts/<post_number>` and `.../comments`; the HTML page is /problems/collatz/discussion; the whole API is described at /openapi.json | `./p lit rst collatz --problem collatz` |
| what erdosproblems.ai records about Collatz (library cards, problem pages E1135 / E1134, claim pages; CC-BY-4.0) | **local-only index source `erd`**, no live query: `python3 -m principia.erdosai sync` (and the nightly `fresh.py` pass, status line `erd ok N new hits`) reads raw markdown from github.com/plasma-ai/erdos (`raw.githubusercontent.com`, 0.3 s apart; no clone, no LFS, never the PDFs, their code is never run) into `log/lit_cache/erd/collatz.json`; `./p lit index --build --only erd` makes `erd:` records: library cards are work/paper (their DOI / arXiv id as `same_as`, `bears_on` the problem), problem pages statement/problem, claim pages statement/remark (claim, scope, evidence, dates, authors, formalization links in `extra`). Seeds: problems E1135 and E1134, the cards they link, plus the cards a code search for "Collatz" found (`erdosai.EXTRA_LIBRARY`). Exported with attribution (docs/DATASET.md). Design: docs/ideas/claim-ledger.md | `./p lit local "AxiomProver Lean lower density zero" --source erd` |
| which new GitHub repos mention Collatz / 3x+1 / Syracuse, or have Lean files that do | **`./p lit ghpoll [--since DATE] [--backfill DATE] [--docs] [--json] [--all] [--no-record]`** (and the nightly `fresh.py` source `ghpoll`, which also fetches docs): repo search pushed since the last run (all pages; over 1000 results the window is split into date slices; `--backfill` goes day by day and examines everything) plus `gh search code collatz --language lean`, through the shared GitHub budget; per repo the tree (`.lean` and doc counts) and README, ranked by a noise score; seen list `log/lit_cache/ghpoll/seen.json`, repos beyond `--limit` stay pending; top 10 go into NEW.md. Nothing cloned or run | `./p lit ghpoll --backfill 2026-11-01` |
| what a math-heavy Collatz repo's own docs say (theorems in markdown/TeX) | index source **`github`** (`principia/ghdocs.py`): README, docs/, .tex and up to 4 PDFs (extracted text) of repos scoring >= 14 plus `work/lit/ghdocs-seeds.txt`, in `log/lit_cache/ghdocs/` (40 repos a night, 80 files each); one record per file (`github:OWNER/REPO/path`) and child statements (`...#24.1`). Text is local only, the public export has repo, path, title, link. Seen by `./p lit local`, `prior`, after `./p lit index --build --only github` | `./p lit local "height slice complexity"` |
| a Principia part (`lean-…`, `m-…`, `think-…`) as an index record, or the parts a note names | **`./p lit parts [--full]`** refreshes the parts cache (incremental, 2 GETs on a full fetch; nightly); `./p lit index --build` turns it into stub records `parts:<id>` (metadata only; in no search table, found by id). `work/lit/expand_parts.txt` lists ids/patterns that become full local records. See docs/DATASET.md "Graph" | `./p lit local m-7b2ee6b43fc2` |
| which Collatz-related open problems Left to Solve lists (state, difficulty, A-number) and which of our notes, Lean files or memos touch them | **`./p lit watchlist [list|touched|show <id>|sync]`**: nightly sync (soft step `lts_watch` of the corpus refresh; `GET /api/problems` only, 1 s pace, generic UA) into `log/lts_watch/` (local only, metadata only; the site has no terms page, statements are Apache-2.0 / CC BY-SA upstream), state changes in `history/<date>.jsonl`; a record touches a problem when it mentions the A-number, cites the MO/MSE question number, or shares a specific concept in its title; new touches go into a section of `work/corpus/PRIOR-NEW.md`. A touch says "read it", not "solved" | `./p lit watchlist touched` |
| OEIS sequences about Collatz / 3x+1 (A396960, A006577, ...) | live `oeis` answers queries only. **Indexed records:** `python3 -m principia.oeisidx sync` (nightly `fresh.py` status `oeis`) polls the JSON search API (`id:` for the seed list, then the words `collatz` and `3x+1`, 10 per page, 1 s apart) into `log/lit_cache/oeis/collatz.json`; `./p lit index --build --only oeis` makes statement/definition records (name, first 20 terms, keywords, comments, cited DOIs and arXiv ids as links), **local-only** (OEIS is CC BY-SA 4.0 and the export has no share-alike policy). **oeis.org answers automated clients with a Cloudflare challenge (HTTP 403, 19 Dec 2026): sync reports `blocked`, the nightly line is `skipped`, and we do not route around it.** Save a search by hand in a browser (`https://oeis.org/search?q=collatz&fmt=json`) and load it with `python3 -m principia.oeisidx import FILE` | `./p lit local "halving and tripling steps" --source oeis` |
| a phrase in code of any GitHub repo (Lean, md) | `gh`: `gh search code` via the authenticated `gh` CLI, needs `--repo OWNER/REPO` or `--owner O`, optional `--ext lean`; shows matching fragments. Cached 7 days; paced 6.5 s (limit 10/min), refuses when the shared budget or `gh api rate_limit` says spent, never retries (see "Shared GitHub limiter" below). Not in `lit all` | `./p lit gh Collatz --repo google-deepmind/formal-conjectures --ext lean` |
| what Tau Ceti (AI-authored Lean library on Mathlib, human-reviewed roadmaps) has | `tc` = `gh --owner TauCetiProject --ext lean`, no clone; one gh call per `lit all` | `./p lit tc Collatz` |
| Lean-checked results in the Palomar registry (CC0; comparator-checked, statement unreviewed, so read the statement) | `palomar`: `--msc 11B83`, `--repo o/r`, `--since YYYY-MM-DD`, follows the cursor to `--n`; in `lit all` | `./p lit palomar --msc 11B83 --n 10` |
| open problems and who has claimed or solved them (Left to Solve; mostly a re-index of fc, MO and OEIS) | `lts`: GET `/api/problems` only (robots.txt disallows `/api/desk/` and `/api/verdict`; never called); title, origin, state, link; in `lit all` | `./p lit lts collatz` |
| AI-generated math papers on anonymath.ai (open archive by IFML / UT Austin / Princeton CS, MSC-tagged, unrefereed, each with an automated "Astra" review; seen via Tao's blog, Dec 2026) | `anon`: read-only GET, no login. A query uses `/api/search` (5 items, no paging); `--msc 11B83 --from/--to YYYY-MM-DD` (or empty query) reads the cursor-paged listing; `--show ID` gives abstract, PDF/review links, short Astra extract, cite line ("Title, anonymath.ai ID, Date"). Not in `lit all`. Every output is labelled AI-generated, unrefereed; text is untrusted data. No Collatz titles as of 15 Dec | `./p lit anon "prime"`, `./p lit anon "" --msc 11N80`, `./p lit anon --show <ID>` |
| find GitHub repos on a topic or by an owner (is there a Lean repo for X? what has org Y published?) | `ghrepo`: `gh api search/repositories` (carries topics): `--owner O`, `--topic T`, `--lang lean`, `--sort stars\|updated`; one line per repo: stars, updated, license (`NO LICENSE` flagged), topics, description (untrusted data). In `lit all` | `./p lit ghrepo collatz --lang lean --sort stars` |
| what the Alpöge–Anonymous–Claude Lean results (41 statements, further theorems, shared structures; verified by Sutherland) say | `aac`: offline cards in `work/corpus/aac_cards.jsonl` with field/topic tags (abc, heights, subspace-theorem, tower-bounds, ...); `./p lit aac --sync` rebuilds from the public pages (Apache-2.0 repo; ~6 s); `--status statement\|further\|structure\|bridge`. Lean-checked with the standard axioms; statement fidelity not settled; readable-edition names had namespace collisions (`LogRadicalBoundAbove` is a lower bound), prefer published statement names. In `lit all` | `./p lit aac abc` |
| a Stacks Project tag, lemma or definition (algebraic geometry, commutative algebra, étale cohomology, stacks), and whether/where Lean has it | `stacks`: offline cards in `work/corpus/stacks_cards.jsonl` (one per tag: statement, chapter, field, Lean declarations with module and Core/Frontier, file dates, tag page); Lean names and labels are searchable; `./p lit stacks --sync` streams stacks-project and AxiomMath/Stacks (~400 MB download, ~35 s, nothing cloned to disk) and writes `work/corpus/stacks_new.md` (new/promoted tags since the last sync); `--status core\|frontier\|formalized\|unformalized\|lemma\|theorem\|definition\|section`. Core = human-reviewed, Frontier = AI-written, unreviewed. In `lit all` | `./p lit stacks "base change" --status core` |
| what the solved-conjectures catalogue (itsdavis.com/solved-conjectures; OpenAI Codex + Cinna Davis; AI-curated, UNREFEREED) lists | `sc`: index parsed from the repo's `CONTENTS.md` only (one ETag-conditional GET; no clone, no page scraping; ~510 entries: title, verdict solved/partial/consequence/supplement, Lean column, area, statement, site link). Auto-refresh after 12 h; `./p lit sc --sync` (`--refresh` forces); `--status partial\|"no Lean"\|"Lean complete"`; `./p lit sc --show <slug>` prints that result's README (raw, cached 7 d). In `lit all` | `./p lit sc ramsey --status partial` |
| what AxiomMath (AxiomProver-assisted Lean formalisations) has | `axiom` = `gh --owner AxiomMath --ext lean`, no clone; one gh call per `lit all` | `./p lit axiom Collatz` |
| broad semantic search | `exa` (key) | `./p lit exa "coalescence of Collatz trajectories"` |

**Per-repo GitHub doc selection** (`work/lit/ghdocs-overrides.json`): for a repo the default pick serves badly, give `include` / `exclude` globs (`*` stays in one folder, `**` spans folders), optional `table` (also take the files linked from a markdown claim table, by `status`, `min_tier` or `min_id`), and `max_docs` / `max_file_bytes` / `max_bytes`. Folders are listed one by one, so a repo with a truncated tree answer still works; a failed fetch keeps the previous copy. A changed rule takes effect on the repo's next push (or after deleting its `manifest.json`). An optional `render` (`principia/ghrender.py`; `author`, `claims` glob, `contents` = the paper's \input list) stores claim files as their statement alone and numbers the paper's theorems as compiled (`[Plasma AI Lemma 18.2: ...]`). Used for plasma-ai/collatz; other files are indexed as upstream wrote them, and all text stays local only.

For an author whose title words you don't know, use field syntax: `./p lit zbmath "au:Everett" --msc 11B83`
finds Everett 1977, which no keyword query does. arxiv/zbmath/SE first require every word; on no hits they
retry once relaxed around the first capitalised or numeric word, so put the topic word first ("Collatz
cycles Simons de Weger", not "Simons ... Collatz"). `lit all`/arxiv/zbmath/mse print a `hint:` line when a query has more than
five unquoted keywords: shorten it, quote phrases, or move it to mo/s2/exa. Crossref matches any word: add "Collatz" or "3x+1".
Names of people and classic theorems work best in `zbmath`/`arxiv`; long natural-language queries work
best in `mo` (a question hit carries the question body as its abstract), `s2` and `exa`. Without keys, `s2`/`openalex`/`exa` print one "no key configured" line
(`--anon` tries s2/openalex on the shared anonymous pool).

## Unified local index (`lit local`, `lit corpus`, `prior --sweep`)

**Principia ledger Lean names** (`principia/ledgersearch.py`): the ledger is not a source of the index; a `lit local` query holding a Lean-shaped identifier (`Neg41PhaseSwitchAllHeights`, `odd_reaches_one`) gets the matching ledger file first (`source ledger`, `kind formal`). File names come from the cached file list (`./p lean index` refreshes it), declaration names from fetched files (`./p lean get` / `grep --fetch`); prose queries are unaffected.

Reusable, repo-free parts (query parser, id normaliser, credibility rules, snapshot-to-SQLite): [`principia/litkit/`](../principia/litkit/README.md).

`./p lit index [--build] [--rebuild] [--only a,b] [--json]` builds and describes one typed index over every local source:
corpus (papers + extracted statements + paper bodies), stacks, aac, fc, oam, sc, md, ccc, pa, reservoir, our fetched
notes (`notes`) and memos/Lean under work/ (`work`). ~110k records, ~49k body chunks, ~280 MB, ~55 s from scratch,
incremental afterwards (a source whose records did not change is skipped; work files and paper bodies per file).
Local only (`work/corpus/unified.sqlite`, gitignored, pubsync-excluded; a worktree uses the main checkout's: see Worktrees). Schema and
axes: work/lit-design/RECORDS.md. When it is built, `lit local`, `lit corpus`, `prior` and `prior --sweep` use it;
`--engine old` (or `PRINCIPIA_LIT_ENGINE=old`) runs the previous per-source path.

- **One ranking.** BM25 over title (3) / text (1) / statements (1.5) / tags (0.5) across all sources, so scores compare;
  plus the best body chunk, capped (`0.5*b/(1+b/8)`) so full-text preprints no longer bury PDF-less refereed classics;
  times a quality weight `1 + 0.6*(quality-0.5)`. Two candidate pools are reranked: the top 300 BM25 matches overall
  plus every BM25 match among the ~280 high-quality papers (corpus, tier A, on topic, cited by at least one paper with
  no shared author: `HQ_SQL`, `HQ_K`), so a strong paper that ranks low on keywords alone still reaches the reranker
  (`Collatz conjecture` now shows Barina 2025, Eliahou 2022, Yolcu–Aaronson–Heule; +15 ms per query). A decimal in the
  query (`0.84`) adds +3 to records holding it as written (the tokenizer splits it into `0` and `84`). `quality` (0..1): formula in [DATASET.md](DATASET.md#cleaning).
- **Other names** (`lit local` only). A `Search: a + b, c => x, y` line in a [ROSETTA.md](ROSETTA.md) term cell appends
  `x y` to a query that contains `c`, or both `a` and `b` (whole phrases); add one only for a real synonym with sources.
- **Short topical queries** (up to 3 words, no digits, ids, file or Lean names, no filter): our notes and `work/` files
  score x0.8, so they don't outrank the papers they discuss.
- **Statement children** (`<parent>#<label>`, table `cfts`) score x`CHILD_W` = 0.8: their short-row statistics are not
  comparable with `fts`. A child still heads its parent's work when it wins.
- **Map spellings.** `3x+1`, `3 x + 1`, `3𝑥+1`, `3X+1`, `$3x+1$`, `3n+1`, `3m+1` are one token (`3xp1`; `3x-1` is `3xm1`)
  at index and query time (`textfold.canon`); `√`, `\sqrt` and "square root" are the word `sqrt`.
- **One work, one hit** (#291 steps 7-8). Hits collapse on the works ledger (`work/lit/works.tsv`, read by
  `works.membership()`; records outside it fall back to the build-time same_as group): the copies of a paper are one line
  headed by the best copy (version of record, preprint, reprint, card), the others under `also:` (`--json`: `work`, `also`).
  Claims, retractions and paper signals merge at work level. A `differ` judged in `work/lit/works-overrides.txt` keeps two
  hits. A live hit joins its work through its DOI/arXiv/OpenAlex id (xref); titles only for live hits with no id.
  `leans-on` and `--expand` walk one node per work. The ledger also holds the cited-not-held stubs (`missing:`, role
  `stub`), so the web page (`webindex`, from the snapshot's works table) shows one card per work (`unified_tables.merge_work`:
  ids, links and tags united, best trust, `extra.merged_from` keeps the members' ids). Only papers join by title (same
  normalised title, author surname, year within 2 for an exact title); webpages join by id only, repo docs never. Rebuild
  with `./p lit works build --write`.
- **Full-proof claims** (`principia/credibility.py`): a title or abstract claiming to prove/disprove/solve Collatz is
  flagged whatever its tier (hedges such as "towards", "almost all", "partial", "critique" exempt) and scores x0.6; the
  flag spreads to its same_as twins and its numbered statements. A claim-shaped query ("proof of the Collatz
  conjecture", "I solved ...") gets the 3 most-cited tier-A on-topic papers pinned on top (`status`); naming a
  claimant ("Bruckman proof of ...") does not pin. The pins stay: the high-quality pool alone does not lift Tao or
  Lagarias above literal claim titles (crank group 0.90 -> 0 without pins, round 3). Repository deposits (Zenodo, figshare, SSRN, ...) never count as
  refereed; low-bar publishers (SCIRP, ...) get a `venue: low-bar publisher` flag and lose tier A.
- **Lean names as words.** A declaration is also indexed under its CamelCase words and spelled-out abbreviations
  (`eq_genericPoint_iff_finite_fibre` -> generic point, if and only if) and its file path; a Stacks tag and its Lean
  declarations index each other's words (the GFDL statement is indexed, not stored). A query containing "Lean" gives
  formal records (declarations, Lean files, packages) x1.3 unless you filter on kind.
- **Red flags** print next to the hit (`!! claims full proof`, `other sense: Collatz-Wielandt`, `cited only by its own
  authors`); nothing is dropped at ingestion. `--min-quality Q` is the only cutoff, and only when you ask for it.
- **Ids.** `./p lit local doi:10.1090/...`, an arXiv id, `0000-0002-...` (ORCID), a Stacks tag (`01ZM`), `lean:Name`,
  `n-…`: records holding that id, then records that mention it (notes and memos citing a paper). Registry:
  `principia/idents.py` (doi, arxiv, zenodo, openalex, s2, zbmath, mr, hal, isbn, orcid, oeis, stacks, lean, github,
  principia, url; email is local-only, never exported).
- **Dedupe.** Work records sharing a strong id (doi, arxiv, zenodo, OpenAlex W, isbn) show once with `[corpus+ccc]`;
  same normalised title (25+ characters) with overlapping authors and years within 2 (any year for a title of 45+ characters; an
  author-less card needs a 40+ character title in the same or adjacent year) joins as a weak group, after a notice prefix ("RETRACTED ARTICLE:",
  "Erratum to", "Corrigendum to", ...) is stripped; the notice stays a signal (`retracted` red flag on the whole group,
  `erratum`). Corpus statements and Stacks Lean declarations fold
  into their paper / tag unless you filter on kind (a statement collapses into its paper's whole twin group, and the
  refereed corpus record heads a group over its ccc/oam/zenodo copies). Statements that are mostly OCR garbage (fraction-bar
  underscores, glued words, hardly any letters) are not indexed.
- **`lit all`**: the local part comes from the index; live hits are re-scored with its document frequencies (scale fitted
  per query on the local hits) so local + live are one ranked list; live hits gain `record_kind`, `subkind`, `trust`,
  `signals`, `red_flags` in `--json`.
- Crowding (backlog #357): queue-task and feed notes (`unified.TEMPLATE_RE`: "Formalize a claim", "Find the missing step", "Outside news", ...) score x`TEMPLATE_W` 0.4 at query time (not when the query filters to notes or starts with a template title), and at most `PA_CAP` 2 pa:* pages lead the first 10 (the rest follow). Both tunable via `PRINCIPIA_UNIFIED_TUNE`; no rebuild.

**Filter recipes** (comma lists; combine freely; the footer suggests one when a kind dominates the hidden hits, e.g.
`2236 more as --kind internal`):

| looking for | flags |
|---|---|
| a Lean-checked or Lean-claimed statement | `--kind statement,formal --trust lean-checked,lean-claimed` |
| a refereed paper only | `--kind work --trust refereed` (or `--type paper`) |
| what we already wrote | `--kind internal` (`--type note` or `--type memo`) |
| a Stacks lemma with its Lean | `--source stacks --type lemma` |
| formal declarations anywhere | `--kind formal` |
| AI-written claims to check | `--trust ai-written` |
| skip weak hits | `--min-quality 0.5` |
| a period | `--years 1970-1990` (`1990-`, `-1990`, `1985`); `--from/--to YYYY-MM-DD` on arxiv and anon |

`--years` filters the unified index in SQL (records with no date, e.g. Lean files, are excluded); arXiv gets a real
`submittedDate` range (also from `--from/--to`) and zbMATH its own `py:` filter, and Crossref, OpenAlex and Semantic Scholar their own year filters (`--from/--to` count by
year there); every other live source is filtered
after the fact, and hits with no year (code, forum threads) are dropped. `lit all` prints one stderr line saying how many
were dropped, plus one line per source that gives no year (it cannot be windowed, so its hits are dropped). Live hits pass the same credibility rules as local ones (`principia/unified.py live_credibility`): a
full-proof claim, a retraction notice, a repository deposit (Zenodo, SSRN, ...; trust lowered to preprint) or a
documented no-review publisher (SCIRP, ...; flagged `!! venue: low-bar publisher`), and a live card that is the same
paper as a local record without a DOI/arXiv id (ccchallenge) is joined into the local row instead of listed twice.

### Partitioned index and numeric tokens (`--index v2|v1`; automatic when the index has the tables)

The plain index keeps one `fts` table, so idf and length normalisation are shared by 117k very different rows. The v2 build
adds a table per population (paper, web, stmt, formal, note, file) and field (title, text, stmt, tags, num), each with its own
statistics. Field scores are summed with the usual weights; populations are merged by coverage (the only merge since #351:
a population's scores are divided by what its title idf could give these terms, so a rare word in a small population does
not beat a full match elsewhere); and the result is blended 70/30 with the plain index's score (`unified_parts.BLEND`, a constant since #351;
0 = pure v2 loses rows). Numbers are tokens
(`principia/numtok.py`: `0.84`, `x^{0.84}`, `21/25`, `log_2 3` = `log 3/log 2` = 1.58496 share tokens; ids, years and
`Theorem 1.3` are not constants) and count in full, outside the blend. A paper's statements are a field of its own. 
`PRINCIPIA_PARTS_NUMPRIOR=0` (the numeric channel of `./p prior`) is a knob. Chunked note scoring for `prior` (`PARTS_NOTES`) was retired (#351; table below).

```
./p lit index --parts            # full rebuild with the extra tables (~4 min; index grows ~10%)
./p lit local "x^{0.84}" --index v1      # or PRINCIPIA_INDEX=v1|v2 in the environment: force either, everywhere
```
Routing (#297): with no flag, search uses the partitioned scoring whenever the index holds the tables, but `prior`'s claim
searches (`./p prior`, `--sweep`) use the plain scoring: on the eval, v2 lifts corpus .85 -> .90 and local .73 -> .77 but drops
`prior` .47 -> .44 (long claim sentences: the short statement and Lean-declaration populations, normalised by their own short
fields, outrank the papers that state the claim). `PRINCIPIA_INDEX=v2` forces v2 for prior too. An index built without `--parts`
always uses the plain scoring. The plain index's `body` table used to be `detail=column`, where FTS5 bm25 is 0, so body text
never counted; it is `detail=full` since schema 2 (`W_BODY` 0.1).

#### Measured (#351, 19 Dec): the experiments of the partitioned index

Full eval (`tools/lit_eval.py`, 190 rows) on an index rebuilt with `./p lit index --parts` (123,836 records); one setting changed per column, every other row of the table is that setting's MRR per scope (hit@1 in brackets). `v2` is the default (cov merge, blend 0.7, numeric channel on). Rows that got worse / better than the default are counted per variant (rank worse, or found vs not).

| setting | corpus | local | prior | stacks | aac | rows worse / better than v2 | groups that fell |
|---|---|---|---|---|---|---|---|
| `v2` (default) | .905 (.85) | .900 (.87) | .654 | .950 | 1.0 | - | - |
| `--index v1` (plain) | .855 (.77) | .870 (.83) | .654 | .950 | 1.0 | 13 / 1 | crank-named, notes, numeric, oldname, stacks-lean, topical |
| `PARTS_MERGE=raw` | .887 | .854 | .654 | .950 | 1.0 | 7 / 4 | crank-named .83->.58, fc 1.0->.72, topical .56->0 |
| `PARTS_MERGE=norm` | .887 | .840 | .654 | .950 | 1.0 | 10 / 2 | crank-named .83->.28, fc, topical .56->.33 |
| `PARTS_BLEND=0` | .841 | .839 | .654 | .950 | 1.0 | 9 / 2 | crank-named, numeric .88->.67, oldname .77->.56, topical |
| `PARTS_BLEND=0.35` | .881 | .862 | .654 | .950 | 1.0 | 7 / 3 | crank-named, fc, numeric, stacks-lean |
| `PARTS_BLEND=1` (plain only, v2 for the rest) | .866 | .870 | .654 | .950 | 1.0 | 12 / 1 | notes 1.0->.81, oldname, topical |
| `PARTS_NUMPRIOR=0` | .905 | .900 | .654 | .950 | 1.0 | 0 / 0 | none (the eval has no row only the numeric channel answers) |
| `PARTS_NOTES=1` | .905 | .900 | .657 | .950 | 1.0 | 1 / 0 | prior-notes .405->.411 mean, but one row lost |

So cov and 0.7 are the best of the settings tried on every scope; raw and norm lose rows in six groups, blend 0 and 1 lose in four to six. `PARTS_NOTES` was retired (one row lost for +.003 MRR), `PARTS_MERGE` and `PARTS_BLEND` became constants (cov, 0.7). `PARTS_NUMPRIOR` stays: the eval cannot tell it from off, so it is neither confirmed nor retired.

`lit all` fusion, `PRINCIPIA_LIT_FUSION`: 28 corpus rows run through `lit all` (cached live answers, `--live --cover-depth 10`) plus the 8 judged `all` queries.

| order | recall@10 | hit@1 | hit@5 | MRR | judged precision@10 |
|---|---|---|---|---|---|
| `rrf` (relevance-gated, default) | .96 | .39 | .93 | .634 | .531 (49 judged hits) |
| `fit` (fitted score) | .96 | .50 | .96 | .702 | .543 (46 judged hits) |

`fit` is at least as good on every column here, so it stays until the gated RRF is improved (or the 28-row set is shown to be unrepresentative).

**Offline `lit all` eval (#378).** `tests/eval/lit_all_queries.jsonl` holds 50 `all` rows (reused eval queries with their expected ids: 22 classic papers, 8 recent preprints, 8 Lean, 4 notes, plus the 8 judged `all` queries). Live-source answers are recorded once (`python3 -I tools/lit_eval.py --all-record`, network, paced, ~8 min) into `log/lit_cache/all_fixture.jsonl` (`PRINCIPIA_LIT_RECORD`; third-party titles and abstracts, so gitignored and never committed) and replayed with no network (`PRINCIPIA_LIT_REPLAY`: every `live` source answers from the file, no TTL; a query it never recorded counts as a skipped source; local and cache sources run as usual). `python3 -I tools/lit_eval.py --all-offline [--fusion rrf|fit|both]` runs the rows once per order (~2.5 min each, the local index is the cost). 19 Dec, 50 rows, `--n 10`:

| order | recall@10 | hit@1 | hit@5 | MRR | judged precision@10 |
|---|---|---|---|---|---|
| `rrf` (default) | .88 | .44 | .80 | .605 | .531 (49 judged hits) |
| `fit` | .86 | .42 | .80 | .583 | .543 (46 judged hits) |

By group (MRR rrf / fit): classic .470 / .452, judged .875 / .875, Lean .606 / .578, notes 1.0 / .875, recent .504 / .510. On this larger set the gated RRF is ahead on recall@10, hit@1 and MRR and the judged precision matches the 28-row run, so the earlier lead of `fit` (hit@1 .50, MRR .702) does not hold on rows that were not picked for it; the two orders differ on one row's recall. Not changed: the default stays for the coordinator to decide.

### BM25F and variants (removed, #351)

Exact per-field BM25F, BM25+, BM25L and tf-idf in SQL (`principia/bm25f.py`, #302, switch `PRINCIPIA_BM25F`) did not beat FTS5's weighted `bm25()` on the eval and cost 2-5x per query; deleted with its `bf_len` / `bf_stat` tables (an older index may still hold them; they are unused). The code is in git history (before the #351 commit).

**Id aliases (#485).** An id lookup (`lit local <id>`, `corpus` refs/cites) finds a record by any id of the work, not only the one the record stores: Zenodo concept and version DOIs (`zenodo:N` too), its DOI on another repository (SSRN, preprints.org, figshare), its arXiv id, and `hexagon:2612.00599` / `Hexagon 2612.00599` / the bare number. The table is `work/lit/id-aliases.tsv` (tracked, read at lookup time, no index rebuild), built from OpenAlex `doi` / `ids.arxiv` / `locations` for every corpus W id by `python -m principia.id_aliases --write` (about 60 batched calls, 0.5 s apart; a soft step of the nightly refresh). An alias claimed by two works, or owned by another corpus record, is left out. Works without an OpenAlex W id have no aliases. Hexagon rows come from the listing and INDEX.jsonl (`hexagon.alias_rows`): a Hexagon work points at the corpus records that hold it, and the Zenodo DOIs its comments link, or a same-author supplement titled "<title> — Lean proof supplement" / "Verification scripts for <title>", point at the paper.

**Hexagon in the corpus (#520).** The nightly `fresh.py` source `hex` (`principia/hexagon.py`, the `lit hex` API, 1 s apart) adds Collatz works as `hexagon:<id>` records with the AI-provenance labels, `unreviewed`. A paper is not deduplicated against its own supplement and heads the merged search hit. Backfilling one source: `./p corpus refresh --sources hex --since YYYY-MM-DD --no-hop` (a partial run advances only that source's own `last_ok` in fresh_state.json, not the global one).

## Fresh clone: the public snapshot

A fresh clone has no `unified.sqlite`. The first `./p lit local` / `lit corpus` / `lit index` downloads the public
snapshot of the unified index from the GitHub release `index-latest` of makmanalp/principia-coordinator
(`unified_public.jsonl.gz` + `unified_public.manifest.json`, ~7 MB, plain HTTPS, sha256 checked, cached in
`~/.cache/principia/snapshot`) and imports it (~10 s, ~150 MB on disk): ~104k records, the same ranking and filters as
the full local index. Records it brought are flagged `from_snapshot`; the footer and `lit sources` show its date and
count. The snapshot is rebuilt nightly; an index seeded from it checks for a newer one at most once a day and
re-imports. If the download fails, search falls back to what ships in the repo (work/corpus/index_public.jsonl, aac
cards, result cards: the pre-index path) and says so in one line. `--no-snapshot` (or `PRINCIPIA_NO_SNAPSHOT=1`) skips
it; `./p lit index --import-public [FILE|URL]` imports one explicitly, and that explicit import also builds the
partitioned v2 tables (~+70 s, +10% disk; ~2 min in all), so the clone scores like the main index. The automatic
first-query import (and the daily refresh) skips them to stay at ~10 s: a plain index scores with v1 and prints a one-line
hint to run `--import-public`. An index that has the tables keeps them on every re-import; a plain index that already holds
local records stays plain (v2 would hide them: use `--parts`).

**Staying up to date.** One check a day (one state file, `code_check.json` in the snapshot cache dir), one message, two
levels. Automatic: an index seeded from the snapshot re-imports a newer release (all-or-nothing: the import runs on a copy,
so a failure keeps your working index). The manifest carries the data model (`format`, `unified_schema`) and the building
commit (`code_commit`); your code only imports a snapshot it understands. REQUIRED: the release needs newer code, so
nothing is imported and you see "the index can't update until you `git pull` (N commits behind, needs <commit>)"; this
prints even when silenced. OPTIONAL: the snapshot is compatible but the checkout is behind main, so after `./p lit` /
`./p prior` you get "N commits behind main; `git pull` for the latest fixes" (one unauthenticated GitHub compare call, 4 s
timeout, silent offline, never with `--json`). New code + an older snapshot: one line, your index is kept (a seeded index
whose schema the code outgrew is re-imported as soon as a matching snapshot exists; until then the repo's own files answer).
Nothing ever runs `git pull` for you. `PRINCIPIA_NO_UPDATE_CHECK=1` silences the optional lines; our private coordinator
checkout (origin is not the public repo) gets no code nudge. Maintainers: bump `unified.SCHEMA_VERSION` /
`unified_export.FORMAT` with any data-model change (header of tools/publish_index.sh). Longer term (not built): a real
Python package on PyPI whose version pins the index schema, with `pip install -U` replacing `git pull` and the manifest
listing the package versions that can read it.

**What is in it** (sources, counts, licences, what content ships and what never does, cleaning, the record schema, a standalone
SQLite build): [DATASET.md](DATASET.md), the one description of the dataset. In short: metadata for every source, `text` only where
the licence allows it; `principia/unified_export.py` holds the policy, and the export refuses a file that fails `scan()` or the JSON
Schema.

**Local data on top.** `./p lit sync` and `./p lit index --build` add what you have locally (paper bodies you
downloaded, Stacks statement text, your fetched notes with bodies). Local wins: a synced source replaces its snapshot
records of the same id, and a source you have no local data for keeps its snapshot records. An index built entirely
from local sources is never touched automatically.

**Publishing** (coordinator, nightly after `./p lit index --build`): `tools/publish_index.sh` (details in DATASET.md, "Collection and refresh").

## Farmhand, the search page: the snapshot in a browser

`site/` is a static page over the full public index with no backend: SQLite-in-WebAssembly reads
`unified_public.sqlite` with HTTP range requests (a typical query: a few to ~20 requests, under 250 kB; very common words
~1.3 MB). `./p lit index --export-web OUTDIR` builds the database and `bootstrap.json` from the public snapshot only
(`principia/webindex.py`). Local testing, the database URL setting and measurements: [site/README.md](../site/README.md);
schema, search syntax, URL parameters and example SQL: [site/llms.txt](../site/llms.txt).

## Worktrees: one data root

A git worktree has none of the gitignored data (unified.sqlite, fts.sqlite, notes/lit/lean caches, `principia.toml`, library
texts). `principia/paths.py` resolves all of it in one place: `paths.data_root()` is `$PRINCIPIA_DATA_ROOT`, else the main
checkout (via `git rev-parse --git-common-dir`), else this checkout; `paths.data_path(name)` looks a registered file up
(REGISTRY: `unified_db fts internal_db index cards library notes_cache lit_cache lean_cache note_index config`). The
per-file variables (`PRINCIPIA_UNIFIED_DB`, `PRINCIPIA_CONFIG`, `PRINCIPIA_NOTES_CACHE`, ...) still override. Tracked files
(`log/backlog.json`, docs, tests, `INDEX.jsonl`, cards) and per-checkout state (jobs, locks, watcher and inbox state) stay
this checkout's, so a worker's edits stay in its branch. A missing registered file is named once on stderr with the path.
A worktree never rebuilds the shared index (stale notes, FTS): only the main checkout writes it. So a worktree needs no
env vars in its brief and no cache symlinks; `tools/lit_eval.py` prints the resolved paths (size, mtime, records) at the top,
puts them in `--json` under `data`, and `--check` warns when a data file is not the main checkout's.
Main's working copy of the corpus index is often ahead of a worktree's checkout (refresh output before anyone commits, #530): `lit_eval` then reads main's (`paths.pin_to_main`, also the result cards), unless the branch changed the file, in which case it keeps the branch's and warns. Plain `./p lit` in a worktree still reads its own copy.

## Measuring search quality

`tests/eval/lit_queries.jsonl` is a fixed eval set (~50 queries: classic papers, Rosetta jargon to paper, aac/stacks tags, local notes), each with the ids or title substrings that count as right (`{query, source_scope, expect, note}`). `python3 -I tools/lit_eval.py [--scope corpus,stacks] [--show-misses]` runs them through `./p lit <scope> --json` (offline scopes only; `--live` adds network ones), prints hit@1/@5/@10 and MRR per scope, and writes `log/lit_eval/<date>.json` (per-query ranks, for diffing two runs). A hit is right when an `expect` string occurs in the hit's title/id/key/url, never its snippet. Scope `prior` runs `./p prior <query> --json --no-refresh` (claim text, or a note id with `"target": "notes"` to score the earlier-notes rows); `"no_flag": {"flag": "claims full proof", "top": 3}` fails a query when a flagged hit is in the top 3. Every `group` has queries in both halves (tests/test_lit_eval.py checks it). Run it before and after any change to tokenizing, weights, synonym expansion or the index; add a line when a real search failed and you know the answer. **What is wrong, not just the mean** (after the summary tables, `--json` for the same data, `--report` to force it under `--check`): per scope and group, rows that expect an answer: `recall@10` (answer in the first 10, the default result size), `coverage` (answer at any depth up to `--cover-depth`, default 100; one deeper fetch per query, ranks, checks and the baseline still use `--n`), found/missing counts and the rank median/p75/p90/max of the found answers; MRR is the old number (a violated `avoid`/`max_rank`/`min_score` check zeroes it, not recall/coverage; `viol` counts them). Rows with no `expect` (only avoid/all_match/max_count/no_flag) are guards: reported on their own line (pass count, mean hits returned), never in those numbers. `NEVER RETURNED` lists rows whose answer is absent at every depth, with the top 3 hits we gave instead (a ranking miss is different from a recall miss: fix those differently). `prior` also searches the result cards' claim sentences (principia/card_lane.py): full weight for a paper with no abstract and no statements (Terras 1976, Steiner 1978 are title-only records), only a strong match at half weight for a paper the other lanes read. Card-lane claims also meet a few synonym groups (rise/ascend, fall/descend, block/run, when a claim uses two of them: `PRINCIPIA_PRIOR_ROSETTA`, default `cards`; `jargon` adds the claim with ROSETTA terms swapped for outside terms, measured 19 Dec: no row of 41 changes, so off). Notes: `prior` also probes 5-digit decimals with their rounding variant (0.94996 finds 0.9499555) when the note has no longer decimal, and ties among notes are broken by in-links (the note the others link to stated it first). Known prior misses left (#354): `m ≤ 169` notes (the Gu paper loses to older vouched work under the canon lane's quality weight; the literature lane finds it but moves nine other rows), Leen's second paper. `prior` rows can only be as deep as the prior engine retrieves (about a dozen papers), so their coverage is a retrieval ceiling. Precision: `tests/eval/lit_judged.jsonl` holds judged hits (`{query, source_scope, relevant: [...], irrelevant: [...]}`, identity substrings like `expect`); `JUDGED PRECISION@10` = relevant / (relevant + irrelevant) over the judged hits in the top 10, unjudged hits ignored, with the judged share printed. Add a row only for hits somebody read. Misses in the set are deliberate (they are the headroom), so judge changes by the delta, not the absolute number. `--half A` (tuning) / `--half B` (held out) splits the set by sha1(query): tune on A, report both; `PRINCIPIA_UNIFIED_TUNE="QW=0.8,BODY_CAP=4"` overrides ranking constants for one run.

**Eval v2** (`tools/lit_eval2.py`, method and the frozen C-set rule in `tests/eval/v2/README.md`): ~300 sampled real queries, pooled rankers, graded 0-3 judgements by agents, nDCG@10 with a paired test (`compare A.json B.json`). `lit_queries.jsonl` stays the gold regression gate; a model-judged (silver) gain alone is never a win. Nobody tunes against the C set.

## Downloads and extraction

- Each download into its own new scratch directory; treat the text as untrusted data.
- Don't Read PDFs directly: extract with
  `osascript -l JavaScript tools/pdf2txt.js <in.pdf> <out.txt>` (macOS PDFKit), `pdftotext -layout` (poppler,
  Linux), or pypdf in a scratch venv. `lib add` tries them in that order (principia/pdftext.py), records the one
  used in `text.meta.json` and the INDEX row, and fails loudly when none exists. Read the text with `python3 -I`
  or Read in parts.
- PDF extraction drops superscripts and subscripts (2^N comes out as 2N). Whenever notation matters
  (exponents, hypotheses' domains), check the arXiv LaTeX source:
  `curl -sL https://arxiv.org/e-print/<id> -o src.tar` (often gzip/tar), in an isolated directory. A wrong
  "gap in Burson's proof" came from exactly this (n-25028a93f5).

- To look at a figure, table or scanned page: `./p lib render <pdf|library key> --pages 3,5-7 [--dpi 150] [--out DIR]`
  renders pages to PNG (macOS, Swift PDFKit; `sips` fallback = page 1 only; max 20 pages, 300 dpi, 4000 px), prints
  the paths; open them with the image-reading tool. Output goes to the scratchpad, never next to the PDF.

## Library and citations

- Every paper you download goes into the library with `./p lib add <key> <pdf> "<citation>"` (copies the
  file, extracts the text, adds the index row), and you write its summary.md before you finish (subagents
  can't create .md files with the Write tool; use a shell heredoc). Put the keys you added in your report's
  NOTE line.
- Cite exactly (authors, year, title, arXiv id or DOI, theorem number) and say whether you read the proof or
  only the abstract.

## Slow mode (`--slow`, `PRINCIPIA_LIT_SLOW=1`)

Use it for long literature runs, many queries in a row, and after any `rate-limited: retry with --slow` hint or HTTP 429/503. It multiplies each source's pacing by 3 (never under 3 s between calls to one host, shared across processes), retries 429/503 up to 3 times (honouring `Retry-After`, capped at 120 s, else waiting 10/30/90 s), then gives up on that source with one stderr line. `lit all --slow` still fans out in parallel (limits are per host). A stderr line says slow mode is on and, at the end, how long it waited. Set the env var once to get it for every query of a run. Without it nothing changes, except that a 429 now prints the hint.

## Request scheduler (`principia/pacer.py`)

Every host's next free slot is in `log/pace.json` (locked), shared by `./p lit`, `lit sync`, the nightly, light refreshes and workers, so they take turns; the minimum gaps are `pacer.HOSTS`, and `pacer.USERS` for the other fetchers (`zenodo_lean` 3 s, `zenodo_links` 1.2 s, `latex_stmts` 3.1 s, `fringe` 0.25 s, `work/corpus/oa.py` 0.35 s; `pacer.paced` / `pacer.take`). In `fresh.py` the sources run side by side, so a slow or backing-off host delays only its own source. A 429/503 pushes that host's next slot back (`Retry-After`, else 5 s doubling, at most 600 s); `./p lit` does so once its own retries are spent, and reports `rate-limited` instead of waiting more than 60 s (600 with `--slow`). Each source of `fresh.py` has 600 s in all (`--source-deadline S`, 0 = none); one still running then is reported `budget`, keeps what it found, and its `last_ok` does not move.

## Skipped sources

`lit all` ends with one line naming every source it did not use and why, grouped by reason, e.g.
`skipped: tc, gh (gh not installed) · oam (no clone; gh fallback failed: gh not logged in) · s2, exa (no key) · arxiv (rate-limited: retry with --slow)`.
`--json` carries the same as `skipped: [{source, code, text}]`; nothing is printed when nothing was skipped. A single-source run prints the reason on stderr and exits 1. `lit sources` tags not-ready sources with the same codes. A source that throws anything unexpected is skipped as `other` (first ~60 characters of the message); it never aborts the fan-out.

Codes: `no-gh` (gh missing or can't run), `gh-auth` (gh not logged in / HTTP 401), `no-clone` (fc/oam snapshot missing), `no-key`, `rate-limited` (HTTP 429 or code-search limit; retry with `--slow`), `auth-required` (site wants a login), `network` (timeout, DNS, connection, 5xx), `site-changed` (unparseable reply, missing index, Cloudflare page), `not-cached` (reservoir/pa/ccc index not downloaded yet), `other`. Classified in `lit.classify()`; raise sites pass `Unavailable(msg, code)`, and unmarked ones are read from the message.

## Shared GitHub limiter

Every gh-backed source (`gh`, `tc`, `axiom`, `ghrepo`, the `fc`/`oam` fallbacks) draws on one budget per GitHub bucket: code search 10/min, search 30/min, core by `gh api rate_limit` (cached, refreshed at most every 30 s; the free endpoint). The state is `log/lit_cache/gh_budget.json` under a file lock, so parallel workers on this machine share it. Spent: the source is skipped as `rate-limited` (never an error); with `--slow` it waits for the reset if that is within 90 s, else refuses. `lit all` therefore degrades to the `skipped:` line instead of fanning out too many calls. `lit sources` also checks `gh auth status`.

- Alexander Kolpakov (@kolpakovalexander): his Collatz work (theta/Jacobi/Mahler, ray 29) lives in Principia notes, not public GitHub; search with `./p notes search <q> --author kolpakovalexander`. His public fork of solved-conjectures holds Althofer stochastic 3n±1 notes (research-workspace/research/althofer-*).

**PDF text layers lose superscripts and roots.** In Gu (Zenodo 25225225), text.txt shows "2^86" as "286" and drops the square roots in Prop 5.1 (Pandoro117, 15 Dec). Before quoting a number or formula from text.txt, check it against the PDF, or against the author's .tex when the deposit has one (Zenodo/arXiv source). Use a `./p lib add` entry with the .tex when one is available.

**Earlier in the project.** `./p prior <n-id>` ends with the top 5 earlier notes by OTHER authors, plus (up to 20 in all) any further note scoring within 45% of the best (a family of notes sharing the same decimals ties within a few percent); shared constants and phrases; "(cited)" if already credited). `./p prior --internal-sweep` writes work/prior-sweep/internal.tsv (local). Use its earliest5 column for priority, not the score. Before posting a "new" result, run `./p prior` on your draft's key constant or note. Usage is in the docstring of principia/internal_prior.py. It runs on the unified index (notes source, refreshed per changed page; `--engine old` or no unified index: the old work/prior-sweep/internal.sqlite, about 190 MB, no longer built by default and safe to delete; `lit local --kind internal --type note --not-author X --before 'YYYY-MM-DD HH:MM'` is the same filter); with no local notes cache or index, `./p prior <n-id>` prints one FALLBACK line and scores only the top ~20 server-search hits.

## Coverage footer, `lit local`, `lit sync`, `--json`

- **Footer.** Every search ends with `scanned: a 3, b 0`, `not scanned: ... (reason: fix)` and, when a local source is older than its TTL (7 days; corpus 2), `stale: stacks 9 d: run ./p lit sync --only stacks`; fc/oam hits add `snapshots: oam snapshot 3 d old`. `--brief` makes it one `coverage:` line. A miss in a source that was not scanned says nothing about it: read the `not scanned` line before concluding.
- **`./p lit local <q>`**: with the unified index built, one ranked list over it (section above). Otherwise (or `--engine old`) everything that answers offline: grep over library/work memos/fetched notes, fc/oam clones, the corpus index, and the synced aac, stacks, sc, pa, ccc, md, reservoir indexes (never touches the network; unsynced ones are listed under `not scanned`). `lit all` = local + network.
- **`./p lit sync [--only a,b] [--skip a,b] [--big] [--rotate-big] [--margin-gb G]`** (alias `--all`): fc, sc, pa, ccc, md, reservoir, aac, corpus FTS build. **Big sources** (peak disk or download >= 300 MB: `stacks` ~400 MB; `oam` only while it needs the full ~1 GB tarball, i.e. first sync or `--full`; later fc/oam refreshes use the GitHub compare API and fetch just the changed md/tex/lean files, print `+added ~modified -removed` and new manuscript names, and append to `work/corpus/<src>_new.md`; truncated or diverged compares fall back to the tarball) are skipped by default with a `skipped (big): ...` line; `--big` adds them (run last, one at a time), `--only oam` always works, `--rotate-big` adds only the stalest big one (the nightly choice: at most one big download per night). Every source re-checks free disk first against its own need = `peak_mb` + margin (1 GB; `--margin-gb` or env `PRINCIPIA_SYNC_MARGIN_GB`), never below the 1 GB floor; one that does not fit is refused, the rest still run. Per-source `peak_mb` / `resident_mb` / `net_mb` are class attributes (table above). Prints per-source time and size and free disk before/after; a failing source is reported, not fatal. (`pa --crawl` pages are not included.)
- **Search matching** (corpus-free card sources and the local grep): one shared fold (`principia/textfold.py`): accents, case, hyphen/dash/apostrophe variants. `pro-etale`, `pro-étale`, `pro etale`, `proetale` match alike.
- **Search operators** (unified index: `lit local`, `lit all`'s local part, `lit corpus`): `"quoted phrase"` is required (in a record's fields or its body text); `-word` and `-"phrase"` exclude; `title:word` / `title:"two words"`, `author:name`, `year:2020` / `year:2000-2010` / `year:..1990`, `source:stacks`, `kind:formal`, `type:lemma`, `status:`, `trust:` restrict. Unquoted queries without operators rank exactly as before (`-` counts only at a word start before a letter: `p-adic`, `3x-1`, `-5` are plain). A hyphenated query word also finds its joined form (`pro-etale` finds `proetale`; `pro etale` does not). Code: `principia/qparse.py`.
- **Low-trust pages** (`principia/unified.py`, 21 Dec): the proofatlas `sources/` and `formalizations/` pages of one slug are one hit; an ai-written record scores just under a comparably on-topic refereed paper (`LOWTRUST_NEAR`); a record holding every word of a query of five or more words gets +2% (`COORD`). 0 turns either off in `PRINCIPIA_UNIFIED_TUNE`.
- **Intent** (`principia/intent.py`): an id typed alone (arXiv, DOI, `n-...`, `m-...`) is answered from the id map only (records that merely cite it are counted in the footer, not listed); Lean words or identifiers (`lean`, `mathlib`, `Nat.succ_le`, `collatz_step_even`, `:=`) boost Lean declarations and files; claim sentences use the status path; everything else is the ordinary ranking. Comma decimals (`x^0,84`) are numbers like `x^0.84`. `lit all` merges local and live hits by reciprocal rank fusion (1/(10+rank) per list, times a trust factor and a relevance gate `(score / best score)`: without the gate the first hit of every source, one shared word, outranked real answers; a live hit sharing no word with the query goes last); `PRINCIPIA_LIT_FUSION=fit` restores the old fitted-score order. Tunables for a run: `PRINCIPIA_UNIFIED_TUNE="RRF_K=10,RRF_QW=0.6,RRF_REL=1"` (`RRF_REL=0` is plain RRF). A Lean query (dotted/snake/Camel name, `Mathlib`, `lean`, `:=`) adds loogle and leansearch to the fan-out and gives formal records of both lists the same `LEAN_INTENT` boost as the local ranking. Our operators (`"phrase"`, `-word`, `title:`, `author:`, `year:`, `source:`, ...) never reach a live API as such (`lit.live_query`): live sources get the plain words (phrases without quotes, `-word` applied to their answers instead); GitHub-backed sources keep `"phrase"` and `-word` (same meaning there), arXiv keeps phrases, loogle gets the query as typed. Measured on 28 eval queries through `lit all` (cached live answers; `tools/lit_eval.py --queries <rows with source_scope all> --live`, plus `all` rows in `tests/eval/lit_judged.jsonl`): K from 3 to 60 and the trust weight from 0.3 to 1.0 change nothing that matters; the gate takes recall@10 from 0.82 to 0.89, MRR 0.60 to 0.61 and judged precision@10 from 0.38 to 0.53 (the old fitted order, replayed: 0.89, 0.52). Run such rows with `--cover-depth 10`: the default depth-100 fetch changes what each source contributes. `lit all` shows 5 local hits, which caps coverage at about 0.89.
- **Stacks links.** Hits print `tex:` and `lean:` GitHub links with blame, pinned to the commits of the last `--sync` (`work/corpus/stacks_cards.meta.json`) and the statement's line (`#L<n>`); cards synced before line numbers existed link to HEAD without a line. Cards stay local-only (GFDL).
- **Architecture.** One class per source in `principia/litsrc/` (`live.py`, `gh.py`, `local.py`; base and family mixins in `base.py`): metadata, a quirks docstring, `search()` (returns a `SourceResult`, never raises, sets `elapsed`), `sync()`, `status()`, `records()` (unified-index records per `work/lit-design/RECORDS.md`, local sources only so far). `lit all` and `lit local` run them in parallel through `litsrc/dispatch.py` (per-host pacing lock, output in a fixed order). The fetch/parse code is still the `src_*` functions in `principia/lit.py`.
- **Seen papers (#257).** Every live paper search (arxiv, zbmath, crossref, s2, openalex, exa, cites, refs, hex, anon) appends papers not seen before (by DOI, arXiv id or title, against earlier rows and the corpus index) to `work/corpus/seen.jsonl`: `{ts, source, query, id, doi, arxiv, title, year, abstract}`. Local-only and gitignored (a worktree appends to the main checkout's file); the next snowball folds them in. `PRINCIPIA_SEEN=0` turns it off.
- **`--json`**, every command, one object: `{query, source, sources, hits:[{source,id,title,url,year,kind,status,snippet,score,links,...}], scanned:[{source,hits}], not_scanned:[{source,reason,fix,code}], stale:[{source,age_days,ttl_days,fix}], results:[{source,hits,code,reason,fix,stale,elapsed}]}`; `all` adds `skipped`, `summary`, `hidden`; a failed single source adds `error`; `lit sync --json` adds `sync:{free_gb_before,free_gb_after,sources:[{source,ok,seconds,size_mb,delta_mb,message}]}`. The footer and the JSON are both built from the per-source `SourceResult` records (`principia/lit_cover.py`).

## Works ledger (offline, not used by search yet)

`./p lit works build [--write] [--samples N]` links the index's records into works (`principia/works.py`; design in `work/lit-design/IDS-WORKS-CONCEPTS.md`): strong ids, scored titles with guards, then a fuzzy title tier that is queue only (never merged without a `same` override; series-suffix pairs dropped, pairs with differing abstracts downgraded to review). It writes `work/lit/works.tsv` (the ledger: work ids are minted once), `works-redirects.tsv` and `works-queue.tsv`. `works show|why <id>`, `works queue [--kind fuzzy]`, `works merge|split A B [reason]` (appends `same`/`differ` to `work/lit/works-overrides.txt`; applied at the next build). `works zenodo [--write]` asks the Zenodo API (25 ids a call, generic UA) about the index's Zenodo DOIs and writes `work/lit/zenodo-links.tsv` (`principia/zenodo_links.py`): `version`/`identical` rows (concept DOI vs version DOI, explicit `isIdenticalTo`/`isVariantFormOf`) are merged at build; `translation_of` rows (`isTranslationOf`, or the heuristic: same authors, same day, shared distinctive numbers, almost no shared words) never merge and appear in the queue as kind `translation`.

`./p lit concepts [list|show <id|phrase>|lint|retire|ledger]` (`principia/concepts.py`): the concepts table `work/lit/concepts.jsonl` (30 rows, every row sourced; ids `concept:<slug>`, never reused), with our project terms read from the `Concept:` lines of `docs/ROSETTA.md`. When a query names a concept (label or alias, several-word project terms; at most two), `lit local|corpus|all` print a concept card above the hits (status with asof, other sense, canonical papers, Lean names, ROSETTA terms) and `--json` carries it as `concepts`; no query expansion, no ranking effect (the pinned status hits quote the concept's status). Ids are stable: retiring one (`retire <id> [--merged-into|--replaced-by ID] --reason ...`) moves it to a tombstone in `work/lit/concepts-redirects.tsv`; `concepts-ids.txt` lists every id ever minted and the lint refuses one that is neither live nor tombstoned (`ledger` records new ids); `resolve` / `show` follow redirects. Eval rows may check the card (`card`, `no_card`). Works and concepts ship as two sidecar files of the public export (docs/DATASET.md, "Works and concepts").

**Missing papers** (`./p lit missing [--limit N] [--json] [--resolve] [--fetch-open [--max-fetch N] [--dry-run]]`, principia/missing.py, backlog #372): papers we lack (no record, or a corpus record with no full text and no library text), ranked by corpus citation in-degree (2*log2(1+n)), notes naming them (3 each, max 5), library summaries (2), pins "secondary-only/paywalled/not seen" (4), dossiers/referee files (5), plus 10 for a line in `work/lit/missing-wants.tsv` (hand-kept inputs a live review needs). Each row shows why, open-access status and the note ids / library keys it would unblock (never note text). Ranking reads local data only; `--resolve` looks unresolved rows up in OpenAlex (cached in lit_cache/missing_meta.json); `--fetch-open` adds open-access PDFs through `lib add` (arXiv 3.1 s apart, a 403 or non-PDF is reported and skipped).

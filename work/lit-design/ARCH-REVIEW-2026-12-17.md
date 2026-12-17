# Literature search: architecture review (17 Dec 2026, Pandoro140)

Scope: the unified offline index (principia/unified.py), `prior` (corpus.unified_prior, internal_prior), the `lit all` merge,
credibility, and the eval. Evidence tags: **[R]** read in code or data, **[M]** measured here (scripts in
`work/lit-design/proto/`, run against the live index, read-only), **[I]** inference.

## Executive summary: the top 3 changes, in order

1. **Partition the index by population and by field.** Today one FTS5 table holds 117k very different rows (25.6k notes
   up to 60k chars, 34k Stacks decls, 2.7k papers with all their statements glued into one column). FTS5's `bm25()`
   normalises by the length of the *whole row*, and takes idf over *all* rows. Both statistics are wrong for every
   subpopulation. This one cause sits behind the full-text-vs-abstract imbalance, statements swamping titles, the
   `collatz_conjecture` miss, and most of the `prior` slowness. Separate tables per population (work, statement, formal,
   internal) and per major field, with scores merged in Python, gave **corpus MRR .783 -> .858 with untouched weights
   (both eval halves improve)** and moved `collatz_conjecture` from **>50 to 3** for a plain-English query. [M]
2. **Put identity and knowledge in data: a works + concepts layer (#285, extended).** The hand-held special cases
   (status pins, LEAN_INTENT, twin joins inside `prior`, `drop_local_twins`, display picking the ccc twin) all encode
   facts about *what a thing is* inside scoring code. With a `works` table (one row per work, its manifestations
   attached) and a small curated `concepts` table (Collatz conjecture, Terras density theorem, cycle bounds, the
   0.9499555 exponent, ...; aliases, status, canonical works, Lean decls, constants), claim queries get an honest
   "status card" instead of fake scores, and old names, Lean lookups and famous constants become lookups.
3. **Rebuild `prior` as a pipeline: typed claim cards -> multi-channel candidates -> a calibrated scorer -> hub
   damping, incremental.** The current additive points (5..9 per shared constant, 0.4 per trigram, ...) don't separate
   classes: the Dec 15 judging found the top scorers were false matches. Constants need types and idf (`196609` is in
   1,202 notes [M]), the 85 judged rows are training data for a 10-feature logistic model, "repeat winners" is the
   known *hubness* problem with a known fix, and a sweep only needs to process the deltas.

Supporting all three is an **eval v2**: graded, pooled LLM judgements of sampled real queries (4,492 logged in
`log/lit_queries.jsonl` [R]), nDCG@10 and a paired test, with today's 142 hand-made rows kept as regression gates.

**Bugs found on the way** (small; see the end): `constants_of` reads arXiv ids, DOI prefixes and Zbl numbers as
constants (still there since the 15 Dec sweep report); corpus statements collapse by *parent id* while their paper
collapses by *grp*, so 539 statements of 49 papers (Tao 2022 included) show up as a second hit for the same work [M].

---

## 1. Structural causes (not symptoms)

### C1. One bag of rows, one set of statistics [M]

`bm25(fts, 3, 1, 1.5, 0.5)` looks like field weighting, but FTS5 multiplies *term frequencies* by the column weights
and then normalises by the token count of the **whole row** against the **table-wide** average. Proof in
`proto/bm25_rowlen.py`: two rows with the same title, one with 3,000 unrelated words of text. With weights (1, 0) (text
weight zero) the title match scores **4.78 vs 0.15**. So:

- **Full text and statements punish the title.** `sync_source` concatenates every extracted statement of a paper into
  its `statements` column (Tao 2022: 24 statements, 7.2k chars [M]). Each linked full text adds statements, so the
  paper's title match gets weaker. That explains why linking 15 classics *dropped* paper search (.761 -> .746): the
  mechanism is length normalisation, not "long bodies are noisy". Metadata-only rows (ccc cards, snapshot imports) beat
  their richer twins on title queries for the same reason: for "the 3x+1 problem and its generalizations", Korec's
  bare ccc card scores ts 24.7 and Lagarias 1985 scores 15.2 [M].
- **Global idf is wrong for every population.** `collatz` occurs in 29,906 of 116,699 rows (26%) but in only 26 of
  52,072 formal decls [M]. For a Lean query it's the most telling word, and the index treats it as near-stopword.
  The same goes for every project word in `prior` (the notes dominate df) and for single letters and boilerplate.
- **Match sets are huge.** OR queries over low-idf words make FTS5 score tens of thousands of rows before the
  source filter applies. A `prior` claim search costs **157 ms per `rec_scores` call vs ~40 ms** for a plain query,
  and 19 claims take 7.3 s, 6.0 s of it in `rec_scores` [M] (`proto/timing.py`, cProfile). That *is* the sweep time.

### C2. Identity lives in the ranking code, not in the data [R, M]

The index has records and a `grp` column, but no entity for a *work* or a *concept*. So each consumer rebuilds identity
on its own: `prior` looks up "the corpus twin of this ccc row" per hit; `lit all` has `drop_local_twins` with its own
title rule; `lookup` sorts twins by trust to pick a display row; `search` collapses statements by `parent` but works by
`grp`, and the two keys disagree whenever a group's root is not the corpus row (**539 statements / 49 papers** [M]).
The twin rule itself is too narrow: it needs the exact same year, so **138 of 254** same-title clusters stay split
(ccc 2005 vs corpus 2004, Zenodo version DOIs, preprint vs journal year) [M].

The same gap explains the special cases. "Proof of the Collatz conjecture" *lexically is* best matched by crank titles:
a per-field index doesn't fix that and neither would any scorer [M: `proto/crank_nopins.py`, both engines rank
claimants first with pins off]. The right answer is a fact about the concept ("open; read these"), and today it's coded
as a score pin. LEAN_INTENT, DEC_BONUS and the abandoned synonym expansion are the same pattern.

### C3. Evidence is added up, never calibrated [R]

Ranking is `text score x (1 + QW (quality - 0.5)) x demotion`, plus status pins. `prior` adds hand-set points per
channel. None of these numbers means anything outside its own formula, which is why:
- the `prior` score doesn't separate same/special/related/false (work/prior-sweep/REPORT.md);
- `lit all` has to fit a per-query scale (median ratio) to compare live and local hits, and `--n` surprises;
- every fix becomes a new constant (QW, PRIOR_QW, CLAIM_W, HQ_K, STATUS_K, DEC_BONUS, FLAG_PENALTY, TRIAGE_PENALTY,
  LEAN_INTENT, INT_W, DEC_CAP, TRI_CAP, BM_CAP...: 14 tunables in `_tune()` alone).
Constants are matched with no notion of rarity or type: powers of 2 and 3, dates (`20261215` in 517 notes), round
numbers, `196609` (1,202 notes) and arXiv ids all count like a genuine shared exponent [M].

### C4. Query intent is detected per case [R]

`credibility.claim_query` (a regex), `"lean" in terms`, `idents.parse`, a CamelCase test in `local_search`: four
intent detectors, each wired to its own effect. Exact-title (known-item) queries have no detector at all, which is why
"almost all orbits of the Collatz map attain almost bounded values" can rank Tao 4th in `lit corpus` [M]. Scholarly
engines treat known-item lookup as a first-class intent.

### C5. The eval measures the fixes it was built from [R]

142 hand-made rows, binary relevance, first-right-hit MRR. Most rows were added with the fix that makes them pass.
6 of the 19 `prior` rows expect the same note (`n-60d84439a0`), so one cluster sets a third of that score. There's no
significance test: a change of one query moves corpus MRR by ~.02. The 4.5k logged real queries and the 85 judged
prior pairs aren't used.

---

## 2. Systemic proposals

### P1. Partitioned index: per-population, per-field BM25 (deep idea #1)

**Design.** Keep `records`, `links`, `idmap`. Replace the single `fts` table with population tables, and inside the
populations that need it, field tables:

| population | rows | fields (own table each where it matters) |
|---|---|---|
| work | corpus/ccc/oam/pa papers (~4.7k) | title (bare title + authors), abstract, tags/venue |
| statement | corpus statements, Stacks tags, atlas, aac, sc, md (~32k) | one row **per statement** (never concatenated into the parent) |
| formal | fc, Stacks decls, aac structures, reservoir (~52k) | name words (CamelCase split), docstring, path/module, linked tag text |
| internal | notes, memos (~27k) | title + key_terms; body as chunks like memos (no 60k-char rows) |
| body | chunks (as today) | per chunk |

A query runs against the populations its filters or intent allow (P5). Each field table gives its own BM25 (its own
idf and avgdl). The field scores add up with today's weights, and a paper's statement evidence is `max` (or a small
top-k sum) over its statement rows, not one long column. The populations are merged by normalising each
population's scores (divide by the population's best score, or reciprocal rank fusion), then quality and the
red-flag factors apply as today.

**What it fixes.** Full text vs abstract (statements and bodies no longer lengthen the paper row); OCR statements
outranking papers (a statement competes with statements, and its paper wins on the paper's own fields);
`collatz_conjecture` (formal idf); `prior` speed (claim searches hit ~10k work+statement rows instead of 117k);
notes no longer set df for papers; snapshot vs local rows behave the same.

**Measured backing** (`proto/bm25f.py`, `proto/population_idf.py`):
- corpus scope, 40 queries, the live code path with only `rec_scores` swapped for per-field tables and today's
  weights 3/1/1.5: **MRR .783 -> .858, hit@1 27 -> 32**, half A .746 -> .848, half B .833 -> .873. Weights 3/1/0.5 give
  .894 (tuned on this set, so treat it as an upper bound); flat 1/1/1 gives .747 (title weighting is what carries
  it, as expected).
- formal: `collatz_conjecture` rank **>50 -> 11** ("Collatz conjecture every orbit reaches one") and **>50 -> 3** ("every
  positive integer eventually reaches 1 under the Collatz map"). The rest of the gap is vocabulary ("one" vs "1",
  "orbit" vs "sequence"): that part is for P2 and P8.
- Changes: 7 queries better, 6 worse, mostly by one rank (old-name queries such as Kakutani/Hasse/Ulam, and
  "density zero set of exceptional integers 3x+1": 3 -> miss), the "topic words in abstract only" class. The abstract field weight and the statement aggregation need one
  tuning pass on half A.

**Cost** M (one worker run: schema, builder, search, merge; the snapshot format doesn't change, import builds the
tables). **Size**: about the same total tokens; FTS5 overhead per extra table is small (docsize ~8 B/row) [I]. The
contentless trick and body chunks stay. **Risk**: the cross-population merge is the new hard part. Use RRF first:
it's parameter-free and robust.

### P2. Works and concepts (deep idea #2; extends #285)

**Works.** `works(wid, title, year_first, authors_norm, signals, best_rid)` + `manifestations(rid, wid, role)`, where
role is one of version-of-record / preprint / deposit-version / card / reprint, like OpenAlex's work + `locations` with
a `primary_location`. Resolution rules: strong ids; Zenodo concept-DOI <-> version DOIs; arXiv <-> DOI relations from
OpenAlex/Crossref (`is-preprint-of`); otherwise normalised-title token Jaccard >= .9 with |year difference| <= 1 and the
same first-author surname. Signals (claims, retraction, venue class, citations by others) are computed once per work.
Display uses `best_rid` (the refereed copy, not the ccc card). Search collapses on `wid` everywhere, which removes the
parent/grp bug class. `prior`, `lit all` and `lookup` share one resolver.

**Concepts.** A small curated table, ~100–200 rows to start, seeded from docs/ROSETTA.md, principia/jargon.py, the
atlas and PRIMER's frontier: `concepts(cid, name, aliases[], status, canonical_works[], formal[], constants[], parent)`.
Examples: `collatz-conjecture` (aliases 3x+1, Syracuse, Kakutani, Hasse, Ulam; status open; works Lagarias 1985, Tao
2022, Terras 1976; formal fc `collatz_conjecture`); `terras-density`; `cycle-length-bounds` (Eliahou 1993, Simons–de
Weger, Hercher; constants 17087915, 68, 91); `h2-log3-2-exponent` (0.9499555...: Lagarias 1990,
Kontorovich–Lagarias).
- A claim-shaped or status query returns a **concept card** above the results ("open; canonical work: ..."), the way a
  knowledge panel works, instead of pinned fake scores. The crank eval rows test the card plus "no claimant in the
  top 3".
- Alias matching becomes a *concept-match feature* (does this record link to the concept the query names?), not OR
  expansion of terms, which is why the earlier synonym attempt helped one query and hurt another [R].
- Lean: query -> concept -> linked decls answers "the Lean statement of X" directly.
- `prior`: a constant or claim that belongs to a concept is reported as "classical: see concept X" instead of being
  matched against 258 notes and 8 papers that share 0.94995 [M].

**Cost** M for works (resolver + table + callers), S–M for concepts (schema S; curation is an LLM-assisted worker run
with review, and it grows with use). **Risk**: false merges (mitigate: keep `grp_weak`-style confidence on
manifestations, never merge across different first authors); concept table drift (it's data: review it like ROSETTA).
**Measure**: dedupe rows, crank rows with pins removed, the formal rows, a new "display picks the refereed twin" check.

### P3. `prior` as a pipeline (deep idea #3)

1. **Claim cards** (per note, cached by note id + body hash): claim sentences minus template text (a sentence
   whose word-shingles appear in more than ~1% of notes is boilerplate: "Nothing here is Lean-checked..." is today's
   first "claim" of n-5cb23ea59a [M]); **typed constants**: id-shaped (arXiv, DOI, Zbl, hex/SHA), date, power of
   2/3, round, known record (837799), known constant (a small table: log2 3, log3 2, 0.7925 = log 3/log 4, 0.9499555, ...),
   generic, each with idf over corpus+notes; object terms from the concept vocabulary (cycles, stopping time, density,
   parity vector, 2-adic, ...); the ids the note cites (resolved to works: "cited prior art", shown separately and
   never counted as discovery).
2. **Candidates** from separate channels: statement population search (P1), work title/abstract search, a real
   **constant index** (`consts(norm_prefix, rid)` built at index time; today a Python loop compares every constant
   with every paper's pool: 597k `num_match` calls per note [M]), concept co-membership, citation neighbours.
3. **A calibrated scorer**: logistic regression on ~10 features (best statement BM25, abstract BM25, max constant idf ×
   type weight, number of independent constants, concept overlap, target hubness, same author series, target quality,
   date order), trained on `log/prior_sweep_judged.jsonl` (85 rows: 41 false, 23 related, 14 special, 7 same [M]) and
   every later judgement. Output: P(same or special). Leakage guard: leave-one-author-series-out CV. Stdlib
   (gradient descent, ~40 lines). Thresholds then mean something ("P>0.3").
4. **Hub damping**: "repeat winners" is *hubness*, a known retrieval problem (some targets are near everything). Use
   a CSLS-style correction: score(note, t) - mean score of t over a random sample of notes, precomputed per sweep.
   It's principled, and it subsumes ad-hoc damping and the "one row per (work, author series)" rule.
5. **Incremental sweeps**: cache results per (note, target-population generation). A nightly sweep handles new
   notes forward, and new papers *in reverse* (the new paper's statements as queries against the notes). Together
   with P1's smaller match sets, the 21/38-minute sweeps become a few minutes of deltas [I].

**Cost** M–L (two runs: cards + constant index + incremental; then the scorer + hubness). **Risk**: the judged set is
small and author-correlated (Kudeba/jackrichards series), so grow it with each sweep's judging (the rule already asks
for this). **Measure**: prior MRR on the eval, AUC of P(same|special) under CV, sweep minutes, "top-target share" (the
share of notes whose best hit is the overall most frequent target).

### P4. Eval v2: pooled, graded, tested

- **Sample** ~300 queries from `log/lit_queries.jsonl`, stratified by scope and intent (4,492 rows: 1,108 `all`, 489
  `corpus`, 481 `local`, 188 `fc`, ...) [M], plus the current 142.
- **Pool** the top 10 of 3 configurations (current; P1; BM25 title-only) and have a Sonnet judge grade 0–3 from title
  + abstract/statement. An Opus/human spot-check of ~10% measures judge agreement. Store as qrels
  (`tests/eval/qrels.jsonl`), each with a judge id and date.
- **Metrics**: nDCG@10 (graded) as the headline, MRR rows kept as regression gates (every fixed bug keeps its row).
  Add a **paired randomization test** per change (stdlib, 1k shuffles) and report p alongside the delta.
- **Implicit signal**: a reformulation within ~60 s by the same worker in the log marks the first query as a
  probable failure. That mines new cases for free.
- **Leakage guards**: the A/B split stays by hash; a frozen **C set** (e.g. 25% of pooled queries) that tuning
  workers never see in `--show-misses`.

**Cost** M (one run; judging is ~6k query-doc pairs at a few hundred tokens each, so watch the budget: run it on
Sonnet, once, then top up incrementally). **Risk**: judge bias toward fluent crank abstracts. Mitigation: the judge
prompt asks for topical relevance only, and trust is evaluated separately by the crank rows.

### P5. An explicit intent layer (small, but it removes the special cases)

One function, `intent(q, filters) -> {id, known_item, author_year, status_claim, formal, topical}`. known_item
fires when a works-title match covers >= 80% of the query tokens; status_claim covers today's `claim_query`;
formal fires on Lean words, CamelCase, `--kind formal` or a decl-shaped query. Each intent picks populations (P1),
a merge policy and cards (P2). LEAN_INTENT, the status pins and the CamelCase test become table entries. **Cost** S
after P1/P2. **Measure**: per-intent rows in eval v2. Known-item should take "exact title ranks 4" to rank 1.

### P6. Learning to rank, kept small (after P4 only)

Semantic Scholar reranks the top ~1,000 lexical candidates with a LightGBM LambdaRank model over ~20 matching and
metadata features (title/abstract/venue/author matches, citations, recency) [web, s2search]. Our version: a linear
model over ~12 features (per-field BM25s, phrase, decimal match, body, tier, pagerank, cited_by_others, flag count,
concept match, population), fitted by coordinate ascent on nDCG (stdlib), with monotone sign constraints (more
citations by others never hurts). Trust then becomes **features**, and QW, CLAIM_W, FLAG_PENALTY and the tier
letters stop being knobs. **Honest:** on 142 binary rows this would overfit. It's worth doing only with P4's
graded pool (300+ queries) and CV by query. **Cost** M.

### P7. Numbers and formulas as typed tokens (cheap, targeted)

At index and query time, emit canonical numeric tokens at several precisions (`n0p949`, `n0p9499`, `n0p94995`), so
FTS matches at the shared precision and DEC_BONUS's phrase hack can go. Evaluate tiny closed forms numerically
(`log 3 / log 4`, `log_2 3`, `log2(3)-1`, `3/2`, `2^{0.05}`) and emit the same tokens: "c > log 3/log 4 ≈ 0.7925"
then meets a paper that writes 0.79248. The known-constants table is shared with P3. **Not** recommended: Approach0 or
MathWebSearch-style formula-tree search. Our formulas sit in OCR text and abstracts, and the payoff is small at
2.7k papers. **Cost** S.

### P8. Enrichment at index time (instead of a model at query time)

What LeanSearch and LeanExplore get from embeddings, they first get from **LLM-written informal statements** of each
declaration. LeanExplore builds them inductively along dependencies, then adds PageRank over the dependency graph
[web]. Our transferable part: generate, once, (a) a one-sentence informal statement for formal decls without
docstrings in the Collatz-relevant files (fc Collatz/Wikipedia/OEIS iterates, the ledger, aac), and (b) "also known as" +
3 key results for works with no abstract (Terras 1976, Steiner 1977, Kurtz–Simon 2007 today [R]). Store them as an
`enrich` field with provenance `ai-written`; they go in the public snapshot only when derived from public metadata
(never from GFDL Stacks text or local full text). Query time stays stdlib BM25. **Cost** S–M (a few thousand items, one
Sonnet run, bounded). **Measure**: the formal and prior rows. **Risk**: hallucinated summaries. Show them labelled,
and weight them below real abstracts.

### P9. Dense or hybrid retrieval: optional, later

Small CPU encoders (all-MiniLM-L6-v2 Apache-2.0, bge-small-en-v1.5 MIT, model2vec static models MIT) fit the budget:
5k works × 384 dims int8 ≈ 2 MB in the snapshot; all 117k rows ≈ 45 MB local [I]. But they need numpy/onnx at query time
(a static-embedding model can be done in pure Python for the 5k works only), and generic small encoders are weak on
symbol-heavy math (a LeanExplore user reports it for bge-base [web]). ARQMath's best runs fused structure/lexical
retrieval with fine-tuned dense models; dense alone was generally *below* the lexical system [web]. **Verdict**: after
P1, P2 and P8 the remaining vocabulary gap is small. Trial it as an optional extra on the prior and formal scopes
only, fused by RRF, and keep it only if eval v2 shows a significant gain. **Cost** M. **Licence**: don't publish
vectors of local-only text.

### P10. `lit all`: merge by rank, not by fitted score

Drop the per-query scale fit. Either (a) reciprocal rank fusion across sources, with quality as a post-factor, or
(b) after P1, score live hits as *transient members of the work population* (an in-memory per-field table carrying
the population's df), so live and local scores really share a scale. Resolve live hits to works (P2) before ranking,
which subsumes `drop_local_twins`. `--n` then means n works. **Cost** S–M.

### What wouldn't pay off (honest list)

- Tuning more constants on the current single-table scorer: the remaining errors come from C1 and C2.
- A cross-encoder reranker on CPU: too slow for 0.1 s/query, and no math-specific model with a usable licence.
- Formula-tree search (Approach0/MWS): see P7.
- Source rankings: P2's work-level signals and P6's monotone features give the trust effect without ranking sources.
- Big LTR (GBDT, many features) before eval v2 exists.

---

## 3. What comparable systems do, and what transfers at our scale

| system | what it does | transferable here |
|---|---|---|
| Semantic Scholar search | Elasticsearch candidates, then a LightGBM LambdaRank reranker over ~20 features (title/abstract/venue/author matches, citations, recency); the model is public (allenai/s2search) | two-stage retrieve -> rerank; metadata as features (P6), not multipliers |
| OpenAlex | works with `locations` (every copy), `primary_location` / `best_oa_location` chosen by rules; duplicate works merged with redirects | works + manifestations, best-copy display rule (P2) |
| zbMATH Open | curated author and serial identity, reviews, MSC; formula search via MathWebSearch (substitution-tree unification, exact formula queries) | curated identity yes (P2); formula trees no (P7) |
| arXiv search | Elasticsearch with field-specific queries (title, author, abstract) | per-field scoring (P1) |
| ARQMath (Approach0, Mabowdor, ...) | hybrids of structure-aware lexical and fine-tuned dense retrieval, fused; the lexical side alone is strong | fusion by rank; dense only if fine-tuned (P9) |
| LeanSearch | informal-language queries, LLM query augmentation, semantic retrieval over informalized Mathlib | informalization at index time (P8) |
| LeanExplore | LLM informal translations built along dependencies + embeddings + PageRank over the dependency graph | P8; dependency PageRank as a formal-population feature |
| Lean Finder | fine-tuned on real user intents | mine our query log for intents (P4/P5) |
| Loogle | type/pattern search over Mathlib | structural Lean search stays separate (#281) |

Sources: [S2 search blog](https://blog.allenai.org/building-a-better-search-engine-for-semantic-scholar-ea23a0b661e7),
[allenai/s2search](https://github.com/allenai/s2search),
[OpenAlex location object](https://docs.openalex.org/api-entities/works/work-object/location-object),
[OpenAlex locations](https://help.openalex.org/data/locations/),
[zbMATH formula search chapter](https://ems.press/content/book-chapter-files/47864),
[MathWebSearch](https://github.com/KWARC/mws/wiki),
[dense retrieval for math IR](https://arxiv.org/pdf/2203.11163), [ARQMath-3 paper](https://ceur-ws.org/Vol-3180/paper-09.pdf),
[LeanSearch](https://arxiv.org/html/2403.13310v2), [LeanExplore](https://arxiv.org/html/2506.11085v1),
[LeanExplore Zulip thread](https://leanprover-community.github.io/archive/stream/113488-general/topic/Discussion.3A.20LeanExplore.html),
[Lean Finder](https://arxiv.org/html/2510.15940v2).

---

## 4. Proposals table

| # | change | fixes | cost | risks | how to measure | fits constraints |
|---|---|---|---|---|---|---|
| P1 | per-population, per-field BM25; statements as rows; notes chunked | full-text imbalance, OCR statements, formal idf, prior speed, notes in df | M | cross-population merge; one tuning pass | corpus/local/stacks MRR; formal rows; prior s/note | yes: stdlib sqlite, same snapshot, ~same size |
| P2 | works + manifestations + concepts | twins, display, collapse bug, pins, old names, Lean concept lookup, classical constants | M (+S curation) | false merges; concept upkeep | dedupe rows; crank rows without pins; new display checks | yes: data in sqlite; concept table public |
| P3 | prior: claim cards, typed+idf constants, constant index, calibrated LR, hubness, incremental | prior .35, repeat winners, boilerplate, single letters, 21–38 min sweeps | M–L (2 runs) | small, author-correlated labels | prior MRR, CV AUC, sweep minutes, top-target share | yes: stdlib LR |
| P4 | eval v2: pooled graded qrels from the query log, nDCG, paired test, frozen C set | small/correlated eval, no significance | M (tokens) | judge bias | judge agreement on spot-check | yes (offline after judging) |
| P5 | explicit intent layer | known-item misses, special-case sprawl | S (after P1/P2) | misrouting | per-intent eval rows | yes |
| P6 | small monotone linear LTR | knob sprawl, trust as features | M | overfit if before P4 | nDCG on C set | yes: stdlib fit |
| P7 | numeric tokens + closed-form evaluation | constants written many ways, DEC_BONUS hack | S | token bloat (cap per record) | prior constant rows, tokens rows | yes |
| P8 | LLM enrichment (informal decls, missing abstracts) | Lean plain English, records with no text | S–M | hallucination; licence of sources | formal + prior rows | yes (index-time only) |
| P9 | optional dense hybrid | residual vocabulary gap | M | weak on math; deps | eval v2, prior/formal only | partly: optional extra |
| P10 | `lit all` by rank fusion / population scoring, works first | live/offline scale, `--n` surprises | S–M | less control per source | `--live` eval rows | yes |

---

## 5. Suggested sequence (worker runs)

1. **Fix + P1 (tooling, Opus or Sonnet, M).** First the two bugs below, each with an eval row (house rule). Then the
   partitioned index behind a flag (`PRINCIPIA_UNIFIED_LAYOUT=v2`), statements as rows aggregated by max, notes
   chunked, RRF merge across populations, and one weight pass on half A only. Gate: no tracked row down beyond noise,
   corpus >= .85, `prior` s/note halved.
2. **P2 works + concepts (tooling + a short curation pass, M).** The resolver (strong ids, Zenodo versions, year ±1 +
   author + title Jaccard), the `works`/`manifestations` tables, collapse on `wid`, best-copy display, a concepts
   table seeded from ROSETTA/jargon/atlas (~100 rows), concept cards for status queries (pins retired once the crank
   rows pass without them), alias matching as a feature. Folds in #285 and the #288 nits.
3. **P3 + P7 prior pipeline (tooling, M–L).** Claim cards, typed constants with idf, the constant index, known-
   constants table and numeric tokens, hubness correction, incremental sweeps; the logistic scorer once the judged
   set passes ~150 rows (each sweep's judging adds to it).
4. **P4 eval v2 (Sonnet judging + tooling, M).** Can run in parallel with run 2. Then P5/P6/P8 are measured on it
   rather than on the hand-made rows; P9 only if a gap remains.

---

## Urgent findings (small, do in run 1)

- **Ids read as constants** [M]: `corpus.constants_of("arXiv:0910.1944 ... 10.4236/... Zbl 0567.10006")` returns
  `['0910.1944', '2603.11066', '10.4236', '0567.10006', ...]`. Both `prior` channels count these as shared constants,
  and the notes hold 806 id-shaped constant occurrences [M]. It was first reported in REPORT.md (15 Dec) and is still
  there. Fix: mask `idents.find_all` spans (and hex/SHA runs) before `NUM`.
- **Collapse-key mismatch** [M]: in `Index.search`, statements collapse by `parent` and works by `grp`. When a work's
  `grp` root is a ccc/oam twin (49 papers, 539 statements: Tao 2022, Lagarias 1985, ...), the same work appears twice
  ("Tao 2022" via ccc at rank 1, its "Theorem 1.3" at rank 2 for the Tao title query). Fix: collapse statements on
  the parent's `grp`.
- **Weak twin rule too strict** [M]: exact year required; 138 of 254 same-title clusters split. Year ±1 with the same
  first author is safe.
- **Eval skew** [R]: 6 of the 19 `prior` rows expect `n-60d84439a0`. Add rows from other judged SAME/SPECIAL pairs
  (REPORT.md has 9).
- **Licence** [R/I]: nothing new is at risk today. For P8/P9: no LLM paraphrase of GFDL Stacks statements and no
  vectors of local-only full text in the public snapshot.

## Appendix: prototypes (work/lit-design/proto/)

- `bm25_rowlen.py`: FTS5 bm25 normalises by whole-row length (title-only weights, long unrelated text: 4.78 vs 0.15).
- `bm25f.py <repo> <unified.sqlite> <queries.jsonl> [wT wA wS]`: per-field re-scoring of `lit corpus` (corpus eval rows),
  ~10 s; prints MRR per half and the per-query rank changes.
- `population_idf.py <repo> <unified.sqlite>`: df of `collatz` (all vs formal) and the `collatz_conjecture` rank,
  whole index vs formal-only.
- `crank_nopins.py`: claim-shaped queries, pins off, both engines rank claimants (P1 doesn't fix intent).
- `timing.py`: per-stage search timings (rec_scores dominates; prior claim searches ~157 ms per call).
All of them are read-only against the live index and build only in-memory tables.

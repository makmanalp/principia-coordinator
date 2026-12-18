# Review: corpus and indexing pipeline (book of Mali, stage 90%)

**Verdict:** keep using it nightly. The part you asked about, joins against unindexed tables, checks out clean. What matters now is that three generations of the same index are still alive, and two settings are decided by hand when they should be decided by data. Fast tests pass (53 in prior_sweep, unified_parts and internal_prior).

## What I checked first

- Every JOIN in unified.py, unified_parts.py, corpus_fts.py and internal_prior.py lands on an index. Examples: `records.id` (UNIQUE), `chunks.rowid`, `pt_chunk.chunk` (PK), `idmap_sv`, `links_src`, `links_dst`. `EXPLAIN QUERY PLAN` on the idmap-to-records join shows `SEARCH ... USING INDEX`. I found no join against an unindexed table.
- The scans I did find are over 130k rows and run only at build or regroup time, so they are fine. They are `files WHERE rid LIKE 'work:%'` (unified.py:1004, 1034, 995) and `signals LIKE '%"grp%'` (unified.py:1111).
- The build is already incremental. `srcsig` stores a content hash per source, and the last build took 0.1 to 40 s per source. The notes source re-reads only changed cache pages.

## What matters most

### 1. The same notes and papers are indexed three times, and the oldest copies are still wired in

Sizes:
- `work/prior-sweep/internal.sqlite`: 438 MB.
- `work/corpus/fts.sqlite`: 158 MB.
- `work/corpus/unified.sqlite`: 534 MB.

The unified index replaced the other two. The internal_prior.py docstring (line 11) says the old internal.sqlite "is no longer built by default and can be deleted", yet the code and tests for it remain. The same goes for corpus_fts.py and the pure-Python `prior()` path in corpus.py:
- internal_prior.py has `build`, `refresh`, `ensure`, `query_terms`, `earlier` and `lookup` (lines 125-280, 401), next to the unified twins `earlier_u` and `unified_lookup`.
- corpus.py still carries `--engine old` plumbing (corpus.py:1105, 1136-1167, 1179-1207), and `PRINCIPIA_LIT_ENGINE`, `PRINCIPIA_PRIOR_ENGINE` and `PRINCIPIA_INTERNAL_DB` still exist.

Inside unified.sqlite the text is also indexed twice. The v1 tables (`fts`, `body`) are 131 MB and the v2 `pt_*` population tables are 100 MB. v2 is only partly in use: the "prior" route forces v1 scoring (unified_parts.py:80-83, "#297: .468 -> .437"), so the sweep reads the v1 tables.

- **Fix:** put a date on the old path. Delete `internal.sqlite`, then drop `--engine old` and the old-engine functions in internal_prior.py and the `corpus_fts` fallback in the next cleanup. Delete the `Pages` fallbacks as you go. Run the eval (`tools/prior_eval.py`) before and after. For the v1/v2 split, write down which route uses which. Drop whichever side loses on the eval once v2 stops losing on "prior" (or v1 stops being the fallback).
- **Why:** "Say it once." Each old engine is a second place where a ranking fix has to be made. A fix made in one place and forgotten in the other produces two answers to the same question, and you see it as a "why did prior say X yesterday" mystery. Old code kept "just in case" also gets tested forever (internal_prior tests and `tests/conftest.py` still build `internal.sqlite`).

### 2. Experiment switches have become permanent configuration

There are 24 `PRINCIPIA_*` environment variables across these files. Tuning ones include `PARTS_BLEND`, `PARTS_MERGE`, `PARTS_NUMPRIOR`, `BM25F`, `DF_MAX`, `LIT_FUSION`, `UNIFIED_TUNE`, `INDEX`, `LIT_ENGINE` and `PRIOR_ENGINE`. Each was a reasonable way to run an A/B test (#297, #302), and PRIOR-SWEEP.md records the wins. But the winners are still behind a switch.
- Every switch doubles the states a nightly run can be in, and only the default is exercised by the nightly. Several of these are read by the search path on every query (`os.environ.get` inside `corpus.unified_prior`, corpus.py:1067, and `unified_parts.enabled`).
- **Fix:** after each eval decision, turn the loser into a deleted branch and keep the winner as a constant with a comment holding the eval number. Do it one switch at a time, starting with `BM25F` ("off by default", unified.py:1437), which is exact scoring that nobody runs. Write the final knob values once into the `eval` docs.
- **Why:** from "build for change, not for every future": a switch is for the length of an experiment.

### 3. The sweep rewrites its whole state file after every note, and trims it by the wrong key

At prior_sweep.py:309 `save_state(... sorted(done)[-50000:] ...)` runs per note, and the file (`log/prior_sweep.json`, 192 KB, 12,018 ids) is rewritten each time. The nightly incremental run is small, so this is fine today. A first full sweep (12k notes) writes about 2 GB, though.
- The cap is wrong. Ids are hashes, so `sorted(done)[-50000:]` drops arbitrary notes, not the oldest. At 50k ids a note could be swept again.
- **Fix:** save every 25 notes (you already print progress there, line 311) plus once at the end. Keep the cap, but trim by `created_at`, or drop it. The `last` mark already prevents a re-sweep.
- **Why:** "don't do the same work twice". Writing and re-sorting the same list per item is the one real instance in this pipeline.

## What is good, keep it

- Hash-based incremental sync per source (`srcsig`, per-page `notepages`). This was the right fix for the slow nightly run.
- The sweep is resumable and lists failures under `skipped` instead of dying (the lesson of the 503 after 12 min). It is tested (388 lines in tests/test_prior_sweep.py).
- PRIOR-SWEEP.md records measured decisions: the numbers behind each rule, an `eval` script that replays judged pairs, and a note that precision did not improve ("37.9%"). That honesty is worth more than the rules.
- Contained messiness: `unified_parts.py` keeps the v2 scoring in one file behind `active(ix)`, so unified.py does not know much about it.
- `unified_export.py` checks for email-like strings before publishing (line ~306). That is a guard in the structure, not in a hope.

## Smaller notes

- unified.py is 1,988 lines. Split along the ingest side (`sync_*`, `regroup`, `child_signals`) and the search side (`Index.search`, `filters_sql`, `rec_scores`). Do it only when you next touch it.
- `filters_sql` uses `json_extract(r.extra,'$.dt')` and `authors LIKE '%x%'` (unified.py:1301, 1317). Both scan, but the pool is already cut by FTS, so no action.
- unified.sqlite stores `signals` and `extra` as JSON text and `regroup` parses and re-dumps them for every group member (unified.py:1100-1144). Fine at 130k rows, but it is the first place to look if the build time grows.
- `corpus_fts.py` uses a lock file (`fts.sqlite.lock`, 0 bytes). Check that a crashed build clears it (`LockBusy` is handled at corpus.py:451).
- Scale: one person, one machine. The big-company version of the indexing story is "one search service, one schema version, old indexes retired by policy". For you that is just item 1.

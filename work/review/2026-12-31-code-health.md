# Code health pass: lit sources, corpus, webindex, Farmhand site (#608)

Kunafa434 (Opus 5.5), 31 Dec 2026. A book-of-Mali pass (`references/review.md`, "smells common in agent-written code" and "when the whole codebase is the problem"; `references/design.md`) over `principia/litsrc/`, `principia/litkit/`, `principia/corpus.py`, `principia/webindex.py` and `site/`. Behaviour unchanged; the fixes are on branch `worktree-agent-a4adde4b8e19157c8`. This file is the part that was **not** fixed: the bigger shapes, ranked, for the ultrareview or a later pass. The pipeline review of the same day (`work/review/2026-12-31-farmhand-index.md`, Doofus417) covers export, release and deploy; nothing here repeats it.

**Stage (step 0).** A 90% codebase: it runs every night and is well tested, so it gets contained fixes. As it is written: "That's a 90% codebase with 1% design behind it, so resist 1% advice like "restructure everything"." Blessed are the small diffs, for they shall be reviewed.

**Overall.** Better than the file sizes suggest. `litkit/` is clean, typed and walled off (a boundary test enforces it), which is exactly "mess is fine if it's contained" done right. `litsrc/` is a tidy registry. Most functions already carry a why-docstring. The pain is concentrated in `corpus.py`, and in the out-of-scope ranking code it shares state with.

## Done in this pass (for the reviewer's orientation)

- Comments: why-docstrings on the nondescript or contract-carrying functions (`corpus.Index` and its id()-identity contract, `load`, `search`, `fmt_hit`, `claims_of`, `prior`, `_short`; `webindex.classify`, the facet blob's byte format, `_varint`, `Pages.page`'s 100-byte header offset; `seen.py`; the three "mark handled" `.catch(() => {})` in `site/worker.js`).
- Dead code: `corpus.main_root`, `corpus.OA_ACCESS`, `site/analyze.js MAX_ROWS_NOTE`, `site/query.js FACETS`. `litsrc.base.KINDS`/`IN_ALL` looked dead and were not: `tests/test_litsrc.py` checks every source against them (a fence; now commented).
- Small refactors, one commit each: `corpus._by_key()` instead of three copies of the same lazy dict (a function, not a method, because test stand-ins for `Index` carry only `.recs`); the full-text host paces named once (`FULLTEXT_PACE`); three silent `except: pass` made loud (prior's notes-cache read, the lit result hooks, Farmhand's hit enrichment; the first two pinned by tests) and one narrowed (`_shared_index` close -> `sqlite3.Error`); the corpus record URL chain in `litsrc/local.py` as a named function.

## Ranked findings (not fixed)

### 1. `corpus.py` does four jobs and shares hidden state between them

`principia/corpus.py` (1430 lines) is corpus search (`Index`, FTS autobuild), citation hops (`hops`), the `--rebuild` fetcher (`fetch_paper` :618, `rebuild` :657), and the whole `./p prior` engine (`unified_prior` at :1171, 87 lines; `prior_main` at :1299, 108 lines, C901 29). They talk through one module dict, `_CACHE` (:49), with nine unrelated keys (`pkey`, `papers`, `prmax`, `key`, `idx`, `fkey`, `fts`, `sigkey`, `fts_shared`), and through lazy attributes set on `Index` by `hasattr` (`_pos`, `_cix`, `_bykey`). `boosted()` (:143) reads `_CACHE["prmax"]`, which only exists because `pagerank()` happened to call `papers()` first: an order dependency nobody wrote down.

- **Smallest useful step:** move the prior half (from `NUM` at :853 to the end) into `principia/prior.py`, keeping `corpus.prior`/`unified_prior` as re-exports so `prior_sweep`, `lit_eval` and tests don't move. Then give `_CACHE` one small class per concern (papers table, loaded index, open FTS) so each cache says what invalidates it.
- **Why:** "Say it once" and "think in end-to-end paths": a reader of `./p prior` today has to hold the search, hops and rebuild code in their head too.

### 2. Three ranking paths behind `lit corpus`, two behind `prior`

`lit corpus` can answer from the pure-Python BM25 (`Index.search`, :304), FTS5 (`Index.search_fts`, :275) or the unified index (`unified_hits`, :733); `prior` from `prior()` (:989, corpus only) or `unified_prior()`. Each has its own weights (title 3 / statements 1.5 / abstract 1, phrase boosts 1.5x+2 vs 0.5x+2 vs +1.5, the 0.4 statement bonus). The eval gate measures only the path that is active on this machine, so the others can rot unseen; a public clone (no INDEX.jsonl) runs a path the gate never sees.

- **Step:** decide which fallbacks still earn their keep (the public-clone path probably does; is `--engine old` still used?). For each kept path add one eval or pytest that runs it explicitly, and delete the rest. As it is written: "Each rule and fact lives in one place."

### 3. `seen.jsonl` is written into the checkout, not the data root

`principia/litsrc/seen.py:24` builds `paths.ROOT / "work" / "corpus" / "seen.jsonl"`, the one local-data path in scope that bypasses `paths.data_path` (house rule in `principia/AGENTS.md`). In a worktree, every live fetch appends to the worktree's own copy, which the next snowball run on main never reads; the worktree is then deleted. Papers found by worker searches are silently lost.

- **Fix (behaviour change, so not done here):** register `seen` in `paths.py` and use `paths.data_path("seen")`; a pytest that a worktree-shaped root resolves to main's file. `paths.py` is being edited by another worker today, hence a finding.

### 4. Silent fallbacks that change results without a line

- `principia/corpus.py:395`: when `corpus_fts.Fts(p)` fails to open, `fts` becomes `None` and every query quietly drops to the pure-Python BM25: a different ranking, same output shape. One `note()` with the error would make it visible.
- `principia/corpus.py:489`: a malformed INDEX.jsonl line is skipped without a count; a truncated index looks like a smaller one.
- `principia/litsrc/seen.py:93`: an `OSError` writing seen.jsonl is dropped (now at least the hook runner would report a raised error, but this one is caught inside).

As it is written: "Silence is not good news." Each wants one stderr line, not a raise.

### 5. `site/app.js` is the one Farmhand module with no tests

The DOM-free modules (`query.js`, `analyze.js`, `progress.js`, `boot.js`, `statslog.js`, `pagestore.js`) are node-tested; `app.js` (1457 lines, 90 functions) is covered only by source greps for two bugs. It is well sectioned. The cheapest gain is to move the pure pieces out of it (state <-> URL at :349, attribute chips at :428, snippets at :477) into a DOM-free module and test those at the stable interface, the way `query.js` already is.

## Out of scope today (other workers' files), noted for the ultrareview

- **`unified.py:44` `SIGNALS_VERSION` is a hand-bumped cache key.** Today's commit a0b1ff5a ("the merge changed signals() but cached sources skipped re-ingest") is the failure it invites. Correct by design: derive the srcsig from a hash of the code that shapes a record (`signals`, `quality`, the record text builders), or add a test that pins a digest of those functions' source next to the version, so changing one without the other fails CI.
- **`prior_sweep.py:153` `fetch_body` duplicates `corpus.prior_text`** (cache, then API, with the same swallowed `except Exception: pass` at :163). One should call the other; `corpus.prior_text` now reports a failing cache read.
- **`unified.py:1533`**: `except Exception: pass` around the missing-stub edges also hides a failing `INSERT`, not just "no stub cache". Narrow it to the missing-cache case. `unified.py:1511` (`corpus.corpus_file` failing) is the same shape.
- **`pub.py:20` `export_dir`**: two `except Exception: cand = None`; a broken config.toml silently means "no export dir". Say which file failed to parse.
- **Complexity hot spots** (ruff C901): `unified.py` `_search` (34), `prior_sweep.main` (32), `prior_sweep.sweep` (25), `chores.run_chores` (24), `unified.filters_sql` (21), `unified_export.scan` (20). `unified.py` at 2765 lines is the biggest file in the package; its ranking half was not read closely by either review today.

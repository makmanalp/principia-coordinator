# Repo review: a programmer's pass over the code (Pandoro164, 19 Dec 2026)

Read-only review of `principia/`, `tools/`, `work/corpus/`, `work/kg/` and `tests/`, with `work/` surveyed at the folder
level. Lens: the book of Mali (`references/review.md`, `design.md` sections 5, 6, 9 and 16). Clickable map of the same
findings: `work/review/repo-review/index.html` (data: `graph.json`). Measurement scripts are ast-based and stdlib; the
numbers below are from 19 Dec, commit `329e57e9`.

**Verdict:** a healthy, fast-growing 90% codebase with unusually good guard rails. It needs a few contained fixes, not a
restructure. The two commit gates have holes that let changes through unchecked, and one 4,480-line file is where most
of the future pain is collecting.

**Stage.** This is a working tool that ships daily (202 commits to `principia/` in a week). `principia/` grew from 8.4k lines
(13 Dec) to 15.7k (15 Dec), 22.5k (17 Dec) and 29.8k today: about 3.5k lines a day. At that speed, *rules for new code* pay
far more than cleaning old code. As the book puts it: "Fix behavior from now on, before fixing the past."

## The numbers

| | files | lines | functions |
|---|---:|---:|---:|
| `principia/` (top level) | 68 | 21,852 | 1,209 |
| `principia/affine` · `controls` · `litkit` · `litsrc` | 45 | 7,990 | 455 |
| `tools/` (Python only) | 22 | 2,176 | 122 |
| `work/corpus` + `work/kg` scripts | 20 | 2,808 | 158 |
| `tests/` | 86 | 14,616 | 1,300 (980 `test_` functions, ~1,380 with parameters) |
| `work/` research scripts (not reviewed line by line) | 1,645 | 93,745 | |

- Functions are small: median **8 lines** across 1,944 non-test functions. Only 10 are over 100 lines and 4 over 200:
  `lit.main` (475, `principia/lit.py:4005-4479`), `work/kg/build_data.py` `main` (312) and `emit` (266), and
  `affine.cli.main` (233, mostly argparse declarations, which is fine).
- Files: one giant (`lit.py`, 4,480 lines, 247 functions, 15% of the package), two large (`unified.py` 2,124,
  `corpus.py` 1,223), and `tools/lit_eval2.py` 1,224. Most modules are 100 to 450 lines, which is a comfortable size.
- Dead code is rare: about 11 unreferenced functions in ~1,950 (for example `api.file_raw`, `corpus.main_root`,
  `cost.newest_active_worker`, `unified.kind_counts`, `lit._dir_size`, `lit._stamp_age_h`). One dead *copy* matters more
  (see recommendation 5).
- Imports: `paths` is imported by 55 modules, `unified` 26, `flags` 25, `corpus` 22, `lit` 21. There are **18 two-way import
  pairs**, nearly all in the search core, hidden behind **183 function-local imports** (`lit.py` alone has ~40).
- ruff (repo config): green. With more rules turned on: 59 unannotated `except Exception` (36 of them in the watchers),
  32 `open()` without `with`, 124 `noqa` comments for rules that aren't enabled, `lit.main` at complexity 109.

## Top 5 recommendations (value for effort, best first)

### 1. Close the two holes in the commit gates (small)

**What goes wrong.** Two checks pass while checking nothing:

- The eval gate in `tools/hooks/pre-commit` decides whether a commit touches ranking code with a hand-written path regex
  (`principia/(lit[^/]*\.py|unified[^/]*\.py|bm25f\.py|qparse\.py|textfold\.py|credibility\.py|corpus[^/]*\.py|...)`).
  The regex was written before the litkit move (18 Dec, #349), so `principia/litkit/qparse.py`, `textfold.py`,
  `credibility.py`, `idents.py` and `curie.py` no longer trigger it, and neither do `intent.py`, `numtok.py`, `jargon.py`,
  `cards.py` and `card_lane.py`, which `unified.py` and `corpus.py` call while ranking. It still names `bm25f.py`, which
  no longer exists. (I checked each path against the regex with `grep -E`.)
- The main checkout's `.venv` has no `ruff` or `ty`: it is a plain `python3.15 -m venv` (created 18 Dec 21:54, with
  pytest but not the uv dev group), and neither tool is on PATH. The hook prints "ruff not installed, skipping lint" and passes. So the ANN, format and ty
  rules for new files are skipped in the main checkout right now.

**Fix.** Make the gate correct by design instead of by remembering: run the eval check when *any* staged file under
`principia/` is something `lit`, `corpus` or `unified` imports, directly or indirectly. A 20-line ast walk over the import graph
does it, and you can reuse `s2.py`'s approach. If that's too much, gate on all of `principia/` except a short exclusion list
(watchers, bookkeeping, affine, controls). Then make a missing linter fail the hook when `uv.lock` lists it, instead of
skipping, and run `uv sync` once.

**Why.** As it is written: "Our current strategy is 'try to think of all the edge cases and hope you don't miss any'.
We shouldn't keep doing this." A path list is a checklist, and it went stale the moment a file moved. Silence is not good
news: a gate that skips should be as loud as one that fails.

### 2. Finish the litsrc migration, then cut `lit.py` along its own section comments (medium, in steps)

**What goes wrong.** `principia/lit.py` holds 4,480 lines, 247 functions and 18 outgoing package imports. Its
`main` is 475 lines, with one flat argparse of about 50 flags shared by roughly 30 sources (`--status` means one thing to ccc
and another to md), at complexity 109. A cleaner design already exists: `principia/litsrc/` has one class per source,
results in place of exceptions, and per-family mixins. But `litsrc/base.py` says it plainly: "The actual fetching and parsing still
lives in principia/lit.py (the `src_*` functions in lit.SOURCES, which tests monkeypatch)". So there are two ways to
define a source, and the file grew by 830 lines after Sorbet79's 15 Dec review recommended splitting it.

What pins it in place is the tests: **134 `monkeypatch.setattr` calls target `lit.*` internals** (`GH_RUN` 22,
`cache_search` 14, `local_search` 13, `CACHE` 11, `_pace`, `SLEEP`, `_urlopen`, ...). If you move a function out of
`lit.py`, a patch on `lit.X` silently stops affecting it.

**Fix, one family at a time.** The section comments already mark the seams: ProofAtlas `1248`, ccc `1548`, md `1669`,
sc `1989`, aac `2205`, stacks `2266`, hex/rst/gh `2564`, anon `2643`. About 1,500 lines of adapters sit in 842-2766.
1. Move one family into `litsrc/<family>.py` behind `Source.fetch_hits`, which base.py already provides for this.
2. Move that family's tests from patching `lit.src_x` to calling `litsrc.get("x").search(...)` against a fake HTTP layer
   (see recommendation 3). That is testing at the stable interface.
3. Repeat. When the adapters have all moved, split `lit.main` into one handler per subcommand. That lines up with the
   `p search` / `p fetch` work in #377.

**Stop it getting worse today:** add a ratchet test, `assert line_count("principia/lit.py") <= 4480`, lowered with each
move, plus one sentence in AGENTS.md: new sources go in `litsrc/` only.

**Why.** Mali sayeth of a clean interface: "you shouldn't have to care that one thing requires a grpc call and parsing yaml,
and another thing requires an http call and parsing json … Just get me the darned data." `litsrc` is that interface,
two-thirds built. This isn't a rewrite; it's moving furniture into a room that's already there.

### 3. One HTTP layer for outside APIs (small to medium)

**What goes wrong.** `principia/http.py` opens with "The one HTTP client", but there are three: `http.py` for
Principia (GET, retries), lit's own section (`lit.py:361-488`: pacing per host, backoff, 7-day cache), and five direct
`urllib.request.urlopen` calls: `ghsnap.py:37`, `corpus_seed.py:120`, `update_check.py:52`, `unified_export.py:529` and
`litkit/snapshot_db.py:91`. The code also uses seven different User-Agent strings (`curl/8.7.1`, `principia-lit/0.1`,
`principia-cli`, `collatz-corpus-script/1.0`, `snapshot_to_sqlite`, ...). Sorbet79 proposed this on 15 Dec (idea 3) too.

**Fix.** Move `lit.py`'s HTTP section into its own module, for example `principia/litkit/fetch.py`, keeping `lit.fetch` as a
one-line re-export so current patches still work. Route the five stragglers through it, and set the UA in one constant.
Name the two layers for what they are: `http.py` talks to the Principia API, `fetch.py` to the outside literature.

**Why.** "Say it once": pacing, retry and the no-credentials rule are rules, and each rule belongs in one place. It also
gives recommendation 2's tests a single seam to fake.

### 4. Give the search core a layer order, and retire the losing engines (medium)

**What goes wrong.** `lit`, `corpus`, `unified`, `internal_prior`, `prior_sweep`, `unified_export`, `unified_parts` and
`corpus_seed`/`corpus_refresh` import each other in both directions (`corpus`↔`lit`, `corpus`↔`unified`,
`corpus`↔`internal_prior`, `unified`↔`internal_prior`, `unified`↔`unified_export`, `lit`↔`litsrc.dispatch`, ...). Function-local imports
keep these cycles from crashing, but they also hide them. Retrieval runs through four engines side by side: corpus BM25
in pure Python, `corpus_fts` (FTS5), `unified.Index`, and `internal_prior`'s sqlite, plus `unified_parts` (v2). Two
flags say "loser-kept" (`PRINCIPIA_LIT_ENGINE`, `PRINCIPIA_PRIOR_ENGINE`).

**Fix.**
1. Write the intended order down once: `litkit` (pure) → engines (`corpus_fts`, `unified`, `internal_prior`) →
   pipelines (`prior`, `sweep`, `export`) → commands (`lit`, `corpus` main). Then add a stdlib test that fails when a
   module imports upward, starting from today's edges as an allowlist that may only shrink.
2. Move down the shared helpers that cause the upward edges. `litsrc.dispatch` calls `lit._fan_out`, `ghsnap` reads `lit.UA`,
   and `corpus.papers()`/`pagerank` are read by `unified`.
3. Retire the two loser-kept engines when `./p flags --stale` says so. Each one deletes a whole code path and its tests.

**Why.** "Every new component has to pay rent" (`design.md` §4). Building the new beside the old is right
(`changing-live.md`), and deleting the old is how that step finishes. Mali again: "all abstractions are leaky, you can't
pretend the layer below you doesn't exist". Today you can't even tell which layer is below.

### 5. Bring the nightly pipeline scripts in from `work/` (medium, part of #377)

**What goes wrong.** Production code is living in the research folder:
- `corpus_refresh.py:173` runs `work/corpus/{fresh,merge_fresh,build_index,build_public,new_digest,...}.py` by path in a
  staging copy. `corpus_seed.py:141` runs `work/corpus/oa.py`, and `lit.py:3901` loads `work/corpus/new_digest.py` with
  `spec_from_file_location`.
- `pyproject.toml` excludes `work` from ruff, and ty only covers litkit, so these scripts get no lint, no types and no eval gate.
  Some are golfed: `work/corpus/fetch.py` is all `import sys,json,os,re,...`, one-letter names, and an
  `except Exception: time.sleep(4)` that swallows every error.
- `work/corpus/build_public.py:43-95` still defines its own `claims_full_proof` and the five regexes behind it, but line 128
  calls litkit's version. The stale copy is dead, and the next reader will edit the wrong one.

**Fix.** Move the ~15 scripts into `principia/corpus_pipeline/` (or `litkit/pipeline/`), called as functions, and
delete the dead copy. Then `p corpus refresh` from #377 calls code, not paths. Leave the data files in `work/corpus/`.

**Why.** Mali sayeth: "reuse stuff from main codebase as much as possible." And "think in end-to-end paths": the nightly
refresh is one of the fattest paths you have, and today it crosses from linted code into unlinted scripts and back.

---

## Per area

### Orderliness and layout

**Good.** The package has a clear front door (`./p` → `principia.py` → `principia/cli.py`). Docstrings are on every
module and say what it's for and where its data lives. `paths.py` splits per-checkout state from shared local data
(`data_root()`), and the reasons are in its docstring. Sub-packages with their own CLIs (`affine`, `controls`) are
cleanly walled off: almost nothing outside imports their insides.

**Matters most.**
1. **`principia/` is flat: 68 modules whose families show only in their prefixes** (`watch*` ×5 plus `waitland`, `inbox`,
   `stophook`, `stale`; `corpus*` ×4; `unified*` ×4; `lit*`). Don't move them in one go, because tests patch module paths.
   Move each family into a sub-package when #377 gives it a CLI group: `principia/watch/`, `principia/search/` (lit + index),
   `principia/ops/` (begin, finish, logrun, cost, backlog, lines, pub). Then the CLI group, the package and the folder-level
   AGENTS.md (#374) all line up.
2. **`tools/` is four things in one folder:** 17 eleven-line compatibility wrappers, three eval programs, git hooks, and
   shell/Swift/JS helpers. Once the docs stop calling `tools/x.py` by path (cli-structure.md counts ~30 such references),
   delete the wrappers. Until then, put a removal date in their docstring so they don't become permanent.
3. **`work/`** has 545 top-level directories, many named after the worker who made them (`goober` ×9, `jester` ×4,
   `dingus` ×4, ...), with 1,645 Python files and 94k lines, three times the package. That's fine for research. The
   rule that's missing is the boundary: *anything another command runs goes in `principia/`* (see recommendation 5). A
   generated `work/INDEX.md` (directory, date, author, part or line, first line of its README) would make it searchable.

**Can wait.** There are 12 Markdown files at the root. They're each well used, but README could link the reading order
(AGENTS → WORKER/COORDINATOR → docs/).

### Naming

**Matters most.**
1. **The CLI verb and the module name often differ**, so you have to translate every time:

   | `./p` command | module |
   |---|---|
   | `watch` | `watchall` |
   | `chatwatch` | `watch` |
   | `wait` | `waitland` |
   | `watchlist` | `watchnotes` |
   | `prior` | `corpus` |
   | `corpus` | `corpus_refresh` |
   | `lean` | `leanfiles` |
   | `note`, `notes` | `notefetch` |

   The worst pair is `./p prior`, which runs `corpus.py`, while `./p corpus` runs `corpus_refresh.py`. As it is written:
   "One naming scheme for the same object everywhere". Fix it as part of #377: name each module after its command group.
2. **The same option goes by several names.** "How many" is `--n` (lit), `-n` (chat tail), `--limit` (5 modules),
   `--max` (watchers) or `-k`. Pick `-n/--limit` for the new CLI and keep the old spellings as aliases.
3. **Abbreviations nobody can guess:** `pj` (extractors for spilled JSON), `aac`, `ghsnap`, `md`/`sc`/`ccc` as source names
   inside lit. They're fine as CLI shortcuts, but the module names should say what they do (`spill.py`, `github_snapshot.py`).

**Good.** Function names are short and verb-first (`fetch`, `parse`, `render`, `build`), and the house names in flags
are consistent (`PRINCIPIA_*`, all declared in `flags.py`).

### Tooling, linting, tests

**Good, and worth keeping exactly as it is.**
- `flags.py` is the only module that reads `PRINCIPIA_*`, and `tests/test_flags.py` enforces that. Every experiment flag
  records its owner, decision, evidence and `retire_when`. This is correct by design, and rare.
- The ratchet for new code: ANN, `ruff format` and ty apply to *newly added* files only, so old branches don't conflict.
  It's the book's "stop it getting worse" put into tooling.
- `filterwarnings = error::ResourceWarning` makes a leaked file, socket or sqlite connection fail the suite.
- The pre-commit hook carries its own incident history: it clears git env vars (the 18 Dec core.bare incident) and refuses
  absolute symlinks (the 19 Dec venv deletion). Each lesson got a guard and a comment.
- Test categories, the slow marker, `-n 4` (never auto), and an eval gate where "no row may drop".

**Matters most.**
1. The gate holes in recommendation 1 (eval path regex, missing ruff/ty).
2. **Turn on `BLE001` in ruff.** 50 `except Exception` sites already carry `# noqa: BLE001  <reason>` comments, but the rule
   isn't enabled, so those comments do nothing and the 59 *unannotated* ones go unnoticed. They cluster in the watchers:
   `partwatch` 11, `waitland` 10, `watch` 6, `watchall` 5, `watchd` 4. Enabling it turns the existing annotations into a
   real check. Next candidates, cheapest first: `SIM115` (32 `open()` without `with`, in a suite that errors on leaked
   files), `RUF100` (124 unused noqa), `UP017`/`UP041` (auto-fixable).
3. **Tests are tied to `lit.py`'s internals** (134 patches, see recommendation 2). New tests for sources should go through
   `litsrc.get(name).search()`. Modules with no direct test import: `feed`, `tracker`, `gistbacklog`, `controls.worlds`,
   `litsrc.gh`, `litsrc.live`. Some may be covered indirectly through the CLI.

**Can wait.** `ty` is clean only on litkit (158 errors elsewhere). Widen `[tool.ty.src] include` one package at a time,
starting with `principia/affine` or `controls`. They're walled off, so fixes stay local.

### Best practices

**Good.** Every `subprocess` call takes a list, with no `shell=True`, and most have timeouts. `cli.run` turns HTTP and URL
errors into one line with the status and path ("check the id; 5xx: retry later"), so error messages work as an interface.
`fileio.locked` / `atomic_write` are correct, and their docstring explains when a lock isn't needed (O_APPEND writes
under 4 KB). `jobs.py` scopes every stop to jobs we started. `http.py` drops cookie and auth headers by construction.

**Matters most.**
1. **JSON state files are read and written a dozen ways.** There are 18 functions named `load`, 43 hand-written jsonl parse
   loops, and 19 files doing their own `os.replace`, but only 5 modules use `fileio`. In the watchers, `try:
   state = json.load(...) except Exception: state = {}` (for example `partwatch.py:167`, `:220`, `:323`, `waitland.py:49`, `:130`)
   quietly resets a corrupt state file to empty. **Fix:** add `fileio.read_json(path, default)` (narrow except,
   one stderr line when a file exists but won't parse), `write_json`, and `read_jsonl`/`append_jsonl`. Use them in new code and in
   whatever you touch.
2. **The "what wakes the coordinator" rule lives in three places and has drifted.** `waitland.is_urgent` (`:139`),
   `watchall.is_urgent` (`:39`) and `watchd.is_urgent` (`:54`) take different inputs and disagree. Only watchd ignores the
   user's own human-chat posts and "Joined this shared part" notices. One rule, one function: `principia/wake.py`, called by all
   three. The same pattern on a smaller scale: `pid_alive` is identical in `stophook.py:26` and `watchd.py:260`, and
   watcher v1 (`watchall` + `watch` + `partwatch`) still runs beside v2 (`watchd` + `inbox`, "[prototype]").
3. **The CLI shells out to itself.** `corpus.py:608` runs `./p lib add` as a subprocess and keeps the last 120 characters of
   stderr. `finish.py:110` runs `principia.py logrun add`. Call `libadd`/`logrun` as functions: errors stay whole and you
   skip a Python startup.

**Can wait.**
- `cli.main` ends every branch with `sys.exit(...)`, even `return sys.exit(...)`, though `principia.py` already does
  `sys.exit(main())`. Return codes would make it testable without catching SystemExit.
- `checkpoint` is 15 lines inline in the dispatcher (`cli.py:192-201`) and hard-codes
  `Co-Authored-By: Claude Opus 5.5` even when a Fable session commits. Move it into its own module and take the model from config.
- Nine modules work out the repo root from `__file__` themselves (`config.py:11`, `gistbacklog.py:56`, `lit.py:3901`,
  `corpus_seed.py:141`, `controls/check.py:49`, ...). Use `paths.ROOT` / `paths.data_path()`.
- Hand-parsed argv: 40 modules index `argv` directly, 14 use argparse, and there are five private `opt()` helpers. `feed.py`'s
  version mutates a module-global `ARGV` and raises IndexError when a flag comes last. #377 replaces these anyway, so
  don't fix them one by one.

### Sizes (files and functions)

- **Too long:** `lit.py` (see recommendation 2). `unified.py` (2,124) is large but tidy: two classes (`Builder`, `Index`)
  and labelled sections. Split it later along those sections (text helpers 135, signals 347, internal sources 467, build
  608, search 1352, output 1827, callers 1902) if it keeps growing. `corpus.py` mixes the old BM25 index, citation hops,
  the public-clone rebuild and `prior`, so its sections would make separate modules once the old engine retires.
- **Long functions worth splitting:** `lit.main` (475), `corpus_seed.seed` (107), `corpus_refresh.refresh` (104),
  `unified_export.import_snapshot` (97), `partwatch.main` (88), `corpus.prior_main` (86), `watchd.main` (78), and in work/kg
  `build_data.main` (312) and `emit` (266). Long argparse tables (`affine.cli.main` 233, `controls.cli.main` 110) are
  long but flat, so leave them alone.
- **Too short:** the four 5-line shims (`principia/{credibility,idents,qparse,textfold}.py`) and the 17 tool wrappers are
  scaffolding, which is fine, but internal code still imports through the shims (`unified.py:39` imports
  `principia.credibility`, and `idents` is reached through the shim from 9 files). Point internal imports at
  `principia.litkit.*` now, so the shims only serve outside callers and can be deleted on a date.

### Abstraction: too much or too little

- **Too little, where it hurts:** source adapters as functions in one big file next to a class design for the same thing
  (recommendation 2), HTTP (recommendation 3), and JSON state files (above). In all three a good abstraction already
  exists and the code just hasn't moved into it.
- **Too much: hardly anywhere.** The closest is *parallel* machinery rather than deep machinery: four retrieval engines,
  two watcher generations, two eval harnesses (`lit_eval` and `lit_eval2`). Each was the right way to trial a change, and
  each now needs an end date. `flags.py` already records one for the engines.
- **Duplicates to merge (exact bodies):** `backlog.main` = `lines.main`, `aac.read_cards` = `stacks.read_cards`,
  `corpus_fts.__del__` = `unified.__del__`, `unified.find` = `litkit/snapshot_db.find` (union-find; unified should use
  litkit's), `live.utc` = `notefetch.utc`. Near duplicates: three `pagerank`s (`corpus`, `notetop`, `work/corpus/build_public`;
  weighted variants, so check before merging), five `now()`s, five `opt()`s.

### Refactorings, ranked by value for effort

| # | Change | Effort | Value |
|---|---|---|---|
| 1 | Eval gate derived from imports; fail on missing ruff/ty; `uv sync` | S | Closes silent holes in both gates |
| 2 | Enable ruff `BLE001` (+ `SIM115`, `RUF100`) | S | Existing annotations become a check; new broad excepts get caught |
| 3 | `wake.py`: one `is_urgent` for waitland, watchall and watchd | S | Ends a drifting rule that decides when the coordinator wakes |
| 4 | `fileio.read_json/write_json/read_jsonl` and use them in new code | S | Corrupt state stops resetting silently |
| 5 | Delete the dead `claims_full_proof` in `build_public.py`; internal imports via `litkit.*` | S | One copy of each rule |
| 6 | Outside-API fetch module; route the 5 direct `urlopen`s; one UA | S-M | One place for pacing, retry and the no-credentials rule; one fake for tests |
| 7 | `lit.py` line-count ratchet test + "new sources in litsrc" rule | S | Stops the main file growing today |
| 8 | Move lit source families into `litsrc/` one at a time, with their tests | M per family | The main file shrinks by about 1.5k lines |
| 9 | Layer-order test for the search core; retire the loser-kept engines | M | Cycles visible and shrinking; whole code paths deleted |
| 10 | Pipeline scripts into the package, called as functions (with #377) | M | Lint, types and gates cover the nightly path |
| 11 | Module families into sub-packages as each CLI group lands | M, gradual | Package = CLI group = AGENTS.md folder |

Blessed are the small diffs, for they shall be reviewed: rows 1 to 7 are each an afternoon or less, and none blocks the others.

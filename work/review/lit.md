# Review: literature search and ranking (Sorbet184, book of Mali)

**Verdict:** safe to keep using as is; push on with the contain-then-split plan below, no rewrite. 198 of the fast tests
for lit / bm25f / litsrc / credibility pass in 2.6 s, and `tests/eval/lit_queries.jsonl` gives a real baseline. Stage is
90%, so the advice is specific and small.

## What matters most

1. **`lit.py` is four programs in one file, and the half-finished move to `litsrc/` leaves three lists of sources.**
   `principia/lit.py` holds: HTTP transport and pacing (160-460), about 35 source parsers (640-3040, including the
   pa/md/sc/aac/stacks local-index machinery at 1254-2410), merge, format and enrich (3065-3600), a transcript auditor
   (3667-3860), and a 470-line `main` (3953-4424). `litsrc/base.py:12` says parsing "still lives in principia/lit.py", and
   `Source.fetch_hits` just calls back into `lit.search`. The same source names are listed in `lit.SOURCES` (3039),
   `litsrc/__init__.py:ORDER`, the local-cache tuple in `lit.search` (3057) and `LOCAL_SOURCES` (3872). A test pins
   ORDER to SOURCES, so drift is caught, but adding a source still means editing four places.
   Fix, in this order, one commit each, tests green after each:
   (a) rule from now on: a new source is a class in `litsrc/`, with its parser next to it; nothing new in `lit.py`.
   (b) Move the auditor (3667-3860) to `principia/lit_audit.py`. It has no ties to the rest and
   `PROJECTS_DIR` (3680) is hard-coded to `<home>/.claude/...`, which breaks on any other machine.
   (c) Move one local-index family at a time (stacks, then aac, sc, md, pa) into `litsrc/local.py` or a sibling file.
   Keep `lit.src_x = litsrc.x.search_hits` aliases so the tests that monkeypatch `lit.src_*` keep working, then delete
   the aliases when the tests are repointed. (d) Derive `LOCAL_SOURCES` and the cache-skip tuple from
   `Source.kind` instead of retyping them.
   Why: contain before you clean. The file only gets harder to change while the new structure is half built. Finishing
   a started move one slice at a time beats a big-bang split (`design.md`, "Mess is fine if it's contained"). At bigger
   scale this is a plugin interface with a registry.

2. **Which ranker ran is invisible, and the switches that choose it are environment variables.**
   `unified.engine()` (`unified.py:1788`) quietly returns "old" when the snapshot import fails or is disabled, and `lit.py`
   then runs the pre-#276 grep path (`local_all`, 3875) with a different ranking. `--engine` works by writing
   `os.environ` (4040). Ranking can also be changed by `PRINCIPIA_UNIFIED_TUNE`, `PRINCIPIA_BM25F`, `PRINCIPIA_LIT_FUSION`
   and `PRINCIPIA_DF_MAX`, about 19 `PRINCIPIA_*` names across these files, with no single list. An agent comparing
   results across two runs, or two workers on different machines, can't tell why the order differs.
   Fix: print one stderr line (and add an `engine`/`tune` field to `--json`) whenever the engine is "old" or any tuning
   variable is set, e.g. `lit: old engine (no unified index)`. Put the variable names in one tuple in one module and have
   `./p lit sources` or a `doctor` line show which are set. Decide whether "old" is still wanted; if the index always
   imports, retire `local_all`/`local_search` (about 250 lines) in the same pass as finding 1.
   Why: a result you can't reproduce is a number that doesn't say what it measures. Hidden switches are how a "worse
   search" bug becomes a week of guessing (`observability.md`, "know what a number counts").

3. **Failure reasons are recovered by matching message text.** `_code_from_message` (`lit.py:188-209`) maps an exception
   to a reason code by substrings such as "not logged", "http 429" and "lists no pages". Anyone rewording an
   `Unavailable("...")` elsewhere silently changes the code, and with it the hint the agent sees (`not-synced` versus
   `other`). The better path already exists: `Unavailable(msg, code)`.
   Fix: pass `code=` at each raise site (grep `Unavailable(` without a second argument; the gh and key ones first), and
   keep `_code_from_message` only as the last fallback. Add one test per code that raises the real exception and checks
   the code, not the text. Same smell in miniature: `except Exception` at 1394, 1819 and 3457 swallow parse failures
   with no trace. Count them, e.g. a one-line stderr note under `--verbose`.
   Why: correct by design. A code that is a field can't be broken by someone editing a sentence (`design.md`, "One name,
   one meaning").

## Good, keep

- `litsrc/base.py`'s `Source.search` never raises and returns a result with code, reason and fix. `dispatch.run_many`
  turns hung sources into `timeout` results using daemon threads. Agents get an honest "skipped: a, b (why)" line.
- Shared per-host pacing with a file lock (`_pace_file`, `_budget_lock`), and a `gh` budget across processes.
  Respectful to arXiv and gh, and it survives parallel workers.
- `cached()` writes through a tmp file and `os.replace`, so a crash can't leave a half-read cache entry.
- Eval discipline: gold set plus an A/B split, a held-out C set nobody tunes on, paired test, and the stated rule "a
  model-judged (silver) gain alone is never a win" (`docs/LIT-SEARCH.md`). Rare and right.
- `bm25f.py` is a self-contained module with a docstring that explains the formula and says the default is unchanged.
  `credibility`, `ontopic` and `jargon` are small and single-purpose.

## Can wait

- `--md`/`--write` regenerating the sources table in the docs from the classes: nice, keep it, and extend that to the
  4 duplicated lists above.
- Globals as state (`OFFLINE[0]`, `SLOW_FLAG`, `RATE_LIMITED`, `WAITED`) are mutated by `main` while worker threads run.
  Fine today (one `main` per process), but tests must reset them; a small `RunState` object would do when you touch
  fetch next.
- `_fan_out` polls with `sleep(0.02)`; a `queue`/`Event` would be tidier, but this is not a measured cost.
- `main()` builds about 40 argparse flags in one block; per-subcommand parsers would help after the split in finding 1.
- Eval tooling sits in `tools/` (194 + 1221 lines) and is tested; `lit_eval2.py` is big for a tool, so consider trimming
  once the v2 judging settles.
- No speed measurement was done here: I did not time the grep fallback or the unified query, so no performance claim.

## One-line big-company version

A plugin interface with a registry, versioned ranking configs and an experiment framework with logged exposure.
For one person: the four steps in finding 1 and a printed engine line in finding 2 are enough.

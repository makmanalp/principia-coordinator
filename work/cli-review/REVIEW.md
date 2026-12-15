# CLI review (Sorbet79, read-mostly)

Facts: 42 modules, 33 test files, `./p --help` 0.19 s (fine). Biggest: `lit.py` 3651 lines (a third of all code), `corpus.py` 514, `rosetta.py` 530, `controls/adapters.py` 598. `log/workers.jsonl` does not record commands, so command usage could not be counted; propose logging the subcommand in `cli.run` (idea 9). Worktrees have no `.venv`; use the main checkout's `.venv/bin/python`.

## Ranked ideas

| # | Idea | Files | Effort | Payoff | Risk |
|---|------|-------|--------|--------|------|
| 1 | Fix rosetta smoke test: parse trailing inline grade on bullet rows (backlog #208) | principia/rosetta.py, tests/test_rosetta.py | S | clears a red test on main | low |
| 2 | `./p note` should append errata (as `collatz_get_note` does) | principia/notefetch.py | S-M | agents misread corrected notes | low |
| 3 | One HTTP layer: `lit.py` imports urllib directly (5 call sites), `api.py`, `live.py`, `waitland.py`, `precheck.py` import urllib.error; route via `principia/http.py` (retries, UA, timeouts, error text) | lit.py, live.py, waitland.py, api.py | M | one place for retries and errors | med |
| 4 | Split `lit.py` (3651 lines) into `lit/` package: sources, pdf, library, audit | lit.py | L | maintainability, faster review | med (tests are many, so mechanical) |
| 5 | `controls run --kind pair`: document/print what `failed` counts, and print the disagreement rate next to "holds" (depth-10 pair said `holds, failed=0` while ray P disagrees 8.9%) | principia/controls/*, docs/CONTROLS.md | S-M | prevents false reassurance | low |
| 6 | `cli.run`: catch `BrokenPipeError`, `KeyboardInterrupt`, `json.JSONDecodeError`, `FileNotFoundError` with one-line messages (only HTTP/URL errors are handled now) | principia/cli.py | S | fewer tracebacks in agent context | low |
| 7 | `tools/pdf2txt.js` needs osascript (macOS PDFKit): add `pdftotext`/`pypdf` fallback in `./p lit` text extraction when osascript is missing | tools/pdf2txt.js, lit.py | M | portability | low |
| 8 | Duplicate stale files: `log/parts_state.json` lists retired parts open (#208); prune on `parts watch` full refresh | partwatch.py | S | correct state | low |
| 9 | Log subcommand name per `./p` call (one line to log/cmd.log) to decide which commands are dead | cli.py | S | data-driven pruning | low (privacy: names only) |
| 10 | Atomic writes helper (`paths.atomic_write`) shared by leanfiles, begin, backlog, jobs, notefetch (several do `write_text` non-atomically; `classes.json` and `active.md` race under concurrent workers) | begin.py, backlog.py, jobs.py | M | fewer corrupt state files | low |
| 11 | JSON-spill parsing: `pj.py`, `notefetch.py`, `precheck.py`, `lit.py` each load/guess shapes; centralise `load_spill(path)` | pj.py, notefetch.py | M | less duplicated shape logic | med |
| 12 | Flag consistency: `begin` hand-parses `--class` with argv index (also `finish`); use argparse/click everywhere; accept `--class=x` | begin.py, finish.py | S | small | low |
| 13 | Test gaps: no direct tests for `cli.run` error mapping, `begin` active.md rewrite, `finish` NOTES line, `watchall`, `inbox`, `feed` | tests/ | M | regression safety on most-used commands (begin/finish/note) | low |

## Top 5 sketches

1. Rosetta (#1): in the row parser, if the grade cell is empty, `m = re.search(r"\b(Cousin|Same|Known|Sibling|Novel)\.?\s*$", text)` and use `m.group(1)` as grade (use the real grade names in the file's legend). Test: the real-table smoke test must pass.
2. Note errata (#2): after printing the body in `notefetch.main` for `note <id>`, fetch/print `errata` list from the same payload if present: `for e in d.get("errata", []): print(f"\nERRATUM ({e['at']}): {e['text']}")`. Check what field `collatz_get_note` returns first.
3. HTTP unification (#3): add `http.get_json(url, **kw)` and `http.get_bytes`; replace `lit.fetch` internals with `http.request(url, headers, timeout, retries=2)`; keep `lit.fetch` as a thin wrapper so tests that monkeypatch it still work.
4. `cli.run` (#6):
```python
except BrokenPipeError: return 0
except KeyboardInterrupt: return 130
except (json.JSONDecodeError, FileNotFoundError) as e:
    print(f"principia {cmd}: {type(e).__name__}: {e}", file=sys.stderr); return 1
```
Keep `PRINCIPIA_DEBUG=1` to re-raise.
5. Pair semantics (#5): print in the summary `failed = <what>` plus "this check does not test agreement with ray P"; add a line to docs/CONTROLS.md.

## Quick wins

Implemented (commit on this branch; tests: test_lit_tooling, test_lean, test_cost, 19 passed):
- `./p begin --class critic` (also `research`->jump, `lean`->grind) now maps to a real class; error lists aliases. Test added.
- `leanfiles.fetch` writes through a per-pid temp file, fixing the concurrent `lean grep --fetch` collision in #208.
- `cost me` with no identity now says exactly what to run.

Proposed only: ideas 1, 2, 6, 8, 12 (all S).

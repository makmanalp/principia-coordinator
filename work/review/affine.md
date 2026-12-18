# Review: principia/affine/ and principia/controls/ (Sorbet183, book of Mali)

**Stage:** about 90%. It is in use, 157 non-slow tests pass (47 s), and the data flow is clear. This asks for contained fixes, not a redesign.

**Verdict:** keep using it. Fix the three things below the next time you are in these files.

## What matters most

1. **The same "compile the C core" block is pasted three times.**
   - Locations: `principia/affine/forest.py:182-198`, `principia/affine/pairs.py:204-219`, `principia/affine/ternary_gen.py:225-240`. `ternary_gen` already imports `forest.cache_dir()`, and `pairs` does too, so the sharing is half done.
   - Fix: add `forest.compile_cached(c_src, stem, force=False)`, holding the hash, the cache check, `shutil.which`, the `cc -O2` call and the `os.replace`. Each of the three becomes a 2-line wrapper.
   - Why: "say it once". These blocks include the one fiddly bit, the temp file plus atomic rename. The first time you add a flag (`-DNDEBUG`, `-march`, a `-Wall` check, a cc timeout) you will fix two of the three, and the stale one will build differently. That kind of bug is silent: results come out the same, only the speed or the overflow assert differs.
   - Worth checking in the same change: `forest.c` says "overflow asserted", and that only works while `assert` is not compiled out. A single shared compile function is the right place to pin that choice with a test.

2. **The Python twin and the C core are only tested against each other in a few places, and the C test silently shrinks.**
   - `tests/test_affine.py:184` runs the C path only `if shutil.which("cc")`, and `ternary_gen` and `pairs` follow the same pattern. On a machine without `cc` the suite stays green and covers half the engine. `grep skipif` finds nothing in these files, so no skip is even reported.
   - Fix: one shared helper or fixture, `needs_cc`, that uses `pytest.mark.skipif(..., reason="no cc")`. Then a skipped C comparison shows up in the "N skipped" line instead of vanishing.
   - Why: "a green suite can skip the risky path" (`tests-and-agents.md`). Your design is correct: a pure-Python reference plus a fast C core, compared "byte for byte" (README). That comparison is the whole safety net for the C code, so it must never turn off without a sound.

3. **Two large functions are the places where the next change will hurt: `affine/cli.py:32 main` (233 lines) and `affine/export.py:163 check_export` (143 lines). `controls/cli.py:140 main` is 109 lines.**
   - `affine/cli.py` builds every subparser and then dispatches inside one function. `check_export` is the verifier that foreign packages go through, so it is the function you most want to keep readable.
   - Smallest fix, no redesign: in `cli.py`, move each subcommand body to a `_cmd_<name>(args)` function and dispatch with a dict, `{"run": _cmd_run, ...}[args.cmd](args)`. Do it one command at a time, when you next touch that command. For `check_export`, extract the stages the code already names ("stage by stage": manifest, price, tiling, replay) into `_check_manifest`, `_check_price`, and so on. Keep each raising `ExportError(stage, ...)`, which is already the right shape.
   - Why: "one thing at a time" and "a bit better is a win". The tests are strong enough (the `check-export` and sieve tests) to catch a slip, so this is cheap to do safely. Leave `py_forest`, `_py_search` and `gen_cell` alone: they are long because the recursion is long.

## What is good, and worth keeping

- **Verifier separate from producer.** `export.py` is a "strict data-only verifier" that never runs foreign code (matches your rule that code from others is data). `checks.py` replays witnesses with plain integer arithmetic, independent of the engine that made them. This is the strongest part of the design.
- **Say-what-you-did honesty.** The sieve manifest writes `"hull soundness: assumed, source: ..."` and `check-export --hull F` pins the hull you trust. The unchecked assumption is written into the output, not hidden. Keep that style.
- **Errors are narrow and named.** `ExportError(stage, message)`, `MapError`, `VerifyError`, `GuardError`, `CellError`. Messages include the bad value (`"price %r: %s"`). The broad `except Exception` in `export.py:238` is commented and re-raised as a typed error, which is acceptable.
- **The verdict vocabulary in `controls/adapters.py`** (`breaks / blind / sees / holds / n.a.`) is defined once, at the top, with meanings. That is "one name, one meaning" done properly. The controls with teeth (a planted counterexample that must break the candidate) are a test of the checker itself.
- **Resource guards** in `controls/` (memory cap, disk floor, chunking) match the shared-CPU, small-disk reality.
- **Config over scripts.** A new ray is a TOML file, not a new script. That removes the usual agent habit of copying a script per experiment.

## Smaller notes (can wait)

- `affine/ternary.py:133-134`: `if h.cls is None or h.dom is None: pass` does nothing and looks like a leftover. Delete it, or say in a comment what was meant to happen.
- `affine/ternary_gen.py:272`: `except Exception: self.p.kill()` in `close()` is fine for cleanup, but narrow it to `subprocess.TimeoutExpired` plus `OSError` so a real bug is not swallowed.
- `controls/mapred.py:94`: `except BaseException: stop.set(); raise` is correct, since it re-raises. A one-line comment saying why `BaseException` (so Ctrl-C stops the sibling cells) will save the next reader.
- `affine/lean.py` is a 10-line stub marked "format still moving". "Every new component has to pay rent": either leave the stub as a pointer, or delete it until the format settles.
- `controls/adapters.py` (616 lines) holds five candidate kinds (identity, chain, pair, density, plus loaders). It is cohesive today. If a sixth kind arrives, split by kind then, not before.
- Two docs describe the same controls (`docs/CONTROLS.md`, `docs/CHEAP-TESTS.md`) plus `skills/principia-cli/controls-reference.md`. The adapters docstring points at the last one. Make sure each says which one is the master, so they do not drift.
- Scale: this is a one-person workspace, so no more process is needed. The big-company version of finding 1 would be a build system with a pinned toolchain.

*Sources I used from the book:* `review.md` (the output shape and the "agent-written code" smells), `design.md` section 9 "Say it once", and `tests-and-agents.md` section 15 "A green suite can skip the risky path".

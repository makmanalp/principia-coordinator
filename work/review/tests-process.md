# Tests, tools and agent process: what the book says

Stage: this is a 90% codebase (it works, 1,068 fast tests pass in 61 s) with a 1% design behind it, so the advice below is "stop it getting worse", not "restructure". Scale: one person plus agents.

Churn, for context: 2,539 commits total, 1,461 in the last 7 days. In that week tests grew by about 22.7k lines and `principia/` + `tools/` by about 28.5k. Tests are nearly as big as the code they guard, which is how you got to 1,039 and then 1,121.

## What matters most

### 1. The eval gate is a rule on paper; the pytest gate is too
- `tests/README.md:31-34` says "No existing eval row may drop", and `COORDINATOR.md:221` has you check it by hand. Nothing runs it. `tests/test_lit_eval.py:36-41` only checks that `lit_queries.jsonl` is well formed (90-200 rows, a `why` on each); it never scores a ranker. `tools/lit_eval.py` has no baseline file and no failing exit on a drop. `.git/hooks` has no active hook. The pytest "merge gate" (`AGENTS.md:47`) is equally a sentence agents are asked to honour.
- Smallest fix: a committed `tests/eval/baseline.json` (row id -> best rank so far) and a `--check` flag on `tools/lit_eval.py` that exits 1 if any row got worse. Run it from one pre-commit hook that also runs `pytest -q -m "not slow"`. About 40 lines.
- Why: the book prefers red lines to aspirations (watercooler.md section 6b, principles as red lines) and warns that a green suite can skip the risky path (tests-and-agents.md section 15). Right now an agent optimizing "my tests pass" can drop an eval row without anyone noticing, because the check that would notice isn't part of "passing". Same point for the human: you can only keep the rule if the machine keeps it for you.

### 2. Tests pin internals more than the stable edge (mocks of the thing that breaks)
- `tests/test_lit_fanout.py:38-45` replaces `lit.search` and `lit.cache_search` with lambdas and then asserts on the printed output. `FakeGh`/`net` in `tests/lit_common.py` fake the GitHub and HTTP layer; `test_lit_fanout.py` has 54 `monkeypatch.setattr` calls, `test_behaviors.py` 39, `test_endpoints.py` 30. Roughly 70 test lines monkeypatch module internals (`lit.paths.LOG`, `lit.search`) rather than going through `./p` with a temp dir.
- The tests that do hit the stable edge are the best in the repo: `tests/test_help.py:10-16` runs every subcommand's `--help` through the real entry point, and `test_affine_controls.py` mutates real packages and checks the real validator catches it.
- Smallest fix (not a rewrite): for any test you are about to change anyway in `test_lit_fanout.py` / `test_lit_sources.py`, move the fake one level down, to a local HTTP stub or a fixture file that the real `lit.search` reads, and keep the assertion on CLI output. Do this as you touch them, not in one sweep. Rule for new tests: "mock the network, never our own functions".
- Why: "A mock that pretends a dependency behaves a certain way only tests that your code agrees with your assumption" (tests-and-agents.md section 12), and tests tied to internals mean every refactor of `lit.py` breaks green tests that were not wrong. That is the cost of the clay being less clay: you will want to reshape `lit` (it already has `lit_sources`, `litsrc`, `unified`, `corpus` side by side) and each reshape drags dozens of mocks with it.

### 3. Say each rule once: the slow list and the doc numbers have already drifted
- `tests/conftest.py:155-182` is a hand-kept `SLOW` set of 27 names, "measured with --durations". In my run, 14 of the 15 slowest non-slow tests take 1.0-1.5 s and are not in it (`test_affine_controls.py::test_dropped_leaf`, `test_controls_check.py::test_check_density`, ...). Meanwhile the docs disagree with each other and with reality: `AGENTS.md:47` says `-m "not slow"` is "~30 s"; measured 61 s. `tests/README.md:3` says "~2 min serial; ~45 s with -n 4"; `AGENTS.md:47` says "~1 min with -n 4". The commands table is repeated in `AGENTS.md`, `docs/CLI.md:8`, `skills/principia-cli/SKILL.md:10` and `tests/README.md`.
- Smallest fix: (a) replace the `SLOW` list with a one-liner in conftest that marks any test whose last duration exceeded 1 s, from `--durations` output saved to a file, or simply delete the set and use `--durations=15` when the loop feels slow; (b) in `AGENTS.md`/`docs/CLI.md`/`SKILL.md` keep one line, "tests: see `tests/README.md`", and keep the numbers only in the README, as "about a minute".
- Why: a fact that lives in four places is wrong in at least three within a week (design.md "say it once"). A hand-kept list that agents are told to edit is a chore agents will skip or pad, so the "fast loop" quietly becomes slow, and then agents run less of it.

## What is good, keep it
- The autouse isolation fixtures in `tests/conftest.py:17-130` (clear `PRINCIPIA_*`, empty notes cache, no network, 100 GB disk). They stop tests reading real data or depending on the machine, which is exactly the mold the book asks for. Each has a docstring saying which accident it prevents.
- `test_categories.py` fails when a new file has no category: a check that the process itself follows.
- The regression rule in `tests/README.md:31-34` and the fixtures: `tests/data/controls_*`, `tests/golden`, `lit_queries.jsonl` with a required `why` per row. Real cases kept as fixtures, with the reason attached.
- The affine "controls": mutate a known-good package and see the validator reject it. That is "test the recovery path, on purpose" done well, and a fine template for others.
- `tools/*.py` wrappers are ten lines and delegate to `principia/` (`tools/pj.py`): the logic lives in one place. Pre-commit export hook with `pubcheck.sh` is a real "never publish X" guard.
- `AGENTS.md` itself: concrete, sized for agents, rules like "never run foreign code" are specific and checkable.

## Smaller notes
- `tools/lit_eval2.py` is 1,221 lines, the largest file in `tools/`, tested by a 348-line file. It is research apparatus, not a gate; consider moving it under `work/` so `tools/` only holds things the workflow depends on.
- `test_behaviors.py` ("one per refined behavior of the old tools", numbered `test_01_...` against "the coordinator's checklist") names tests after a checklist that no longer exists in the repo. Rename to the behavior when next touched.
- 13 warnings include unclosed files in `work/kg/notegraph.py:41` (`json.load(open(...))`) surfaced by `test_notetop.py`; a noisy suite hides new warnings. Wrap them in `with` or filter them once.
- `AGENTS.md`, `COORDINATOR.md` (242 lines), `WORKER.md` (93) overlap on pacing, names and cost rules; fine at this size, but the next time you add a rule, put it in one file and link.
- Test count itself is not the problem; test lines per changed code line is. A one-line check in the `finish` step ("did this part add tests for the bug and not near-duplicates of existing ones?") would slow the growth cheaply.
- Big-company version, one line: a CI job running the suite plus eval baseline on every PR.

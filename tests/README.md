# Tests

This is the one place for test commands and timings (other docs point here; timings: `-m "not slow"` about a minute serial (measured 68 s under load 19, was 100 s under similar load before the slow list was refreshed), the full suite about 1.5 min with `-n 4`; `test_jobs.py::test_mem_cap_kills_and_says_why` can fail under heavy machine load but passes alone).
Plain `pytest` runs the whole suite (the merge gate; use `-n 4`, needs `pip install pytest-xdist`). Every test file has a category
(table `CATEGORIES` in `tests/conftest.py`), so a new test file needs one line there (`test_categories.py` fails until it has one).
Tests over ~1 s are marked `slow` from `tests/slow_tests.txt`, which is measured, not hand-kept: when the quick loop
drifts, run `.venv/bin/python tools/update_slow.py` (serial full run, rewrites the file).

Use `.venv/bin/python -m pytest -q ...`:

| Want | Command |
|---|---|
| everything (gate) | `pytest -q` |
| parallel gate (4 workers, never `auto`: CPU is shared) | `pytest -q -n 4` |
| fast loop (no slow tests) | `pytest -q -m "not slow"` |
| one area | `pytest -q -m lit` |
| one area, fast | `pytest -q -m "lit and not slow"` |
| two areas | `pytest -q -m "lit or corpus"` |
| only the slow ones | `pytest -q -m slow` |
| live smoke tests | `pytest -q -m network` |
| minutes-long affine reproductions | `pytest -q -m heavy` |

Tests must not touch real data: conftest points the notes cache, internal index and `PRINCIPIA_EXT_DIR` snapshots at empty tmp dirs (autouse), and a test that needs its own sets them.

`network` and `heavy` are opt-in: skipped unless named in `-m`. List categories with `pytest --markers | grep assigned`.

Categories: `lit` (lit sources, unified index, idents, cards, stacks, eval, snapshots), `corpus` (local corpus FTS,
fresh digest), `kg`, `lean`, `affine`, `controls`, `watch` (watcher, inbox, chat, waits), `backlog` (stores),
`notes` (note checks, parsers), `api` (http, endpoints), `docs` (rosetta), `cli` (begin, jobs, help, cost, init, portability), `skills` (skill folders and their links).

Sparse worktrees (`tools/sparse.sh`) keep `site/`: `test_webindex` reads the Farmhand shell from it.

Python tooling (uv, ruff, ty; nothing is published, the CLI stays stdlib only): `uv sync` (dev group: pytest, pytest-xdist, ruff, ty;
creates `.venv`, `uv.lock` is committed), `uv run pytest -q -n 4`, `uv run ruff check`, `uv run ty check principia/litkit`
(`principia/litkit/` is the first fully typed package: ty clean, annotations required). `.venv/bin/python -m pytest -q -n 4`
stays the merge gate. New Python gets types: the pre-commit hook runs `ruff check` on every staged .py, and on newly ADDED
files also `ruff format --check`, annotations on functions (ruff ANN; tests/ exempt) and `ty check`; existing files are
not reformatted or retyped (other branches would conflict). The hook FAILS with a one-line fix (`uv sync`) when ruff/ty are missing; `PRINCIPIA_SKIP_HOOKS=1` or `--no-verify` is the escape hatch.
`ruff` config is in pyproject.toml (E9, F, a few B bug-catchers; existing hits carry `# noqa`: fix them when you touch the line).

Hooks: `tools/install_hooks.sh` installs `tools/hooks/pre-commit`: with files under principia/, tools/ or tests/ staged it
runs `pytest -q -m "not slow" -n 4`; with any module the search path imports staged (the import closure of lit, unified, corpus,
prior_sweep, internal_prior, derived by `tools/search_deps.py`; plus tests/eval/) it also runs `tools/lit_eval.py --check --quick`. Skip with `git commit --no-verify`
or `PRINCIPIA_SKIP_HOOKS=1`; the full suite stays the merge gate.

Regression rule (17 Dec): every bug or miss we fix gets a case that would have caught it. For search, scoring and
ranking (lit, prior, sweeps, unified index), add a line to `tests/eval/lit_queries.jsonl` and check it with
`python3 -I tools/lit_eval.py`. For everything else, add a pytest. A case that can't pass yet goes in as a known miss.
No existing eval row may drop: `tests/eval/lit_baseline.json` holds each row's rank (stable id, not position), and
`python3 -I tools/lit_eval.py --check` (full offline run; `--quick` skips the slow `prior` scope) exits 1 listing every row
that dropped, and reports improvements and new rows. After adding rows or genuinely improving ranks, refresh it with
`--update-baseline` (full run only) and commit the file. Needs the local data (corpus, notes cache); rows that can't run are `unmeasured`. Breakages too (user, 18 Dec): when a change breaks an eval row or a test, or something breaks in use, add a new focused case for that exact breakage (the input that broke) alongside the fix, so the same break can't come back unnoticed.

Environment: an autouse fixture in conftest.py clears every PRINCIPIA_* variable per test (the suite passes whatever a worker has exported); a test that needs one sets it with monkeypatch.

The eval prints a report after its tables (recall@10, coverage, rank distribution, guard rows, the never-returned list, judged precision; `--json`, `--cover-depth N`): see docs/LIT-SEARCH.md, "What is wrong, not just the mean".

- Fixture names and strings: avoid words the public-push privacy check refuses (see the word list in tools/pubcheck.sh). It scans tests/ on purpose, and a hit blocks every push until renamed (twice on 22 Dec).

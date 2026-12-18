# Tests

Plain `pytest` runs the whole suite (the merge gate, ~2 min serial; ~45 s with `-n 4`, needs `pip install pytest-xdist`). Every test file has a category and
tests over ~1 s are marked `slow`; both are assigned in `tests/conftest.py` (tables `CATEGORIES` and `SLOW`),
so a new test file needs one line there (`test_categories.py` fails until it has one).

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
`notes` (note checks, parsers), `api` (http, endpoints), `docs` (rosetta), `cli` (begin, jobs, help, cost, init, portability).

Slow tests: add `"test_x.py::test_name"` to `SLOW` in `tests/conftest.py` (parametrized variants share the name).

Regression rule (17 Dec): every bug or miss we fix gets a case that would have caught it. For search, scoring and
ranking (lit, prior, sweeps, unified index), add a line to `tests/eval/lit_queries.jsonl` and check it with
`python3 -I tools/lit_eval.py`. For everything else, add a pytest. A case that can't pass yet goes in as a known miss.
No existing eval row may drop. Breakages too (user, 18 Dec): when a change breaks an eval row or a test, or something breaks in use, add a new focused case for that exact breakage (the input that broke) alongside the fix, so the same break can't come back unnoticed.

Environment: an autouse fixture in conftest.py clears every PRINCIPIA_* variable per test (the suite passes whatever a worker has exported); a test that needs one sets it with monkeypatch.

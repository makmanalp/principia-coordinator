import os
import shutil
import sys
import urllib.error

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from principia import config  # noqa: E402


def make_cfg(user="mali", maintainers=("anton", "progress-critic-agent")):
    return config.Config(user, "0123456789abcdef0123456789abcdef", maintainers, sessions_dir="/nonexistent")


# PRINCIPIA_* variables other autouse fixtures below set themselves; everything else is cleared per test.
_FIXTURE_SET_ENV = {"PRINCIPIA_CORPUS_INDEX", "PRINCIPIA_CORPUS_AUTOBUILD", "PRINCIPIA_NO_SNAPSHOT", "PRINCIPIA_NO_UPDATE_CHECK",
                    "PRINCIPIA_TEST_FREE_GB", "PRINCIPIA_SEEN", "PRINCIPIA_INTERNAL_DB", "PRINCIPIA_NOTES_CACHE", "PRINCIPIA_EXT_DIR"}


@pytest.fixture(autouse=True)
def _clean_principia_env(monkeypatch):
    """Workers export PRINCIPIA_CONFIG, PRINCIPIA_UNIFIED_DB, ... in their shells; the suite must pass either way.
    Clear every other PRINCIPIA_* variable (tests that need one set it with monkeypatch)."""
    for k in list(os.environ):
        if k.startswith("PRINCIPIA_") and k not in _FIXTURE_SET_ENV:
            monkeypatch.delenv(k)


@pytest.fixture(autouse=True)
def cfg(request):
    """Unit tests use a fixed config, never the local principia.toml (network tests load the real one)."""
    if request.node.get_closest_marker("network"):
        config.set_config(None)
        yield None
    else:
        c = make_cfg()
        config.set_config(c)
        yield c
    config.set_config(None)


@pytest.fixture(autouse=True)
def _isolate_wait_start(tmp_path, monkeypatch):
    """waitland keeps per-check start times in log/wait_start.json; tests must not read or write the live file."""
    from principia import waitland
    monkeypatch.setattr(waitland, "START_FILE", tmp_path / "wait_start.json")


@pytest.fixture(autouse=True)
def no_real_corpus(monkeypatch):
    """Tests never read the local prior-art index (work/corpus/INDEX.jsonl); test_lit_corpus.py sets its own."""
    monkeypatch.setenv("PRINCIPIA_CORPUS_INDEX", "/nonexistent/INDEX.jsonl")


@pytest.fixture(autouse=True)
def _no_corpus_autobuild(monkeypatch):
    """The corpus FTS autobuild is opt-in in tests (tests/test_lit_corpus.py sets it where it checks it)."""
    monkeypatch.setenv("PRINCIPIA_CORPUS_AUTOBUILD", "0")


@pytest.fixture(autouse=True)
def _no_index_snapshot(monkeypatch):
    """Never download the public index snapshot (#282) in tests; test_unified_export.py clears this where it checks it."""
    monkeypatch.setenv("PRINCIPIA_NO_SNAPSHOT", "1")
    monkeypatch.setenv("PRINCIPIA_NO_UPDATE_CHECK", "1")  # no GitHub call from `./p lit` in tests; test_update_check clears it


@pytest.fixture
def pkg(package, tmp_path):
    """A private copy of the module's `package` fixture (an exported affine package) for tests that mutate it."""
    d = tmp_path / "p"
    shutil.copytree(package, d)
    return d


_REAL_DISK_USAGE = shutil.disk_usage


def _roomy_disk_usage(path):
    """The real usage, but never less than 100 GB free: the suite must not depend on the machine's disk."""
    u = _REAL_DISK_USAGE(path)
    return shutil._ntuple_diskusage(max(u.total, 10 ** 12), u.used, max(u.free, 100 * 10 ** 9))


@pytest.fixture(autouse=True)
def _fake_free_disk(monkeypatch):
    """Tests never depend on the real free disk (the guard refuses below 1 GB); subprocesses inherit this too.
    Tests of the guard itself delenv PRINCIPIA_TEST_FREE_GB or monkeypatch guard.free_gb."""
    monkeypatch.setenv("PRINCIPIA_TEST_FREE_GB", "100")
    # in-process readers of shutil.disk_usage (lit_cover's sync guard) see 100 GB too; tests of the refusal path
    # monkeypatch shutil.disk_usage themselves (later patch wins)
    monkeypatch.setattr(shutil, "disk_usage", _roomy_disk_usage)


@pytest.fixture(autouse=True)
def _close_http_errors(monkeypatch):
    """Tests build urllib HTTPErrors for fake transports; production paths that swallow them can't close what a test
    made, and an unclosed HTTPError is a ResourceWarning. Close every one at teardown."""
    made = []
    orig = urllib.error.HTTPError.__init__

    def init(self, *a, **k):
        orig(self, *a, **k)
        made.append(self)

    monkeypatch.setattr(urllib.error.HTTPError, "__init__", init)
    yield
    for e in made:
        e.close()


@pytest.fixture(autouse=True)
def _no_seen_log(tmp_path, monkeypatch):
    """Live lit fetches append new papers to work/corpus/seen.jsonl (#257); tests write to a temp file instead."""
    monkeypatch.setenv("PRINCIPIA_SEEN", str(tmp_path / "seen.jsonl"))


@pytest.fixture(autouse=True)
def _isolate_internal_prior(tmp_path, monkeypatch):
    """The internal-notes index (work/prior-sweep/internal.sqlite) and the notes cache are real data: a test that reaches
    ensure()/refresh() would rebuild or rewrite them (a 60 s build of the real notes, and the real index changed).
    Tests get an empty private pair; the ones that need a cache or db set their own."""
    monkeypatch.setenv("PRINCIPIA_INTERNAL_DB", str(tmp_path / "internal.sqlite"))
    monkeypatch.setenv("PRINCIPIA_NOTES_CACHE", str(tmp_path / "notes_cache"))


@pytest.fixture(autouse=True)
def _isolate_ext_snapshots(tmp_path, monkeypatch):
    """`lit all` fans out to fc/oam, which walk the real ~/.cache/principia snapshots (tens of thousands of files, ~3 s a
    run, and results that depend on the machine). Tests see an empty dir; the ones that build snapshots set their own."""
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "ext_none"))


# ---- categories and speed markers (see tests/README.md) ----
# One line per test file: new files only need an entry here (test_categories.py fails otherwise).
CATEGORIES = {
    "lit": "test_aac test_atlas test_cards test_credibility test_idents test_internal_prior test_lit test_lit_fanout test_lit_sources test_lit_audit test_lit_eval "
           "test_lit_slow test_lit_snapshot test_lit_tooling test_lit_ux test_litsrc test_prior_sweep test_prior_precision "
           "test_stacks test_unified test_unified_export test_update_check test_unified_parts test_search_ops test_intent test_bm25f",
    "corpus": "test_lit_corpus test_lit_eval2 test_fresh_digest test_corpus_refresh test_corpus_seed test_library_link",
    "kg": "test_kg_outreach",
    "lean": "test_lean",
    "affine": "test_affine test_affine_controls test_affine_maps test_affine_pairs test_affine_sieve "
              "test_affine_ternary test_affine_ternary_paired",
    "controls": "test_controls test_controls_check test_controls_mapred",
    "watch": "test_watch test_watchd test_watchd_health test_partwatch_prune test_waitland",
    "backlog": "test_stores",
    "notes": "test_notecheck test_parsers test_notetop",
    "api": "test_core test_endpoints test_network",
    "docs": "test_rosetta",
    "cli": "test_begin test_finish_claim test_behaviors test_cost test_help test_init test_jobs test_portability test_categories test_pubcheck test_fileio_locking",
}
FILE_CATEGORY = {f: cat for cat, files in CATEGORIES.items() for f in files.split()}

# Tests over ~1 s (measured with --durations; parametrized variants share the base name). Add new ones here.
SLOW = {
    "test_affine_maps.py::test_forest_matches_ctl",
    "test_affine_pairs.py::test_pandoro_complete_D_le_S_line_straight",
    "test_affine_pairs.py::test_price_and_residue_filters",
    "test_affine_sieve.py::test_estimate_matches_exact_counts",
    "test_affine_ternary.py::test_c_core_equals_python_scan_both_orientations_and_procs",
    "test_affine_ternary.py::test_generated_pool_replays_on_a_neighbour",
    "test_affine_ternary_paired.py::test_generator_recall_on_anton_p_hops",
    "test_affine_ternary_paired.py::test_paired_scan_makes_p_hops_on_neighbour",
    "test_controls.py::test_cli_run_and_matrix",
    "test_controls_mapred.py::test_chunked_reduce_equals_single_run",
    "test_help.py::test_every_subcommand_help_prints_and_never_runs",
    "test_internal_prior.py::test_fallback_server_search_mocked",
    "test_jobs.py::test_log_and_tail",
    "test_jobs.py::test_mem_cap_kills_and_says_why",
    "test_jobs.py::test_sigkill_after_grace",
    "test_lit_fanout.py::test_all_default_includes_new_sources",
    "test_lit_fanout.py::test_all_degrades_gh_sources_to_skipped_when_spent",
    "test_lit.py::test_all_fanout_merges_and_reports_failures",
    "test_lit_sources.py::test_all_includes_palomar_lts_axiom_and_sources_ready",
    "test_lit_sources.py::test_ccc_all_membership_dedupe_and_skip",
    "test_lit_sources.py::test_md_all_membership_and_palomar_dedupe",
    "test_lit_corpus.py::test_locked_no_db_waits_then_builds",
    "test_lit_corpus.py::test_locked_second_caller_uses_old_db",
    "test_lit_ux.py::test_json_single_source_and_local",
    "test_litsrc.py::test_run_many_parallel_ordered_with_timeout",
    "test_watchd.py::test_wait_times_out_on_routine_only",
    "test_watchd.py::test_wait_wakes_on_urgent",
}
OPT_IN = ("network", "heavy")  # skipped unless named in -m


def pytest_configure(config):
    for cat in CATEGORIES:
        config.addinivalue_line("markers", f"{cat}: tests of the {cat} area (assigned by tests/conftest.py)")


def pytest_collection_modifyitems(config, items):
    expr = config.option.markexpr or ""
    keep, dropped = [], []
    for item in items:
        stem = os.path.basename(str(item.fspath))[:-3]
        cat = FILE_CATEGORY.get(stem)
        if cat:
            item.add_marker(getattr(pytest.mark, cat))
        base = item.nodeid.split("::", 1)[-1].split("[")[0]
        if f"{os.path.basename(str(item.fspath))}::{base}" in SLOW:
            item.add_marker(pytest.mark.slow)
        if any(item.get_closest_marker(m) and m not in expr for m in OPT_IN):
            dropped.append(item)
        else:
            keep.append(item)
    if dropped:
        config.hook.pytest_deselected(items=dropped)
        items[:] = keep

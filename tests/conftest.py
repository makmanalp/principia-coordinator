import os
import shutil
import sys
import urllib.error

import pytest

# Never let a test inherit git's hook environment (GIT_DIR, GIT_INDEX_FILE, GIT_WORK_TREE, ...): a test that runs
# `git init`/`git config` in a temp dir would otherwise change the real repository (18 Dec: core.bare=true).
for _k in [k for k in os.environ if k.startswith("GIT_") and k not in ("GIT_TERMINAL_PROMPT", "GIT_ASKPASS", "GIT_SSH_COMMAND")]:
    del os.environ[_k]

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from principia import config  # noqa: E402


def make_cfg(user="mali", maintainers=("anton", "progress-critic-agent")):
    return config.Config(user, "0123456789abcdef0123456789abcdef", maintainers, sessions_dir="/nonexistent")


# PRINCIPIA_* variables other autouse fixtures below set themselves; everything else is cleared per test.
_FIXTURE_SET_ENV = {"PRINCIPIA_CORPUS_INDEX", "PRINCIPIA_CORPUS_AUTOBUILD", "PRINCIPIA_NO_SNAPSHOT", "PRINCIPIA_NO_UPDATE_CHECK",
                    "PRINCIPIA_TEST_FREE_GB", "PRINCIPIA_SEEN", "PRINCIPIA_INTERNAL_DB", "PRINCIPIA_NOTES_CACHE", "PRINCIPIA_EXT_DIR",
                    "PRINCIPIA_DATA_ROOT"}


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
def _isolate_inbox(tmp_path, monkeypatch):
    """`./p pub` refusals write to the watcher inbox; tests must never add lines to the live log/inbox.jsonl."""
    from principia import watchd
    monkeypatch.setattr(watchd, "INBOX", tmp_path / "inbox.jsonl")


@pytest.fixture(autouse=True)
def _isolate_pace(tmp_path, monkeypatch):
    """The fetchers' slots (principia/pacer.py `shared`) must not touch the live log/pace.json or wait on it."""
    from principia import pacer
    monkeypatch.setattr(pacer, "SHARED_PATH", tmp_path / "pace.json")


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
def _isolate_data_root(request, tmp_path, monkeypatch):
    """Local data (caches, indexes, config, library; principia/paths.py REGISTRY) resolves through the data root, which in a
    worktree is the MAIN checkout: a test that writes a cache would write main's (19 Dec: test_lean replaced the real
    lean index with a fake). Tests get an empty private data root; network tests keep the real one (they need the config)."""
    if not request.node.get_closest_marker("network"):
        monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path / "data_root"))


@pytest.fixture(autouse=True)
def _isolate_ext_snapshots(tmp_path, monkeypatch):
    """`lit all` fans out to fc/oam, which walk the real ~/.cache/principia snapshots (tens of thousands of files, ~3 s a
    run, and results that depend on the machine). Tests see an empty dir; the ones that build snapshots set their own."""
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "ext_none"))


# ---- categories and speed markers (see tests/README.md) ----
# One line per test file: new files only need an entry here (test_categories.py fails otherwise).
CATEGORIES = {
    "lit": "test_public_canary test_publish_config test_aac test_atlas test_card_lane test_cards test_credibility test_idents test_internal_prior test_lit test_lit_fanout test_lit_sources test_lit_audit test_lit_eval test_lit_baseline  test_signals_version "
           "test_lit_slow test_lit_snapshot test_lit_fm test_lit_tooling test_lit_ux test_litsrc test_prior_sweep test_prior_fulltext test_prior_sweep_cached_list test_prior_precision test_lit_all_replay "
           "test_stacks test_unified test_unified_links test_unified_export test_index_release test_update_check test_unified_parts test_search_ops test_lit_queryops test_intent test_dataset test_export_stubs test_flags test_snapshot_db test_data_root test_stale_index_notice test_litkit_boundary test_curie test_cids test_works test_zenodo_links test_id_aliases test_public_triage test_works_search test_concepts test_rstation test_erdosai test_partstubs test_oeisidx test_rediscovery test_rediscovery_step2 test_ghpoll test_missing test_libindex test_ghdocs test_children test_ledgersearch test_webindex test_farmhand_site",
    "corpus": "test_lit_corpus test_latex_stmts test_lit_eval2 test_fresh_digest test_hexagon test_fresh_sources test_pacer test_corpus_refresh test_zenodo_lean test_lean_attached test_ccc_ids test_prior_digest test_parsememo test_tagged_post test_lts_watch test_record_history test_corpus_seed test_fringe test_library_link test_librender test_corpus_keys test_atom_feed test_impan test_figshare",
    "kg": "test_kg_cluster_names test_kg_outreach test_kg_outside_authors test_kg_build_site test_threads",
    "graph": "test_graphwalk",
    "lean": "test_lean test_lean_check test_lean_deps test_lean_exact",
    "affine": "test_affine test_affine_controls test_affine_maps test_affine_pairs test_affine_sieve "
              "test_affine_ternary test_affine_ternary_paired",
    "controls": "test_controls test_controls_check test_controls_mapred",
    "watch": "test_watch test_watchd test_watchd_health test_partwatch_prune test_partwatch_skip test_waitland test_usage test_duet_idle",
    "skills": "test_skills",
    "backlog": "test_stores",
    "notes": "test_notecheck test_parsers test_notetop test_notefetch_errata test_notefetch_scan test_p221_witness",
    "api": "test_core test_endpoints test_net test_network test_overload_retry",
    "docs": "test_rosetta",
    "seq": "test_seq",
    "cli": "test_subprocess_timeouts test_linux_portability test_browser test_begin test_finish_claim test_behaviors test_cost test_help test_init test_jobs test_portability test_categories test_pubcheck test_fileio_locking test_git_env_guard test_lint_hook test_search_deps test_cli_contract test_pub_alert test_pub_remote test_farmhand_deploy test_chores test_datapack test_datapublish test_hf_upload",
}
FILE_CATEGORY = {f: cat for cat, files in CATEGORIES.items() for f in files.split()}

# Tests over ~1 s live in tests/slow_tests.txt ("test_x.py::test_name", parametrized variants share the name).
# Regenerate with tools/update_slow.py (measured, not hand-kept).
with open(os.path.join(os.path.dirname(__file__), "slow_tests.txt")) as _f:
    SLOW = {l.strip() for l in _f if l.strip() and not l.startswith("#")}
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

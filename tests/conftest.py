import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from principia import config  # noqa: E402


def make_cfg(user="mali", maintainers=("anton", "progress-critic-agent")):
    return config.Config(user, "0123456789abcdef0123456789abcdef", maintainers, sessions_dir="/nonexistent")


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
def _fake_free_disk(monkeypatch):
    """Tests never depend on the real free disk (the guard refuses below 1 GB); subprocesses inherit this too.
    Tests of the guard itself delenv PRINCIPIA_TEST_FREE_GB or monkeypatch guard.free_gb."""
    monkeypatch.setenv("PRINCIPIA_TEST_FREE_GB", "100")


@pytest.fixture(autouse=True)
def _no_seen_log(tmp_path, monkeypatch):
    """Live lit fetches append new papers to work/corpus/seen.jsonl (#257); tests write to a temp file instead."""
    monkeypatch.setenv("PRINCIPIA_SEEN", str(tmp_path / "seen.jsonl"))

import email.message
import urllib.error

import pytest

from principia import lit


def _err(code, retry_after=None):
    h = email.message.Message()
    if retry_after is not None:
        h["Retry-After"] = str(retry_after)
    return urllib.error.HTTPError("http://x/", code, "Too Many", h, None)


@pytest.fixture
def env(monkeypatch, tmp_path):
    sleeps, calls = [], []
    monkeypatch.setattr(lit, "CACHE", tmp_path)
    monkeypatch.setattr(lit, "SLEEP", sleeps.append)
    monkeypatch.setattr(lit, "SLOW_FLAG", False)
    monkeypatch.delenv("PRINCIPIA_LIT_SLOW", raising=False)
    lit.WAITED[0] = 0.0
    del lit.RATE_LIMITED[:]

    def fake(errors):
        it = iter(errors)

        def uo(req, timeout):
            calls.append(req.full_url)
            e = next(it, None)
            if e is None:
                return 200, {}, b"ok"
            raise e
        monkeypatch.setattr(lit, "_urlopen", uo)
    return sleeps, calls, fake


def test_slow_backoff_then_success(env):
    sleeps, calls, fake = env
    fake([_err(429), _err(503)])
    lit.SLOW_FLAG = True
    assert lit.fetch("http://x/", pace="arxiv") == b"ok"
    assert len(calls) == 3 and 10 in sleeps and 30 in sleeps


def test_slow_retry_after_capped_and_give_up(env, capsys):
    sleeps, calls, fake = env
    fake([_err(429, 500), _err(429, 5), _err(429), _err(429)])
    lit.SLOW_FLAG = True
    with pytest.raises(urllib.error.HTTPError):
        lit.fetch("http://x/", pace="arxiv")
    assert len(calls) == 4  # first try + 3 retries, never more
    assert 120 in sleeps and 5 in sleeps and 90 in sleeps and max(sleeps) <= 120
    assert "giving up" in capsys.readouterr().err


def test_slow_pacing_multiplied(env, monkeypatch):
    sleeps, calls, fake = env
    monkeypatch.setenv("PRINCIPIA_LIT_SLOW", "1")
    assert lit.slow()
    fake([])
    lit.fetch("http://x/", pace="arxiv")
    lit.fetch("http://x/", pace="arxiv")
    assert any(s > 3.1 for s in sleeps)  # gap 9.3 s, not 3.1
    sleeps.clear()
    lit.fetch("http://other.example/")  # unpaced source still gets >= 3 s between calls
    lit.fetch("http://other.example/")
    assert sleeps and sleeps[0] > 0


def test_normal_mode_unchanged_and_hint(env, capsys, monkeypatch):
    sleeps, calls, fake = env
    fake([_err(429)] * 10)
    with pytest.raises(urllib.error.HTTPError):
        lit.fetch("http://x/", pace="arxiv")
    assert len(calls) == 4 and lit.RATE_LIMITED == ["arxiv"]
    fake([_err(429)] * 10)
    monkeypatch.setitem(lit.SOURCES, "arxiv", lambda q, n, o: lit.fetch("http://x/", pace="arxiv"))
    assert lit.main(["arxiv", "collatz", "--refresh"]) == 1
    assert "rate-limited: retry with --slow" in capsys.readouterr().err


def test_all_notice_and_total_wait(env, capsys, monkeypatch):
    for s in ("arxiv", "zbmath"):
        monkeypatch.setitem(lit.SOURCES, s, lambda q, n, o: [])
    monkeypatch.setattr(lit, "local_search", lambda *a, **k: [])
    monkeypatch.setattr(lit, "cache_search", lambda *a, **k: [])
    assert lit.main(["all", "collatz", "--slow", "--sources", "arxiv,zbmath", "--refresh"]) == 0
    err = capsys.readouterr().err
    assert "slow mode on" in err and "waited" in err

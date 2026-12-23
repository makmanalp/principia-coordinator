"""./p notes scan survives Principia's transient HTTP 500s (#518): backoff with injectable sleeps."""

import email.message
import urllib.error

import pytest

from principia import api, notefetch


def err(code: int, retry_after: str | None = None) -> urllib.error.HTTPError:
    headers = email.message.Message()
    if retry_after:
        headers["Retry-After"] = retry_after
    return urllib.error.HTTPError("https://x/api", code, "D1 overloaded", headers, None)


@pytest.fixture
def cache(tmp_path, monkeypatch):
    for name, rel in (
        ("CACHE", ""),
        ("INDEX", "index.json"),
        ("CHANNELS", "channels.json"),
    ):
        monkeypatch.setattr(notefetch, name, str(tmp_path / rel))
    chans = {"channels": [{"slug": "a", "size": 1, "updated_at": 1}]}
    monkeypatch.setattr(api, "notes_channels", lambda: chans)
    return tmp_path


def scripted(monkeypatch, *answers):
    left = list(answers)

    def page(slug):
        x = left.pop(0)
        if isinstance(x, Exception):
            raise x
        return x

    monkeypatch.setattr(api, "notes_page", page)


def test_scan_retries_500_then_succeeds(cache, monkeypatch, capsys):
    scripted(monkeypatch, err(500), err(503, "7"), {"body": '<a id="n-abcdef"></a>'})
    slept: list[float] = []
    notefetch.cmd_scan([], sleep=slept.append)
    assert slept == [30, 7]  # schedule, then the server's Retry-After
    assert "fetched 1 page(s)" in capsys.readouterr().out
    assert notefetch.load_index()["notes"] == {"n-abcdef": "a"}


def test_scan_gives_up_after_the_schedule(cache, monkeypatch):
    scripted(monkeypatch, err(500), err(500), err(500), err(500))
    slept: list[float] = []
    with pytest.raises(urllib.error.HTTPError):
        notefetch.cmd_scan([], sleep=slept.append)
    assert slept == [30, 60, 120]


def test_scan_does_not_retry_404(cache, monkeypatch):
    scripted(monkeypatch, err(404))
    slept: list[float] = []
    with pytest.raises(urllib.error.HTTPError):
        notefetch.cmd_scan([], sleep=slept.append)
    assert slept == []

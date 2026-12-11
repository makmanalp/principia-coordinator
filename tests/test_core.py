import urllib.request

import pytest

from principia import cli, config, http


def test_http_never_sends_cookies_or_auth():
    h = http._headers({"Cookie": "a=b", "authorization": "Bearer x", "If-None-Match": "e"})
    assert {k.lower() for k in h} == {"user-agent", "accept", "accept-encoding", "if-none-match"}
    assert h["User-Agent"] == "curl/8.7.1" and h["Accept-Encoding"] == "gzip"
    kinds = {type(x) for x in http._OPENER.handlers}
    assert urllib.request.HTTPCookieProcessor not in kinds
    assert not any(issubclass(k, (urllib.request.AbstractBasicAuthHandler, urllib.request.AbstractDigestAuthHandler))
                   for k in kinds)


def test_http_retry_once(monkeypatch):
    calls = []

    class Resp:
        headers = {}

        def read(self):
            return b'{"ok": 1}'

        def __enter__(self):
            return self

        def __exit__(self, *a):
            return False

    def fake_open(req, timeout):
        calls.append(req.full_url)
        if len(calls) == 1:
            raise urllib.error.URLError("boom")
        return Resp()

    monkeypatch.setattr(http._OPENER, "open", fake_open)
    monkeypatch.setattr(http.time, "sleep", lambda s: None)
    assert http.get_json("https://example.invalid/x") == {"ok": 1} and len(calls) == 2


def test_http_404_not_retried(monkeypatch):
    calls = []

    def fake_open(req, timeout):
        calls.append(1)
        raise urllib.error.HTTPError(req.full_url, 404, "nf", {}, None)

    monkeypatch.setattr(http._OPENER, "open", fake_open)
    with pytest.raises(urllib.error.HTTPError):
        http.get_json("https://example.invalid/x")
    assert calls == [1]


def test_config_missing_file(tmp_path, monkeypatch):
    with pytest.raises(config.ConfigError) as e:
        config.load(tmp_path / "nope.toml")
    assert "principia.example.toml" in str(e.value)


def test_config_env_overrides(tmp_path, monkeypatch):
    f = tmp_path / "p.toml"
    f.write_text('[account]\nuser = "alice"\nproject = "p1"\nmaintainers = ["m"]\n')
    c = config.load(f)
    assert (c.user, c.project, c.maintainers, c.mention) == ("alice", "p1", {"m"}, "@alice")
    monkeypatch.setenv("PRINCIPIA_USER", "Bob")
    monkeypatch.setenv("PRINCIPIA_PROJECT", "p2")
    c = config.load(f)
    assert (c.user, c.project, c.mention) == ("Bob", "p2", "@bob")


def test_example_config_loads():
    c = config.load(config.ROOT / "principia.example.toml")
    assert c.user == "your-username" and c.maintainers


def test_cli_help_and_unknown(capsys):
    assert cli.main(["--help"]) == 0
    assert "parts watch" in capsys.readouterr().out
    with pytest.raises(SystemExit) as e:
        cli.main(["frobnicate"])
    assert e.value.code == 2


def test_cli_dispatch(monkeypatch):
    got = {}
    monkeypatch.setattr(cli, "run", lambda mod, argv: got.setdefault("x", (mod, argv)) and 0)
    for argv, want in ((["note", "n-1"], ("notefetch", ["note", "n-1"])),
                       (["parts", "show", "lean-1"], ("precheck", ["--show", "lean-1"])),
                       (["lib", "add", "k", "f.pdf"], ("libadd", ["k", "f.pdf"])),
                       (["watchlist", "ids"], ("watchnotes", ["ids"]))):
        got.clear()
        with pytest.raises(SystemExit):
            cli.main(argv)
        assert got["x"] == want

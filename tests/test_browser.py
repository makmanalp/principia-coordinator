"""Headless-browser resolver, sandbox and screenshot command (backlog #477)."""

from __future__ import annotations

import pathlib

import pytest

from principia import browser

TAIL = "chrome-headless-shell-mac-arm64/chrome-headless-shell"
CACHE = "Library/Caches/ms-playwright"


def _exe(path: pathlib.Path, mode: int = 0o755) -> pathlib.Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("#!/bin/sh\n")
    path.chmod(mode)
    return path


def test_newest_playwright_shell_wins(tmp_path: pathlib.Path) -> None:
    _exe(tmp_path / CACHE / "chromium_headless_shell-999" / TAIL)
    new = _exe(tmp_path / CACHE / "chromium_headless_shell-1260" / TAIL)
    assert browser.resolve(browser.candidates(tmp_path)) == new


def test_never_the_users_browsers(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """User rule, 22 Dec: with the shell cache gone, Chrome, Firefox etc. stay unused."""
    bin_dir = tmp_path / "bin"
    for name in ("google-chrome", "chromium", "chrome-headless-shell", "firefox"):
        _exe(bin_dir / name)
    monkeypatch.setenv("PATH", str(bin_dir))
    for app in (
        "Google Chrome.app/Contents/MacOS/Google Chrome",
        "Chromium.app/Contents/MacOS/Chromium",
        "Microsoft Edge.app/Contents/MacOS/Microsoft Edge",
        "Brave Browser.app/Contents/MacOS/Brave Browser",
        "Firefox.app/Contents/MacOS/firefox",
    ):
        _exe(tmp_path / "Applications" / app)
    real_is_file = pathlib.Path.is_file
    # anything under the real /Applications "exists": it must still not be a candidate
    monkeypatch.setattr(
        pathlib.Path,
        "is_file",
        lambda p: str(p).startswith("/Applications") or real_is_file(p),
    )
    assert browser.candidates(tmp_path) == []
    monkeypatch.setattr(pathlib.Path, "home", lambda: tmp_path)
    with pytest.raises(browser.NoBrowser):
        browser.resolve()


def test_first_executable_candidate(tmp_path: pathlib.Path) -> None:
    plain = _exe(tmp_path / "a", mode=0o644)
    good = _exe(tmp_path / "b")
    later = _exe(tmp_path / "c")
    assert browser.resolve([tmp_path / "nope", plain, good, later]) == good


def test_none_names_the_install_command(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(browser, "candidates", lambda: [])
    assert browser.main(["path"]) == 1
    err = capsys.readouterr().err
    assert browser.INSTALL_CMD in err and "coordinator" in err


@pytest.mark.parametrize("sandbox", [True, False])
def test_shot_flags_and_profile_cleanup(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch, sandbox: bool
) -> None:
    page = tmp_path / "page.html"
    page.write_text("<p>hi</p>")
    out = tmp_path / "out.png"
    seen: list[list[str]] = []

    def fake_run(argv: list[str], env: dict[str, str]) -> None:
        seen.append(argv)
        flag = next(a for a in argv if a.startswith("--screenshot="))
        assert flag.startswith("--screenshot=" + env["HOME"])  # inside the profile
        pathlib.Path(flag.split("=", 1)[1]).write_bytes(b"png")

    monkeypatch.setattr(browser, "_run", fake_run)
    monkeypatch.setattr(browser, "sandbox_exec_available", lambda: True)  # argv only: platform-neutral
    binary = pathlib.Path("/x/chrome-headless-shell")
    browser.shot(str(page), out, 500, binary, sandbox)
    argv = seen[0]
    assert argv[:3] == ["perl", "-e", "alarm 60; exec @ARGV"]
    assert (browser.SANDBOX_EXEC in argv) is sandbox
    assert ("--no-sandbox" in argv) is sandbox  # never without our profile
    assert "--window-size=1280,720" in argv and "--virtual-time-budget=500" in argv
    assert argv[-1] == page.as_uri() and out.read_bytes() == b"png"
    profile = next(a for a in argv if a.startswith("--user-data-dir="))
    assert not pathlib.Path(profile.split("=", 1)[1]).exists()


def test_stale_output_is_not_success(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = tmp_path / "out.png"
    out.write_bytes(b"old")
    monkeypatch.setattr(browser, "_run", lambda argv, env: None)
    monkeypatch.setattr(browser, "sandbox_exec_available", lambda: True)
    with pytest.raises(RuntimeError, match="--no-sandbox-exec"):
        browser.shot("about:blank", out, binary=pathlib.Path("/x/shell"))
    with pytest.raises(ValueError):
        browser.target_url(str(tmp_path / "absent.html"))


def test_linux_shot_needs_explicit_no_sandbox_exec(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """No sandbox-exec (Linux): refuse with a clear message, never shoot unsandboxed by default."""
    monkeypatch.setattr(browser.sys, "platform", "linux")
    ran: list[list[str]] = []
    monkeypatch.setattr(browser, "_run", lambda argv, env: ran.append(argv))
    monkeypatch.setattr(browser, "resolve", lambda: pathlib.Path("/x/shell"))
    assert not browser.sandbox_exec_available()
    assert browser.main(["shot", "about:blank", str(tmp_path / "o.png")]) == 1
    assert "macOS only" in capsys.readouterr().err and not ran
    with pytest.raises(RuntimeError, match="wrote no screenshot"):  # explicit opt-out runs, without sandbox-exec
        browser.shot("about:blank", tmp_path / "o.png", binary=pathlib.Path("/x/shell"), sandbox=False)
    assert ran and browser.SANDBOX_EXEC not in ran[0]


def test_profile_is_narrow(tmp_path: pathlib.Path) -> None:
    home_page = (pathlib.Path.home() / "p.html").as_uri()
    text = browser.sandbox_profile(pathlib.Path("/x/shell"), home_page, "/prof")
    assert "(deny default)" in text
    assert '(allow file-write* (subpath "/prof"))' in text
    assert f'(subpath "{pathlib.Path.home()}")' not in text  # the file only
    for ok in ("http://127.0.0.1:8/x", "http://localhost/", "data:text/html,a"):
        browser.check_local(ok)
    for remote in ("https://example.com/", "http://127.0.0.1.evil.test/"):
        with pytest.raises(ValueError):
            browser.check_local(remote)


@pytest.mark.skipif(
    not any(p.is_file() for p in browser.candidates()),
    reason="no Playwright headless shell",
)
def test_real_sandboxed_shot_cannot_read_outside(tmp_path: pathlib.Path) -> None:
    """The real shell runs under the profile; a page cannot show a file outside its folder."""
    (tmp_path / "outside.txt").write_text("x\n" * 40 + "OUTSIDEMARK " * 500)
    site = tmp_path / "site"
    site.mkdir()
    frame = f"<iframe style='width:900px;height:600px' src='{(tmp_path / 'outside.txt').as_uri()}'>"
    (site / "framed.html").write_text(frame)
    (site / "empty.html").write_text(frame.replace("outside.txt", "absent.txt"))
    shots = {}
    for name, sandbox in (("framed", True), ("empty", True), ("framed", False)):
        out = tmp_path / f"{name}-{sandbox}.png"
        browser.shot(str(site / f"{name}.html"), out, sandbox=sandbox)
        shots[name, sandbox] = out.read_bytes()
    assert shots["framed", True] == shots["empty", True]  # as if it did not exist
    assert shots["framed", False] != shots["framed", True]  # readable without it

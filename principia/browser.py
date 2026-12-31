"""Headless browser for page checks: `./p browser path` | `./p browser shot <url-or-file> <out.png>`.

Only Playwright's headless shell is used (newest revision), never the user's own browsers. Nothing is downloaded
or installed here. The shot runs under a deny-by-default `sandbox-exec` profile (see sandbox_profile): it reads
system files, the browser and the target's folder, writes only a throwaway profile, and reaches only localhost;
`--no-sandbox-exec` turns that off (needed for pages or assets on other hosts). Stdlib only.
"""

from __future__ import annotations

import argparse
import contextlib
import os
import pathlib
import shutil
import signal
import subprocess
import sys
import tempfile
import urllib.parse
import urllib.request

TIMEOUT_S = 60
SIZE = "1280,720"
INSTALL_CMD = (
    "uv run --no-project --with playwright python -m playwright install "
    "chromium-headless-shell"
)
SANDBOX_EXEC = "/usr/bin/sandbox-exec"
_SHELLS = (
    "chromium_headless_shell-*/chrome-headless-shell-mac-arm64/chrome-headless-shell"
)
_LOCAL_HOSTS = ("localhost", "127.0.0.1", "::1")
_SYSTEM = ("/System", "/usr/lib", "/Library/Fonts")


class NoBrowser(Exception):
    """No candidate is an executable file."""


def _revision(path: pathlib.Path) -> int:
    tail = path.parts[-3].rsplit("-", 1)[1]
    return int(tail) if tail.isdigit() else 0


def candidates(home: pathlib.Path | None = None) -> list[pathlib.Path]:
    """Playwright headless shells, newest revision first."""
    cache = (home or pathlib.Path.home()) / "Library/Caches/ms-playwright"
    return sorted(cache.glob(_SHELLS), key=_revision, reverse=True)


def resolve(paths: list[pathlib.Path] | None = None) -> pathlib.Path:
    for p in candidates() if paths is None else paths:
        if p.is_file() and os.access(p, os.X_OK):
            return p
    raise NoBrowser(
        "no Playwright headless shell found. Ask the coordinator, do not install it "
        f"yourself. Install command: {INSTALL_CMD}"
    )


def target_url(target: str) -> str:
    """A URL as given, or an existing file as a file:// URL."""
    if "://" in target or target.startswith(("data:", "about:")):
        return target
    path = pathlib.Path(target).expanduser()
    if not path.is_file():
        raise ValueError(f"not a URL and no such file: {target}")
    return path.resolve().as_uri()


def _sb(kind: str, path: str) -> str:
    quoted = path.replace("\\", "\\\\").replace('"', '\\"')
    return f'({kind} "{quoted}")'


def _target_reads(url: str) -> list[str]:
    """Sandbox read filters for a file:// target: its folder (sibling assets), or only the file
    when that folder holds the home directory."""
    parts = urllib.parse.urlsplit(url)
    if parts.scheme != "file":
        return []
    file = os.path.realpath(urllib.request.url2pathname(parts.path))
    folder = os.path.dirname(file)
    home = os.path.realpath(pathlib.Path.home())
    if os.path.commonpath([folder, home]) == folder:
        return [_sb("literal", file)]
    return [_sb("subpath", folder)]


def check_local(url: str) -> None:
    """The sandbox reaches localhost only; a remote page would be a picture of an error."""
    parts = urllib.parse.urlsplit(url)
    if parts.scheme in ("file", "data", "about") or parts.hostname in _LOCAL_HOSTS:
        return
    raise ValueError(
        f"the sandbox reaches localhost only; for {url} add --no-sandbox-exec"
    )


def sandbox_profile(binary: pathlib.Path, url: str, profile: str) -> str:
    """Deny by default. Chromium may run itself again, meet its own children over its rendezvous
    Mach port, read system files, its folder and the target, write `profile` (realpath), and
    connect to localhost. No other mach lookups, programs, hosts or writes."""
    exe = os.path.realpath(binary)
    own = os.path.dirname(exe)
    system = [_sb("subpath", r) for r in _SYSTEM]
    reads = [_sb("literal", "/"), *system, _sb("subpath", own)]
    reads += [_sb("subpath", profile), *_target_reads(url)]
    reads += [_sb("literal", f"/dev/{n}") for n in ("null", "random", "urandom")]
    rendezvous = (
        r'(global-name-regex #"^org\.chromium\..*MachPortRendezvousServer\.[0-9]+$")'
    )
    return "\n".join(
        [
            "(version 1)",
            "(deny default)",
            f"(allow process-exec {_sb('literal', exe)})",
            "(allow process-fork)",
            "(allow sysctl-read)",
            "(allow file-read-metadata)",
            f"(allow file-read* {' '.join(reads)})",
            f"(allow file-map-executable {' '.join(system)} {_sb('subpath', own)})",
            f"(allow file-write* {_sb('subpath', profile)})",
            '(allow file-write-data (literal "/dev/null"))',
            f"(allow mach-register {rendezvous})",
            f"(allow mach-lookup {rendezvous})",
            '(allow network-outbound (remote ip "localhost:*"))',
            # a second name for the whole user volume, inside /System
            '(deny file-read* (subpath "/System/Volumes/Data"))',
        ]
    )


def shot_argv(
    binary: pathlib.Path,
    url: str,
    out: pathlib.Path,
    profile: str,
    wait_ms: int,
    sandbox: bool = True,
) -> list[str]:
    args = [f"--user-data-dir={profile}", f"--window-size={SIZE}"]
    if wait_ms:
        args.append(f"--virtual-time-budget={wait_ms}")
    args += [f"--screenshot={out}", url]
    # perl's alarm survives exec: headless Chrome often writes its output and never exits
    wrap = ["perl", "-e", f"alarm {TIMEOUT_S}; exec @ARGV"]
    if sandbox:
        wrap += [SANDBOX_EXEC, "-p", sandbox_profile(binary, url, profile)]
        # Chromium's own sandbox cannot nest inside ours; ours is what confines it
        args.insert(0, "--no-sandbox")
    return [*wrap, str(binary), *args]


def _run(argv: list[str], env: dict[str, str] | None = None) -> None:
    """Run in its own process group and kill only that group afterwards."""
    proc = subprocess.Popen(
        argv,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        start_new_session=True,
        env=env,
    )
    try:
        with contextlib.suppress(subprocess.TimeoutExpired):
            proc.wait(timeout=TIMEOUT_S + 10)
    finally:
        with contextlib.suppress(ProcessLookupError, PermissionError):
            os.killpg(proc.pid, signal.SIGKILL)
        proc.wait()


def sandbox_exec_available() -> bool:
    """sandbox-exec exists only on macOS."""
    return sys.platform == "darwin" and os.path.exists(SANDBOX_EXEC)


NO_SANDBOX_EXEC = (
    f"{SANDBOX_EXEC} is macOS only and missing here ({sys.platform}); pass --no-sandbox-exec to shoot "
    "without it (Chromium's own sandbox stays on; the page may then reach any host)"
)


def shot(
    target: str,
    out: pathlib.Path,
    wait_ms: int = 0,
    binary: pathlib.Path | None = None,
    sandbox: bool = True,
) -> None:
    if sandbox and not sandbox_exec_available():
        raise RuntimeError(NO_SANDBOX_EXEC)
    binary = binary or resolve()
    url = target_url(target)
    if sandbox:
        check_local(url)
    out = out.expanduser().resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    out.unlink(missing_ok=True)  # an old picture must not pass for this run's
    with tempfile.TemporaryDirectory(
        prefix="p-browser-", ignore_cleanup_errors=True
    ) as tmp:
        profile = os.path.realpath(tmp)  # the sandbox matches real paths
        # written inside the profile, so the browser needs no write access anywhere else
        png = pathlib.Path(profile) / "shot.png"
        env = {**os.environ, "HOME": profile, "TMPDIR": profile}
        _run(shot_argv(binary, url, png, profile, wait_ms, sandbox), env)
        if png.is_file() and png.stat().st_size:
            shutil.copyfile(png, out)
    if not out.is_file():
        hint = "; retry with --no-sandbox-exec to rule out the sandbox" * sandbox
        raise RuntimeError(
            f"{binary} wrote no screenshot (timeout {TIMEOUT_S} s){hint}"
        )


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(prog="./p browser", description=__doc__)
    sub = ap.add_subparsers(dest="verb", required=True)
    sub.add_parser("path", help="print the headless browser that would be used")
    sp = sub.add_parser("shot", help=f"screenshot at {SIZE} with a throwaway profile")
    sp.add_argument("target", help="URL or file")
    sp.add_argument("out", type=pathlib.Path, help="output .png")
    sp.add_argument(
        "--wait-ms", type=int, default=0, help="let scripts run this long first"
    )
    sp.add_argument(
        "--no-sandbox-exec",
        action="store_true",
        help="run without the macOS sandbox (pages on other hosts)",
    )
    a = ap.parse_args(argv)
    try:
        binary = resolve()
        if a.verb == "path":
            print(binary)
            return 0
        shot(a.target, a.out, a.wait_ms, binary, not a.no_sandbox_exec)
    except (NoBrowser, ValueError, RuntimeError, OSError) as e:
        print(f"browser: {e}", file=sys.stderr)
        return 1
    print(f"{a.out} ({binary.name})")
    return 0

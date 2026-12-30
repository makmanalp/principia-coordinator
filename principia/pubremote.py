"""Guard for `./p pub`: never silently undo a change made on GitHub (a merged pull request) in the export checkout.

`pub` rsyncs the private tree over the export checkout with --delete, so any file a remote-only commit added or
edited that the private tree lacks would be deleted or reverted by the next commit. Before the sync we fetch and
fast-forward; after the sync we compare every file those remote-only commits touched with its remote content and
refuse if any differs. Equality is the whole test (conservative): after `./p pub take <N>` and a merge, the
private tree carries the same content, so the check passes. Files pubsync rewrites (AGENTS.md, COORDINATOR.md,
local paths) pass only when the private copy, after those rewrites, equals the remote copy.
"""

import pathlib
import subprocess
import sys
from dataclasses import dataclass, field

FETCH_TIMEOUT_S = 90


def git(
    d: str | pathlib.Path, *args: str, timeout: int = 600
) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            ["git", "-C", str(d), *args],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(
            args, 124, "", f"git timed out after {timeout} s"
        )


@dataclass
class Remote:
    """What the fetch found: the remote tip and the commits the checkout lacked."""

    tip: str = ""
    commits: list[str] = field(
        default_factory=list
    )  # "<short sha> <author>: <subject>", oldest first
    files: dict[str, str] = field(
        default_factory=dict
    )  # path -> "A"/"M"/"D" in the remote tip vs our HEAD


def prepare(d: str | pathlib.Path) -> tuple[Remote | None, str]:
    """Fetch and fast-forward. Returns (remote-only commits or None, refusal line or warning).
    A fetch failure is a warning only (flaky tether): (None, "warning ..."); a refusal is (None, "refused ...")
    with the text starting "pub: refused"."""
    f = git(d, "fetch", "-q", timeout=FETCH_TIMEOUT_S)
    if f.returncode != 0:
        why = (f.stderr.strip().splitlines() or ["?"])[-1][:120]
        return (
            None,
            f"pub: warning: git fetch failed ({why}); continuing without the remote check",
        )
    tip = git(d, "rev-parse", "--verify", "-q", "@{u}").stdout.strip()
    if not tip:
        return None, ""  # no upstream: nothing to compare against
    rev = git(
        d, "log", "--reverse", "--format=%h %an: %s", "HEAD..@{u}"
    ).stdout.splitlines()
    if not rev:
        return None, ""
    ahead = git(d, "rev-list", "--count", "@{u}..HEAD").stdout.strip()
    if ahead not in ("", "0"):
        return None, (
            f"pub: refused: the export checkout and its remote have diverged ({ahead} local-only, "
            f"{len(rev)} remote-only commit(s)); resolve it by hand in the checkout"
        )
    files: dict[str, str] = {}
    for line in git(
        d, "diff", "--no-renames", "--name-status", "HEAD", tip
    ).stdout.splitlines():
        status, _, path = line.partition("\t")
        if path:
            files[path] = status[:1]
    m = git(d, "merge", "--ff-only", "-q", tip)
    if m.returncode != 0:
        return (
            None,
            "pub: refused: cannot fast-forward the export checkout to its remote: "
            + ((m.stderr.strip().splitlines() or ["?"])[-1][:120]),
        )
    return Remote(tip, rev, files), ""


def reverted(d: str | pathlib.Path, remote: Remote) -> list[str]:
    """Files touched by the remote-only commits whose content in the working tree differs from the remote tip."""
    root = pathlib.Path(d)
    bad: list[str] = []
    for path, status in sorted(remote.files.items()):
        p = root / path
        if status == "D":
            same = not p.exists() and not p.is_symlink()
        else:
            want = git_bytes(d, remote.tip, path)
            same = (
                want is not None
                and p.is_file()
                and not p.is_symlink()
                and p.read_bytes() == want
            )
        if not same:
            bad.append(path)
    return bad


def git_bytes(d: str | pathlib.Path, rev: str, path: str) -> bytes | None:
    r = subprocess.run(
        ["git", "-C", str(d), "show", f"{rev}:{path}"], capture_output=True, timeout=600
    )
    return r.stdout if r.returncode == 0 else None


def restore(d: str | pathlib.Path, remote: Remote) -> None:
    """Back to the fetched remote state: tracked files reset, files the sync added removed."""
    git(d, "reset", "-q", "--hard", remote.tip)
    git(d, "clean", "-fdq")


def refusal(remote: Remote, files: list[str], shown: int = 8) -> str:
    more = f" (+{len(files) - shown} more)" if len(files) > shown else ""
    lines = [
        f"pub: refused: the sync would undo changes made on GitHub in {len(files)} file(s); "
        "nothing was committed and the checkout is back at the remote state; "
        "if it is a pull request: ./p pub take <PR number>, review, merge, then pub again; if it is our own export from another machine: bring this private repo up to date first"
    ]
    lines += [f"  commit {c}" for c in remote.commits[:shown]]
    lines += [f"  file {f}" for f in files[:shown]]
    if more:
        lines.append(f"  ...{more}")
    return "\n".join(lines)


def warn(text: str) -> None:
    print(text, file=sys.stderr)

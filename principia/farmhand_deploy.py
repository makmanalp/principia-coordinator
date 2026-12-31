"""`./p farmhand deploy`: publish site/ (the Farmhand page) to the public export checkout's gh-pages branch (#586).

What the coordinator did by hand five times, with the guards a person forgets: site/ must be committed and the tests
green; origin/gh-pages must hold no commit we did not make since our last deploy (never undo a change made on GitHub,
the same idea as pubremote.py); the commit reuses the previous gh-pages author and names the private HEAD; the live
site is polled until a changed file is served. `--dry-run` shows the file list and pushes nothing. Never run from tests
against the network: every command takes the export checkout and the fetch function as arguments.
Order with the data: site first, data second. A web_schema bump ships here before the nightly publishes it
(hf_upload refuses data newer than the live page's MAX_WEB_SCHEMA; site/config.js).
"""

from __future__ import annotations

import argparse
import hashlib
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from dataclasses import dataclass, field

from principia import publish_config

BRANCH = "gh-pages"
LIVE_URL = publish_config.site_url()  # principia/publish_config.py
TRAILER = "Farmhand-deploy:"  # in the commit message: marks a commit as ours, with the private HEAD it came from
KEEP = ("CNAME", ".nojekyll", "README.md", ".DS_Store")  # on gh-pages, not in site/
TEST_FILES = ("tests/test_farmhand_site.py", "tests/test_webindex.py")
POLL_S, POLL_EVERY_S = 180.0, 5.0

Fetch = Callable[[str], bytes | None]


def _git(
    d: pathlib.Path | str, *args: str, env: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    import os

    try:
        return subprocess.run(
            ["git", "-C", str(d), *args],
            capture_output=True,
            text=True,
            timeout=600,
            env={**os.environ, **(env or {})},
        )
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(args, 124, "", "git timed out")


def dirty_site(root: pathlib.Path) -> list[str]:
    """Paths under site/ that are modified, staged, untracked or deleted (so the working tree differs from HEAD)."""
    out = _git(root, "status", "--porcelain", "--", "site").stdout.splitlines()
    return [line[3:] for line in out]


@dataclass
class Foreign:
    """Commits on origin/gh-pages after our last deploy that we did not make."""

    commits: list[str] = field(default_factory=list)  # "<sha> <author>: <subject>"


def foreign_commits(export: pathlib.Path, ours_emails: set[str]) -> list[str]:
    """Walk origin/gh-pages from the tip back to the newest commit that is ours (carries the deploy trailer, or is by one
    of our emails); every commit passed on the way is foreign. A branch with no commit of ours is all foreign."""
    out = _git(
        export,
        "log",
        f"origin/{BRANCH}",
        "--format=%h%x1f%ae%x1f%an%x1f%s%x1f%B%x1e",
    ).stdout
    foreign: list[str] = []
    for rec in out.split("\x1e"):
        rec = rec.strip("\n")
        if not rec:
            continue
        sha, email, name, subj, body = rec.split("\x1f", 4)
        if TRAILER in body or email.lower() in ours_emails:
            break
        foreign.append(f"{sha} {name}: {subj}")
    return foreign


def last_author(export: pathlib.Path) -> tuple[str, str] | None:
    r = _git(export, "log", "-1", "--format=%an%n%ae", f"origin/{BRANCH}").stdout.split(
        "\n"
    )
    return (r[0], r[1] if len(r) >= 2 else "") if r and r[0] else None  # the hosting branch's commits carry no email (privacy)


def _python(root: pathlib.Path) -> str:
    """The checkout's uv venv interpreter (it has pytest), else the one running ./p."""
    venv = root / ".venv" / "bin" / "python"
    return str(venv) if venv.exists() else sys.executable


def run_tests(root: pathlib.Path, allow_no_node: bool = False) -> tuple[bool, str]:
    # The site tests skip themselves without node, and pytest exits 0 then: a gate that tested nothing. Refuse instead,
    # unless the operator says so (--allow-no-node): then the Python-side tests still run and the line says what was skipped.
    no_node = shutil.which("node") is None
    if no_node and not allow_no_node:
        return False, (
            "node is not installed, so the site tests would be skipped; install node to deploy "
            "(or --allow-no-node to deploy with the JS tests skipped)"
        )
    r = subprocess.run(
        [_python(root), "-m", "pytest", "-q", "-p", "no:cacheprovider", *TEST_FILES],
        cwd=root,
        capture_output=True,
        text=True,
    )
    tail = (r.stdout.strip().splitlines() or [r.stderr.strip()[-200:]])[-1]
    if r.returncode == 0 and re.search(r"\b\d+ skipped\b", tail):
        if no_node:
            return True, f"{tail} (JS site tests skipped: no node, --allow-no-node)"
        return False, f"site tests were skipped, not run ({tail})"
    return r.returncode == 0, tail


def default_fetch(url: str) -> bytes | None:
    from principia.litkit import net

    try:
        with net.urlopen(
            url + ("&" if "?" in url else "?") + f"deploycheck={int(time.time())}",
            timeout=20,
        ) as f:
            return f.read()
    except (OSError, ValueError):
        return None


def _sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def poll_live(
    live: str,
    wt: pathlib.Path,
    changed: list[str],
    fetch: Fetch = default_fetch,
    budget_s: float = POLL_S,
    every_s: float = POLL_EVERY_S,
    sleep: Callable[[float], None] = time.sleep,
) -> str:
    """Poll until the live site serves the new bytes of a changed file (js/css/html first). Returns one result line."""
    pick = sorted(changed, key=lambda p: (not p.endswith((".js", ".css", ".html")), p))
    if not pick:
        return "live check: no changed file to look for"
    rel = pick[0]
    want = _sha((wt / rel).read_bytes())
    url = f"{live.rstrip('/')}/{'' if rel == 'index.html' else rel}"
    waited = 0.0
    while True:
        got = fetch(url)
        if got is not None and _sha(got) == want:
            return f"live check: {url} serves the new {rel} (after {waited:.0f} s)"
        if waited >= budget_s:
            return f"live check: {url} still serves the old {rel} after {waited:.0f} s (Pages can take a few minutes; check by hand)"
        sleep(every_s)
        waited += every_s


def deploy(
    root: pathlib.Path,
    export: pathlib.Path,
    dry_run: bool = False,
    skip_tests: bool = False,
    allow_foreign: bool = False,
    live: str = LIVE_URL,
    tests: Callable[[pathlib.Path], tuple[bool, str]] = run_tests,
    fetch: Fetch = default_fetch,
    poll_budget_s: float = POLL_S,
) -> tuple[int, list[str]]:
    """Returns (exit code, lines to print)."""
    lines: list[str] = []
    site = root / "site"
    if not site.is_dir():
        return 1, [f"farmhand deploy: refused: no site/ in {root}"]
    skew = publish_config.site_skew(site)
    if skew:
        return 1, [f"farmhand deploy: refused: {skew}"]
    bad = dirty_site(root)
    if bad:
        return 1, [
            "farmhand deploy: refused: site/ differs from HEAD (commit or discard first): "
            + ", ".join(bad[:8])
        ]
    head = _git(root, "rev-parse", "HEAD").stdout.strip()
    if not head:
        return 1, [f"farmhand deploy: refused: {root} has no HEAD"]
    if not skip_tests:
        ok, tail = tests(root)
        if not ok:
            return 1, [f"farmhand deploy: refused: site tests failed: {tail}"]
        lines.append(f"site tests: {tail}")
    f = _git(export, "fetch", "-q", "origin", BRANCH)
    if f.returncode != 0:
        return 1, [
            f"farmhand deploy: refused: cannot fetch origin/{BRANCH} in {export}: {f.stderr.strip()[-160:]}"
        ]
    ident = last_author(export)
    if not ident:
        return 1, [
            f"farmhand deploy: refused: origin/{BRANCH} has no commit to take the author from"
        ]
    from principia import pub

    who = pub.identity(
        export
    )  # the export checkout's own identity (git config, else its latest commit)
    ours = {who[1].lower()} if who else set()
    foreign = foreign_commits(export, ours)
    if foreign and not allow_foreign:
        return 1, [
            f"farmhand deploy: refused: origin/{BRANCH} has {len(foreign)} commit(s) we did not make since our last deploy "
            "(deploying would undo them):",
            *[f"  {c}" for c in foreign[:8]],
            "look at them in the export checkout; if they are fine to overwrite, rerun with --allow-foreign",
        ]
    wt = pathlib.Path(tempfile.mkdtemp(prefix="farmhand-deploy-"))
    shutil.rmtree(wt)  # git worktree add wants to create it
    add = _git(export, "worktree", "add", "--detach", str(wt), f"origin/{BRANCH}")
    if add.returncode != 0:
        return 1, [
            f"farmhand deploy: cannot create a worktree: {add.stderr.strip()[-160:]}"
        ]
    try:
        return _publish(
            root, export, wt, head, ident, dry_run, live, fetch, poll_budget_s, lines
        )
    finally:
        _git(export, "worktree", "remove", "--force", str(wt))
        shutil.rmtree(wt, ignore_errors=True)


def _publish(
    root: pathlib.Path,
    export: pathlib.Path,
    wt: pathlib.Path,
    head: str,
    ident: tuple[str, str],
    dry_run: bool,
    live: str,
    fetch: Fetch,
    poll_budget_s: float,
    lines: list[str],
) -> tuple[int, list[str]]:
    ex = [a for k in KEEP for a in ("--exclude", k)]
    r = subprocess.run(
        [
            "rsync",
            "-a",
            "--checksum",
            "--delete",
            "--exclude",
            ".git",
            *ex,
            f"{root / 'site'}/",
            f"{wt}/",
        ],
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        return 1, [*lines, f"farmhand deploy: rsync failed: {r.stderr.strip()[-160:]}"]
    _git(wt, "add", "-A")
    status = _git(
        wt, "diff", "--cached", "--name-status", "--no-renames"
    ).stdout.splitlines()
    if not status:
        return 0, [
            *lines,
            f"farmhand deploy: origin/{BRANCH} already has this site/ ({head[:10]}): nothing to deploy",
        ]
    changed = [s.split("\t", 1)[1] for s in status if not s.startswith("D")]
    stat = _git(wt, "diff", "--cached", "--stat").stdout.strip().splitlines()
    lines += [
        f"{len(status)} file(s) change on {BRANCH}:",
        *[f"  {s}" for s in status[:40]],
    ]
    if len(status) > 40:
        lines.append(f"  ... +{len(status) - 40} more")
    lines.append(stat[-1].strip() if stat else "")
    if dry_run:
        return 0, [*lines, "dry run: nothing committed or pushed"]
    name, email = ident
    env = {
        "GIT_AUTHOR_NAME": name,
        "GIT_AUTHOR_EMAIL": email,
        "GIT_COMMITTER_NAME": name,
        "GIT_COMMITTER_EMAIL": email,
    }
    msg = f"farmhand: deploy site/ from private {head[:10]}\n\n{TRAILER} {head}\n"
    c = _git(wt, "commit", "-q", "-m", msg, env=env)
    if c.returncode != 0:
        return 1, [
            *lines,
            f"farmhand deploy: commit failed: {(c.stderr or c.stdout).strip()[-160:]}",
        ]
    p = _git(wt, "push", "origin", f"HEAD:{BRANCH}")
    if p.returncode != 0:
        return 1, [
            *lines,
            f"farmhand deploy: push refused (nothing deployed): {p.stderr.strip()[-200:]}",
        ]
    sha = _git(wt, "rev-parse", "--short", "HEAD").stdout.strip()
    lines.append(f"pushed {sha} to origin/{BRANCH}")
    lines.append(poll_live(live, wt, changed, fetch, poll_budget_s))
    return 0, lines


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(
        prog="./p farmhand deploy",
        description="publish site/ to the export checkout's gh-pages branch (guards: site/ committed, site tests green, "
        "no foreign commits on gh-pages), then poll the live site",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="show the files that would change; commit and push nothing",
    )
    ap.add_argument("--dir", help="export checkout (else as ./p pub finds it)")
    ap.add_argument(
        "--url", default=LIVE_URL, help="live site to poll (default %(default)s)"
    )
    ap.add_argument(
        "--skip-tests", action="store_true", help="do not run the site tests first"
    )
    ap.add_argument(
        "--allow-foreign",
        action="store_true",
        help="deploy even though gh-pages has commits we did not make",
    )
    ap.add_argument(
        "--allow-no-node",
        action="store_true",
        help="deploy on a machine without node (the JS site tests are skipped; refused otherwise)",
    )
    a = ap.parse_args(argv)
    from principia import paths, pub

    export = pub.export_dir(a.dir)
    pub.say_export_source(a.dir)
    if not export or not (pathlib.Path(export) / ".git").exists():
        print(
            "farmhand deploy: refused: no export checkout (set PRINCIPIA_EXPORT_DIR or --dir)",
            file=sys.stderr,
        )
        return 1
    code, lines = deploy(
        paths.ROOT,
        pathlib.Path(export),
        dry_run=a.dry_run,
        skip_tests=a.skip_tests,
        allow_foreign=a.allow_foreign,
        live=a.url,
        tests=lambda r: run_tests(r, allow_no_node=a.allow_no_node),
    )
    print("\n".join(lines))
    return code

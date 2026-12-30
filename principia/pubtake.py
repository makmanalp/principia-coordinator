"""principia pub take <PR number> [--dir D] [--dry-run]: bring a pull request on the public export into the private repo.

The public repo is exported from this one, so a merge on GitHub would be overwritten by the next `./p pub`. `take`
fetches the PR head into the export checkout (data only), turns its commits into patches with `git format-patch`,
and applies them with `git am --3way` onto a NEW branch `pr-<N>` here, keeping the author. It never touches main,
never merges, and never runs, imports, builds or tests anything from the PR. Review the branch, merge it, and the
commits reach GitHub with the next `./p pub`.
"""

import fnmatch
import pathlib
import re
import shutil
import tempfile
import subprocess
from collections.abc import Callable

from principia import paths
from principia.pubremote import FETCH_TIMEOUT_S, git

# paths that can execute or change policy: listed as a WARNING in the summary
SENSITIVE = (
    "p",
    "principia.py",
    "tools/*",
    ".github/*",
    ".claude/*",
    ".agents/*",
    "skills/*",
    "tests/conftest.py",
    "AGENTS.md",
    "CLAUDE.md",
    "COORDINATOR.md",
    "WORKER.md",
    "*.sh",
)


def sensitive(files: list[str]) -> list[str]:
    return [f for f in files if any(fnmatch.fnmatchcase(f, pat) for pat in SENSITIVE)]


def base_of(d: pathlib.Path, head: str) -> str:
    """The merge base of the fetched PR head with the export's mainline ('' when unknown)."""
    for ref in ("@{u}", "origin/HEAD", "origin/main", "origin/master"):
        r = git(d, "merge-base", head, ref)
        if r.returncode == 0 and r.stdout.strip():
            return r.stdout.strip()
    return ""


def failed_files(out: str) -> list[str]:
    """Paths git am could not apply, read from its messages."""
    pats = (
        r"patch failed: (.+?):\d+",
        r"error: (.+?): patch does not apply",
        r"error: (.+?): does not exist in index",
        r"Merge conflict in (.+)",
        r"error: (.+?): already exists in",
    )
    got: list[str] = []
    for pat in pats:
        for m in re.finditer(pat, out):
            if m.group(1) not in got:
                got.append(m.group(1))
    return got


def take(
    n: int, export: pathlib.Path, repo: pathlib.Path = paths.ROOT, dry: bool = False
) -> tuple[bool, str]:
    """Return (ok, text). Applies the PR's commits to a new branch pr-<n> in `repo` unless dry."""
    branch = f"pr-{n}"
    if not (export / ".git").exists():
        return False, f"pub take: refused: no export checkout: {export}"
    if not dry:
        if (
            git(repo, "rev-parse", "--verify", "-q", f"refs/heads/{branch}").returncode
            == 0
        ):
            return (
                False,
                f"pub take: refused: branch {branch} already exists here; delete or rename it first",
            )
    f = git(export, "fetch", "-q", "origin", f"pull/{n}/head", timeout=FETCH_TIMEOUT_S)
    if f.returncode != 0:
        why = (f.stderr.strip().splitlines() or ["?"])[-1][:150]
        return False, f"pub take: cannot fetch pull request {n}: {why}"
    head = git(
        export, "rev-parse", "FETCH_HEAD"
    ).stdout.strip()  # before the next fetch overwrites FETCH_HEAD
    git(export, "fetch", "-q", timeout=FETCH_TIMEOUT_S)  # the mainline moves too
    base = base_of(export, head)
    if not head or not base:
        return (
            False,
            f"pub take: refused: cannot find where pull request {n} branches off the export's mainline",
        )
    log = git(
        export,
        "log",
        "--reverse",
        "--no-merges",
        "--format=%h %an <%ae>: %s",
        f"{base}..{head}",
    ).stdout.splitlines()
    if not log:
        return False, f"pub take: pull request {n} has no commits beyond the mainline"
    files = git(
        export, "diff", "--no-renames", "--name-only", base, head
    ).stdout.splitlines()
    stat = git(export, "diff", "--stat", base, head).stdout.rstrip()
    warn = sensitive(files)
    lines = [f"pub take: pull request {n}: {len(log)} commit(s), {len(files)} file(s)"]
    lines += [f"  {c}" for c in log]
    lines += ["", stat]
    if warn:
        lines += [
            "",
            "WARNING: touches paths that can execute or change policy; read these first:",
        ]
        lines += [f"  {w}" for w in warn]
    if dry:
        lines += [
            "",
            f"dry run: nothing applied (would create branch {branch} with git am --3way)",
        ]
        return True, "\n".join(lines)
    patches = subprocess.run(
        [
            "git",
            "-C",
            str(export),
            "format-patch",
            "--stdout",
            "--no-merges",
            f"{base}..{head}",
        ],
        capture_output=True,
        timeout=600,
    )
    if patches.returncode != 0 or not patches.stdout:
        return (
            False,
            f"pub take: git format-patch failed: {patches.stderr.decode(errors='replace')[:150]}",
        )
    tmp = pathlib.Path(tempfile.mkdtemp(prefix=f"pub-take-{n}-"))
    wt = tmp / "wt"
    mk = git(repo, "worktree", "add", "-q", "-b", branch, str(wt), "HEAD")
    if mk.returncode != 0:
        shutil.rmtree(tmp, ignore_errors=True)
        return False, "pub take: cannot create the branch: " + (
            mk.stderr.strip().splitlines() or ["?"]
        )[-1]
    am = subprocess.run(
        ["git", "-C", str(wt), "-c", "core.hooksPath=/dev/null", "am", "--3way"],
        input=patches.stdout,
        capture_output=True,
        timeout=600,
    )
    out = am.stdout.decode(errors="replace") + am.stderr.decode(errors="replace")
    git(
        repo, "worktree", "remove", "--force", str(wt)
    )  # the apply happens only in this temporary worktree
    shutil.rmtree(tmp, ignore_errors=True)
    if am.returncode != 0:
        bad = failed_files(out)
        git(repo, "branch", "-D", branch)
        git(repo, "worktree", "prune")
        msg = [
            "pub take: the patches did not apply; nothing was changed (branch removed)"
        ]
        msg += [f"  did not apply: {b}" for b in bad] or [
            "  (git gave no file names; first line: "
            + (out.strip().splitlines() or ["?"])[0][:120]
            + ")"
        ]
        msg.append(
            "  files such as AGENTS.md, COORDINATOR.md and any path text are rewritten by the export, so the PR was made "
            "against a different text than ours; apply those edits by hand"
        )
        return False, "\n".join(msg)
    lines += [
        "",
        f"applied on branch {branch}; author kept; your checkout was not touched. Look at it with:",
    ]
    lines += [f"  git log main..{branch}", f"  git diff main...{branch}"]
    return True, "\n".join(lines)


def main(
    argv: list[str], find_export: Callable[[str | None], pathlib.Path | None]
) -> int:
    args, num, d, dry = list(argv), "", None, False
    while args:
        a = args.pop(0)
        if a == "--dir" and args:
            d = args.pop(0)
        elif a == "--dry-run":
            dry = True
        elif a.lstrip("#").isdigit() and not num:
            num = a.lstrip("#")
        else:
            print("usage: principia pub take <PR number> [--dir D] [--dry-run]")
            return 2
    if not num:
        print("usage: principia pub take <PR number> [--dir D] [--dry-run]")
        return 2
    export = find_export(d)
    if not export:
        print(
            "pub take: refused: no export checkout (set PRINCIPIA_EXPORT_DIR or --dir)"
        )
        return 1
    ok, text = take(int(num), export, paths.ROOT, dry)
    print(text)
    return 0 if ok else 1

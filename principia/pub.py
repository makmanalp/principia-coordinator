"""principia pub "msg" [--dir D] [--no-push] [--dry-run]: sync the public export, commit and push it, print one line.

Export dir: --dir, else $PRINCIPIA_EXPORT_DIR, else principia.toml [paths] export_dir, else the newest
<scratchpad>/pubexport clone under /private/tmp/claude-*/s/*/scratchpad. The commit author is read from that
checkout's own git config (user.name/user.email), else its latest commit; never invented. The checks of
tools/pubcheck.sh run inside pubsync and again in the export's pre-commit hook (tools/install_export_hooks.sh);
any failure refuses the push. Every refusal or failure also writes one URGENT "pub" line to log/inbox.jsonl
(reason, first offending file:line, commit message; never the matched text), since pub runs in the background. Nothing runs automatically: the coordinator calls this on purpose."""
import glob
import os
import pathlib
import re
import subprocess
import sys
import time

from principia import flags, index_release, paths, pubremote, watchd


def export_dir_source(arg=None):
    """(path or None, how): how is "--dir", "PRINCIPIA_EXPORT_DIR", "principia.toml [paths] export_dir",
    "scratchpad glob fallback" (a laptop habit: set the variable on a server) or "none found"."""
    if arg:
        return pathlib.Path(arg).expanduser(), "--dir"
    if flags.get("PRINCIPIA_EXPORT_DIR"):
        return pathlib.Path(flags.get("PRINCIPIA_EXPORT_DIR")).expanduser(), "PRINCIPIA_EXPORT_DIR"
    cand = None
    try:
        from principia import config
        cand = (getattr(config.get(), "export_dir", None) or None)
    except Exception:
        cand = None
    if not cand:
        try:
            import tomllib
            f = paths.data_path("config", quiet=True)
            if f.exists():
                cand = tomllib.loads(f.read_text()).get("paths", {}).get("export_dir")
        except Exception:
            cand = None
    if cand:
        return pathlib.Path(cand).expanduser(), "principia.toml [paths] export_dir"
    found = [p for p in glob.glob("/private/tmp/claude-*/s/*/scratchpad/pubexport") if os.path.isdir(p + "/.git")]
    if found:
        return pathlib.Path(max(found, key=os.path.getmtime)), "scratchpad glob fallback"
    return None, "none found"


def say_export_source(arg=None):
    """Print on stderr which export checkout is in effect and how it was found (a server should not use the glob)."""
    d, how = export_dir_source(arg)
    print(f"export checkout: {d or '-'} ({how}{'; set PRINCIPIA_EXPORT_DIR' if how == 'scratchpad glob fallback' else ''})",
          file=sys.stderr)


def export_dir(arg=None):
    """The export checkout (see export_dir_source). Callers that act on it also call say_export_source."""
    return export_dir_source(arg)[0]


def _git(d, *a):
    try:  # generous: push, and commit with hooks
        return subprocess.run(["git", "-C", str(d), *a], capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(a, 124, "", "git timed out after 600 s")


def identity(d):
    """(name, email) from the export checkout's git config, else its latest commit; None when neither exists."""
    n, e = _git(d, "config", "user.name").stdout.strip(), _git(d, "config", "user.email").stdout.strip()
    if n and e:
        return n, e
    r = _git(d, "log", "-1", "--format=%an%n%ae").stdout.split("\n")
    return (r[0], r[1]) if len(r) >= 2 and r[0] and r[1] else None


RETRY_S = 10.0  # pause before the one retry after another agent committed during the sync


def refresh_hook(dst: str | pathlib.Path, tools: pathlib.Path) -> None:
    """Bring the export checkout's installed hook and pubcheck.sh up to date with `tools`, the tree doing the sync
    (never the export tree, so the export side can't weaken its own check). Installs nothing where no hook of ours is."""
    if tools.resolve().is_relative_to(pathlib.Path(dst).resolve()):
        return
    hooks = pathlib.Path(dst) / _git(dst, "rev-parse", "--git-path", "hooks").stdout.strip()
    check, hook = hooks / "pubcheck.sh", hooks / "pre-commit"
    if not check.is_file() and not (hook.is_file() and b"pre-commit-export" in hook.read_bytes()):
        return
    for src, out in ((tools / "pubcheck.sh", check), (tools / "hooks" / "pre-commit-export", hook)):
        want = src.read_bytes()
        if out.is_symlink() or not out.is_file() or out.read_bytes() != want or not os.access(out, os.X_OK):
            tmp = out.with_name(out.name + ".new")
            tmp.write_bytes(want)
            tmp.chmod(0o755)
            tmp.replace(out)


SHOW_S = 1.0  # steps at least this long are listed after the result line, so slow ones are visible


def step_times(stderr, own):
    """pubsync's "pubsync-times: rsync=3.1s ..." line plus our own (name, seconds) steps, as " [rsync 3.1s, ...]"."""
    got = []
    m = re.search(r"^pubsync-times:(.*)$", stderr or "", re.M)
    for name, sec in re.findall(r"(\w+)=([\d.]+)s", m.group(1) if m else ""):
        got.append((name, float(sec)))
    got += own
    shown = [f"{n} {t:.1f}s" for n, t in got if t >= SHOW_S]
    total = sum(t for _, t in got)
    return f" [{', '.join(shown)}; total {total:.1f}s]" if shown else f" [total {total:.1f}s]"


def hit_lines(out, n=5):
    """The lines a privacy/forbidden-path refusal names (path:line: or path), without the summary line."""
    keep = [x for x in out.splitlines() if x.strip() and not x.startswith(("pubsync-times:", "PRIVACY CHECK HIT"))]
    return keep[-n:]


REASONS = {2: "privacy hit", 3: "secrets hit", 4: "forbidden path"}  # tools/pubcheck.sh exit codes


def location(out: str) -> str:
    """First offending "file:line" (or path) in pubcheck output. Never returns any of the line's text."""
    for line in out.splitlines():
        if line.startswith("forbidden path: "):
            return line.removeprefix("forbidden path: ")
        if not line.startswith(("pubsync-times:", "removed private:")):
            m = re.match(r"(?:secrets hit at )?([^:]+:\d+)(?::|$)", line)
            if m:
                return m.group(1)
    return ""


def alert(reason: str, msg: str, where: str = "") -> None:
    """One URGENT inbox line per refusal. A failing write must not hide the refusal itself."""
    at = f" at {where}" if where else ""
    text = f"URGENT: pub refused ({reason}){at}; nothing was pushed. Commit message: {' '.join(msg.split())[:120]}"
    try:
        watchd.INBOX.parent.mkdir(parents=True, exist_ok=True)
        watchd.emit("pub", text, urgent=True)
    except OSError as e:
        print(f"pub: could not write the inbox alert: {e}", file=sys.stderr)


def run(msg, dst, sync=None, push=True, dry=False, source=""):
    """Return (ok, one-line text)."""
    sync = sync or paths.TOOLS / "pubsync.sh"
    if not dst or not (pathlib.Path(dst) / ".git").exists():
        alert("no export checkout", msg)
        return False, f"pub: refused: no export checkout (set PRINCIPIA_EXPORT_DIR or --dir): {dst}"
    who = identity(dst)
    if not who:
        alert("no author identity", msg)
        return False, "pub: refused: no author identity in the export checkout (git config or a past commit)"
    refresh_hook(dst, pathlib.Path(sync).parent)
    remote, note = pubremote.prepare(dst)  # fetch + fast-forward: commits made on GitHub must not be overwritten
    if note.startswith("pub: refused"):
        alert("export checkout cannot follow its remote", msg)
        return False, note
    if note:
        print(note, file=sys.stderr)
    own = []
    for attempt in (1, 2):
        r = subprocess.run(["bash", str(sync), str(dst)], capture_output=True, text=True)
        if r.returncode != 0:  # never retried: a privacy hit or a broken sync
            out = (r.stdout + r.stderr).strip()
            tail = [x for x in out.splitlines() if not x.startswith("pubsync-times:")][-1:] or ["failed"]
            hits = "".join(f"\n  {x[:200]}" for x in hit_lines(out) if x != tail[0])
            where = location(r.stdout) if r.returncode in REASONS else ""
            alert(REASONS.get(r.returncode, f"pubsync failed, exit {r.returncode}"), msg, where)
            return False, f"pub: refused (pubsync exit {r.returncode}): {tail[0][:150]}{step_times(r.stderr, own)}{hits}"
        why = index_release.check_unchanged(source) if source else ""
        if not why:
            break
        if attempt == 2:  # the tree moved while pubsync ran, twice
            alert("source tree moved during the sync", msg)
            return False, "pub: " + why.replace("nothing was uploaded", "nothing was committed")
        print(f"pub: the source tree moved during the sync; retrying once in {RETRY_S:.0f}s", file=sys.stderr)
        time.sleep(RETRY_S)
        source, why = index_release.check_start()
        if why:
            alert("source checkout not clean or unreadable", msg)
            return False, "pub: " + why.replace("nothing was uploaded", "nothing was committed")
    if remote:
        lost = pubremote.reverted(dst, remote)
        if lost:
            pubremote.restore(dst, remote)
            alert("sync would undo changes made on GitHub", msg, lost[0])
            return False, pubremote.refusal(remote, lost)
    if dry:
        return True, "pub: dry run, checks passed; nothing committed" + step_times(r.stderr, own)
    if source:
        msg = f"{msg}\n\nfrom {source}"  # the private commit whose working tree this export is
    _git(dst, "add", "-A")
    if _git(dst, "diff", "--cached", "--quiet").returncode == 0:
        return True, "pub: nothing to commit"
    t = time.monotonic()
    c = _git(dst, "-c", f"user.name={who[0]}", "-c", f"user.email={who[1]}", "commit", "-q", "-m", msg)
    own.append(("commit", time.monotonic() - t))
    if c.returncode != 0:
        out = c.stdout + c.stderr  # the export's pre-commit hook runs pubcheck again
        hit = next((k for k in ("FORBIDDEN PATH", "a secrets.env value", "PRIVACY CHECK HIT") if k in out), "")
        kind = {"FORBIDDEN PATH": 4, "a secrets.env value": 3, "PRIVACY CHECK HIT": 2}.get(hit, 0)
        alert(f"commit failed: {REASONS[kind]}" if kind else "commit failed", msg, location(out) if kind else "")
        return False, "pub: refused (commit failed, hook?): " + ((c.stdout + c.stderr).strip().splitlines() or ["?"])[-1][:150]
    sha = _git(dst, "rev-parse", "--short", "HEAD").stdout.strip()
    if not push:
        return True, f"pub: committed {sha} as {who[0]} (not pushed)" + step_times(r.stderr, own)
    t = time.monotonic()
    p = _git(dst, "push", "-q")
    own.append(("push", time.monotonic() - t))
    if p.returncode != 0:
        alert(f"push failed after commit {sha}", msg)
        return False, f"pub: committed {sha}, push failed: " + ((p.stderr.strip().splitlines() or ["?"])[-1][:150])
    return True, f"pub: pushed {sha} as {who[0]}: {msg[:60]}" + step_times(r.stderr, own)


def main(argv):
    if argv and argv[0] == "take":
        from principia import pubtake

        return pubtake.main(list(argv[1:]), export_dir)
    args, msg, d, push, dry = list(argv), [], None, True, False
    while args:
        a = args.pop(0)
        if a == "--dir" and args:
            d = args.pop(0)
        elif a == "--no-push":
            push = False
        elif a == "--dry-run":
            dry = True
        else:
            msg.append(a)
    text = " ".join(msg) or "public export sync"
    try:
        return _publish(text, d, push, dry)
    except Exception as e:  # e.g. git or bash missing: still a failed publish
        alert(f"crashed: {type(e).__name__}", text)
        raise


def _publish(msg: str, d: str | None, push: bool, dry: bool) -> int:
    source, why = index_release.check_start()  # the export copies the working tree: it must be a commit we have
    if why:
        alert("source checkout not clean or unreadable", msg)
        print("pub: " + why.replace("nothing was uploaded", "nothing was pushed"))
        return 1
    say_export_source(d)
    ok, line = run(msg, export_dir(d), push=push, dry=dry, source=source)
    print(line)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

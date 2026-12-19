"""principia pub "msg" [--dir D] [--no-push] [--dry-run]: sync the public export, commit and push it, print one line.

Export dir: --dir, else $PRINCIPIA_EXPORT_DIR, else principia.toml [paths] export_dir, else the newest
<scratchpad>/pubexport clone under /private/tmp/claude-*/s/*/scratchpad. The commit author is read from that
checkout's own git config (user.name/user.email), else its latest commit; never invented. The checks of
tools/pubcheck.sh run inside pubsync and again in the export's pre-commit hook (tools/install_export_hooks.sh);
any failure refuses the push. Nothing runs automatically: the coordinator calls this on purpose."""
import glob
import os
import pathlib
import re
import subprocess
import sys
import time

from principia import flags, index_release, paths


def export_dir(arg=None):
    cand = arg or flags.get("PRINCIPIA_EXPORT_DIR")
    if not cand:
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
        return pathlib.Path(cand).expanduser()
    found = [p for p in glob.glob("/private/tmp/claude-*/s/*/scratchpad/pubexport") if os.path.isdir(p + "/.git")]
    return pathlib.Path(max(found, key=os.path.getmtime)) if found else None


def _git(d, *a):
    return subprocess.run(["git", "-C", str(d), *a], capture_output=True, text=True)


def identity(d):
    """(name, email) from the export checkout's git config, else its latest commit; None when neither exists."""
    n, e = _git(d, "config", "user.name").stdout.strip(), _git(d, "config", "user.email").stdout.strip()
    if n and e:
        return n, e
    r = _git(d, "log", "-1", "--format=%an%n%ae").stdout.split("\n")
    return (r[0], r[1]) if len(r) >= 2 and r[0] and r[1] else None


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


def run(msg, dst, sync=None, push=True, dry=False, source=""):
    """Return (ok, one-line text)."""
    sync = sync or paths.TOOLS / "pubsync.sh"
    if not dst or not (pathlib.Path(dst) / ".git").exists():
        return False, f"pub: refused: no export checkout (set PRINCIPIA_EXPORT_DIR or --dir): {dst}"
    who = identity(dst)
    if not who:
        return False, "pub: refused: no author identity in the export checkout (git config or a past commit)"
    r = subprocess.run(["bash", str(sync), str(dst)], capture_output=True, text=True)
    own = []
    if r.returncode != 0:
        out = (r.stdout + r.stderr).strip()
        tail = [x for x in out.splitlines() if not x.startswith("pubsync-times:")][-1:] or ["failed"]
        hits = "".join(f"\n  {x[:200]}" for x in hit_lines(out) if x != tail[0])
        return False, f"pub: refused (pubsync exit {r.returncode}): {tail[0][:150]}{step_times(r.stderr, own)}{hits}"
    if source and (why := index_release.check_unchanged(source)):  # the tree moved while pubsync ran
        return False, "pub: " + why.replace("nothing was uploaded", "nothing was committed")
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
        return False, "pub: refused (commit failed, hook?): " + ((c.stdout + c.stderr).strip().splitlines() or ["?"])[-1][:150]
    sha = _git(dst, "rev-parse", "--short", "HEAD").stdout.strip()
    if not push:
        return True, f"pub: committed {sha} as {who[0]} (not pushed)" + step_times(r.stderr, own)
    t = time.monotonic()
    p = _git(dst, "push", "-q")
    own.append(("push", time.monotonic() - t))
    if p.returncode != 0:
        return False, f"pub: committed {sha}, push failed: " + ((p.stderr.strip().splitlines() or ["?"])[-1][:150])
    return True, f"pub: pushed {sha} as {who[0]}: {msg[:60]}" + step_times(r.stderr, own)


def main(argv):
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
    source, why = index_release.check_start()  # the export copies the working tree: it must be a commit we have
    if why:
        print("pub: " + why.replace("nothing was uploaded", "nothing was pushed"))
        return 1
    ok, line = run(" ".join(msg) or "public export sync", export_dir(d), push=push, dry=dry, source=source)
    print(line)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

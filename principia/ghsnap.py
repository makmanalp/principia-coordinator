"""Snapshots of GitHub repos: stream the codeload tarball, keep only the files search needs, swap in atomically.

No .git, no history. The tarball is read as a stream (never written to disk); wanted members are extracted into a temp
directory next to the target (same filesystem), `snapshot.json` + the sync stamp are written, and only when that is
complete is the old snapshot replaced (rename old aside, rename new in, delete old). A failed or aborted sync leaves the
old snapshot untouched and deletes its temp directory. Tarball members are untrusted data: only regular files with a
clean relative path are written, nothing is executed.
"""
import json
import os
import posixpath
import shutil
import tarfile
import time
import urllib.request

SNAP = "snapshot.json"
STAMP = ".principia-sync"
MAX_FILE_MB = 4


class SnapshotError(RuntimeError):
    pass


def _open(url):
    from principia import lit
    lit._pace("codeload.github.com")
    return urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": lit.UA}), timeout=120)


def read_meta(d):
    try:
        with open(os.path.join(d, SNAP)) as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def age_days(d, now=None):
    """Days since the snapshot (snapshot.json date, else the sync stamp); None when neither exists."""
    now = now or time.time()
    m = read_meta(d)
    if m and m.get("time"):
        return (now - m["time"]) / 86400
    try:
        return (now - float(open(os.path.join(d, STAMP)).read().strip())) / 86400
    except (OSError, ValueError):
        return None


def clean_path(name):
    """Relative posix path inside the repo (top dir stripped), or None when it is unsafe or empty."""
    rel = name.split("/", 1)[1] if "/" in name else ""
    if not rel or rel.startswith("/") or ".." in rel.split("/") or "\0" in rel:
        return None
    return posixpath.normpath(rel)


def snapshot(repo, dest, keep, *, branch="HEAD", max_mb=None, say=lambda m: None, open_url=None):
    """Replace `dest` by a snapshot of github.com/<repo>. keep(relpath) -> bool picks the files. Returns the meta dict.
    Raises SnapshotError on a failure or when the kept files exceed max_mb (nothing is changed then)."""
    dest = os.path.abspath(dest)
    parent = os.path.dirname(dest)
    os.makedirs(parent, exist_ok=True)
    tmp = dest + ".new"
    shutil.rmtree(tmp, ignore_errors=True)
    os.makedirs(tmp)
    url = f"https://codeload.github.com/{repo}/tar.gz/{branch}"
    n = size = 0
    sha = ""
    t0 = time.time()
    try:
        with (open_url or _open)(url) as resp, tarfile.open(fileobj=resp, mode="r|gz") as tf:
            for m in tf:
                if not sha and tf.pax_headers.get("comment"):
                    sha = tf.pax_headers["comment"]
                if not m.isfile():
                    continue
                rel = clean_path(m.name)
                if rel is None or not keep(rel) or m.size > MAX_FILE_MB * 1e6:
                    continue
                f = tf.extractfile(m)
                if f is None:
                    continue
                out = os.path.join(tmp, *rel.split("/"))
                os.makedirs(os.path.dirname(out), exist_ok=True)
                with open(out, "wb") as g:
                    shutil.copyfileobj(f, g)
                n += 1
                size += m.size
                if max_mb is not None and size > max_mb * 1e6:
                    raise SnapshotError(f"aborted and removed, kept files exceed {max_mb} MB")
        if not n:
            raise SnapshotError("no files matched (repo layout changed?)")
        meta = {"repo": repo, "branch": branch, "commit": sha, "date": time.strftime("%Y-%m-%d"), "time": int(time.time()),
                "files": n, "size_mb": round(size / 1e6, 1), "seconds": round(time.time() - t0, 1)}
        with open(os.path.join(tmp, SNAP), "w") as f:
            json.dump(meta, f)
        with open(os.path.join(tmp, STAMP), "w") as f:
            f.write(f"{meta['time']}\n")
        swap(tmp, dest)
        return meta
    except SnapshotError:
        shutil.rmtree(tmp, ignore_errors=True)
        raise
    except (OSError, tarfile.TarError, EOFError) as e:
        shutil.rmtree(tmp, ignore_errors=True)
        raise SnapshotError(f"{type(e).__name__}: {getattr(e, 'reason', e)}") from e


def swap(new, dest):
    """new -> dest; the old dest is kept until the new one is in place, then deleted."""
    old = dest + ".old"
    shutil.rmtree(old, ignore_errors=True)
    if os.path.exists(dest):
        os.rename(dest, old)
    try:
        os.rename(new, dest)
    except OSError:
        if os.path.exists(old):
            os.rename(old, dest)  # roll back
        raise
    shutil.rmtree(old, ignore_errors=True)

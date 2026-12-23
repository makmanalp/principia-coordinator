"""Snapshots of GitHub repos: stream the codeload tarball, keep only the files search needs, swap in atomically.

No .git, no history. The tarball is read as a stream (never written to disk); wanted members are extracted into a temp
directory next to the target (same filesystem), `snapshot.json` + the sync stamp are written, and only when that is
complete is the old snapshot replaced (rename old aside, rename new in, delete old). A failed or aborted sync leaves the
old snapshot untouched and deletes its temp directory. Tarball members are untrusted data: only regular files with a
clean relative path are written, nothing is executed.
"""
import pathlib
import json
import os
import posixpath
import shutil
import subprocess
import sys
import tarfile
import time
import urllib.parse
import urllib.request
from principia import flags
from principia.litkit import net

SNAP = "snapshot.json"
STAMP = ".principia-sync"
MAX_FILE_MB = 4
MAX_INCREMENTAL = 500  # kept-type files changed; more than this -> full tarball
COMPARE_PAGES = 3  # x100 files; a full last page means truncated
COMPARE_FILE_CAP = 300  # GitHub's hard cap on files in one compare response (page 1 already returns up to 300)
FULL_ENV = "PRINCIPIA_SNAPSHOT_FULL"  # =1 forces the full tarball (`lit sync --full`)


class SnapshotError(RuntimeError):
    pass


class Truncated(SnapshotError):
    """The compare API cut its file list (it never returns more than 300 files, whatever per_page says)."""


def _open(url):
    from principia import lit
    lit._pace(urllib.parse.urlsplit(url).hostname)
    return net.urlopen(urllib.request.Request(url, headers={"User-Agent": lit.UA}), timeout=120)


class _Counting:
    """File-like wrapper that counts the bytes read (what was downloaded)."""
    def __init__(self, f):
        self.f, self.n = f, 0

    def read(self, k=-1):
        b = self.f.read(k)
        self.n += len(b)
        return b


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
        return (now - float(pathlib.Path(os.path.join(d, STAMP)).read_text().strip())) / 86400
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
        with (open_url or _open)(url) as resp0:
            resp = _Counting(resp0)
            tf = tarfile.open(fileobj=resp, mode="r|gz")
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
                "files": n, "size_mb": round(size / 1e6, 1), "seconds": round(time.time() - t0, 1),
                "mode": "full", "downloaded_mb": round(resp.n / 1e6, 1), "downloaded_bytes": resp.n}
        old_meta = read_meta(dest) if os.path.isdir(dest) and not os.path.isdir(os.path.join(dest, ".git")) else None
        meta["changes"] = diff_dirs(dest, tmp) if old_meta else None  # None: first sync, nothing to compare
        with open(os.path.join(tmp, SNAP), "w") as f:
            json.dump({k: v for k, v in meta.items() if k != "changes"}, f)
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


def _files(root):
    out = {}
    for dp, dn, fns in os.walk(root):
        for fn in fns:
            if fn in (SNAP, STAMP):
                continue
            full = os.path.join(dp, fn)
            out[os.path.relpath(full, root).replace(os.sep, "/")] = full
    return out


def diff_dirs(old, new):
    """{'added','modified','removed': sorted relpaths} between two snapshot dirs (content compare)."""
    a, b = _files(old), _files(new)
    mod = []
    for r in sorted(a.keys() & b.keys()):
        try:
            if os.path.getsize(a[r]) != os.path.getsize(b[r]) or pathlib.Path(a[r]).read_bytes() != pathlib.Path(b[r]).read_bytes():
                mod.append(r)
        except OSError:
            mod.append(r)
    return {"added": sorted(b.keys() - a.keys()), "modified": mod, "removed": sorted(a.keys() - b.keys())}


# ---------------------------------------------------------------- incremental update (compare API + raw files)
def gh_authed():
    try:
        return subprocess.run(["gh", "auth", "status"], capture_output=True, timeout=20).returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def compare(repo, base, head, page, use_gh=None):
    """One page (100 files) of the GitHub compare API as a dict. Uses an authenticated `gh` when there is one, else the
    unauthenticated REST API (paced). Raises SnapshotError on any problem."""
    use_gh = gh_authed() if use_gh is None else use_gh
    path = f"repos/{repo}/compare/{base}...{head}"
    try:
        if use_gh:
            r = subprocess.run(["gh", "api", "-X", "GET", path, "-f", "per_page=100", "-f", f"page={page}"],
                               capture_output=True, text=True, timeout=120)
            if r.returncode:
                raise SnapshotError(f"compare: gh api failed ({r.stderr.strip()[:120]})")
            return json.loads(r.stdout)
        with _open(f"https://api.github.com/{path}?per_page=100&page={page}") as resp:
            return json.load(resp)
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        raise SnapshotError(f"compare: {type(e).__name__}: {getattr(e, 'reason', e)}") from e


def _api(path, use_gh=None):
    """GET one GitHub REST path as a dict (authenticated `gh` when there is one, else the paced unauthenticated API)."""
    use_gh = gh_authed() if use_gh is None else use_gh
    try:
        if use_gh:
            r = subprocess.run(["gh", "api", "-X", "GET", path], capture_output=True, text=True, timeout=120)
            if r.returncode:
                raise SnapshotError(f"api {path}: gh failed ({r.stderr.strip()[:120]})")
            return json.loads(r.stdout)
        with _open(f"https://api.github.com/{path}") as resp:
            return json.load(resp)
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        raise SnapshotError(f"api {path}: {type(e).__name__}: {getattr(e, 'reason', e)}") from e


def _dir_wanted(keep, path):
    """False for a directory none of whose files could be kept (lean/, .../verification/): never walked."""
    return any(keep(f"{path}/x{ext}") for ext in (".md", ".tex", ".lean", ".txt"))


def _tree(repo, sha, api):
    d = api(f"repos/{repo}/git/trees/{sha}")
    if d.get("truncated"):
        raise SnapshotError(f"tree {sha[:10]} truncated")
    return {e["path"]: e for e in d.get("tree", [])}


def _walk_trees(repo, prefix, a, b, keep, api, fetch, remove):
    """Diff two git trees (shas, either may be None) by sha, descending only into directories that differ."""
    la = _tree(repo, a, api) if a else {}
    lb = _tree(repo, b, api) if b else {}
    for name in sorted(la.keys() | lb.keys()):
        ea, eb = la.get(name), lb.get(name)
        if ea and eb and ea["sha"] == eb["sha"]:
            continue
        path = prefix + name
        ta = ea if ea and ea["type"] == "tree" else None
        tb = eb if eb and eb["type"] == "tree" else None
        if (ta or tb) and _dir_wanted(keep, path):
            _walk_trees(repo, path + "/", ta["sha"] if ta else None, tb["sha"] if tb else None, keep, api, fetch, remove)
        fa = ea if ea and ea["type"] == "blob" else None
        fb = eb if eb and eb["type"] == "blob" else None
        if fa and not fb and keep(path):
            remove.append(path)
        if fb and keep(path):
            fetch.append((path, "modified" if fa else "added"))


def plan_by_trees(repo, old_sha, head, keep, api=None):
    """Like plan_changes but by walking git trees (no 300-file cap): (new_sha, {'fetch', 'remove'})."""
    api = api or _api
    new = api(f"repos/{repo}/commits/{head}")
    old = api(f"repos/{repo}/commits/{old_sha}")
    new_sha = new.get("sha", "")
    if not new_sha:
        raise SnapshotError("trees: no head sha")
    if new_sha == old.get("sha"):
        return old_sha, {"fetch": [], "remove": [], "identical": True}
    fetch, remove = [], []
    _walk_trees(repo, "", old["commit"]["tree"]["sha"], new["commit"]["tree"]["sha"], keep, api, fetch, remove)
    if len(fetch) > MAX_INCREMENTAL:
        raise SnapshotError(f"trees: {len(fetch)} kept files changed (> {MAX_INCREMENTAL})")
    return new_sha, {"fetch": fetch, "remove": remove}


def top_up(repo, dest, keep, units_dir, *, max_mb=None, api=None, open_url=None, stats=None):
    """Safety net: fetch every folder of `units_dir` (e.g. 'preprints') that the remote head has and dest lacks, kept
    files only. Repairs a snapshot that missed folders (a truncated compare once did) and reports new folders whatever
    the compare said. Returns the added relpaths (also written into dest); [] when nothing is missing."""
    dest = os.path.abspath(dest)
    meta = read_meta(dest)
    if not meta or not os.path.isdir(os.path.join(dest, units_dir)):
        return []
    api = api or _api
    head = api(f"repos/{repo}/commits/{meta.get('branch') or 'HEAD'}")
    root = _tree(repo, head["commit"]["tree"]["sha"], api)
    if units_dir not in root:
        return []
    remote = {n: e for n, e in _tree(repo, root[units_dir]["sha"], api).items() if e["type"] == "tree"}
    have = set(os.listdir(os.path.join(dest, units_dir)))
    got, size = {}, 0
    for name in sorted(remote.keys() - have):
        fetch, remove = [], []
        _walk_trees(repo, f"{units_dir}/{name}/", None, remote[name]["sha"], keep, api, fetch, remove)
        for rel, _ in fetch:
            url = f"https://raw.githubusercontent.com/{repo}/{head['sha']}/{urllib.parse.quote(rel)}"
            with (open_url or _open)(url) as resp:
                data = resp.read(MAX_FILE_MB * 1000000 + 1)
            if len(data) <= MAX_FILE_MB * 1e6:
                got[rel] = data
                size += len(data)
    if not got:
        return []
    total = meta.get("size_mb", 0) + size / 1e6
    if max_mb is not None and total > max_mb:
        raise SnapshotError(f"top-up would exceed {max_mb} MB")
    for rel, data in got.items():
        out = os.path.join(dest, *rel.split("/"))
        os.makedirs(os.path.dirname(out), exist_ok=True)
        with open(out, "wb") as g:
            g.write(data)
    meta.update(files=meta.get("files", 0) + len(got), size_mb=round(total, 1))
    with open(os.path.join(dest, SNAP), "w") as f:
        json.dump(meta, f)
    if stats is not None:
        stats["bytes"] = size
    return sorted(got)


def plan_changes(repo, old_sha, head, keep, compare_fn=None):
    """Compare old_sha...head -> (new_sha, {'fetch': [(rel, status)], 'remove': [rel]}) or raises SnapshotError when it
    cannot be done incrementally (diverged, truncated, too many kept files)."""
    cmp_ = compare_fn or compare
    files, new_sha = [], ""
    for page in range(1, COMPARE_PAGES + 1):
        d = cmp_(repo, old_sha, head, page)
        if page == 1:
            if d.get("status") == "identical" or d.get("total_commits") == 0:
                return old_sha, {"fetch": [], "remove": [], "identical": True}
            if d.get("status") != "ahead":
                raise SnapshotError(f"compare: status {d.get('status')!r}")
            commits = d.get("commits") or []
            if d.get("total_commits", 0) > len(commits) or not commits:
                raise SnapshotError("compare: commit list truncated")
            new_sha = commits[-1].get("sha", "")
        fs = d.get("files") or []
        files += fs
        if len(fs) < 100:
            break
    else:
        raise Truncated("compare: file list truncated")
    if len(files) >= COMPARE_FILE_CAP:  # the API stops at 300 files and says nothing: a silent truncation
        raise Truncated("compare: file list truncated at the API cap")
    if not new_sha:
        raise SnapshotError("compare: no head sha")
    fetch, remove = [], []
    for f in files:
        st, name = f.get("status"), f.get("filename", "")
        prev = f.get("previous_filename")
        if st == "renamed" and prev:
            remove.append(prev)
        if st == "removed":
            remove.append(name)
        elif st in ("added", "modified", "renamed", "copied", "changed"):
            rel = name if (name and "\0" not in name and ".." not in name.split("/") and not name.startswith("/")) else None
            if rel and keep(rel):
                fetch.append((rel, "added" if st in ("added", "copied") else "modified"))
        elif st != "unchanged":
            raise SnapshotError(f"compare: unknown file status {st!r}")
    if len(fetch) > MAX_INCREMENTAL:
        raise SnapshotError(f"compare: {len(fetch)} kept files changed (> {MAX_INCREMENTAL})")
    return new_sha, {"fetch": fetch, "remove": remove}


def _clone_tree(src, dst):
    """Copy-on-write copy where the filesystem supports it (APFS clonefile, btrfs/xfs reflink); plain copy otherwise."""
    flag = ["-c"] if sys.platform == "darwin" else ["--reflink=auto"]
    try:
        if subprocess.run(["cp", "-R", *flag, src, dst], capture_output=True, timeout=600).returncode == 0:
            return
    except (OSError, subprocess.SubprocessError):
        pass
    shutil.rmtree(dst, ignore_errors=True)
    shutil.copytree(src, dst)


def incremental(repo, dest, keep, *, branch="HEAD", max_mb=None, open_url=None, compare_fn=None, tree_api=None):
    """Update the snapshot in `dest` to the branch head by fetching only changed kept files. Raises SnapshotError when
    that is not possible (no usable snapshot, diverged/truncated/big compare, fetch error); nothing is changed then."""
    dest = os.path.abspath(dest)
    old = read_meta(dest)
    if not old or not old.get("commit") or old.get("repo") != repo or os.path.isdir(os.path.join(dest, ".git")):
        raise SnapshotError("no usable snapshot to update")
    t0 = time.time()
    try:
        new_sha, plan = plan_changes(repo, old["commit"], branch, keep, compare_fn)
    except Truncated:
        new_sha, plan = plan_by_trees(repo, old["commit"], branch, keep, tree_api)
    tmp = dest + ".new"
    shutil.rmtree(tmp, ignore_errors=True)
    changes = {"added": [], "modified": [], "removed": []}
    got = 0
    try:
        if plan.get("identical"):
            meta = dict(old, time=int(time.time()), date=time.strftime("%Y-%m-%d"), mode="unchanged", downloaded_mb=0.0, downloaded_bytes=0,
                        seconds=round(time.time() - t0, 1))
            with open(os.path.join(dest, SNAP), "w") as f:
                json.dump(meta, f)
            with open(os.path.join(dest, STAMP), "w") as f:
                f.write(f"{meta['time']}\n")
            return dict(meta, changes=changes)
        _clone_tree(dest, tmp)
        for rel in plan["remove"]:
            p = os.path.join(tmp, *rel.split("/"))
            if os.path.isfile(p):
                os.remove(p)
                changes["removed"].append(rel)
        for rel, st in plan["fetch"]:
            url = f"https://raw.githubusercontent.com/{repo}/{new_sha}/{urllib.parse.quote(rel)}"
            with (open_url or _open)(url) as resp:
                data = resp.read(MAX_FILE_MB * 1000000 + 1)
            got += len(data)
            if len(data) > MAX_FILE_MB * 1e6:
                continue  # too big to keep, as in the full path
            out = os.path.join(tmp, *rel.split("/"))
            existed = os.path.isfile(out)
            os.makedirs(os.path.dirname(out), exist_ok=True)
            if existed and pathlib.Path(out).read_bytes() == data:
                continue
            with open(out, "wb") as g:
                g.write(data)
            changes["modified" if existed else "added"].append(rel)
        # a rename shows up as removed + added; a path both removed and fetched is just modified
        files = _files(tmp)
        size = sum(os.path.getsize(p) for p in files.values())
        if max_mb is not None and size > max_mb * 1e6:
            raise SnapshotError(f"aborted and removed, kept files exceed {max_mb} MB")
        if not files:
            raise SnapshotError("no files left after update")
        meta = dict(old, commit=new_sha, date=time.strftime("%Y-%m-%d"), time=int(time.time()), files=len(files),
                    size_mb=round(size / 1e6, 1), seconds=round(time.time() - t0, 1), mode="incremental",
                    downloaded_mb=round(got / 1e6, 2), downloaded_bytes=got)
        with open(os.path.join(tmp, SNAP), "w") as f:
            json.dump(meta, f)
        with open(os.path.join(tmp, STAMP), "w") as f:
            f.write(f"{meta['time']}\n")
        swap(tmp, dest)
        return dict(meta, changes=changes)
    except SnapshotError:
        shutil.rmtree(tmp, ignore_errors=True)
        raise
    except (OSError, EOFError) as e:
        shutil.rmtree(tmp, ignore_errors=True)
        raise SnapshotError(f"{type(e).__name__}: {getattr(e, 'reason', e)}") from e


def can_update(dest, repo):
    """True when a refresh of dest can be incremental (a snapshot with a commit sha, not a legacy clone, not forced)."""
    if flags.get(FULL_ENV):
        return False
    m = read_meta(dest)
    return bool(m and m.get("commit") and m.get("repo") == repo and not os.path.isdir(os.path.join(dest, ".git")))


def refresh(repo, dest, keep, *, say=lambda m: None, units_dir=None, tree_api=None, **kw):
    """Incremental update when possible, else (first sync, forced, any problem) the full tarball. Meta has mode/changes.
    With units_dir, folders of it that the remote has and dest lacks are fetched afterwards (and listed as added)."""
    meta = None
    if can_update(dest, repo):
        try:
            meta = incremental(repo, dest, keep, tree_api=tree_api, **kw)
        except SnapshotError as e:
            say(f"incremental update not possible ({e}); fetching the full tarball")
    if meta is None:
        kw.pop("compare_fn", None)
        meta = snapshot(repo, dest, keep, **kw)
        return meta
    if units_dir:
        st = {"bytes": 0}
        try:
            added = top_up(repo, dest, keep, units_dir, max_mb=kw.get("max_mb"), api=tree_api, open_url=kw.get("open_url"), stats=st)
        except SnapshotError as e:
            say(f"folder top-up skipped ({e})")
            added = []
        if added:
            meta = dict(meta, files=meta["files"] + len(added), downloaded_bytes=meta.get("downloaded_bytes", 0) + st["bytes"], mode="incremental" if meta.get("mode") == "unchanged" else meta.get("mode"))
            ch = meta.get("changes") or {"added": [], "modified": [], "removed": []}
            meta["changes"] = dict(ch, added=sorted(ch["added"] + added))
    return meta

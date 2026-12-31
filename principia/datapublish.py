"""`./p data publish`: put a fresh data pack on a private GitHub repo as a release, using only `gh api`
(cloud sessions refuse `gh release ...`; `gh api` works there because the proxy injects credentials per repo).

    ./p data publish [--repo OWNER/REPO] [--tag data-YYYY-MM-DD[-N]] [--dir PACKDIR]
                     [--keep-daily 3] [--keep-weekly 4] [--dry-run]

Order: list releases (fails fast without access) -> draft release (a session that may not write releases is refused
here, before any packing) -> pack (--base public, 95M parts) -> upload each file -> compare asset names and sizes with the local files -> publish (draft=false) -> retention. Retention keeps the
newest release of each of the last N days and of each of the last M ISO weeks that have one, and deletes other
published data-YYYY-MM-DD[-N] releases with their tags. It never touches other releases or drafts. A failed upload
leaves the draft and says how to delete it and retry. Where releases live is a `Backend`; `GitHubReleases` is the
only one (a second one, e.g. a Hugging Face dataset repo, implements the same six methods). Claude cloud sessions can
read releases but not write them, so publishing works only where `gh` has the user's own login.
"""

from __future__ import annotations

import datetime as dt
import json
import re
import shutil
import subprocess
import tempfile
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Any, Protocol
from urllib.parse import quote

from principia import chores_status, datapack, paths

REPO = "makmanalp/principia-handover"
SPLIT = "95M"
KEEP_DAILY, KEEP_WEEKLY = 3, 4
STALE_DAYS = 7
TAG_RX = re.compile(r"data-(\d{4}-\d{2}-\d{2})(?:-(\d+))?")
API_TIMEOUT_S, UPLOAD_TIMEOUT_S = 120.0, 3600.0

# (argv after "gh api", timeout in seconds) -> finished process with text stdout/stderr
Runner = Callable[[list[str], float], "subprocess.CompletedProcess[str]"]
Release = dict[
    str, Any
]  # at least tag_name, id, draft; published_at/created_at for the age check
NO_WRITE_RX = re.compile(r"not permitted for this session type", re.I)


class PublishError(datapack.PackError):
    pass


class SessionRefused(PublishError):
    """This session may read releases but never write them (Claude cloud sessions, 31 Dec)."""


def gh_api(args: list[str], timeout: float) -> subprocess.CompletedProcess[str]:
    if shutil.which("gh") is None:
        raise PublishError("refused: `gh` is not installed or not on PATH")
    try:
        return subprocess.run(
            ["gh", "api", *args], capture_output=True, text=True, timeout=timeout
        )
    except subprocess.TimeoutExpired as e:
        raise PublishError(f"gh api timed out after {timeout:.0f}s") from e


def _call(
    run: Runner, repo: str, args: list[str], timeout: float = API_TIMEOUT_S
) -> Any:
    r = run(args, timeout)
    if r.returncode != 0:
        err = (r.stderr or r.stdout or "").strip()[:300]
        if NO_WRITE_RX.search(err):
            raise SessionRefused(
                f"refused: this session type cannot write releases on {repo} (publish from the laptop)"
            )
        if re.search(r"HTTP 40[34]\b", err):
            raise PublishError(
                f"refused: GitHub access to {repo} not enabled for this session? ({err})"
            )
        raise PublishError(f"gh api failed: {err}")
    return json.loads(r.stdout) if r.stdout.strip() else None


def list_releases(repo: str, run: Runner = gh_api) -> list[Release]:
    out: list[Release] = []
    for page in range(1, 51):
        got = _call(run, repo, [f"repos/{repo}/releases?per_page=100&page={page}"])
        out += got or []
        if not got or len(got) < 100:
            break
    return out


class Backend(Protocol):
    name: str  # where the releases live, for messages

    def releases(self) -> list[Release]: ...
    def create(self, tag: str) -> Release:
        """An unpublished release: invisible to fetch until publish()."""
        ...

    def upload(self, rel: Release, files: list[Path]) -> None: ...
    def verify(self, rel: Release, files: list[Path]) -> None: ...
    def publish(self, rel: Release) -> None: ...
    def delete(self, rel: Release) -> None: ...
    def delete_hint(self, rel: Release) -> str:
        """The command that removes a left-over draft."""
        ...


class GitHubReleases:
    def __init__(self, repo: str = REPO, run: Runner = gh_api) -> None:
        self.name, self.run = repo, run

    def _call(self, args: list[str], timeout: float = API_TIMEOUT_S) -> Any:
        return _call(self.run, self.name, args, timeout)

    def releases(self) -> list[Release]:
        return list_releases(self.name, self.run)

    def create(self, tag: str) -> Release:
        args = ["-X", "POST", f"repos/{self.name}/releases"]
        args += ["-f", f"tag_name={tag}", "-f", f"name={tag}", "-F", "draft=true"]
        return self._call(args)

    def upload(self, rel: Release, files: list[Path]) -> None:
        url = rel["upload_url"].split("{")[0]  # a full https://uploads.github.com URL
        for f in files:
            print(f"  upload {f.name} ({f.stat().st_size / 1e6:.1f} MB)", flush=True)
            args = ["-X", "POST", f"{url}?name={quote(f.name)}"]
            args += ["-H", "Content-Type: application/octet-stream", "--input", str(f)]
            self._call(args, UPLOAD_TIMEOUT_S)

    def verify(self, rel: Release, files: list[Path]) -> None:
        got = self._call(
            [f"repos/{self.name}/releases/{rel['id']}/assets?per_page=100"]
        )
        have = {
            a["name"]: a["size"]
            for a in got
            if a.get("state", "uploaded") == "uploaded"
        }
        want = {f.name: f.stat().st_size for f in files}
        if have != want:
            diff = sorted(n for n in {*have, *want} if have.get(n) != want.get(n))
            raise PublishError(
                f"refused: uploaded assets differ from local files: {', '.join(diff)}"
            )

    def publish(self, rel: Release) -> None:
        url = f"repos/{self.name}/releases/{rel['id']}"
        self._call(["-X", "PATCH", url, "-F", "draft=false"])

    def delete(self, rel: Release) -> None:
        self._call(["-X", "DELETE", f"repos/{self.name}/releases/{rel['id']}"])
        if not rel.get("draft"):  # a draft never made a git tag
            url = f"repos/{self.name}/git/refs/tags/{rel['tag_name']}"
            self._call(["-X", "DELETE", url])

    def delete_hint(self, rel: Release) -> str:
        return f"gh api -X DELETE repos/{self.name}/releases/{rel['id']}"


def _key(tag: str) -> tuple[dt.date, int] | None:
    m = TAG_RX.fullmatch(tag)
    if not m:
        return None
    try:
        return dt.date.fromisoformat(m.group(1)), int(m.group(2) or 1)
    except ValueError:
        return None


def data_releases(rels: Sequence[Release]) -> list[Release]:
    """Published data-YYYY-MM-DD[-N] releases, newest first."""
    ok = [r for r in rels if not r.get("draft") and _key(r.get("tag_name", ""))]
    return sorted(ok, key=lambda r: _key(r["tag_name"]) or (dt.date.min, 0))[::-1]


def age_days(rels: Sequence[Release], now: dt.datetime | None = None) -> float | None:
    """Age of the newest data release, None when there is none."""
    stamps = [
        dt.datetime.fromisoformat(s.replace("Z", "+00:00"))
        for r in data_releases(rels)
        if (s := r.get("published_at") or r.get("created_at"))
    ]
    if not stamps:
        return None
    return (
        (now or dt.datetime.now(dt.timezone.utc)) - max(stamps)
    ).total_seconds() / 86400


def retention(
    tags: Sequence[str], daily: int = KEEP_DAILY, weekly: int = KEEP_WEEKLY
) -> tuple[list[str], list[str]]:
    """-> (keep, delete), newest first. Tags that are not data-YYYY-MM-DD[-N] appear in neither."""
    ours = sorted(
        (t for t in tags if _key(t)),
        key=lambda t: _key(t) or (dt.date.min, 0),
        reverse=True,
    )
    days: dict[dt.date, str] = {}
    weeks: dict[tuple[int, int], str] = {}
    for t in ours:
        k = _key(t)
        assert k
        days.setdefault(k[0], t)
        weeks.setdefault(k[0].isocalendar()[:2], t)
    keep = set(list(days.values())[:daily]) | set(list(weeks.values())[:weekly])
    keep |= set(ours[:1])  # never delete the newest, whatever the flags say
    return [t for t in ours if t in keep], [t for t in ours if t not in keep]


def next_tag(rels: Sequence[Release], today: dt.date) -> str:
    """A tag that sorts after every existing release of the day. Filling a gap (data-D after data-D-2 was kept and
    data-D deleted) would make the new pack the "older" one, and retention deleted it right after upload (31 Dec)."""
    base = f"data-{today.isoformat()}"
    ns = [k[1] for r in rels if (k := _key(r.get("tag_name", ""))) and k[0] == today]
    return base if not ns else f"{base}-{max(ns) + 1}"


def pack_files(d: Path) -> list[Path]:
    """The files of the one pack in `d`: parts, .parts.json and .manifest.json (or a whole pack and its manifest)."""
    idx = datapack.find_parts(d)
    if idx:
        doc = json.loads(idx.read_text())
        files = [d / p["name"] for p in doc["parts"]]
        bad = [
            f.name
            for f, p in zip(files, doc["parts"], strict=True)
            if not f.is_file() or f.stat().st_size != p["bytes"]
        ]
        if bad:
            raise PublishError(
                f"refused: missing or wrong-size part(s): {', '.join(bad)}"
            )
        name = doc["pack"]
        files.append(idx)
    else:
        whole = datapack.whole_pack(d)
        files, name = [whole], whole.name
    man = d / f"{Path(name).name}.manifest.json"
    if not man.is_file():
        raise PublishError(f"refused: {man.name} is missing in {d}")
    return [*files, man]


def make_pack(out: Path) -> None:
    datapack.pack(
        paths.data_root(),
        out,
        split=datapack.parse_size(SPLIT),
        base=datapack.resolve_base("public"),
    )


def prune(
    backend: Backend,
    rels: Sequence[Release],
    daily: int,
    weekly: int,
    dry_run: bool = False,
) -> None:
    """Delete the data releases retention() drops. A refused delete is a warning, never a failed publish."""
    by_tag = {r["tag_name"]: r for r in data_releases(rels)}
    keep, drop = retention(list(by_tag), daily, weekly)
    print(f"  retention: keep {', '.join(keep) or 'none'}")
    print(f"  retention: delete {', '.join(drop) or 'none'}")
    if dry_run:
        return
    for tag in drop:
        try:
            backend.delete(by_tag[tag])
        except PublishError as e:
            print(f"  warning: could not delete {tag} completely: {e}")


def publish(
    backend: Backend,
    tag: str | None = None,
    pack_dir: Path | None = None,
    keep_daily: int = KEEP_DAILY,
    keep_weekly: int = KEEP_WEEKLY,
    dry_run: bool = False,
    packer: Callable[[Path], None] = make_pack,
    today: dt.date | None = None,
) -> str:
    """-> the tag published (or that would be, with dry_run)."""
    where = backend.name
    rels = backend.releases()
    if tag is None:
        tag = next_tag(rels, today or dt.date.today())
    elif not _key(tag):
        raise PublishError(f"refused: tag {tag!r} is not data-YYYY-MM-DD[-N]")
    elif any(r.get("tag_name") == tag for r in rels):
        raise PublishError(f"refused: {where} already has a release (or draft) {tag}")
    if dry_run:
        what = (
            f"the pack in {pack_dir}" if pack_dir else f"a new pack (--split {SPLIT})"
        )
        print(f"data publish (dry run): would upload {what} to {where} as {tag}")
        new: Release = {"tag_name": tag, "id": 0}
        prune(backend, [*rels, new], keep_daily, keep_weekly, dry_run=True)
        return tag
    files = pack_files(pack_dir) if pack_dir else []  # a bad --dir makes no draft
    rel = backend.create(tag)
    work = pack_dir
    try:
        if work is None:
            work = Path(tempfile.mkdtemp(prefix="principia-pack-"))
            packer(work)
            files = pack_files(work)
    except (datapack.PackError, OSError) as e:  # nothing uploaded: drop the empty draft
        try:
            backend.delete({**rel, "tag_name": tag, "draft": True})
            left = ""
        except PublishError:
            left = f"\n  empty draft {tag} left; delete it: {backend.delete_hint(rel)}"
        if work and work != pack_dir:
            shutil.rmtree(work, ignore_errors=True)
        raise PublishError(f"{e}{left}") from e
    try:
        backend.upload(rel, files)
        backend.verify(rel, files)
        backend.publish(rel)
    except PublishError as e:
        raise PublishError(
            f"{e}\n  draft {tag} left on {where}; delete it: {backend.delete_hint(rel)}"
            f"\n  the pack is kept in {work}; retry: ./p data publish --repo {where} --dir {work}"
        ) from e
    size = sum(f.stat().st_size for f in files)
    print(
        f"data publish: published {tag} on {where} ({len(files)} assets, {size / 1e6:.1f} MB)"
    )
    if pack_dir is None:
        shutil.rmtree(work, ignore_errors=True)
    new = {"tag_name": tag, "id": rel["id"]}
    prune(backend, [*rels, new], keep_daily, keep_weekly)
    return tag


def run_cli(repo: str, **kw: Any) -> None:
    """publish() for `./p data publish`. Under chores a session that may not write releases is a skip, not an ALERT."""
    try:
        publish(GitHubReleases(repo), **kw)
    except SessionRefused as e:
        if not chores_status.active():
            raise
        why = f"skipped: this session type cannot write releases on {repo}"
        print(f"data publish: {why} ({e})")
        chores_status.emit("ok", why)

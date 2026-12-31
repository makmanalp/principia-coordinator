"""Versions and releases of the public index snapshot (docs/DATASET.md, "Versions and releases").

Standard library only, so tools/publish_index.sh can run it as `python3 -I principia/index_release.py <cmd>`.

  version string   <FORMAT>.<YYYY-MM-DD>[.<n>]   e.g. 3.2026-12-19, then 3.2026-12-19.2 for a second changed publish that day
  dated release    index-<YYYY-MM-DD>[.<n>]      never overwritten; tag created at the manifest's code_commit
  moving pointer   index-latest                  what clients read; its notes say which dated release it currently is
  code guard       refuse to publish (or `./p pub`) while the code paths have uncommitted changes, or when those
                   paths changed during the run (a commit elsewhere, e.g. log/, is fine), so the manifest's code_commit can't lie. Data files are not checked.

Commands: guard (print HEAD, exit 1 with one line if the code is dirty), recheck HEAD, next REPO (print "VERSION TAG"),
publish ... (see main). Nothing here talks to GitHub except through the injected `gh` callable."""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:  # run as a script (python3 -I principia/index_release.py) by tools/publish_index.sh
    sys.path.insert(0, str(ROOT))
from principia import chores_status, publish_config  # noqa: E402
from principia.datapublish import NO_WRITE_RX  # noqa: E402

REPO = publish_config.repo()  # principia/publish_config.py: the one table of publishing identity
LATEST = "index-latest"
CODE_PATHS = ("principia", "principia.py", "p", "tools", "tests", "docs/dataset")
_TAG = re.compile(r"^index-(\d{4}-\d{2}-\d{2})(?:\.(\d+))?$")

Gh = Callable[..., str]


def today() -> str:
    return time.strftime("%Y-%m-%d", time.gmtime())


def next_version(fmt: str, tags: list[str], day: str | None = None) -> tuple[str, str]:
    """(version, tag) for a publish today: the first is `<fmt>.<day>`, later ones on the same UTC day `.2`, `.3`, ...
    `tags` are the existing release tags (anything not named index-<date>[.n] is ignored)."""
    day = day or today()
    used = []
    for t in tags:
        m = _TAG.match(t)
        if m and m.group(1) == day:
            used.append(int(m.group(2) or 1))
    n = max(used, default=0) + 1
    suffix = "" if n == 1 else f".{n}"
    return f"{fmt}.{day}{suffix}", f"index-{day}{suffix}"


def _git(args: list[str], root: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(root), *args], capture_output=True, text=True, timeout=60
    )


def head(root: Path = ROOT) -> str:
    r = _git(["rev-parse", "HEAD"], root)
    return r.stdout.strip() if r.returncode == 0 else ""


def dirty_code(root: Path = ROOT) -> list[str]:
    """Porcelain lines of uncommitted changes (tracked or untracked) in the code paths."""
    r = _git(["status", "--porcelain", "--", *CODE_PATHS], root)
    return [x for x in r.stdout.splitlines() if x.strip()]


def check_start(root: Path = ROOT) -> tuple[str, str]:
    """(HEAD, '') when the code paths are clean; ('', one-line refusal) otherwise."""
    h = head(root)
    if not h:
        return (
            "",
            "refused: cannot read git HEAD, so code_commit could not be trusted; nothing was uploaded",
        )
    d = dirty_code(root)
    if d:
        more = f" (+{len(d) - 1} more)" if len(d) > 1 else ""
        return (
            "",
            f"refused: uncommitted code changes ({d[0].strip()}{more}); commit them first, nothing was uploaded",
        )
    return h, ""


def check_unchanged(start_head: str, root: Path = ROOT) -> str:
    """'' when the code paths are as at the start; else one refusal line. HEAD may move through commits that leave
    CODE_PATHS alone (`./p finish` commits log/ and NOTES.md all night); an unreadable diff refuses."""
    h = head(root)
    if h != start_head:
        r = _git(["diff", "--quiet", start_head, h, "--", *CODE_PATHS], root)
        if not h or r.returncode != 0:
            return f"refused: git HEAD moved during the run ({start_head[:10]} -> {h[:10]}, code changed); nothing was uploaded"
    d = dirty_code(root)
    if d:
        return f"refused: code changed during the run ({d[0].strip()}); nothing was uploaded"
    return ""


def code_clean(root: Path = ROOT) -> bool:
    return bool(head(root)) and not dirty_code(root)


def _link(repo: str, tag: str) -> str:
    return f"https://github.com/{repo}/releases/tag/{tag}"


KG_URL = "https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3"  # the public interactive knowledge-graph page
HF_REPO = publish_config.hf_repo()  # the Hugging Face copy (unified_hf writes its card)
HF_URL = publish_config.hf_url()


def files_notes(repo: str, recs: str) -> str:
    docs = f"https://github.com/{repo}/blob/main/docs"
    return f"""Public part of the Principia Collatz unified literature index: papers, statements, Lean declarations and project notes ({recs} records), cleaned and refreshed nightly.

**Files**
- `unified_public.jsonl.gz`: one JSON record per line (metadata for every source; text only where the licence allows). Schema: [record.schema.json]({docs}/dataset/record.schema.json)
- `unified_public_works.jsonl.gz`: works, one row per paper across its copies. Schema: [works.schema.json]({docs}/dataset/works.schema.json)
- `unified_public_concepts.jsonl.gz`: concepts (labels, aliases, links). Schema: [concepts.schema.json]({docs}/dataset/concepts.schema.json)
- ids: every id is a CURIE; the prefix list is [prefixes.json]({docs}/dataset/prefixes.json) (also the manifest's `prefixes`), links join on `cid`
- `unified_public.manifest.json`: per-source counts, licences and attribution, sha256, data-model version, version and release.
- sources: one per `source` value (counts in the manifest). `fringe` holds papers one citation hop from the Collatz literature or from seed papers of a neighbouring line (metadata and abstracts only, ranked below core in search; `extra.fringe_of` and `extra.fringe_reason` say what each hangs off and why)
- `snapshot_to_sqlite.py`: builds a SQLite with ids, authors, links and full-text tables: `python3 snapshot_to_sqlite.py` (standard library only; downloads and checks the snapshot and its manifest).

**Also**: the same data on Hugging Face, one config per source: [{HF_REPO}]({HF_URL}). An interactive view of the project's notes, Lean files, parts and papers: [knowledge graph]({KG_URL}).

**Docs**: sources, cleaning, ids and tables in [DATASET.md]({docs}/DATASET.md). In a clone of the repo, the first `./p lit local` downloads and imports the snapshot automatically."""


def _commit_link(repo: str, commit: str) -> str:
    return (
        f"[{commit[:10]}](https://github.com/{repo}/commit/{commit})"
        if commit
        else "an unknown commit"
    )


def latest_notes(repo: str, man: dict[str, Any], recs: str) -> str:
    rel = man.get("release") or ""
    if not rel:  # an old snapshot published before dated releases
        return files_notes(repo, recs)
    top = (
        f"**This is [{rel}]({_link(repo, rel)})**, version {man.get('version', '?')}, built from "
        f"{_commit_link(repo, man.get('code_commit', ''))}. `{LATEST}` moves; the dated release never changes.\n\n"
    )
    return top + files_notes(repo, recs)


def dated_notes(repo: str, man: dict[str, Any], recs: str) -> str:
    top = (
        f"Version {man.get('version', '?')} of the public index snapshot, built from "
        f"{_commit_link(repo, man.get('code_commit', ''))} (this release's tag points at that commit). "
        f"Never overwritten. The moving pointer is [{LATEST}]({_link(repo, LATEST)}).\n\n"
    )
    return top + files_notes(repo, recs)


def run_gh(*args: str, timeout: float = 1800) -> str:
    try:  # generous: release asset uploads go through here
        r = subprocess.run(["gh", *args], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise RuntimeError(f"gh {' '.join(args[:2])} timed out after {timeout:.0f} s") from None
    if r.returncode != 0:
        raise RuntimeError(
            f"gh {' '.join(args[:2])} failed: {(r.stderr.strip().splitlines() or ['?'])[-1]}"
        )
    return r.stdout


def release_tags(repo: str, gh: Gh = run_gh) -> list[str]:
    # REST, not `gh release list`: cloud sessions refuse GraphQL
    out = gh("api", "--paginate", f"repos/{repo}/releases?per_page=100", "--jq", ".[].tag_name")
    return out.split()


_HF_TAG = re.compile(r"^\d+\.(\d{4}-\d{2}-\d{2}(?:\.\d+)?)$")


def hf_release_tags(tags: Callable[[str], set[str]] | None = None) -> list[str]:
    """HF dataset tags `<fmt>.<day>[.n]` as `index-<day>[.n]`, so a version that only reached Hugging Face (release
    writes refused) is not handed out again. Best effort: [] when hf cannot answer."""
    try:
        if tags is None:
            from principia import hf_upload

            tags = hf_upload.tags
        return [f"index-{m.group(1)}" for t in tags(HF_REPO) if (m := _HF_TAG.match(t))]
    except Exception:  # noqa: BLE001 - no hf, no login, no network
        return []


SKIPPED_MARK = "github_release_skipped"  # file in the export dir; tools/publish_index.sh reads it
SKIP_LINE = "skip github release: this session type cannot write releases (HF upload still runs)"


def releases_refused(repo: str, gh: Gh = run_gh) -> bool:
    """True when this session may not write releases (Claude cloud sessions). Side-effect free: PATCHes release id 0,
    which cannot exist, so a session that may write gets a 404. Any other answer is False: the real write reports it."""
    try:
        gh("api", "-X", "PATCH", f"repos/{repo}/releases/0", "-f", "name=probe")
    except (RuntimeError, OSError) as e:
        return bool(NO_WRITE_RX.search(str(e)))
    return False


def exists(repo: str, tag: str, gh: Gh) -> bool:
    try:
        gh("release", "view", tag, "-R", repo)
        return True
    except RuntimeError:
        return False


def version_info(
    flags: Any = None, repo: str = REPO, gh: Gh | None = None
) -> dict[str, str]:
    """{version, release} for an export made outside the publish script: the flags tools/publish_index.sh sets, else the
    next number computed from the release tags (offline-safe: no tags known means the first of today)."""
    if flags is not None:
        v, r = (
            flags.get("PRINCIPIA_INDEX_VERSION").strip(),
            flags.get("PRINCIPIA_INDEX_RELEASE").strip(),
        )
        if v:
            return {"version": v, "release": r}
    try:
        tags = release_tags(repo, gh or run_gh)
    except Exception:  # no gh, no network, not logged in
        tags = []
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    from principia import unified_export

    v, r = next_version(unified_export.FORMAT, tags)
    return {"version": v, "release": r}


def dated_manifest(man: dict[str, Any], repo: str) -> dict[str, Any]:
    """The manifest attached to a dated release: same content, urls pointing at that release's own assets, so a client
    that reads it can never fetch the moving latest blob."""
    base = f"https://github.com/{repo}/releases/download/{man['release']}/"
    out = dict(man, url=base + man["file"])
    if "tables" in man:
        out["tables"] = {
            n: {**t, "url": base + t["file"]} for n, t in man["tables"].items()
        }
    return out


SHRINK_FRAC = 0.10  # a source may lose at most this share of its records ...
SHRINK_FLOOR = 50  # ... and only drops of more than this many records count (small sources jitter)


def check_shrink(
    new_man: dict[str, Any],
    old_man: dict[str, Any] | None,
    allow: Iterable[str] = (),
) -> str:
    """Per-source shrink guard (#593): "" when fine, else one line naming each source that lost more than SHRINK_FRAC
    of its records (and more than SHRINK_FLOOR) against the last published manifest. `allow` lists sources (or "all")
    whose drop is intended. A source missing from the new export counts as dropping to 0."""
    if not old_man:
        return ""
    ok = set(allow)
    if "all" in ok:
        return ""
    new_src = new_man.get("sources", {})
    bad = []
    for src, v in sorted(old_man.get("sources", {}).items()):
        old_n = int(v.get("records", 0))
        new_n = int(new_src.get(src, {}).get("records", 0))
        drop = old_n - new_n
        if old_n > 0 and new_n == 0 and src not in ok:  # a whole source vanished: caught whatever its size
            bad.append(f"{src} {old_n} -> 0 (vanished)")
        elif drop > SHRINK_FLOOR and drop > SHRINK_FRAC * old_n and src not in ok:
            bad.append(f"{src} {old_n} -> {new_n} (-{drop / old_n:.0%})")
    if not bad:
        return ""
    return (
        "refused: source(s) shrank sharply vs the last release: "
        + "; ".join(bad)
        + "; nothing was uploaded. If intended, rerun with "
        + " ".join(f"--allow-shrink {b.split()[0]}" for b in bad)
    )


def publish(
    out: Path,
    repo: str,
    start_head: str,
    old_manifest: dict[str, Any] | None,
    sqlite_script: Path,
    gh: Gh = run_gh,
    root: Path = ROOT,
    allow_shrink: Iterable[str] = (),
) -> tuple[int, str]:
    """_publish, or skip the GitHub release (exit 0, SKIPPED_MARK in out) when this session may not write releases."""
    (out / SKIPPED_MARK).unlink(missing_ok=True)
    try:
        return _publish(out, repo, start_head, old_manifest, sqlite_script, gh, root, allow_shrink)
    except RuntimeError as e:  # the probe did not see it, the write did
        if not NO_WRITE_RX.search(str(e)):
            raise
        return _skip_github(out)


def _skip_github(out: Path) -> tuple[int, str]:
    """No GitHub release will exist: blank its name in the manifest (the HF card would link to it) and leave the mark."""
    p = out / "unified_public.manifest.json"
    p.write_text(json.dumps({**json.loads(p.read_text()), "release": ""}, indent=1, sort_keys=True) + "\n")
    (out / SKIPPED_MARK).write_text(SKIP_LINE + "\n")
    return 0, SKIP_LINE


def _publish(
    out: Path,
    repo: str,
    start_head: str,
    old_manifest: dict[str, Any] | None,
    sqlite_script: Path,
    gh: Gh,
    root: Path,
    allow_shrink: Iterable[str],
) -> tuple[int, str]:
    """Upload what changed. out holds the export + manifest. Returns (exit code, last line). Guard first: HEAD and the
    code paths must be as at the start of the run, or nothing is uploaded."""
    why = check_unchanged(start_head, root)
    if why:
        return 1, why
    man = json.loads((out / "unified_public.manifest.json").read_text())
    blob, works, concepts = (
        out / man["file"],
        out / "unified_public_works.jsonl.gz",
        out / "unified_public_concepts.jsonl.gz",
    )
    why = check_shrink(man, old_manifest, allow_shrink)
    if why:
        return 1, why
    recs = format(man["records"], ",")
    changed = not old_manifest or old_manifest.get("sha256") != man["sha256"]
    if changed and not man.get("code_commit"):
        return (
            1,
            "refused: the manifest has no code_commit (public repo unreachable?); nothing was uploaded",
        )
    if changed and not man.get("release"):
        return (
            1,
            "refused: the manifest has no release name (run via tools/publish_index.sh); nothing was uploaded",
        )
    if releases_refused(repo, gh):
        return _skip_github(out)
    tables = [p for p in (works, concepts) if p.is_file()]
    asset_dir = Path(tempfile.mkdtemp())
    sqlite_asset = (
        asset_dir / "snapshot_to_sqlite.py"
    )  # the asset keeps its old name so the release link in docs/DATASET.md works
    shutil.copy(sqlite_script, sqlite_asset)
    shown = (
        man
        if changed
        else {
            **man,
            **{
                k: old_manifest[k]
                for k in ("release", "version", "code_commit")
                if old_manifest and k in old_manifest
            },
        }
    )
    if changed:
        gh(
            "release",
            "create",
            man["release"],
            "-R",
            repo,
            "--target",
            man["code_commit"],
            "--latest=false",
            "--title",
            f"Unified index snapshot {man['version']}",
            "--notes",
            dated_notes(repo, man, recs),
            str(blob),
            *map(str, tables),
            str(sqlite_asset),
        )
        dated_dir = Path(tempfile.mkdtemp())
        dated_man = dated_dir / "unified_public.manifest.json"
        dated_man.write_text(
            json.dumps(dated_manifest(man, repo), indent=1, sort_keys=True) + "\n"
        )
        gh(
            "release", "upload", man["release"], str(dated_man), "-R", repo
        )  # manifest last, as on index-latest
    notes = latest_notes(repo, shown, recs)
    if not exists(repo, LATEST, gh):
        gh(
            "release",
            "create",
            LATEST,
            "-R",
            repo,
            "--latest=false",
            "--title",
            "Unified index snapshot (latest)",
            "--notes",
            notes,
        )
    gh(
        "release",
        "upload",
        LATEST,
        str(sqlite_asset),
        *map(str, tables),
        "-R",
        repo,
        "--clobber",
    )
    if changed:  # blob first, manifest last: a client never sees a manifest whose blob is not there yet
        gh("release", "upload", LATEST, str(blob), "-R", repo, "--clobber")
        gh(
            "release",
            "upload",
            LATEST,
            str(out / "unified_public.manifest.json"),
            "-R",
            repo,
            "--clobber",
        )
    gh("release", "edit", LATEST, "-R", repo, "--notes", notes)
    if not changed:
        return 0, "unchanged since the current release: snapshot not re-uploaded"
    return (
        0,
        f"uploaded {man['release']} (version {man['version']}) and moved {LATEST}: {_link(repo, man['release'])}",
    )


Fetch = Callable[[str, Path], int]  # (url, dest) -> HTTP status (0 = no response at all); writes dest on 200


def curl_fetch(url: str, dest: Path) -> int:
    """HTTP status of a GET (following redirects); 0 when curl got no response (DNS, timeout, refused)."""
    r = subprocess.run(
        ["curl", "-sL", "--max-time", "30", "-o", str(dest), "-w", "%{http_code}", url],
        capture_output=True,
        text=True,
    )
    try:
        return int(r.stdout.strip() or 0)
    except ValueError:
        return 0


def fetch_old_manifest(
    repo: str, dest: Path, tag: str = "index-latest", fetch: Fetch = curl_fetch
) -> tuple[int, str]:
    """Fetch the previous release's manifest into dest. Only a real HTTP 404 means "no previous release" (first
    publish: dest is removed, exit 0). Anything else that is not a 200 (timeout, DNS, 5xx) is an error (exit 1), so
    the shrink guard is never skipped by a network blip."""
    url = f"https://github.com/{repo}/releases/download/{tag}/unified_public.manifest.json"
    code = fetch(url, dest)
    if code == 200 and dest.is_file():
        return 0, f"previous manifest fetched from {tag}"
    dest.unlink(missing_ok=True)
    if code == 404:
        return 0, f"no previous release ({tag} is 404): first publish"
    got = f"HTTP {code}" if code else "no response"
    return 1, f"refused: cannot fetch the previous manifest ({got} from {url}); nothing was uploaded"


def main(argv: list[str]) -> int:
    cmd, rest = (argv[0] if argv else ""), argv[1:]
    if cmd == "guard":
        h, why = check_start()
        print(h or why)
        return 0 if h else 1
    if cmd == "recheck" and rest:
        why = check_unchanged(rest[0])
        if why:
            print(why)
        return 1 if why else 0
    if cmd == "next" and rest:
        sys.path.insert(0, str(ROOT))
        from principia import unified_export

        v, t = next_version(unified_export.FORMAT, release_tags(rest[0]) + hf_release_tags())
        print(v, t)
        return 0
    if cmd == "old-manifest" and len(rest) >= 2:
        code, line = fetch_old_manifest(rest[0], Path(rest[1]))
        print(line)
        return code
    if cmd == "publish" and len(rest) >= 4:
        # OUT REPO START_HEAD OLD_MANIFEST_FILE(or "") [--allow-shrink SOURCE ...]
        out, repo, start, old, *extra = rest
        allow = [b for a, b in zip(extra, extra[1:]) if a == "--allow-shrink"]
        om = (
            json.loads(Path(old).read_text())
            if old and Path(old).is_file() and Path(old).stat().st_size
            else None
        )
        try:
            code, line = publish(
                Path(out),
                repo,
                start,
                om,
                ROOT / "principia/litkit/snapshot_db.py",
                allow_shrink=allow,
            )
        except (RuntimeError, OSError, ValueError, KeyError) as e:
            code, line = 1, f"publish failed: {e}"
        print(line)
        if line == SKIP_LINE:
            chores_status.emit("ok", SKIP_LINE, out=sys.stdout)
        return code
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

"""`./p data pack|unpack|status`: move the local data (the gitignored inputs of the nightly) to another machine.

The nightly (`./p chores`) reads about 850 MB that git does not hold: the notes cache, the lit cache, the library texts,
the corpus stores. A new machine that starts without them builds a smaller, worse index that passes most gates. So:

    ./p data pack [--out DIR] [--root DIR]      tar of the INPUT entries (PACK, EXTRA below) + DATA-MANIFEST.json
    ./p data pack --base public|private|DIR     which clone the new machine starts from (default public)
    ./p data unpack PACK [--root DIR] [--force] extract to a staging dir, verify every file against the manifest, then
                                                move into place; refuses on any mismatch (nothing is moved)
    ./p data status [--root DIR]                the on-disk counts the doctor compares (no hashing)
    ./p data pack --split 95M                   numbered parts + .parts.json (GitHub's per-file limit is 100 MB)
    ./p data split PACK --size 95M              the same for a pack already written
    ./p data fetch --from DIR|URL|gh-release:OWNER/REPO@TAG [--out DIR]   download only; then unpack DIR
    ./p data publish [--dry-run]                pack + upload as a release on the private repo (datapublish.py)
                                                (unpack takes the parts directory; every part's sha256 is checked)

What goes in: registry entries (principia/paths.py REGISTRY) that are inputs, never what a build regenerates (DERIVED);
a file git tracks is left out only when the clone brings the same bytes. With --base public (default) that means
committed and unchanged in the public export checkout (found like `./p pub`); excluded and rewritten files are
packed, and unpack may replace the public copy the manifest names ("replaces"). With --base private it means
unchanged in this checkout.
Never: secrets (~/.config/principia/secrets.env is outside the data root; names like *.env, *token*, *.pem are skipped;
every packed byte is scanned for the values in secrets.env and a hit refuses the pack, naming only the key).
principia.toml: packed only when none of its key names looks like a credential (checked by name; values are never
printed). Today it holds account/site/paths keys, so it goes in; edit [paths] sessions_dir on the new machine.

The manifest (per entry: files, bytes, records, a sha256 fingerprint over (path, size, sha256), the on-disk counts,
and the git commit) is also written to <root>/log/data_manifest.json, the doctor's "last good manifest"
(principia/datadoctor.py). Written with Python's tarfile: zstd when this Python has it (3.14+), else gzip; members are
only regular files listed in the manifest, so there are no AppleDouble `._*` members (COPYFILE_DISABLE is moot).
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import importlib.util
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tomllib
from collections.abc import Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from principia import flags, guard, paths

MANIFEST_NAME = "DATA-MANIFEST.json"
BASELINE_REL = "log/data_manifest.json"
FORMAT = 1

# registry entries that are inputs: packed, and counted by the doctor
PACK: dict[str, str] = {
    "index": "corpus index (git tracks it; packed when the data root's copy is ahead)",
    "fringe": "fringe tier store",
    "zenodo_lean": "Zenodo Lean names",
    "seen": "papers seen in live fetches",
    "lean_attached": "GitHub/arXiv Lean names",
    "viz_ideas": "local KG ideas scripts",
    "cards": "result cards",
    "library": "paper library (PDFs, text.txt)",
    "kg_raw": "KG snapshots",
    "notes_cache": "Principia notes paged over weeks",
    "oeis_bulk": "OEIS bulk files",
    "lit_cache": "lit fetch cache (and the GitHub docs store)",
    "lean_cache": "fetched Lean files",
    "note_index": "note id -> page index",
    "usage_log": "plan-usage history",
    "workers_log": "worker cost history",
    "agent_names": "agent id -> worker label",
    "config": "principia.toml (see config_decision)",
}
# registry entries a build regenerates: never packed
DERIVED: dict[str, str] = {
    "unified_db": "./p lit index --build",
    "web_index": "./p farmhand build",
    "fts": "built on first use",
    "internal_db": "old prior engine, rebuilt from the notes cache",
    "pace": "runtime pacing state",
    "usage_cache": "recomputed from transcripts",
}
# gitignored inputs that are not in the registry (found by `git check-ignore` over work/corpus and log/)
EXTRA: dict[str, tuple[str, str]] = {
    "fringe_pool": (
        "work/corpus/fringe_pool.jsonl",
        "snow.py rejected records, fringe input",
    ),
    "latex_statements": (
        "work/corpus/latex_statements.jsonl",
        "statements from arXiv LaTeX",
    ),
    "stacks_cards": (
        "work/corpus/stacks_cards.jsonl",
        "Stacks Project card text for the index (missing from the 31 Dec pack: 14 eval rows missed in Fugue's cloud build)",
    ),
    "fresh_state": ("work/corpus/fresh_state.json", "nightly search windows"),
    "prior_sweep": ("log/prior_sweep.json", "prior sweep state"),
    "prior_candidates": ("log/prior_sweep_candidates.tsv", "prior sweep candidates"),
    # tracked here, never exported: a public clone has no other copy
    "claude_memory": ("work/private/claude-memory", "coordinator's Claude memory copy"),
    "backlog_state": ("log/backlog.json", "backlog data behind ./p backlog"),
    "lines_state": ("log/lines.json", "research lines behind ./p lines"),
    "classes_state": ("log/classes.json", "part classes"),
    "claims_state": ("log/claims.json", "claims ledger"),
    "skip_rules": ("log/skip_rules.json", "local skip rules"),
    "part_owners": ("log/part_owners.json", "part owners"),
    "note_authors": ("log/note_authors.json", "note authors"),
    "prior_judged": ("log/prior_sweep_judged.jsonl", "prior sweep verdicts"),
    "claude_settings": (
        ".claude/settings.json",
        "project Claude Code settings (hooks, worktree paths)",
    ),
    "claude_agents": (".claude/agents", "subagent definitions"),
    "claude_rules": (".claude/rules", "Claude Code rules files"),
}

SKIP_NAMES = {".DS_Store", "__pycache__"}
SKIP_RX = re.compile(r"(^\._)|(\.lock$)|(\.pyc$)|(\.tmp-\d+$)")
SECRET_NAME_RX = re.compile(
    r"(^\.?env$)|(\.env$)|(secr[e]t)|(token)|(credential)|(\.pem$)|(^id_rsa)|(^\.netrc$)",
    re.I,
)
SECRET_KEY_RX = re.compile(
    r"token|secr[e]t|passw|api_?key|apikey|(^|[._])key$|auth|cookie|credential|session_?id",
    re.I,
)
MIN_SECRET_LEN = 8
# registry counts that are raw directory entries (lock files included, which are never packed): the per-file check
# covers these; comparing the count would refuse a good pack (found on the real data: lit_cache/gh_budget.json.lock)
RAW_COUNT = ("lit_cache", "lean_cache")


class PackError(RuntimeError):
    pass


class PackChanged(PackError):
    """A file changed between hashing and writing it into the pack (a live writer); pack() retries."""


def entries() -> dict[str, str]:
    """name -> path relative to the data root, for every input entry (PACK then EXTRA)."""
    out = {n: paths.REGISTRY[n][0] for n in PACK}
    out.update({n: rel for n, (rel, _) in EXTRA.items()})
    return out


def _walk(p: Path) -> Iterator[Path]:
    """Regular files under p (or p itself), without symlinks, lock files, caches and macOS junk."""
    if p.is_symlink():
        return
    if p.is_file():
        yield p
        return
    if not p.is_dir():
        return
    for dirpath, dirnames, filenames in os.walk(p):
        dirnames[:] = sorted(
            d
            for d in dirnames
            if d not in SKIP_NAMES and not (Path(dirpath) / d).is_symlink()
        )
        for f in sorted(filenames):
            fp = Path(dirpath) / f
            if (
                f in SKIP_NAMES
                or SKIP_RX.search(f)
                or fp.is_symlink()
                or not fp.is_file()
            ):
                continue
            yield fp


def records(name: str, p: Path) -> int | None:
    """Record count of an entry: the registry's count where it has one, else lines of a .jsonl/.tsv file."""
    if not p.exists():
        return None
    if name in paths.REGISTRY and name != "config":
        n = paths._count(name, p)
        if n is not None:
            return n
    if p.is_file() and p.suffix in (".jsonl", ".tsv"):
        with open(p, "rb") as f:
            return sum(1 for _ in f)
    return None


def disk_stats(name: str, p: Path) -> dict[str, Any]:
    """What the doctor compares: exists, files, bytes, records (everything on disk, tracked files included)."""
    if not p.exists():
        return {"exists": False, "files": 0, "bytes": 0, "records": None}
    files = list(_walk(p))
    return {
        "exists": True,
        "files": len(files),
        "bytes": sum(f.stat().st_size for f in files),
        "records": records(name, p),
    }


def status(root: Path) -> dict[str, dict[str, Any]]:
    return {
        n: dict(rel=rel, **disk_stats(n, root / rel)) for n, rel in entries().items()
    }


# ---------------------------------------------------------------- git and secrets
def _git(*args: str, cwd: Path) -> str | None:
    try:
        r = subprocess.run(
            ["git", *args], cwd=cwd, capture_output=True, text=True, timeout=60
        )
    except (OSError, subprocess.SubprocessError):
        return None
    return r.stdout if r.returncode == 0 else None


def git_commit(checkout: Path) -> dict[str, Any]:
    head = (_git("rev-parse", "HEAD", cwd=checkout) or "").strip() or None
    dirty = _git("status", "--porcelain", "--untracked-files=no", cwd=checkout)
    return {"commit": head, "dirty": bool(dirty and dirty.strip())}


def tracked_unchanged(
    root: Path, checkout: Path, under: tuple[str, ...] = ()
) -> set[str]:
    """Paths (relative) that git tracks in `checkout` and whose copy under `root` is the same: the clone brings these,
    so they are not packed. When root is the checkout itself, "same" means unmodified against HEAD. `under`: only
    paths at or below these prefixes."""
    out = _git("ls-files", "-z", cwd=checkout)
    if out is None:
        return set()
    tracked = {
        t
        for t in out.split("\0")
        if t and (not under or any(t == u or t.startswith(u + "/") for u in under))
    }
    if root.resolve() == checkout.resolve():
        mod = _git("diff", "--name-only", "-z", "HEAD", cwd=checkout) or ""
        return tracked - {t for t in mod.split("\0") if t}
    same = set()
    for t in tracked:
        a, b = root / t, checkout / t
        try:
            if (
                a.is_file()
                and b.is_file()
                and a.stat().st_size == b.stat().st_size
                and a.read_bytes() == b.read_bytes()
            ):
                same.add(t)
        except OSError:
            continue
    return same


def committed_unchanged(base: Path) -> set[str]:
    """Paths committed in the checkout `base` whose working copy equals HEAD: what a clone of it brings."""
    tracked = _git("ls-files", "-z", cwd=base)
    modified = _git("diff", "--name-only", "-z", "HEAD", cwd=base)
    if tracked is None or modified is None:
        raise PackError(f"refused: cannot read git state of the base checkout {base}")
    return {t for t in tracked.split("\0") if t} - set(modified.split("\0"))


def resolve_base(base: str) -> Path | None:
    """--base public|private|DIR -> the clone to compare with (None: this checkout, the private repo)."""
    if base == "private":
        return None
    if base == "public":
        from principia import pub

        d, how = pub.export_dir_source()
    else:
        d, how = Path(base).expanduser(), "--base"
    if d is None or not (d / ".git").exists():
        raise PackError(
            f"refused: no public export checkout at {d or '-'} ({how}): set PRINCIPIA_EXPORT_DIR or principia.toml "
            "[paths] export_dir, pass --base DIR, or --base private for a machine that clones the private repo"
        )
    return d


def secrets_file() -> Path:
    return Path(
        flags.get("PRINCIPIA_SECRETS_ENV") or "~/.config/principia/secrets.env"
    ).expanduser()


def secret_values(path: Path | None = None) -> dict[str, bytes]:
    """KEY -> value bytes from secrets.env (values shorter than MIN_SECRET_LEN are too common to scan for). Values stay
    in memory only: callers report the key name, never the value."""
    out: dict[str, bytes] = {}
    try:
        text = (path or secrets_file()).read_text()
    except OSError:
        return out
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.removeprefix("export ").split("=", 1)
        v = v.strip().strip('"').strip("'")
        if len(v) >= MIN_SECRET_LEN:
            out[k.strip()] = v.encode()
    return out


def config_decision(p: Path) -> tuple[bool, str, list[str]]:
    """(include, why, key names) for principia.toml. Only key NAMES are looked at; values are never returned."""
    if not p.is_file():
        return False, "absent", []
    try:
        data = tomllib.loads(p.read_text())
    except (OSError, tomllib.TOMLDecodeError) as e:
        return False, f"unreadable ({type(e).__name__}); not packed", []

    def keys(d: dict[str, Any], pre: str = "") -> Iterator[str]:
        for k, v in d.items():
            if isinstance(v, dict):
                yield from keys(v, f"{pre}{k}.")
            else:
                yield f"{pre}{k}"

    names = sorted(keys(data))
    bad = [k for k in names if SECRET_KEY_RX.search(k)]
    if bad:
        return (
            False,
            f"not packed: credential-like keys {', '.join(bad)} (copy it by hand)",
            names,
        )
    return (
        True,
        "packed: no credential-like key names (values never read out); edit [paths] on the new machine",
        names,
    )


# ---------------------------------------------------------------- pack
@dataclass
class Entry:
    name: str
    rel: str
    files: list[tuple[str, int, str]] = field(
        default_factory=list
    )  # (rel path, size, sha256)
    tracked_skipped: int = 0
    excluded: list[str] = field(default_factory=list)
    note: str = ""
    # rel -> sha256 of the base clone's different copy: unpack may overwrite exactly that content
    replaces: dict[str, str] = field(default_factory=dict)


def _fingerprint(files: list[tuple[str, int, str]]) -> str:
    h = hashlib.sha256()
    for rel, size, sha in sorted(files):
        h.update(f"{rel}\t{size}\t{sha}\n".encode())
    return h.hexdigest()


def collect(
    root: Path, checkout: Path, secrets: dict[str, bytes], base: Path | None = None
) -> tuple[list[Entry], dict[str, Any]]:
    """Walk, hash and credential-scan every input entry. Raises PackError on a hit."""
    under = tuple(entries().values())
    in_base: set[str] = set()
    if base is None:
        skip_tracked = tracked_unchanged(root, checkout, under)
    else:  # byte-compare with the base clone; only what it has committed counts
        in_base = committed_unchanged(base)
        skip_tracked = tracked_unchanged(root, base, under) & in_base
    out: list[Entry] = []
    hits: list[str] = []
    cfg: dict[str, Any] = {}
    secret_path = secrets_file().resolve() if secrets_file().exists() else None
    for name, rel in entries().items():
        e = Entry(name, rel)
        p = root / rel
        if name == "config":
            inc, why, names = config_decision(p)
            cfg = {"included": inc, "why": why, "keys": names}
            e.note = why
            if not inc:
                out.append(e)
                continue
        for f in _walk(p):
            r = f.relative_to(root).as_posix()
            if r in skip_tracked:
                e.tracked_skipped += 1
                continue
            if SECRET_NAME_RX.search(f.name) or (
                secret_path and f.resolve() == secret_path
            ):
                e.excluded.append(r)
                continue
            data = f.read_bytes()
            for k, v in secrets.items():
                if v in data:
                    hits.append(f"{r} contains the value of {k}")
            e.files.append((r, len(data), hashlib.sha256(data).hexdigest()))
            if base is not None and r in in_base and (base / r).is_file():
                e.replaces[r] = _sha(base / r)
        out.append(e)
    if hits:
        raise PackError("refused: secrets found in the data: " + "; ".join(hits))
    return out, cfg


def zstd_ok() -> bool:
    """Python 3.14+ has compression.zstd; on older Pythons find_spec raises for the missing parent package."""
    try:
        return importlib.util.find_spec("compression.zstd") is not None
    except ModuleNotFoundError:
        return False


def build_manifest(
    root: Path, checkout: Path, ents: list[Entry], cfg: dict[str, Any]
) -> dict[str, Any]:
    m: dict[str, Any] = {
        "format": FORMAT,
        "created": dt.datetime.now(dt.UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git": git_commit(checkout),
        "data_root": str(root),
        "config": cfg,
        "derived_not_packed": DERIVED,
        "secrets": "never packed: secrets.env lives outside the data root; secret-like names skipped; content scanned",
        "entries": {},
    }
    for e in ents:
        p = root / e.rel
        m["entries"][e.name] = {
            "rel": e.rel,
            "files": len(e.files),
            "bytes": sum(s for _, s, _ in e.files),
            "records": records(e.name, p) if e.name != "config" else None,
            "fingerprint": _fingerprint(e.files),
            "tracked_skipped": e.tracked_skipped,
            "excluded": e.excluded,
            "note": e.note,
            "replaces": e.replaces,
            "disk": disk_stats(e.name, p),
            "list": [list(f) for f in e.files],
        }
    return m


def _add_bytes(tf: tarfile.TarFile, name: str, data: bytes) -> None:
    ti = tarfile.TarInfo(name)
    ti.size, ti.mode, ti.mtime = len(data), 0o644, int(dt.datetime.now().timestamp())
    tf.addfile(ti, io.BytesIO(data))


def _clean(ti: tarfile.TarInfo) -> tarfile.TarInfo:
    ti.uid = ti.gid = 0
    ti.uname = ti.gname = ""
    return ti


def pack(
    root: Path,
    out_dir: Path,
    checkout: Path | None = None,
    secrets: dict[str, bytes] | None = None,
    write_baseline: bool = True,
    split: int | None = None,
    base: Path | None = None,
    attempts: int = 3,
) -> tuple[Path, dict[str, Any]]:
    """_pack_once, retried when a live file changed mid-pack (logs written by watchers or agents)."""
    for i in range(attempts):
        try:
            return _pack_once(
                root, out_dir, checkout, secrets, write_baseline, split, base
            )
        except PackChanged:
            if i == attempts - 1:
                raise
    raise AssertionError("unreachable")


def _pack_once(
    root: Path,
    out_dir: Path,
    checkout: Path | None = None,
    secrets: dict[str, bytes] | None = None,
    write_baseline: bool = True,
    split: int | None = None,
    base: Path | None = None,
) -> tuple[Path, dict[str, Any]]:
    """Write <out_dir>/principia-data-<date>-<commit>.tar.{zst,gz} and its .manifest.json; with split=N bytes, numbered
    parts and a .parts.json instead of the whole tar. -> (pack or .parts.json path, manifest)."""
    checkout = checkout or paths.ROOT
    out_dir.mkdir(parents=True, exist_ok=True)
    secrets = secret_values() if secrets is None else secrets
    ents, cfg = collect(root, checkout, secrets, base)
    total = sum(s for e in ents for _, s, _ in e.files)
    try:  # the pack is at most about the input size; keep the house 1 GB free on top
        guard.check_disk(
            str(out_dir),
            guard.MIN_FREE_GB + total / 1e9,
            what="data pack: refusing to start",
        )
    except guard.DiskLow as e:
        raise PackError(str(e)) from e
    m = build_manifest(root, checkout, ents, cfg)
    m["base"] = (
        {"kind": "private"}
        if base is None
        else {"kind": "clone", **git_commit(base)}  # commit of the public clone
    )
    ext, mode = ("zst", "w:zst") if zstd_ok() else ("gz", "w:gz")
    m["compression"] = ext
    stamp = dt.datetime.now().strftime("%Y%m%d-%H%M")
    commit = (m["git"]["commit"] or "nogit")[:10]
    dst = out_dir / f"principia-data-{stamp}-{commit}.tar.{ext}"
    tmp = dst.with_name(dst.name + ".part")
    mbytes = json.dumps(m, indent=1, sort_keys=True).encode()
    opener: Any = (
        tarfile.open
    )  # the mode is chosen at run time ("w:zst" only on 3.14+): the stubs cannot see it
    tf: tarfile.TarFile
    with opener(tmp, mode) as tf:
        _add_bytes(tf, MANIFEST_NAME, mbytes)
        changed: list[str] = []
        for e in ents:
            for rel, size, sha in e.files:
                # read once and check against the manifest: a file written while we pack (live logs) must not
                # land with bytes the manifest doesn't describe (found in the 31 Dec cloud rehearsal)
                data = (root / rel).read_bytes()
                if len(data) != size or hashlib.sha256(data).hexdigest() != sha:
                    changed.append(rel)
                    continue
                st = (root / rel).stat()
                ti = _clean(tarfile.TarInfo(rel))
                ti.size, ti.mode, ti.mtime = (
                    len(data),
                    st.st_mode & 0o7777,
                    int(st.st_mtime),
                )
                tf.addfile(ti, io.BytesIO(data))
    if changed:
        tmp.unlink(missing_ok=True)
        raise PackChanged(
            f"refused: {len(changed)} file(s) changed while packing (live writers?): "
            + ", ".join(changed[:8])
            + "; rerun when they are quiet (stop ./p watchd and running jobs)"
        )
    tmp.replace(dst)
    dst.with_name(dst.name + ".manifest.json").write_bytes(mbytes)
    if write_baseline:
        b = root / BASELINE_REL
        b.parent.mkdir(parents=True, exist_ok=True)
        b.write_bytes(mbytes)
    if split:
        dst = split_pack(dst, split)
    return dst, m


def pack_bytes(p: Path) -> int:
    """Size of a pack on disk: the file, or all parts of a split pack."""
    if p.name.endswith(PARTS_SUFFIX):
        return int(json.loads(p.read_text())["bytes"])
    return p.stat().st_size


# ---------------------------------------------------------------- split, join, fetch
PARTS_SUFFIX = ".parts.json"


def parse_size(text: str) -> int:
    """'95M' -> bytes (K, M, G are powers of 1024; a bare number is bytes)."""
    m = re.fullmatch(r"\s*(\d+(?:\.\d+)?)\s*([KMG]?)i?B?\s*", text, re.I)
    if not m:
        raise PackError(f"bad size {text!r} (e.g. 95M)")
    n = (
        float(m.group(1))
        * {"": 1, "K": 1 << 10, "M": 1 << 20, "G": 1 << 30}[m.group(2).upper()]
    )
    if n < 1 << 20:
        raise PackError(f"size {text!r} is under 1M")
    return int(n)


def split_pack(pack_path: Path, size: int, keep: bool = False) -> Path:
    """Cut a pack into <name>.part000, part001, ... of at most `size` bytes, plus <name>.parts.json (part names, sizes,
    sha256, and the whole pack's sha256). The whole pack is removed unless keep. -> the .parts.json path."""
    whole = hashlib.sha256()
    parts: list[dict[str, Any]] = []
    with open(pack_path, "rb") as f:
        i = 0
        while True:
            name = f"{pack_path.name}.part{i:03d}"
            h, n = hashlib.sha256(), 0
            with open(pack_path.with_name(name), "wb") as out:
                while n < size:
                    chunk = f.read(min(1 << 20, size - n))
                    if not chunk:
                        break
                    out.write(chunk)
                    h.update(chunk)
                    whole.update(chunk)
                    n += len(chunk)
            if n == 0:
                pack_path.with_name(name).unlink()
                break
            parts.append({"name": name, "bytes": n, "sha256": h.hexdigest()})
            i += 1
    doc = {
        "format": FORMAT,
        "pack": pack_path.name,
        "bytes": sum(p["bytes"] for p in parts),
        "sha256": whole.hexdigest(),
        "parts": parts,
    }
    idx = pack_path.with_name(pack_path.name + PARTS_SUFFIX)
    idx.write_text(json.dumps(doc, indent=1))
    if not keep:
        pack_path.unlink()
    return idx


def find_parts(path: Path) -> Path | None:
    """The .parts.json for a directory or file argument, else None (a plain pack). A directory holding exactly one
    whole pack and no .parts.json is not an error: unpack() resolves it with whole_pack()."""
    if path.is_dir():
        found = sorted(path.glob("*" + PARTS_SUFFIX))
        if len(found) > 1:
            raise PackError(
                f"refused: {len(found)} split packs in {path}; name one .parts.json"
            )
        return found[0] if found else None
    return path if path.name.endswith(PARTS_SUFFIX) else None


def whole_pack(path: Path) -> Path:
    """A pack file argument as is; a directory -> its one principia-data-*.tar.* file."""
    if not path.is_dir():
        return path
    found = [
        p
        for p in sorted(path.glob("principia-data-*.tar.*"))
        if re.search(r"\.tar\.(zst|gz)$", p.name)
    ]
    if len(found) != 1:
        raise PackError(
            f"refused: expected one pack or one *{PARTS_SUFFIX} in {path}, found {len(found)} pack(s)"
        )
    return found[0]


def join_parts(idx: Path, dst_dir: Path) -> Path:
    """Check every part's size and sha256, then join them into dst_dir/<pack name>; refuses on a missing or bad part."""
    try:
        doc = json.loads(idx.read_text())
    except (OSError, ValueError) as e:
        raise PackError(f"refused: cannot read {idx}: {e}") from e
    bad = []
    for p in doc.get("parts", []):
        f = idx.parent / p["name"]
        if not f.is_file():
            bad.append(f"{p['name']}: missing")
        elif f.stat().st_size != p["bytes"] or _sha(f) != p["sha256"]:
            bad.append(f"{p['name']}: size/sha256 differ")
    if bad or not doc.get("parts"):
        raise PackError(
            "refused: bad split pack: " + ("; ".join(bad) or "no parts listed")
        )
    out = dst_dir / Path(doc["pack"]).name
    whole = hashlib.sha256()
    with open(out, "wb") as w:
        for p in doc["parts"]:
            with open(idx.parent / p["name"], "rb") as r:
                for chunk in iter(lambda: r.read(1 << 20), b""):
                    w.write(chunk)
                    whole.update(chunk)
    if whole.hexdigest() != doc["sha256"]:
        out.unlink()
        raise PackError("refused: joined pack sha256 differs from the index")
    return out


def _fetch_gh_release(repo: str, tag: str, out_dir: Path, tries: int = 3) -> list[Path]:
    """Download a release's principia-data-* assets over the REST API (`gh api`): cloud sessions refuse GraphQL, which
    `gh release download` uses. Each asset is retried until its size matches; unpack checks every part's sha256."""
    r = subprocess.run(
        ["gh", "api", f"repos/{repo}/releases/tags/{tag}"],
        capture_output=True,
        text=True,
        timeout=120,
    )
    if r.returncode != 0:
        raise PackError(
            f"gh api releases/tags/{tag} failed: {(r.stderr or r.stdout).strip()[:300]}"
        )
    assets = [
        a
        for a in json.loads(r.stdout).get("assets", [])
        if str(a.get("name", "")).startswith("principia-data-")
    ]
    if not assets:
        raise PackError(f"release {tag} on {repo} has no principia-data-* assets")
    got: list[Path] = []
    for a in assets:
        dst = out_dir / a["name"]
        for i in range(tries):
            with open(dst, "wb") as w:
                d = subprocess.run(
                    [
                        "gh",
                        "api",
                        "-H",
                        "Accept: application/octet-stream",
                        f"repos/{repo}/releases/assets/{a['id']}",
                    ],
                    stdout=w,
                    stderr=subprocess.PIPE,
                    timeout=3600,
                )
            if d.returncode == 0 and dst.stat().st_size == a["size"]:
                break
            if i == tries - 1:
                raise PackError(
                    f"{a['name']}: download failed after {tries} tries "
                    f"({dst.stat().st_size} of {a['size']} bytes; {d.stderr.decode(errors='replace').strip()[:200]})"
                )
        got.append(dst)
    return sorted(got)


def fetch(src: str, out_dir: Path) -> list[Path]:
    """Copy a pack (whole or split, with its manifest) into out_dir from
    a directory, an http(s) URL of a .parts.json / .manifest.json / pack file, or gh-release:OWNER/REPO@TAG
    (REST asset downloads via `gh api`, so a private repo works with your gh login and in cloud sessions). -> files written. Downloads only."""
    out_dir.mkdir(parents=True, exist_ok=True)
    if src.startswith("gh-release:"):
        m = re.fullmatch(r"gh-release:([\w.-]+/[\w.-]+)@(.+)", src)
        if not m:
            raise PackError("expected gh-release:OWNER/REPO@TAG")
        return _fetch_gh_release(m.group(1), m.group(2), out_dir)
    if re.match(r"https?://", src):
        from principia.litkit import net

        def get(url: str) -> Path:
            dst = out_dir / url.rsplit("/", 1)[-1]
            with net.urlopen(url, timeout=600) as r, open(dst, "wb") as w:
                shutil.copyfileobj(r, w, 1 << 20)
            return dst

        base, name = src.rsplit("/", 1)
        got = [get(src)]
        if name.endswith(PARTS_SUFFIX):
            doc = json.loads(got[0].read_text())
            got += [get(f"{base}/{p['name']}") for p in doc["parts"]]
            name = doc["pack"]
        elif name.endswith(".manifest.json"):
            name = name.removesuffix(".manifest.json")
            got.append(get(f"{base}/{name}"))
        if not name.endswith(".manifest.json"):
            try:
                got.append(get(f"{base}/{name}.manifest.json"))
            except OSError:
                pass  # the manifest is inside the pack too
        return got
    d = Path(src).expanduser()
    files = (
        [d]
        if d.is_file()
        else sorted(p for p in d.glob("principia-data-*") if p.is_file())
    )
    if not files:
        raise PackError(f"nothing named principia-data-* in {d}")
    out = []
    for f in files:
        shutil.copy2(f, out_dir / f.name)
        out.append(out_dir / f.name)
    return out


# ---------------------------------------------------------------- unpack
def _sha(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify(stage: Path, m: dict[str, Any]) -> list[str]:
    """Every problem of an extracted tree against its manifest (empty = good)."""
    probs: list[str] = []
    want: dict[str, tuple[int, str]] = {}
    for name, ent in m.get("entries", {}).items():
        files = [tuple(x) for x in ent.get("list", [])]
        if len(files) != ent.get("files") or _fingerprint(files) != ent.get(
            "fingerprint"
        ):  # type: ignore[arg-type]
            probs.append(
                f"{name}: manifest list does not match its own counts/fingerprint"
            )
        for rel, size, sha in files:
            want[rel] = (size, sha)
        got_bytes = sum(s for _, s, _ in files)
        if got_bytes != ent.get("bytes"):
            probs.append(
                f"{name}: expected {ent.get('bytes')} bytes, manifest list has {got_bytes}"
            )
    have: set[str] = set()
    for dirpath, _dirs, filenames in os.walk(stage):
        for f in filenames:
            fp = Path(dirpath) / f
            r = fp.relative_to(stage).as_posix()
            if r == MANIFEST_NAME:
                continue
            if fp.is_symlink() or not fp.is_file():
                probs.append(f"{r}: not a regular file")
                continue
            have.add(r)
            if r not in want:
                probs.append(f"{r}: in the pack but not in the manifest")
                continue
            size, sha = want[r]
            if fp.stat().st_size != size or _sha(fp) != sha:
                probs.append(f"{r}: size/sha256 differ from the manifest")
    for r in sorted(set(want) - have):
        probs.append(f"{r}: in the manifest but missing from the pack")
    for name, ent in m.get(
        "entries", {}
    ).items():  # whole entries (nothing left to git): records must match too
        if (
            name not in RAW_COUNT
            and ent.get("tracked_skipped") == 0
            and ent.get("records") is not None
            and ent.get("files")
        ):
            n = records(name, stage / ent["rel"])
            if n != ent["records"]:
                probs.append(f"{name}: expected {ent['records']} records, found {n}")
    return probs


def read_manifest(pack_path: Path) -> dict[str, Any]:
    with tarfile.open(pack_path, "r:*") as tf:
        f = tf.extractfile(MANIFEST_NAME)
        if f is None:
            raise PackError(f"refused: {pack_path} has no {MANIFEST_NAME}")
        return json.loads(f.read())


def unpack(
    pack_path: Path, root: Path, force: bool = False
) -> tuple[dict[str, Any], list[str]]:
    """Extract to <root>/.data-unpack-<pid>, verify, then move into place. -> (manifest, lines). PackError refuses.
    pack_path may be a split pack: its directory or .parts.json (every part is checked, then joined under root)."""
    idx = find_parts(pack_path)
    if idx is not None:
        root.mkdir(parents=True, exist_ok=True)
        joined_dir = root / f".data-join-{os.getpid()}"
        shutil.rmtree(joined_dir, ignore_errors=True)
        joined_dir.mkdir()
        try:
            return unpack(join_parts(idx, joined_dir), root, force=force)
        finally:
            shutil.rmtree(joined_dir, ignore_errors=True)
    pack_path = whole_pack(pack_path)
    if (
        pack_path.name.endswith(".zst") and not zstd_ok()
    ):  # Python < 3.14 (e.g. a Linux box): the zstd tool decompresses
        if not shutil.which("zstd"):
            raise PackError(
                "refused: a .zst pack needs Python 3.14+ or the zstd tool (`uv python install 3.14`)"
            )
        root.mkdir(parents=True, exist_ok=True)
        zdir = root / f".data-zstd-{os.getpid()}"
        shutil.rmtree(zdir, ignore_errors=True)
        zdir.mkdir()
        try:
            plain = zdir / pack_path.name.removesuffix(".zst")
            r = subprocess.run(
                ["zstd", "-d", "-q", "-o", str(plain), str(pack_path)],
                capture_output=True,
                text=True,
            )
            if r.returncode != 0:
                raise PackError(f"refused: zstd -d failed: {r.stderr.strip()[:200]}")
            return unpack(plain, root, force=force)
        finally:
            shutil.rmtree(zdir, ignore_errors=True)
    try:
        m = read_manifest(pack_path)
    except (OSError, tarfile.TarError, KeyError, json.JSONDecodeError) as e:
        raise PackError(f"refused: cannot read {pack_path}: {e}") from e
    if m.get("format") != FORMAT:
        raise PackError(
            f"refused: manifest format {m.get('format')} (this tool reads {FORMAT})"
        )
    root.mkdir(parents=True, exist_ok=True)
    need = sum(e.get("bytes", 0) for e in m["entries"].values())
    try:
        guard.check_disk(
            str(root),
            guard.MIN_FREE_GB + need / 1e9,
            what="data unpack: refusing to start",
        )
    except guard.DiskLow as e:
        raise PackError(str(e)) from e
    stage = root / f".data-unpack-{os.getpid()}"
    shutil.rmtree(stage, ignore_errors=True)
    stage.mkdir()
    try:
        with tarfile.open(pack_path, "r:*") as tf:
            tf.extractall(stage, filter="data")
        probs = verify(stage, m)
        if probs:
            raise PackError(
                f"refused: {len(probs)} mismatch(es), nothing moved: "
                + "; ".join(probs[:20])
            )
        moves: list[tuple[Path, Path]] = []
        conflicts: list[str] = []
        replaced = 0
        for ent in m["entries"].values():
            for rel, _size, sha in ent["list"]:
                src, dst = stage / rel, root / rel
                if dst.exists() and not dst.is_dir():
                    have = _sha(dst)
                    if have == sha:
                        continue
                    if have != ent.get("replaces", {}).get(rel):
                        conflicts.append(rel)
                moves.append((src, dst))
                replaced += dst.is_file() and rel in ent.get("replaces", {})
        if conflicts and not force:
            raise PackError(
                f"refused: {len(conflicts)} file(s) exist with other content (use --force to overwrite): "
                + ", ".join(conflicts[:10])
            )
        for src, dst in moves:
            dst.parent.mkdir(parents=True, exist_ok=True)
            os.replace(src, dst)
        b = root / BASELINE_REL
        b.parent.mkdir(parents=True, exist_ok=True)
        b.write_text(json.dumps(m, indent=1, sort_keys=True))
    finally:
        shutil.rmtree(stage, ignore_errors=True)
    lines = [
        f"data unpack: {len(moves)} file(s) placed under {root} ({len(conflicts)} overwritten), manifest verified"
        + (f"; {replaced} public copies replaced" if replaced else ""),
        f"  pack of git {(m['git'].get('commit') or '?')[:10]} made {m.get('created')}; baseline {BASELINE_REL}",
    ]
    cfg = m.get("config") or {}
    if not cfg.get("included"):
        lines.append(
            f"  principia.toml {cfg.get('why', 'not packed')}: create it (keys: {', '.join(cfg.get('keys', []))})"
        )
    return m, lines


# ---------------------------------------------------------------- CLI
def summary(m: dict[str, Any]) -> list[str]:
    rows = []
    for name, e in m["entries"].items():
        rec = "" if e.get("records") is None else f", {e['records']} records"
        extra = (
            f", {e['tracked_skipped']} tracked left to git"
            if e.get("tracked_skipped")
            else ""
        )
        rows.append(
            f"  {name:17s} {e['files']:6d} files {e['bytes'] / 1e6:9.1f} MB{rec}{extra}"
        )
    return rows


def _fmt_status(st: dict[str, dict[str, Any]]) -> list[str]:
    out = []
    for n, s in st.items():
        rec = "" if s["records"] is None else f", {s['records']} records"
        out.append(
            f"  {n:17s} {'ok     ' if s['exists'] else 'MISSING'} {s['files']:6d} files "
            f"{s['bytes'] / 1e6:9.1f} MB{rec}  ({s['rel']})"
        )
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="./p data", description=__doc__.split("\n\n")[0] if __doc__ else None
    )
    sub = ap.add_subparsers(dest="cmd", required=True)
    p1 = sub.add_parser("pack", help="tar the input entries with a manifest")
    p1.add_argument("--out", default=".", help="directory for the pack (default: here)")
    p1.add_argument("--root", help="data root to pack (default: paths.data_root())")
    p1.add_argument(
        "--base",
        default="public",
        metavar="public|private|DIR",
        help="what the new machine clones (default public: the export checkout); files it brings are left out",
    )
    p1.add_argument(
        "--split",
        metavar="SIZE",
        help="numbered parts of at most SIZE (e.g. 95M; GitHub's file limit is 100 MB)",
    )
    p2 = sub.add_parser(
        "unpack", help="extract, verify against the manifest, move into place"
    )
    p2.add_argument(
        "pack", help="a pack file, or a split pack's directory or .parts.json"
    )
    p2.add_argument("--root", help="where to put it (default: paths.data_root())")
    p2.add_argument(
        "--force",
        action="store_true",
        help="overwrite files that exist with other content",
    )
    p3 = sub.add_parser("status", help="on-disk counts of every input entry")
    p3.add_argument("--root")
    p4 = sub.add_parser(
        "split", help="cut an existing pack into numbered parts + .parts.json"
    )
    p4.add_argument("pack")
    p4.add_argument("--size", required=True, metavar="SIZE", help="e.g. 95M")
    p4.add_argument("--keep", action="store_true", help="keep the whole pack too")
    p5 = sub.add_parser(
        "fetch",
        help="download a pack (whole or split) from a dir, an http(s) URL or gh-release:OWNER/REPO@TAG",
    )
    p5.add_argument("--from", dest="src", required=True)
    p5.add_argument("--out", default=".", help="directory to put it in (default: here)")
    p6 = sub.add_parser(
        "publish",
        help="pack and upload as a release on a private GitHub repo (gh api), then prune old data-* releases",
    )
    p6.add_argument("--repo", help="OWNER/REPO (default makmanalp/principia-handover)")
    p6.add_argument("--tag", help="data-YYYY-MM-DD[-N] (default: today, next free)")
    p6.add_argument(
        "--dir", dest="pack_dir", help="upload this pack instead of packing now"
    )
    p6.add_argument(
        "--keep-daily", type=int, default=3, help="days to keep (default 3)"
    )
    p6.add_argument(
        "--keep-weekly", type=int, default=4, help="ISO weeks to keep (default 4)"
    )
    p6.add_argument(
        "--dry-run", action="store_true", help="print the plan; write nothing"
    )
    a = ap.parse_args(sys.argv[1:] if argv is None else argv)
    root = Path(a.root).expanduser() if getattr(a, "root", None) else paths.data_root()
    try:
        if a.cmd == "pack":
            base = resolve_base(a.base)
            for n in PACK:
                env = paths.REGISTRY[n][1]
                if env and flags.get(env):
                    print(
                        f"data pack: note: {env} is set; packing {root / paths.REGISTRY[n][0]}",
                        file=sys.stderr,
                    )
            dst, m = pack(
                root,
                Path(a.out).expanduser(),
                split=parse_size(a.split) if a.split else None,
                base=base,
            )
            print(
                f"data pack: {dst} ({pack_bytes(dst) / 1e6:.1f} MB, {m['compression']}); git "
                f"{(m['git']['commit'] or '?')[:10]}{' dirty' if m['git']['dirty'] else ''}"
            )
            print("\n".join(summary(m)))
            if base is not None:
                print(f"  base clone {base} at {(m['base']['commit'] or '?')[:10]}")
            print(f"  principia.toml: {m['config'].get('why')}")
            return 0
        if a.cmd == "split":
            idx = split_pack(Path(a.pack).expanduser(), parse_size(a.size), keep=a.keep)
            print(
                f"data split: {len(json.loads(idx.read_text())['parts'])} part(s), index {idx}"
            )
            return 0
        if a.cmd == "fetch":
            got = fetch(a.src, Path(a.out).expanduser())
            print(
                f"data fetch: {len(got)} file(s) into {a.out}; next: ./p data unpack {a.out}"
            )
            return 0
        if a.cmd == "unpack":
            _m, lines = unpack(Path(a.pack).expanduser(), root, force=a.force)
            print("\n".join(lines))
            return 0
        if a.cmd == "publish":
            from principia import datapublish  # it imports this module

            datapublish.run_cli(
                repo=a.repo or datapublish.REPO,
                tag=a.tag,
                pack_dir=Path(a.pack_dir).expanduser() if a.pack_dir else None,
                keep_daily=a.keep_daily,
                keep_weekly=a.keep_weekly,
                dry_run=a.dry_run,
            )
            return 0
        print(f"data root {root}")
        print("\n".join(_fmt_status(status(root))))
        return 0
    except PackError as e:
        print(f"data {a.cmd}: {e}", file=sys.stderr)
        return 1

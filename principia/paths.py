"""Repository paths shared by every subcommand: repo root, log/, caches and state files, and LOCAL DATA.

Two kinds of path, kept apart on purpose (docs/LIT-SEARCH.md "Worktrees"):
  tracked / per-checkout   ROOT, LOG, TOOLS ... : files git tracks (log/backlog.json, docs, tests) and per-checkout state (job
                           pids, locks, watcher state). In a worktree these are the worktree's own, so edits stay in its branch.
  local data               the REGISTRY below: gitignored indexes, caches, the config and the library texts. A git worktree has
                           none of them, so they resolve through data_root(): $PRINCIPIA_DATA_ROOT, else the main checkout (found
                           via `git rev-parse --git-common-dir`), else this checkout. data_path(name) is the one way to find them;
                           the registry's env var (PRINCIPIA_UNIFIED_DB, ...) still overrides. A missing file is reported once.
"""
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLS = ROOT / "tools"
LOG = ROOT / "log"
NOTES_MD = ROOT / "NOTES.md"

# caches (gitignored). FEED_CACHE / TRACKER_CACHE stay per-checkout (rewritten on every poll); the rest is local data
# (see the registry): these constants are the default location, data_path("...") also honours the env override.
FEED_CACHE = LOG / "feed_cache.json"
TRACKER_CACHE = LOG / "tracker_cache.json"

# watcher state and logs
WATCH_STATE = LOG / "watch_state.json"
CHAT_DIGEST = LOG / "chat_digest.log"
PARTS_STATE = LOG / "parts_state.json"
PARTS_CHANGES = LOG / "parts_changes.log"
SKIP_PARTS = LOG / "skip_parts.txt"
SKIP_RULES = LOG / "skip_rules.json"  # local rules: extend the tracked default, same name overrides
SKIP_RULES_DEFAULT = ROOT / "principia" / "data" / "skip_rules.default.json"
ACTIVE = LOG / "active.md"
WATCH_JSON = LOG / "watch.json"
LINES_JSON = LOG / "lines.json"
BACKLOG_JSON = LOG / "backlog.json"
WORKERS_JSONL = LOG / "workers.jsonl"
DIGEST_MD = LOG / "digest.md"



# ---------------------------------------------------------------- local data
_CACHE = {}


def main_checkout():
    """Root of the main checkout when this is a linked git worktree, else None. Cached."""
    if "main" not in _CACHE:
        r = None
        try:
            out = subprocess.run(["git", "rev-parse", "--git-common-dir"], cwd=ROOT, capture_output=True, text=True,
                                 timeout=10).stdout.strip()
            if out:
                c = (ROOT / out).resolve()
                if c.name == ".git" and c.parent != ROOT.resolve():
                    r = c.parent
        except (OSError, subprocess.SubprocessError):
            pass
        _CACHE["main"] = r
    return _CACHE["main"]


def data_root():
    """Where local data lives: $PRINCIPIA_DATA_ROOT, else the main checkout (in a worktree), else this checkout."""
    from principia import flags
    e = flags.get("PRINCIPIA_DATA_ROOT")
    if e:
        return pathlib.Path(e).expanduser()
    return main_checkout() or ROOT


# name -> (path under the data root, env override flag or None, mode, what)
#   mode "data"    always from the data root (a worktree has none of it)
#   mode "sparse"  this checkout's own file when it has one (git tracks it; a sparse checkout may lack it), else the data root's
#   a leading "?"  optional: absent is normal, so a missing file is not reported
REGISTRY = {
    "unified_db": ("work/corpus/unified.sqlite", "PRINCIPIA_UNIFIED_DB", "data", "unified search index"),
    "web_index": ("work/corpus/web", "PRINCIPIA_WEB_INDEX", "data", "?Farmhand web build for ./p farmhand search (./p farmhand build)"),
    "fts": ("work/corpus/fts.sqlite", "PRINCIPIA_CORPUS_FTS", "data", "?corpus body index (built on first use)"),
    "internal_db": ("work/prior-sweep/internal.sqlite", "PRINCIPIA_INTERNAL_DB", "data", "?old prior engine's notes index"),
    "index": ("work/corpus/INDEX.jsonl", "PRINCIPIA_CORPUS_INDEX", "sparse", "prior-art corpus index"),
    "fringe": ("work/corpus/fringe.jsonl", "PRINCIPIA_CORPUS_FRINGE", "data", "?corpus fringe tier store (the file stays local; its records ship in the snapshot, principia/fringe.py)"),
    "seen": ("work/corpus/seen.jsonl", "PRINCIPIA_SEEN", "data", "?papers seen in live fetches (principia/litsrc/seen.py)"),
    "zenodo_lean": ("work/corpus/zenodo_lean.json", None, "data", "?Lean file/declaration names of Zenodo deposits (principia/zenodo_lean.py)"),
    "lean_attached": ("work/corpus/lean_attached.json", None, "data", "?Lean file/declaration names of GitHub repos and arXiv ancillary files (principia/lean_attached.py)"),
    "viz_ideas": ("work/viz-ideas", None, "sparse", "?local KG ideas-page scripts (untracked; the KG build links Rosetta rows from them)"),
    "cards": ("work/result-cards/cards.jsonl", "PRINCIPIA_CARDS", "sparse", "?result cards"),
    "library": ("work/library", "PRINCIPIA_CORPUS_LIBRARY", "data", "paper library (text.txt files)"),
    "kg_raw": ("work/kg/raw", None, "data", "?KG build snapshots (notes.json meta, parts.json)"),
    "notes_cache": ("log/notes_cache", "PRINCIPIA_NOTES_CACHE", "data", "?fetched Principia notes"),
    "oeis_bulk": ("work/data/oeis", None, "data", "?OEIS bulk files and index (./p seq fetch; CC BY-SA, never exported)"),
    "lit_cache": ("log/lit_cache", "PRINCIPIA_LIT_CACHE", "data", "?lit fetch cache"),
    "lean_cache": ("log/lean_cache", None, "data", "?fetched Lean files"),
    "note_index": ("log/note_index.json", None, "data", "?note id -> spilled page index"),
    "pace": ("log/pace.json", None, "data", "?per-host request slots and backoff, shared by every process (principia/pacer.py)"),
    "usage_log": ("log/usage.jsonl", None, "data", "?pasted plan-usage snapshots (principia/usage.py)"),
    "usage_cache": ("log/usage_cache.json", None, "data", "?per-transcript spend since the last snapshot"),
    "workers_log": ("log/workers.jsonl", None, "data", "?worker cost log (main's copy is the live one)"),
    "agent_names": ("log/agent_names.json", None, "data", "?agent id -> worker label"),
    "config": ("principia.toml", "PRINCIPIA_CONFIG", "data", "account and keys (never printed)"),
}
# Deliberately NOT here (per-checkout state): log/jobs, *.lock, watch/watchd state, inbox cursor, wait files, claims,
# feed_cache.json, tracker_cache.json, logs a command appends to. Tracked files (log/backlog.json, ...) are ROOT/LOG.
_SAID = set()


def data_source(name):
    """-> (path, how): how is "env" (override), "own" (sparse file in this checkout) or "data-root"."""
    from principia import flags
    rel, env, mode, _ = REGISTRY[name]
    if env:
        e = flags.get(env)
        if e:
            return pathlib.Path(e).expanduser(), "env"
    if mode == "sparse" and (ROOT / rel).exists():
        return ROOT / rel, "own"
    return data_root() / rel, "data-root"


def data_path(name, quiet=False):
    """Resolved path of a registered local data file or directory. A missing one is said once on stderr (not for
    optional entries, nor with quiet=True)."""
    p, _how = data_source(name)
    if not quiet and not REGISTRY[name][3].startswith("?") and not p.exists() and (name, str(p)) not in _SAID:
        _SAID.add((name, str(p)))
        print(f"principia: local data '{name}' ({REGISTRY[name][3]}) not found at {p} (data root {data_root()})", file=sys.stderr)
    return p


def _count(name, p):
    import sqlite3
    try:
        if name in ("unified_db", "internal_db", "fts"):
            db = sqlite3.connect(f"file:{p}?mode=ro", uri=True)
            try:
                t = "records" if name == "unified_db" else "notes" if name == "internal_db" else None
                if t is None:
                    t = db.execute("SELECT name FROM sqlite_master WHERE type='table' ORDER BY rowid LIMIT 1").fetchone()[0]
                return db.execute(f'SELECT count(*) FROM "{t}"').fetchone()[0]
            finally:
                db.close()
        if name in ("index", "cards"):
            with open(p, "rb") as f:
                return sum(1 for _ in f)
        if name == "notes_cache":
            return len(list(p.glob("*.md")))
        if name == "library":
            return sum(1 for d in os.scandir(p) if (pathlib.Path(d.path) / "text.txt").is_file())
        if name in ("lit_cache", "lean_cache"):
            return sum(1 for _ in os.scandir(p))
    except Exception:  # noqa: BLE001 - a fingerprint must never fail a run
        return None
    return None


def data_fingerprint():
    """One row per registered data path: what a run would read, so two runs can be compared.
    -> [dict(name, path, how, exists, size, mtime, records, same_as_main)] (the config's contents are never read)."""
    out = []
    main = main_checkout() or ROOT
    for name, (rel, _env, _mode, what) in REGISTRY.items():
        p, how = data_source(name)
        ex = p.exists()
        st = p.stat() if ex else None
        mainp = main / rel
        same = None if not mainp.exists() else (ex and p.resolve() == mainp.resolve())
        if _mode == "sparse" and how == "own":  # git tracks it: this branch's copy is meant to be its own
            same = None
        out.append(dict(name=name, path=str(p), how=how, exists=ex, size=(st.st_size if st and p.is_file() else None),
                        mtime=(int(st.st_mtime) if st else None), records=(_count(name, p) if ex and name != "config" else None),
                        same_as_main=same))
    return out


def _git(*args, cwd=None):
    try:
        return subprocess.run(["git", *args], cwd=cwd or ROOT, capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.SubprocessError):
        return None


def pin_to_main():
    """For comparisons with main (tools/lit_eval.py). A worktree reads its own checked-out copy of the tracked data files
    ("sparse" file entries: the corpus index, result cards), but main's working copy is often ahead of it (the nightly
    refresh writes there before anyone commits), so ranks differ from main's for no reason of the branch's (#530).
    For each such file that differs from main's: if this branch never touched it, point its env override at main's copy
    (inherited by subprocesses); else keep the branch's and say so. -> messages, empty when nothing differs."""
    from principia import flags
    main = main_checkout()
    if main is None:
        return []
    out = []
    for name, (rel, env, mode, _) in REGISTRY.items():
        own, theirs = ROOT / rel, main / rel
        if mode != "sparse" or not env or flags.get(env) or not own.is_file() or not theirs.is_file():
            continue
        if own.read_bytes() == theirs.read_bytes():
            continue
        lst = _git("worktree", "list", "--porcelain")  # the first block is the main checkout
        head = next((ln.split()[1] for ln in (lst.stdout if lst else "").splitlines() if ln.startswith("HEAD ")), None)
        base = _git("merge-base", "HEAD", head) if head else None
        diff = _git("diff", "--quiet", base.stdout.strip(), "--", rel) if base and base.returncode == 0 else None
        if diff is not None and diff.returncode == 0:
            os.environ[env] = str(theirs)
            out.append(f"{name}: using main's copy of {rel} (this branch did not change it and main's differs)")
        else:
            out.append(f"WARNING {name}: this branch's {rel} differs from main's; ranks are NOT comparable with main's")
    return out


def under_shared_data(path):
    """True when `path` is inside the shared data root of a worktree (a read-only place for a worktree: never rebuild it)."""
    d = data_root()
    if d.resolve() == ROOT.resolve():
        return False
    try:
        pathlib.Path(path).resolve().relative_to(d.resolve())
        return True
    except ValueError:
        return False


def write_json(path, obj):
    """Write JSON atomically (tmp + rename): a watcher killed mid-write (watchall terminates the other child on
    every wake) must not leave a truncated state file, which reads back as "first run" and skips messages."""
    import json
    tmp = f"{path}.tmp-{os.getpid()}"
    with open(tmp, "w") as f:
        json.dump(obj, f)
    os.replace(tmp, str(path))


def sessions():
    """Claude Code transcripts of this project (begin/finish/logrun, pj find); from principia.toml."""
    from principia import config
    return config.get().sessions_dir

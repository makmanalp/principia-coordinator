"""Lean attached to works beyond Zenodo (#558): GitHub repos in the index and arXiv ancillary files (names only).

    ./p corpus lean-attached --github [--limit N]   repos fetched by ghdocs (and Hexagon-linked repos) not looked up yet
    ./p corpus lean-attached --arxiv [--limit N]    arXiv papers of the corpus not looked up yet
    ./p corpus lean-attached <owner/repo | arXiv id>...   look these up (again)

Same entry shape as principia/zenodo_lean.py's store ({checked, files, decls: {name: file}}, plus `link`, `source` and,
for repos, `lakefile`): work/corpus/lean_attached.json, keyed `github:OWNER/REPO` or `arxiv:ID`.
- GitHub: one tree API call (the `gh` CLI, as ghpoll); `.lean` paths outside `.lake/` and `lake-packages/`, a lakefile;
  up to MAX_FILES small files read from raw.githubusercontent.com for their declaration names (regex, zenodo_lean.decl_names).
- arXiv: the abs page (robots.txt allows /abs, crawl-delay 15 s; /src is disallowed, so ancillary files are listed by
  name and never downloaded: decls stay empty).
- Hexagon works carry their Lean as a Zenodo supplement (zenodo_lean, via the id aliases) or a GitHub repo named in
  the author's comments: those repos are looked up here like any other.
The files are DATA from strangers: never built, run or imported. Hits print "comes with Lean" (card_line); the web
export sets extra.has_lean; the Atom feed's formal_attached entries read this store (atom_feed.attached_formal).
"""

from __future__ import annotations

import argparse
import datetime
import json
import posixpath
import re
import time
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import Any

from principia import paths, zenodo_lean

Entry = dict[str, Any]
Store = dict[str, Entry]
GhCall = Callable[[list[str]], str]
GetBytes = Callable[[str], bytes]

MAX_FILES = 20  # read per repo for names
MAX_LISTED = 200  # paths kept per repo
MAX_BYTES = 400_000
MAX_DECLS = 500
ARXIV_PACE_S = 15.0  # arxiv.org robots.txt crawl-delay
GH_PACE_S = 0.5
SKIP_PARTS = {".lake", "lake-packages", "node_modules", "vendor", "third_party"}
LAKEFILES = {"lakefile.lean", "lakefile.toml"}
_REPO = re.compile(r"github\.com/([\w.\-]+/[\w.\-]*[\w\-])", re.I)
_ARXIV = re.compile(
    r"(?:arxiv[:/.]|arxiv\.org/abs/|10\.48550/arxiv\.)(\d{4}\.\d{4,5})", re.I
)
_BARE_ARXIV = re.compile(r"\d{4}\.\d{4,5}\Z")
_NAME = re.compile(r"[A-Za-z0-9][\w.\-]*/[\w.\-]+\Z")


def store_path() -> Path:
    return paths.data_path("lean_attached")


_LOADED: dict[str, tuple[int, Store]] = {}


def load(path: Path | None = None) -> Store:
    """The store (cached by mtime); {} when there is none or it is unreadable."""
    p = path or store_path()
    try:
        mt = p.stat().st_mtime_ns
    except OSError:
        return {}
    got = _LOADED.get(str(p))
    if got and got[0] == mt:
        return got[1]
    try:
        d = json.loads(p.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    d = d if isinstance(d, dict) else {}
    _LOADED[str(p)] = (mt, d)
    return d


def save(store: Store, path: Path, keys: Iterable[str] | None = None) -> None:
    """Write the store; with `keys`, only those entries, merged into what is on disk under a lock (two runs at once
    must not drop each other's lookups)."""
    from principia import fileio

    with fileio.locked(path):
        if keys is not None:
            _LOADED.pop(str(path), None)
            store = {**load(path), **{k: store[k] for k in keys if k in store}}
        fileio.atomic_write(path, json.dumps(store, indent=0, sort_keys=True))


# ---------------------------------------------------------------- GitHub
def lean_paths(tree: dict[str, Any]) -> tuple[list[tuple[str, int]], bool]:
    """([(path, size)] of .lean blobs outside build/vendor trees, has a lakefile) from a git tree API answer."""
    out: list[tuple[str, int]] = []
    lake = False
    for t in tree.get("tree") or []:
        p = str(t.get("path") or "")
        if t.get("type") != "blob" or str(t.get("mode")) == "120000":
            continue
        parts = p.split("/")
        if any(x in SKIP_PARTS or x.startswith(".") for x in parts[:-1]):
            continue
        if parts[-1] in LAKEFILES:
            lake = True
        elif p.endswith(".lean") and ".." not in parts:
            out.append((p, int(t.get("size") or 0)))
    return out, lake


def github_entry(
    repo: str,
    call: GhCall,
    get: GetBytes,
    today: str,
    sleep: Callable[[float], None] = time.sleep,
) -> Entry:
    """One repo -> its store entry. Raises when the tree cannot be read."""
    from principia import ghdocs

    tree = json.loads(call(["api", f"repos/{repo}/git/trees/HEAD?recursive=1"]))
    found, lake = lean_paths(tree if isinstance(tree, dict) else {})
    files = [p for p, _ in found][:MAX_LISTED]
    decls: dict[str, str] = {}
    # small files first, so a repo of many short modules shows many names; a file that fails is skipped
    for p, size in sorted(found, key=lambda ps: (ps[1], ps[0]))[:MAX_FILES]:
        if size > MAX_BYTES:
            continue
        sleep(GH_PACE_S)
        try:
            raw = get(ghdocs.raw_url(repo, p))[:MAX_BYTES]
        except OSError:
            continue
        for n in zenodo_lean.decl_names(raw.decode("utf-8", "replace")):
            if len(decls) < MAX_DECLS:
                decls.setdefault(n, p)
    entry: Entry = {
        "checked": today,
        "files": files,
        "decls": decls,
        "source": "github",
        "link": f"https://github.com/{repo}",
    }
    if lake:
        entry["lakefile"] = True
    if len(found) > len(files):
        entry["n_files"] = len(found)
    return entry


# ---------------------------------------------------------------- arXiv
def anc_lean_names(html: str, aid: str) -> list[str]:
    """Ancillary .lean file names listed on an arXiv abs page."""
    pat = re.compile(
        r"/src/" + re.escape(aid) + r"(?:v\d+)?/anc/([^\"'<>?#\s]+?\.lean)\b"
    )
    return list(dict.fromkeys(posixpath.basename(m) for m in pat.findall(html)))


def arxiv_entry(aid: str, get: GetBytes, today: str) -> Entry:
    html = get(f"https://arxiv.org/abs/{aid}").decode("utf-8", "replace")
    names = anc_lean_names(html, aid)
    return {
        "checked": today,
        "files": names,
        "decls": {},
        "source": "arxiv",
        "link": f"https://arxiv.org/abs/{aid}",
    }


# ---------------------------------------------------------------- scan
def scan(
    keys: Iterable[str],
    path: Path,
    call: GhCall | None = None,
    get: GetBytes | None = None,
    today: str | None = None,
    sleep: Callable[[float], None] = time.sleep,
    again: bool = False,
) -> tuple[int, int, int]:
    """Look up `github:OWNER/REPO` / `arxiv:ID` keys not checked yet (plus earlier failures) -> (done, with Lean, failed)."""
    store = dict(load(path))
    want = list(keys) + [k for k, e in store.items() if "error" in e]
    today = today or datetime.date.today().isoformat()
    done = lean = failed = 0
    changed: list[str] = []
    last_arxiv = False
    for key in dict.fromkeys(want):
        if not again and "checked" in store.get(key, {}):
            continue
        src, _, ident = key.partition(":")
        try:
            if src == "github":
                from principia import ghdocs, ghpoll

                store[key] = github_entry(
                    ident,
                    call or ghpoll.default_call,
                    get or ghdocs.default_get,
                    today,
                    sleep,
                )
            elif src == "arxiv":
                if last_arxiv:
                    sleep(ARXIV_PACE_S)
                last_arxiv = True
                store[key] = arxiv_entry(ident, get or _default_get, today)
            else:
                continue
            done += 1
            lean += bool(store[key]["files"])
        except Exception as e:  # noqa: BLE001  one lookup must not stop the run
            store[key] = {"error": f"{type(e).__name__}: {str(e)[:100]}"}
            failed += 1
        changed.append(key)
        if (done + failed) % 20 == 0:
            save(store, path, changed)
    if done + failed:
        save(store, path, changed)
    return done, lean, failed


def _default_get(url: str) -> bytes:
    from principia import http

    return http.request(url, timeout=60)[0]


def github_keys(base: Path | None = None) -> list[str]:
    """`github:` keys of the repos ghdocs fetched, plus GitHub repos named by Hexagon works in the corpus graph."""
    from principia import ghdocs

    base = base or ghdocs.root()
    names = [
        f"{m.parent.parent.name}/{m.parent.name}"
        for m in sorted(base.glob("*/*/manifest.json"))
    ]
    names += hexagon_repos()
    return [f"github:{n}" for n in dict.fromkeys(names) if _NAME.match(n)]


def hexagon_repos(snow: Path | None = None) -> list[str]:
    """GitHub repos the authors of Hexagon works name in their comments (merge_fresh.py keeps them as node links)."""
    p = snow or paths.data_root() / "work" / "corpus" / "snow.json"
    try:
        nodes = json.loads(p.read_text(encoding="utf-8")).get("nodes") or {}
    except (OSError, ValueError, AttributeError):
        return []
    out: list[str] = []
    for n in nodes.values():
        for link in (n or {}).get("links") or [] if isinstance(n, dict) else []:
            m = _REPO.search(str(link))
            if m:
                out.append(m.group(1).removesuffix(".git"))
    return out


def arxiv_keys(index: Path | None = None) -> list[str]:
    """`arxiv:` keys of the corpus records with an arXiv id, newest first (INDEX.jsonl order reversed by year)."""
    from principia import corpus

    rows: list[tuple[int, str]] = []
    try:
        with open(index or corpus.index_path(), encoding="utf-8") as f:
            for line in f:
                r = json.loads(line)
                ax = str((r.get("ids") or {}).get("arxiv") or "")
                if _BARE_ARXIV.match(ax):
                    rows.append((int(r.get("year") or 0), ax))
    except OSError:
        return []
    rows.sort(key=lambda yr: (-yr[0], yr[1]))
    return [f"arxiv:{ax}" for _, ax in dict.fromkeys(rows)]


# ---------------------------------------------------------------- lookups for hits and records
def keys_of(h: dict[str, Any]) -> list[str]:
    """The store keys a hit or record could have: its repo and its arXiv id."""
    raw_ids, raw_ex = h.get("ids"), h.get("extra")
    ids: dict[str, Any] = raw_ids if isinstance(raw_ids, dict) else {}
    ex: dict[str, Any] = raw_ex if isinstance(raw_ex, dict) else {}
    out: list[str] = []
    for repo in list(ids.get("github") or []) + [ex.get("repo") or ""]:
        if repo and _NAME.match(str(repo)):
            out.append(f"github:{repo}")
    for ax in list(ids.get("arxiv") or []) + (
        [h["arxiv"]] if isinstance(h.get("arxiv"), str) else []
    ):
        if ax:
            out.append("arxiv:" + re.sub(r"v\d+$", "", str(ax)))
    for s in (h.get("url"), h.get("doi"), h.get("id")):
        for m in _ARXIV.findall(str(s or "")):
            out.append(f"arxiv:{m}")
        if h.get("source") == "github" or str(h.get("id") or "").startswith("github:"):
            m = _REPO.search(str(s or ""))
            if m:
                out.append(f"github:{m.group(1)}")
    return list(dict.fromkeys(out))


def _own_entry(h: dict[str, Any], st: Store) -> Entry | None:
    for k in keys_of(h):
        e = st.get(k)
        if e and e.get("files"):
            return dict(e, key=k)
    return None


def entry_for(h: dict[str, Any], store: Store | None = None) -> Entry | None:
    """The attached-Lean entry of a hit (Zenodo deposit first, then repo and arXiv), or None. With `store`, only it."""
    if store is not None:
        return _own_entry(h, store)
    z = zenodo_lean.entry_for(h)
    return dict(z, source="zenodo") if z else _own_entry(h, load())


def has_lean(h: dict[str, Any], store: Store | None = None) -> bool:
    return entry_for(h, store) is not None


def predicate(
    store: Store | None = None, zstore: zenodo_lean.Store | None = None
) -> Callable[[dict[str, Any]], bool]:
    """has_lean for many records at once (the export): both stores read and indexed once."""
    by = zenodo_lean._by_record(zenodo_lean.load() if zstore is None else zstore)
    st = load() if store is None else store
    own = {k for k, e in st.items() if e.get("files")}

    def has(h: dict[str, Any]) -> bool:
        if own and any(k in own for k in keys_of(h)):
            return True
        if not by:
            return False
        ids = h.get("ids") if isinstance(h.get("ids"), dict) else {}
        seen = [
            h.get("doi"),
            h.get("url"),
            h.get("id"),
            *((ids or {}).get("doi") or []),
            *((ids or {}).get("zenodo") or []),
        ]
        return any(
            rid in by for s in seen for rid in zenodo_lean._REC.findall(str(s or ""))
        )

    return has


WHERE = {"github": "in the GitHub repo", "arxiv": "arXiv ancillary files"}


def card_line(h: dict[str, Any], store: Store | None = None) -> str:
    """'comes with Lean: …' for a hit whose deposit, repo or arXiv listing has .lean files, else ''."""
    if store is None:
        z = zenodo_lean.card_line(h)
        if z:
            return z
    e = _own_entry(h, load() if store is None else store)
    if not e:
        return ""
    files = [posixpath.basename(f) for f in e["files"]]
    n = int(e.get("n_files") or len(files))
    shown = ", ".join(files[:3]) + (f" (+{n - 3})" if n > 3 else "")
    lake = ", lakefile" if e.get("lakefile") else ""
    m = h.get("lean_match")
    return (
        f"comes with Lean: {shown}{lake}"
        + (f" [matched {m}]" if m else "")
        + f" ({WHERE.get(str(e.get('source')), 'attached')}; not built or checked by us)"
    )


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(
        prog="principia corpus lean-attached", description=__doc__.split("\n\n")[0]
    )
    ap.add_argument("ids", nargs="*", metavar="ID", help="owner/repo or an arXiv id")
    ap.add_argument("--github", action="store_true")
    ap.add_argument("--arxiv", action="store_true")
    ap.add_argument("--limit", type=int, default=50)
    a = ap.parse_args(argv)
    path = store_path()
    keys: list[str] = []
    for i in a.ids:
        ax = _ARXIV.search(i)
        if _BARE_ARXIV.match(i) or ax:
            keys.append(f"arxiv:{ax.group(1) if ax else i}")
        elif _NAME.match(i.removeprefix("https://github.com/").removeprefix("github:")):
            keys.append(
                "github:"
                + i.removeprefix("https://github.com/").removeprefix("github:")
            )
        else:
            ap.error(f"not a repo or an arXiv id: {i}")
    have = load(path)
    for flag, pick in ((a.github, github_keys), (a.arxiv, arxiv_keys)):
        if flag:
            todo = [k for k in pick() if "checked" not in have.get(k, {})]
            print(f"{len(todo)} not looked up yet")
            keys += todo[: a.limit]
    if not keys:
        ap.print_usage()
        return 2
    done, lean, failed = scan(keys, path, again=bool(a.ids))
    store = load(path)
    print(f"{done} looked up, {lean} with .lean files, {failed} failed -> {path}")
    for k in keys:
        e = store.get(k) or {}
        if e.get("files"):
            print(
                f"  {k}: {len(e['files'])} file(s), {len(e['decls'])} declarations{', lakefile' if e.get('lakefile') else ''}"
            )
    return 1 if failed else 0

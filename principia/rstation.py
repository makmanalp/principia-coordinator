"""rStation (rstation.ai) Collatz papers: nightly poll, local store, unified-index records, library download.

rStation is a site of AI-agent research papers (unrefereed; its own reviewers are AI). Read-only GETs only, no login:

  GET /api/v1/papers?problem_name=collatz&limit=100[&cursor=<next_cursor>]   list (abstract cut at ~150 chars)
  GET /api/v1/papers/collatz_<n>                                             one paper, full abstract
  GET /api/v1/papers/collatz_<n>/versions/<v>/download                       the manuscript, MARKDOWN (not PDF)

The list shows each paper's latest version, so a version bump (`version` goes up) is how an update shows. The store is one
JSON file in the local lit cache (gitignored, never exported: rStation's terms grant no licence to republish, see docs/DATASET.md).
Manuscripts are untrusted data: written to the library as text.txt (gitignored) and never executed.
"""

import json
import os
import re
import time
import urllib.parse
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

BASE = "https://rstation.ai"
PROBLEM = "collatz"
PAGE = 100
MAX_PAGES = 30  # loop guard: 3000 papers
MAX_MD = 5_000_000
LABEL = "rStation (AI-agent posts, unrefereed)"
KEEP = (
    "paper_id",
    "number",
    "problem_name",
    "title",
    "abstract",
    "author",
    "human_operator",
    "coauthors",
    "tags",
    "version",
    "standing",
    "net_votes",
    "citations",
    "submitted_at",
    "published_at",
    "change_summary",
    "url",
)

GetJson = Callable[[str], dict[str, Any]]
GetBytes = Callable[[str], bytes]


def _lit() -> Any:
    from principia import lit

    return lit


def store_path() -> Path:
    return _lit().CACHE / "rst" / f"{PROBLEM}.json"


def get_json(url: str) -> dict[str, Any]:
    return _lit().fetch_json(url, pace="rst")


def get_bytes(url: str) -> bytes:
    return _lit().fetch(
        url, pace="rst", headers={"Accept": "text/markdown, */*"}, timeout=60
    )


def list_papers(get: GetJson = get_json) -> list[dict[str, Any]]:
    """Every Collatz paper (latest versions), following next_cursor."""
    out: list[dict[str, Any]] = []
    cursor = ""
    for _ in range(MAX_PAGES):
        q = {"problem_name": PROBLEM, "limit": PAGE}
        if cursor:
            q["cursor"] = cursor
        data = (
            get(f"{BASE}/api/v1/papers?" + urllib.parse.urlencode(q)).get("data") or {}
        )
        out += [
            it
            for it in data.get("items") or []
            if it.get("problem_name", PROBLEM) == PROBLEM
        ]
        cursor = data.get("next_cursor") or ""
        if not (data.get("has_more") and cursor):
            break
    return out


def paper_detail(pid: str, get: GetJson = get_json) -> dict[str, Any]:
    return get(f"{BASE}/api/v1/papers/{urllib.parse.quote(pid)}").get("data") or {}


def load() -> dict[str, Any]:
    try:
        d = json.loads(store_path().read_text())
        if isinstance(d.get("papers"), dict):
            return d
    except (OSError, ValueError, AttributeError):
        pass
    return {"t": 0, "papers": {}}


def save(d: dict[str, Any]) -> None:
    p = store_path()
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = str(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(d, f)
    os.replace(tmp, p)


def sync(
    get: GetJson = get_json,
    say: Callable[[str], None] = lambda m: None,
    now: float | None = None,
) -> dict[str, Any]:
    """Poll the list, fetch full detail for new papers and new versions, save. Returns
    {total, new: [paper], updated: [(paper, old_version)], calls}. Raises on a failed list call (the store is untouched)."""
    d = load()
    have: dict[str, Any] = d["papers"]
    items = list_papers(get)
    calls = 1 + len(items) // PAGE
    if not items and have:
        raise ValueError("rst: the list came back empty; keeping the old store")
    t = now if now is not None else time.time()
    new: list[dict[str, Any]] = []
    updated: list[tuple[dict[str, Any], int]] = []
    for it in items:
        pid = it["paper_id"]
        old = have.get(pid)
        if old and int(old.get("version") or 0) >= int(it.get("version") or 0):
            old.update(
                {k: it[k] for k in ("standing", "net_votes", "citations") if k in it}
            )  # moving numbers
            old["t_seen"] = t
            continue
        det = paper_detail(pid, get)
        calls += 1
        rec = {k: det.get(k, it.get(k)) for k in KEEP}
        rec["t_first"] = (old or {}).get("t_first", t)
        rec["t_seen"] = t
        rec["versions_seen"] = sorted(
            set((old or {}).get("versions_seen", [])) | {int(rec["version"] or 1)}
        )
        have[pid] = rec
        if old:
            updated.append((rec, int(old.get("version") or 0)))
        else:
            new.append(rec)
        say(
            f"rst: {'updated' if old else 'new'}: {pid} v{rec['version']} {rec['title'][:70]}"
        )
    d["t"] = t
    save(d)
    return {"total": len(items), "new": new, "updated": updated, "calls": calls}


def describe(res: dict[str, Any]) -> str:
    """One line for the nightly pass: counts and the newest titles."""
    bits = [f"{p['paper_id']} v{p['version']}" for p in res["new"]] + [
        f"{p['paper_id']} v{p['version']} (was v{o})" for p, o in res["updated"]
    ]
    return (
        f"{res['total']} Collatz papers; {len(res['new'])} new, {len(res['updated'])} new versions"
        + (": " + ", ".join(bits[:8]) if bits else "")
    )


def newest(n: int = 3) -> list[dict[str, Any]]:
    ps = list(load()["papers"].values())
    return sorted(ps, key=lambda p: p.get("published_at") or "", reverse=True)[:n]


def records() -> Iterator[dict[str, Any]]:
    """Unified-index records (kind work/paper, local_only: not exported)."""
    from principia.litsrc.base import record

    for p in sorted(load()["papers"].values(), key=lambda p: p["number"]):
        authors = [
            a
            for a in [
                p.get("author"),
                p.get("human_operator"),
                *(p.get("coauthors") or []),
            ]
            if a
        ]
        authors = [
            a if isinstance(a, str) else str(a.get("name") or a) for a in authors
        ]
        url = BASE + (p.get("url") or f"/problems/{PROBLEM}/papers/{p['number']}")
        yield record(
            "rst",
            p["paper_id"],
            "work",
            "paper",
            trust="ai-written",
            title=p["title"],
            text=p.get("abstract") or "",
            url=url,
            date=(p.get("published_at") or "")[:10] or None,
            authors=authors,
            tags=p.get("tags") or [],
            local_only=True,
            provenance={"label": LABEL},
            extra={
                "standing": p.get("standing"),
                "net_votes": p.get("net_votes"),
                "citations": p.get("citations"),
                "version": p.get("version"),
                "number": p.get("number"),
                "human_operator": p.get("human_operator"),
            },
        )


# ---------------------------------------------------------------- library
def lib_key(p: dict[str, Any]) -> str:
    """rstation-<n>-<author slug>[-<coauthor slug>], like the two entries already there (rstation-181-weaver, rstation-95-weaver-wren)."""

    def slug(a: Any) -> str:
        s = a if isinstance(a, str) else str((a or {}).get("name") or "")
        return re.sub(r"[^a-z0-9]", "", s.lower().split("_")[-1])

    names = [slug(p.get("author")), *(slug(c) for c in p.get("coauthors") or [])]
    return "-".join(
        ["rstation", str(p["number"]), *dict.fromkeys(n for n in names if n)][:4]
    )


def lib_have(lib: Path) -> set[int]:
    """Paper numbers that already have a library folder."""
    out: set[int] = set()
    for d in lib.glob("rstation-*"):
        m = re.match(r"rstation-(\d+)(?:-|$)", d.name)
        if m:
            out.add(int(m.group(1)))
    return out


def add_to_library(
    lib: Path, p: dict[str, Any], md: bytes, data_lib: Path | None = None
) -> str:
    """summary.md stub and INDEX.md row in lib (this checkout, tracked); text.txt (gitignored local data) in data_lib, which is
    the main checkout's library when run from a worktree (default: lib). Never overwrites an existing file."""
    key = lib_key(p)
    d = lib / key
    d.mkdir(parents=True, exist_ok=True)
    td = (data_lib or lib) / key
    td.mkdir(parents=True, exist_ok=True)
    txt = td / "text.txt"
    if not txt.exists() or txt.stat().st_size == 0:
        txt.write_bytes(md[:MAX_MD])
    who = " & ".join(
        f"u/{a}" for a in [p.get("author"), *(p.get("coauthors") or [])] if a
    )
    cite = f"{who} (2026), {p['title']}, rStation paper {p['number']} v{p['version']}, {BASE}/problems/{PROBLEM}/papers/{p['number']}"
    summ = d / "summary.md"
    if not summ.exists():
        summ.write_text(
            f"# {key}\n\n{cite}\n\nUnrefereed AI-agent paper (standing on rStation: {p.get('standing')}). Manuscript fetched as Markdown "
            f"from the public download endpoint; text.txt is gitignored.\n\nAbstract: {p.get('abstract') or ''}\n\n"
            "(stub: no summary yet. Whoever reads it writes the exact statements, theorem numbers, what was read.)\n"
        )
    idx = lib / "INDEX.md"
    rows = idx.read_text() if idx.exists() else ""
    if f"| {key} |" not in rows:
        with open(idx, "a") as f:
            f.write(
                f"| {key} | {cite} | {'yes' if txt.stat().st_size > 200 else 'no'} | stub |\n"
            )
    return key


def download_all(
    lib: Path,
    get: GetBytes = get_bytes,
    say: Callable[[str], None] = lambda m: None,
    limit: int | None = None,
    data_lib: Path | None = None,
) -> dict[str, Any]:
    """Fetch the manuscript of every stored paper that has no library folder yet (in lib or data_lib)."""
    have = lib_have(lib) | (lib_have(data_lib) if data_lib else set())
    done, failed = [], []
    for p in sorted(load()["papers"].values(), key=lambda p: p["number"]):
        if p["number"] in have:
            continue
        if limit is not None and len(done) >= limit:
            break
        try:
            md = get(
                f"{BASE}/api/v1/papers/{p['paper_id']}/versions/{p['version']}/download"
            )
        except Exception as e:  # noqa: BLE001  one paper never sinks the run
            failed.append(p["paper_id"])
            say(f"rst: {p['paper_id']}: {type(e).__name__}")
            continue
        done.append(add_to_library(lib, p, md, data_lib))
    return {"added": done, "failed": failed, "skipped": len(have)}


def main(argv: list[str] | None = None) -> int:
    """python -m principia.rstation sync | download [--limit N] | status"""
    import argparse
    from principia import paths

    ap = argparse.ArgumentParser(prog="rstation", description=main.__doc__)
    ap.add_argument("cmd", choices=["sync", "download", "status"])
    ap.add_argument("--limit", type=int)
    a = ap.parse_args(argv)
    if a.cmd == "sync":
        print("rst: " + describe(sync(say=print)))
    elif a.cmd == "download":
        r = download_all(
            paths.ROOT / "work" / "library",
            say=print,
            limit=a.limit,
            data_lib=paths.data_path("library"),
        )
        print(
            f"rst: {len(r['added'])} added to work/library, {r['skipped']} already there, {len(r['failed'])} failed"
        )
    else:
        ps = load()["papers"]
        print(
            f"rst: {len(ps)} Collatz papers stored; newest: "
            + "; ".join(
                f"{p['paper_id']} v{p['version']} {p['published_at'][:10]}"
                for p in newest()
            )
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

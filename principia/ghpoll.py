"""Nightly GitHub poll (#370): new or updated repos about Collatz / 3x+1 / Syracuse, ranked, metadata only.

Repos are DATA: we never clone, build or run anything. Per repo we read the repository record, the file tree
(count of .lean files, capped) and the README (length, DOI / arXiv links) through the authenticated `gh` CLI, inside
the shared GitHub budget (`principia.lit.gh_call`). A seen list (<lit cache>/ghpoll/seen.json, gitignored) makes later
runs report only repos that are new or whose `pushed_at` changed. Candidates are not added to the search index.

    ./p lit ghpoll [--since YYYY-MM-DD] [--limit N] [--json] [--all] [--no-record]
"""

import argparse
import base64
import datetime
import json
import math
import re
import sys
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

TERMS = ("collatz", '"3x+1"', "syracuse")
LEAN_CAP = 200  # .lean files counted per repo at most
DEFAULT_LIMIT = 30  # repos looked at per run
PER_PAGE = 30
DOI_RE = re.compile(r"\b10\.\d{4,9}/[^\s\"'`<>\]}*]+", re.I)
ARXIV_RE = re.compile(
    r"arxiv(?:\.org/(?:abs|pdf)/|:\s*)(\d{4}\.\d{4,5}|[a-z\-]+(?:\.[A-Z]{2})?/\d{7})",
    re.I,
)

GhCall = Callable[[list[str]], str]
Repo = dict[str, Any]


def _lit() -> Any:
    from principia import lit

    return lit


def state_dir() -> Path:
    return _lit().CACHE / "ghpoll"


def load_state(d: Path) -> dict[str, Any]:
    try:
        st = json.loads((d / "seen.json").read_text())
        if isinstance(st, dict):
            st.setdefault("repos", {})
            return st
    except (OSError, ValueError):
        pass
    return {"repos": {}}


def save_state(d: Path, st: dict[str, Any]) -> None:
    d.mkdir(parents=True, exist_ok=True)
    tmp = d / "seen.json.tmp"
    tmp.write_text(json.dumps(st, indent=1, sort_keys=True))
    tmp.replace(d / "seen.json")


def default_since(st: dict[str, Any], today: datetime.date) -> str:
    """Last run minus a day of overlap (the seen list removes repeats); 30 days back the first time."""
    last = st.get("last_run")
    if isinstance(last, str):
        try:
            return (
                datetime.date.fromisoformat(last) - datetime.timedelta(days=1)
            ).isoformat()
        except ValueError:
            pass
    return (today - datetime.timedelta(days=30)).isoformat()


def _tidy_doi(d: str) -> str:
    """Trim README markup off a DOI: trailing punctuation, badge extensions, an unclosed '(' or ')'."""
    d = d.rstrip(".,;:")
    while d.endswith(")") and d.count(")") > d.count("("):
        d = d[:-1]
    if d.count("(") > d.count(")"):
        d = d[: d.rindex("(")]
    for ext in (".svg", ".png"):
        d = d.removesuffix(ext)
    return d.rstrip(".,;:").lower()


def paper_links(text: str) -> list[str]:
    """DOIs and arXiv ids in a README, deduplicated, in order of appearance."""
    out: list[str] = []
    for m in DOI_RE.finditer(text):
        v = "doi:" + _tidy_doi(m.group(0))
        if v not in out:
            out.append(v)
    for m in ARXIV_RE.finditer(text):
        v = "arxiv:" + m.group(1)
        if v not in out:
            out.append(v)
    return out


def count_lean(tree: dict[str, Any], cap: int = LEAN_CAP) -> tuple[int, bool]:
    """(.lean files, capped-or-truncated) from a git tree API answer."""
    n = sum(
        1
        for t in tree.get("tree") or []
        if isinstance(t, dict)
        and t.get("type") == "blob"
        and str(t.get("path", "")).endswith(".lean")
    )
    return min(n, cap), n >= cap or bool(tree.get("truncated"))


def score(r: Repo) -> float:
    """Noise ranking: Lean files dominate, then paper links, a real README, stars, and a Lean code-search hit."""
    s = 2.0 * min(r.get("lean_files", 0), 20)
    s += 8.0 * min(len(r.get("papers", [])), 3)
    s += min(r.get("readme_len", 0), 5000) / 500.0
    s += min(3.0 * math.log2(1 + max(r.get("stars", 0), 0)), 15.0)
    if "code:lean" in r.get("found_by", []):
        s += 10.0
    if re.search(
        r"collatz|3x\s*\+\s*1|syracuse",
        r.get("full_name", "") + " " + r.get("description", ""),
        re.I,
    ):
        s += 8.0  # the repo itself is about it, not a big repo that happens to mention it
    return round(s, 1)


def _json(raw: str) -> Any:
    try:
        return json.loads(raw or "null")
    except ValueError:
        return None


def search_repos(
    call: GhCall, term: str, since: str, sleep: Callable[[float], None]
) -> list[Repo]:
    """Repositories matching `term` pushed since `since` (a push covers a fresh creation), newest first."""
    q = f"{term} pushed:>={since}"
    args = [
        "api",
        "-X",
        "GET",
        "search/repositories",
        "-f",
        f"q={q}",
        "-f",
        f"per_page={PER_PAGE}",
        "-f",
        "sort=updated",
        "-f",
        "order=desc",
    ]
    d = _json(call(args))
    sleep(2.0)
    items = d.get("items") if isinstance(d, dict) else None
    return [i for i in items or [] if isinstance(i, dict) and i.get("full_name")]


def search_lean_code(
    call: GhCall, sleep: Callable[[float], None], n: int = 50
) -> list[str]:
    """Repos with a .lean file that mentions Collatz (`gh search code`, no date filter): full names."""
    d = _json(
        call(
            [
                "search",
                "code",
                "collatz",
                "--language",
                "lean",
                "--json",
                "repository",
                "-L",
                str(n),
            ]
        )
    )
    sleep(6.5)
    names: list[str] = []
    for h in d if isinstance(d, list) else []:
        repo = h.get("repository") if isinstance(h, dict) else None
        nm = repo.get("nameWithOwner") if isinstance(repo, dict) else None
        if nm and nm not in names:
            names.append(nm)
    return names


def repo_record(item: dict[str, Any], found_by: list[str]) -> Repo:
    lic = item.get("license") or {}
    spdx = lic.get("spdx_id") or lic.get("name") if isinstance(lic, dict) else None
    return {
        "full_name": item.get("full_name") or "",
        "url": item.get("html_url")
        or "https://github.com/" + str(item.get("full_name")),
        "created": (item.get("created_at") or "")[:10],
        "pushed": (item.get("pushed_at") or "")[:10],
        "pushed_at": item.get("pushed_at") or "",
        "stars": int(item.get("stargazers_count") or 0),
        "language": item.get("language") or "",
        "license": "none" if not spdx else spdx,
        "description": re.sub(r"\s+", " ", str(item.get("description") or ""))[:140],
        "found_by": found_by,
    }


def _soft(call: GhCall, args: list[str]) -> Any:
    """One call, parsed; a failure that is not the budget (404 no README, empty repo) gives None."""
    try:
        return _json(call(args))
    except _lit().Unavailable as e:
        if e.code in ("rate-limited", "gh-auth", "no-gh"):
            raise
        return None


def enrich(call: GhCall, r: Repo) -> None:
    """Fill lean_files, readme_len and papers from the tree and README APIs (two core calls). Errors leave zeros."""
    name = r["full_name"]
    r.update(lean_files=0, lean_capped=False, readme_len=0, papers=[])
    tree = _soft(call, ["api", f"repos/{name}/git/trees/HEAD?recursive=1"])
    if isinstance(tree, dict):
        r["lean_files"], r["lean_capped"] = count_lean(tree)
    rd = _soft(call, ["api", f"repos/{name}/readme"])
    if isinstance(rd, dict) and isinstance(rd.get("content"), str):
        try:
            text = base64.b64decode(rd["content"]).decode("utf-8", "replace")
        except ValueError:
            text = ""
        r["readme_len"] = len(text)
        r["papers"] = paper_links(text)
    r["score"] = score(r)


def poll(
    call: GhCall,
    since: str,
    seen: dict[str, Any],
    limit: int = DEFAULT_LIMIT,
    sleep: Callable[[float], None] = time.sleep,
    include_seen: bool = False,
) -> tuple[list[Repo], list[str]]:
    """-> (new or updated repos ranked by score, notes). Stops politely on the first budget error."""
    notes: list[str] = []
    cands: dict[str, Repo] = {}
    unavailable = _lit().Unavailable

    def fresh(rec: Repo) -> bool:
        old = seen.get(rec["full_name"])
        return include_seen or not old or old.get("pushed_at") != rec["pushed_at"]

    try:
        for term in TERMS:
            for it in search_repos(call, term, since, sleep):
                rec = cands.setdefault(it["full_name"], repo_record(it, []))
                rec["found_by"].append("repo:" + term.strip('"'))
        for nm in search_lean_code(call, sleep):
            if nm not in cands:
                it = _soft(call, ["api", f"repos/{nm}"])
                if isinstance(it, dict) and it.get("full_name"):
                    cands[nm] = repo_record(it, [])
            if nm in cands:
                cands[nm]["found_by"].append("code:lean")
    except unavailable as e:
        notes.append(f"stopped early: {e}")
    todo = [c for c in cands.values() if fresh(c)]
    todo.sort(key=lambda c: c["pushed_at"], reverse=True)
    if len(todo) > limit:
        notes.append(
            f"{len(todo) - limit} candidates beyond --limit {limit} left for the next run"
        )
        todo = todo[:limit]
    out: list[Repo] = []
    for rec in todo:
        try:
            enrich(call, rec)
        except unavailable as e:
            notes.append(f"stopped early: {e}")
            break
        out.append(rec)
    out.sort(key=lambda c: (-c["score"], c["full_name"]))
    return out, notes


def default_call(args: list[str]) -> str:
    return _lit().gh_call(args)


def run(
    since: str | None = None,
    limit: int = DEFAULT_LIMIT,
    call: GhCall | None = None,
    sdir: Path | None = None,
    today: datetime.date | None = None,
    record: bool = True,
    include_seen: bool = False,
    sleep: Callable[[float], None] = time.sleep,
) -> dict[str, Any]:
    today = today or datetime.date.today()
    sdir = sdir or state_dir()
    st = load_state(sdir)
    since = since or default_since(st, today)
    repos, notes = poll(
        call or default_call, since, st["repos"], limit, sleep, include_seen
    )
    res = {"since": since, "date": today.isoformat(), "repos": repos, "notes": notes}
    if record:
        for r in repos:
            st["repos"][r["full_name"]] = {
                "pushed_at": r["pushed_at"],
                "seen": today.isoformat(),
                "score": r["score"],
            }
        if not any(n.startswith("stopped early") for n in notes):
            st["last_run"] = today.isoformat()
        save_state(sdir, st)
        d = sdir
        (d / "latest.json").write_text(json.dumps(res, indent=1))
    return res


def render_line(r: Repo) -> str:
    lean = f"{r['lean_files']}{'+' if r['lean_capped'] else ''}"
    papers = f"  papers: {', '.join(r['papers'][:3])}" if r["papers"] else ""
    return (
        f"{r['score']:6.1f}  {r['full_name']}  *{r['stars']}  {r['language'] or '-'}  {r['license']}  "
        f"created {r['created']}  pushed {r['pushed']}  lean {lean}  readme {r['readme_len']}{papers}\n        {r['url']}"
        + (f"  {r['description']}" if r["description"] else "")
    )


def describe(res: dict[str, Any]) -> str:
    return f"{len(res['repos'])} new or updated repos since {res['since']}" + (
        f" ({'; '.join(res['notes'])})" if res["notes"] else ""
    )


def digest_section(res: dict[str, Any] | None, top: int = 10) -> list[str]:
    """Markdown lines for the nightly digest: top repos by noise score, metadata only. Empty when nothing was polled."""
    if not res or not res.get("repos"):
        return []
    L = [
        "## New GitHub repos",
        "",
        f"Polled {res.get('date', '?')} (since {res.get('since', '?')}); top {min(top, len(res['repos']))} of {len(res['repos'])} by a noise score "
        "(Lean files, paper links, README length, stars). Mostly noise; unvetted, not in the index.",
        "",
    ]
    for r in res["repos"][:top]:
        lean = f"{r['lean_files']}{'+' if r['lean_capped'] else ''}"
        L.append(
            f"- [{r['full_name']}]({r['url']}) score {r['score']}, *{r['stars']}, {r['language'] or 'no language'}, {r['license']}, pushed {r['pushed']}, {lean} Lean files, README {r['readme_len']} chars"
            + (f", links {', '.join(r['papers'][:2])}" if r["papers"] else "")
        )
    L.append("")
    return L


def latest() -> dict[str, Any] | None:
    try:
        d = json.loads((state_dir() / "latest.json").read_text())
        return d if isinstance(d, dict) else None
    except (OSError, ValueError):
        return None


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="principia lit ghpoll",
        description="New or updated GitHub repos about Collatz, ranked by a noise score (metadata only; nothing is cloned or run).",
    )
    ap.add_argument(
        "--since",
        metavar="YYYY-MM-DD",
        help="pushed on/after (default: last run minus a day, else 30 days)",
    )
    ap.add_argument(
        "--limit",
        type=int,
        default=DEFAULT_LIMIT,
        help="repos examined per run (default %(default)s)",
    )
    ap.add_argument("--json", action="store_true")
    ap.add_argument(
        "--all", action="store_true", help="also list repos already on the seen list"
    )
    ap.add_argument(
        "--no-record", action="store_true", help="do not update the seen list"
    )
    a = ap.parse_args(argv)
    if a.since and not re.fullmatch(r"\d{4}-\d{2}-\d{2}", a.since):
        print("--since wants YYYY-MM-DD", file=sys.stderr)
        return 2
    res = run(a.since, a.limit, record=not a.no_record, include_seen=a.all)
    if a.json:
        print(json.dumps(res, indent=1))
        return 0
    print(describe(res))
    for r in res["repos"]:
        print(render_line(r))
    return 0

"""Nightly GitHub poll (#370): new or updated repos about Collatz / 3x+1 / Syracuse, ranked, metadata only.

Repos are DATA: we never clone, build or run anything. Per repo we read the repository record, the file tree
(count of .lean files, capped; count of markdown/tex docs) and the README (length, DOI / arXiv links) through the authenticated `gh` CLI, inside
the shared GitHub budget (`principia.lit.gh_call`). A seen list (<lit cache>/ghpoll/seen.json, gitignored) makes later
runs report only repos that are new or whose `pushed_at` changed; repos beyond --limit are kept as pending.
Searches page through every result and split a window with more than 1000 (the API cap) into date slices.
`--docs` / `--backfill` also fetch the markdown/tex docs of math repos for the search index (principia/ghdocs.py).

    ./p lit ghpoll [--since YYYY-MM-DD] [--backfill YYYY-MM-DD] [--docs] [--limit N] [--json] [--all] [--no-record]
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

from principia import ghdocs

TERMS = ("collatz", '"3x+1"', "syracuse")
LEAN_CAP = 200  # .lean files counted per repo at most
DEFAULT_LIMIT = (
    200  # repos looked at per run (two core calls each); the rest wait as pending
)
PER_PAGE = 100
SEARCH_CAP = 1000  # the search API returns at most this many results per query
SEARCH_PACE = 2.0  # search bucket: 30/min
RATE_RETRIES, RATE_WAIT = (
    6,
    20.0,
)  # a spent search budget (others share it) is waited out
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


def _qualifier(lo: datetime.datetime, hi: datetime.datetime) -> str:
    """`pushed:` range for lo..hi (inclusive): dates when both sit on day borders, else timestamps."""
    if lo.time() == datetime.time(0) and hi.time() == datetime.time(23, 59, 59):
        return f"pushed:{lo.date().isoformat()}..{hi.date().isoformat()}"
    return f"pushed:{lo:%Y-%m-%dT%H:%M:%SZ}..{hi:%Y-%m-%dT%H:%M:%SZ}"


def _split(
    lo: datetime.datetime, hi: datetime.datetime
) -> tuple[datetime.datetime, datetime.datetime]:
    """(end of the first half, start of the second): on a day border while the window spans several days."""
    days = (hi.date() - lo.date()).days
    if days:
        mid = datetime.datetime.combine(
            lo.date() + datetime.timedelta(days=(days + 1) // 2), datetime.time(0)
        )
    else:
        mid = lo + datetime.timedelta(seconds=int((hi - lo).total_seconds()) // 2)
    return mid - datetime.timedelta(seconds=1), mid


def _search_page(
    call: GhCall, q: str, page: int, sleep: Callable[[float], None]
) -> dict[str, Any]:
    args = ["api", "-X", "GET", "search/repositories", "-f", f"q={q}"]
    for f in (f"per_page={PER_PAGE}", f"page={page}", "sort=updated", "order=desc"):
        args += ["-f", f]
    for attempt in range(RATE_RETRIES):
        try:
            d = _json(call(args))
            break
        except _lit().Unavailable as e:
            if e.code != "rate-limited" or attempt == RATE_RETRIES - 1:
                raise
            sleep(RATE_WAIT)
    sleep(SEARCH_PACE)
    return d if isinstance(d, dict) else {}


def search_repos(
    call: GhCall,
    term: str,
    since: str,
    sleep: Callable[[float], None],
    until: str | None = None,
    notes: list[str] | None = None,
) -> list[Repo]:
    """Every repository matching `term` pushed in since..until (a push covers a fresh creation). All pages are read;
    a window over SEARCH_CAP results is split in two until it fits."""
    lo = datetime.datetime.combine(datetime.date.fromisoformat(since), datetime.time(0))
    last = (
        datetime.date.fromisoformat(until)
        if until
        else datetime.datetime.now(datetime.timezone.utc).date()
        + datetime.timedelta(days=1)
    )
    hi = datetime.datetime.combine(max(last, lo.date()), datetime.time(23, 59, 59))
    found: dict[str, Repo] = {}
    todo: list[tuple[datetime.datetime, datetime.datetime, str]] = [
        (lo, hi, _qualifier(lo, hi) if until else f"pushed:>={since}")
    ]
    while todo:
        a, b, qualifier = todo.pop()
        q = f"{term} {qualifier}"
        d = _search_page(call, q, 1, sleep)
        total = int(d.get("total_count") or 0)
        if total > SEARCH_CAP and (b - a).total_seconds() > 60:
            end, start = _split(a, b)
            todo += [(start, b, _qualifier(start, b)), (a, end, _qualifier(a, end))]
            continue
        if total > SEARCH_CAP and notes is not None:
            notes.append(f"{q}: {total} results, only {SEARCH_CAP} readable")
        page = 1
        while True:
            items = d.get("items") or []
            for i in items:
                if isinstance(i, dict) and i.get("full_name"):
                    found.setdefault(i["full_name"], i)
            if len(items) < PER_PAGE or page * PER_PAGE >= min(total, SEARCH_CAP):
                break
            page += 1
            d = _search_page(call, q, page, sleep)
    return list(found.values())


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
    r.update(lean_files=0, lean_capped=False, readme_len=0, papers=[], doc_files=0)
    tree = _soft(call, ["api", f"repos/{name}/git/trees/HEAD?recursive=1"])
    if isinstance(tree, dict):
        r["lean_files"], r["lean_capped"] = count_lean(tree)
        r["doc_files"] = len(ghdocs.select(tree))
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
    pending: dict[str, Repo] | None = None,
    days: list[str] | None = None,
) -> tuple[list[Repo], list[str]]:
    """-> (new or updated repos ranked by score, notes). Stops politely on the first budget error.
    `pending` (updated in place) holds candidates an earlier run had no room for; `days` searches day by day."""
    notes: list[str] = []
    pending = {} if pending is None else pending
    cands: dict[str, Repo] = {n: dict(r) for n, r in pending.items()}
    unavailable = _lit().Unavailable

    def fresh(rec: Repo) -> bool:
        old = seen.get(rec["full_name"])
        return include_seen or not old or old.get("pushed_at") != rec["pushed_at"]

    try:
        for term in TERMS:
            for day in days or [None]:
                for it in search_repos(
                    call, term, day or since, sleep, until=day, notes=notes
                ):
                    rec = cands.get(it["full_name"])
                    new = repo_record(it, rec["found_by"] if rec else [])
                    cands[it["full_name"]] = new
                    tag = "repo:" + term.strip('"')
                    if tag not in new["found_by"]:
                        new["found_by"].append(tag)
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
    rest = {c["full_name"]: c for c in todo[limit:]}
    todo = todo[:limit]
    out: list[Repo] = []
    for rec in todo:
        try:
            enrich(call, rec)
        except unavailable as e:
            notes.append(f"stopped early: {e}")
            break
        out.append(rec)
    rest.update({c["full_name"]: c for c in todo[len(out) :]})
    pending.clear()
    pending.update(rest)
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
    backfill: str | None = None,
) -> dict[str, Any]:
    today = today or datetime.date.today()
    sdir = sdir or state_dir()
    st = load_state(sdir)
    since = backfill or since or default_since(st, today)
    days = None
    if backfill:
        first = datetime.date.fromisoformat(backfill)
        days = [
            (first + datetime.timedelta(days=i)).isoformat()
            for i in range((today - first).days + 1)
        ]
        limit = 10**9
    pending = dict(st.get("pending") or {})
    repos, notes = poll(
        call or default_call,
        since,
        st["repos"],
        limit,
        sleep,
        include_seen,
        pending,
        days,
    )
    res = {"since": since, "date": today.isoformat(), "repos": repos, "notes": notes}
    if record:
        for r in repos:
            st["repos"][r["full_name"]] = {
                "pushed_at": r["pushed_at"],
                "seen": today.isoformat(),
                "score": r["score"],
                "doc_files": r["doc_files"],
            }
        st["pending"] = pending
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
        "(Lean files, paper links, README length, stars). Mostly noise; unvetted.",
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
    ap.add_argument(
        "--backfill",
        metavar="YYYY-MM-DD",
        help="search day by day since this date, examine everything, then fetch docs",
    )
    ap.add_argument(
        "--docs",
        action="store_true",
        help="fetch markdown/tex docs of math repos for the search index (principia/ghdocs.py)",
    )
    ap.add_argument("--json", action="store_true")
    ap.add_argument(
        "--all", action="store_true", help="also list repos already on the seen list"
    )
    ap.add_argument(
        "--no-record", action="store_true", help="do not update the seen list"
    )
    a = ap.parse_args(argv)
    for flag, value in (("--since", a.since), ("--backfill", a.backfill)):
        if value and not re.fullmatch(r"\d{4}-\d{2}-\d{2}", value):
            print(f"{flag} wants YYYY-MM-DD", file=sys.stderr)
            return 2
    res = run(
        a.since,
        a.limit,
        record=not a.no_record,
        include_seen=a.all,
        backfill=a.backfill,
    )
    if (a.docs or a.backfill) and not a.no_record:
        print(
            ghdocs.describe(
                ghdocs.sync(
                    cap=10**9 if a.backfill else ghdocs.MAX_REPOS,
                    say=lambda m: print(m, file=sys.stderr, flush=True),
                )
            )
        )
    if a.json:
        print(json.dumps(res, indent=1))
        return 0
    print(describe(res))
    for r in res["repos"]:
        print(render_line(r))
    return 0

"""Public research leads. Never execute source text or treat a listing as a proof."""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import re
import time
import xml.etree.ElementTree as ET
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any
from urllib.parse import urljoin, urlsplit

from principia import fileio, http, paths, prior_digest

GOLD = "https://github.com/CGandGameEngineLearner/goldbach-proofs"
LTS = "https://lefttosolve.com"
ZULIP = "https://leanprover-community.github.io/archive/stream/"
BARINA = "https://pcbarina.fit.vutbr.cz/"
SOURCES = {
    "goldbach-releases": GOLD + "/releases.atom",
    "goldbach-commits": GOLD + "/commits/main.atom",
    "goldbach-discussions": GOLD + "/discussions",
    "goldbach-issues": "https://api.github.com/repos/CGandGameEngineLearner/goldbach-proofs/issues?state=all&sort=updated&per_page=30",
    "goldbach-repos": "https://api.github.com/orgs/Goldbach-Proofs/repos?per_page=100",
    "our-proof": "https://our-proof.com/goldbach?lang=en",
    "lts-papers": LTS + "/papers",
    "lts-failures": "https://wiki.lefttosolve.com/api/failures?target=CollatzConjecture.collatz_conjecture",
    "frontiermath": "https://epoch.ai/frontiermath/open-problems",
    "barina": BARINA,
    "barina-records": BARINA + "path-records.htm",
    "goransson": "https://collatz.talonsystems.no/",
    "roosendaal": "http://www.ericr.nl/wondrous/pathrecs.html",
    "mathoverflow": "https://mathoverflow.net/feeds/tag/collatz-conjecture",
    "mathse": "https://math.stackexchange.com/feeds/tag/collatz-conjecture",
    "tao": "https://terrytao.wordpress.com/feed/",
    "erdos-forum": "https://www.erdosproblems.com/forum",
    "zulip-general": ZULIP + "113488-general/index.html",
    "zulip-new": ZULIP + "113489-new-members/index.html",
    "zulip-maths": ZULIP + "116395-maths/index.html",
    "ccchallenge": "https://ccchallenge.org/",
    "palomar": "https://data.palomar-registry.org/api/v1/results?q=collatz",
    "proofatlas": "https://proofatlas.ai/sitemap.xml",
    "anonymath": "https://anonymath.ai/api/search?q=collatz",
    "math-discoveries": "https://mathdiscoveries.org/feed.xml",
    "axiom": "https://api.github.com/orgs/AxiomMath/repos?sort=pushed&per_page=30",
    "tau-ceti": "https://github.com/TauCetiProject/TauCeti/commits/main.atom",
    "formal-conjectures": "https://github.com/google-deepmind/formal-conjectures/commits/main.atom",
    "openai-math": "https://github.com/openai/math/commits/main.atom",
    "anthropic-math": "https://github.com/anthropics/formal-math/commits/main.atom",
    "mathlib": "https://github.com/leanprover-community/mathlib4/commits/master.atom",
}
TOPIC = re.compile(
    r"collatz|syracuse|3\s*[nx]\s*\+\s*1|hailstone|stopping time|diophantine approximation|linear forms? in logarithms|exponential sums?|equidistribution|2-adic|3-adic|parity vector|ternary residues|logarithmic density",
    re.I,
)
Row = dict[str, str]


def clean(text: str) -> str:
    return " ".join(html.unescape(re.sub("<[^>]*>", " ", text)).split())


def lead(url: str, title: str, revision: str = "", author: str = "") -> Row:
    if (
        re.search(r"[\s<>]", url)
        or urlsplit(url).scheme not in {"https", "http"}
        or not urlsplit(url).hostname
        or not title.strip()
    ):
        raise ValueError("missing title or public link")
    return dict(
        url=url,
        title=" ".join(title.split())[:220],
        revision=" ".join(revision.split())[:120],
        author=" ".join(author.split())[:100],
    )


def feed(raw: str) -> Iterator[Row]:
    root = ET.fromstring(raw)
    for item in root.findall("{*}entry") + root.findall("./channel/item"):
        link = next(
            (
                x.get("href") or x.text or ""
                for x in item.findall("{*}link")
                if x.get("rel", "alternate") == "alternate"
            ),
            "",
        )
        yield lead(
            link,
            item.findtext("{*}title") or "",
            item.findtext("{*}updated") or item.findtext("pubDate") or "",
            item.findtext("{*}author/{*}name") or item.findtext("{*}creator") or "",
        )


def parse(name: str, raw: str) -> Iterator[Row]:
    url = SOURCES[name]
    if url.endswith((".atom", "/feed/", "feed.xml")) or name in (
        "mathoverflow",
        "mathse",
    ):
        yield from feed(raw)
    elif name in ("axiom", "goldbach-repos", "goldbach-issues"):
        for item in json.loads(raw):
            if name == "goldbach-issues":
                yield lead(
                    item["html_url"],
                    item["title"],
                    item["state"] + " " + item["updated_at"],
                    item["user"]["login"],
                )
            else:
                yield lead(
                    item["html_url"],
                    item["name"] + " " + (item["description"] or ""),
                    item["pushed_at"] or "",
                    item["owner"]["login"],
                )
    elif name == "lts-failures":
        for item in json.loads(raw)["items"]:
            key = hashlib.sha256(item["strategy"].encode()).hexdigest()[:16]
            yield lead(
                url,
                item["kind"]
                + " / "
                + item["strategy"][:85]
                + " / "
                + item["breaks_at"][:110],
                hashlib.sha256(json.dumps(item, sort_keys=True).encode()).hexdigest()[
                    :12
                ],
            ) | {"key": key}
    elif name == "palomar":
        for item in json.loads(raw)["entries"]:
            yield lead(
                "https://palomar-registry.org/entry?id=" + item["id"],
                item["title"],
                f"v{item['version']} {item['status']}",
                ", ".join(a["name"] for a in item["authors"]),
            )
    elif name == "anonymath":
        for item in json.loads(raw)["items"]:
            yield lead(
                "https://anonymath.ai/papers/" + item["public_id"],
                item["title"],
                item.get("published_bucket") or "",
            )
    elif name == "ccchallenge":
        from principia.lit import ccc_parse

        for r in ccc_parse(raw):
            yield lead(
                url + "#" + r["key"],
                r["title"],
                f"{r['status']} / {r['formalisations']} formalizations",
                ", ".join(r["authors"]),
            )
    elif name == "proofatlas":
        for loc in ET.fromstring(raw).findall(".//{*}loc"):
            if loc.text and TOPIC.search(loc.text):
                yield lead(loc.text, loc.text.rstrip("/").split("/")[-1])
    elif name == "erdos-forum":
        for link, title, posts in re.findall(
            r'<a class="thread-title" href="(/forum/thread/[^"]+)">([^<]+)</a>.*?title="([0-9]+) posts?"',
            raw,
            re.S,
        ):
            yield lead(
                urljoin(url, link), "Erdős thread " + clean(title), posts + " posts"
            )
    elif name == "frontiermath":
        for link, status, title in re.findall(
            r'<a href="(/frontiermath/open-problems/[^"]+)" class="cover-link"></a>\s*<span[^>]*>(.*?)</span>\s*<div[^>]*>(.*?)</div>',
            raw,
            re.S,
        ):
            yield lead(urljoin(url, link), clean(title), clean(status))
    elif name.startswith("zulip-"):
        topics = re.findall(r'<a href="(topic/[^"]+)">(.*?)</a>\s*\(([^)]+)\)', raw)
        if not topics:
            raise ValueError("missing topic list")
        for link, title, latest in topics:
            if TOPIC.search(clean(title)):
                yield lead(urljoin(url, link), clean(title), latest)
    elif name in ("barina", "goransson"):
        pattern = (
            r"The convergence of all numbers below .*?has been verified[.]"
            if name == "barina"
            else r"<h1>(.*?)</h1>"
        )
        m = re.search(pattern, raw, re.S)
        if m:
            title = clean(m[0].replace("<sup>", "^").replace("</sup>", ""))
            yield lead(
                url,
                title,
                author="David Bařina" if name == "barina" else "Robert Göransson",
            )
    elif name in ("barina-records", "roosendaal"):
        for row in re.findall(r"<tr[^>]*>(.*?)</tr>", raw, re.I | re.S):
            cells = [
                clean(x) for x in re.findall(r"<td[^>]*>(.*?)</td>", row, re.I | re.S)
            ]
            if len(cells) >= 2 and cells[0].isdigit():
                yield lead(url, "Path record " + " / ".join(cells)) | {"key": cells[0]}
    else:
        pattern = {
            "goldbach-discussions": r"/CGandGameEngineLearner/goldbach-proofs/discussions/\d+",
            "our-proof": r"https://(?:arxiv.org/abs|zenodo.org/records|doi.org)/[^\s]+",
            "lts-papers": r"/p/[^/]+",
        }[name]
        for link, title in re.findall(
            r'<a\b[^>]*href="([^"]+)"[^>]*>(.*?)</a>', raw, re.S
        ):
            if re.fullmatch(pattern, link) and clean(title):
                yield lead(urljoin(url, link), clean(title))


def fetch(url: str) -> str:
    data, _ = http.request(url, headers={"Accept": "*/*"}, timeout=15, retries=0)
    return data.decode("utf-8", "replace")


def refresh(
    directory: Path,
    today: str,
    read: Callable[[str], str] = fetch,
    sleep: Callable[[float], None] = time.sleep,
) -> dict[str, Any]:
    """One bounded read per source. Failed reads leave the last successful snapshot intact."""
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / "state.json"
    with fileio.locked(path, timeout=120):
        return _poll(path, today, read, sleep)


def _poll(
    path: Path, today: str, read: Callable[[str], str], sleep: Callable[[float], None]
) -> dict[str, Any]:
    state = json.loads(path.read_text("utf-8")) if path.exists() else {}
    for name, url in SOURCES.items():
        old = state.get(name, {})
        if old.get("success") == today and not old.get("error"):
            continue
        try:
            rows = {r.get("key", r["url"]): r for r in parse(name, read(url))}
            if not rows and not (name == "anonymath" or name.startswith("zulip-")):
                raise ValueError("no recognizable records")
        except Exception as exc:  # noqa: BLE001
            state[name] = {
                **old,
                "attempt": today,
                "error": type(exc).__name__ + " " + str(getattr(exc, "code", "")),
            }
        else:
            known = old.get("records", {})
            for key, row in rows.items():
                prev = known.get(key)
                if prev and all(prev.get(k) == v for k, v in row.items()):
                    continue
                known[key] = {
                    **row,
                    "seen": today,
                    "change": ("updated" if prev else "new")
                    if old.get("success")
                    else "baseline",
                }
            state[name] = dict(
                attempt=today, success=today, count=len(rows), records=known
            )
        fileio.atomic_write(path, json.dumps(state, sort_keys=True))
        sleep(1.0)
    return state


def records(state: dict[str, Any]) -> Iterator[Row]:
    for source, data in state.items():
        for row in data.get("records", {}).values():
            yield dict(source=source, **row)


def relevant(row: Row) -> bool:
    return bool(
        TOPIC.search(row["title"])
        or row["source"]
        in {
            "mathoverflow",
            "mathse",
            "palomar",
            "anonymath",
            "barina",
            "barina-records",
            "roosendaal",
            "goransson",
            "ccchallenge",
            "proofatlas",
            "lts-failures",
            "goldbach-releases",
            "our-proof",
            "frontiermath",
        }
    )


def digest(state: dict[str, Any], today: str) -> tuple[bool, str, str]:
    failed = [k for k, v in state.items() if v.get("error")]
    changes = [
        r for r in records(state) if r["seen"] == today and r["change"] != "baseline"
    ]
    leads = [r for r in changes if relevant(r)]
    line = f"{len(state) - len(failed)}/{len(state)} checked, {len(changes)} changes, {len(leads)} shortlisted"
    lines = [
        f"### Research watch ({today})",
        "",
        line + ". Unreviewed source metadata. Inspect the original before citing.",
    ]
    if failed:
        lines.append(
            "Unavailable (last good data retained): " + ", ".join(sorted(failed))
        )
    # Round-robin so a busy stream cannot crowd out a change elsewhere.
    by_source: dict[str, list[Row]] = {}
    for row in sorted(leads, key=lambda r: (r["source"], r["url"])):
        by_source.setdefault(row["source"], []).append(row)
    shown = 0
    while by_source and shown < 20:
        for name in list(by_source):
            row = by_source[name].pop()
            if not by_source[name]:
                del by_source[name]
            # Escape source text and never interpolate it into markdown destinations.
            title = (
                html.escape(row["title"]).replace("[", "&#91;").replace("]", "&#93;")
            )
            lines.append(
                f"- {name} ({row['change']}) {title} <{html.escape(row['url'])}>"
            )
            shown += 1
            if shown == 20:
                break
    lines.append(f"All changes: `./p lit watch --since {today} --changes --json`")
    return not failed, line, "\n".join(lines) + "\n"


def nightly(root: Path, today: str) -> tuple[bool, str]:
    directory = root / "log" / "research_watch"
    state = refresh(directory, today)
    ok, line, block = digest(state, today)
    prior_digest.put_section(
        root / "work" / "corpus" / "PRIOR-NEW.md", today, block, "Research watch"
    )
    return ok, line


def main(argv: list[str] | None = None) -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("query", nargs="?", default="")
    cli.add_argument("--source", choices=sorted(SOURCES))
    cli.add_argument(
        "--since", default="", help="first or latest observation, YYYY-MM-DD"
    )
    cli.add_argument("--changes", action="store_true", help="exclude baseline items")
    cli.add_argument("--json", action="store_true")
    cli.add_argument("--status", action="store_true")
    cli.add_argument(
        "--sync",
        action="store_true",
        help="fetch sources not yet checked successfully today",
    )
    args = cli.parse_args(argv)
    directory = paths.LOG / "research_watch"
    path = directory / "state.json"
    if args.sync:
        from datetime import date

        state = refresh(directory, date.today().isoformat())
    elif path.is_file():
        state = json.loads(path.read_text("utf-8"))
    else:
        cli.error("no snapshot yet; run ./p lit watch --sync --status")
    if args.source:
        state = {k: v for k, v in state.items() if k == args.source}
    if args.status:
        out = [
            {
                "source": k,
                "url": SOURCES.get(k, ""),
                **{x: y for x, y in v.items() if x != "records"},
            }
            for k, v in state.items()
        ]
    else:
        out = [
            r
            for r in records(state)
            if r["seen"] >= args.since
            and (not args.changes or r["change"] != "baseline")
            and all(
                t in " ".join(r.values()).casefold()
                for t in args.query.casefold().split()
            )
        ]
        out.sort(key=lambda r: r["seen"], reverse=True)
    if args.json:
        print(json.dumps(out, ensure_ascii=False))
    else:
        for item in out:
            print(" | ".join(f"{k}={v}" for k, v in item.items() if v != ""))
    return int(args.sync and any(v.get("error") for v in state.values()))

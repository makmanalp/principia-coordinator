"""./p corpus feed [--backfill] [--out PATH]: an Atom feed of what the index finds (work/feed/atom.xml).

One entry per item: a new paper, a new paper that may be related to a project note (one entry per paper and note, rows
of the prior digest), a new work that
comes with formal proofs (Lean), whatever the source (`formal_attached`; one adapter per source in FORMAL_ADAPTERS,
Zenodo deposits, GitHub repos and arXiv ancillary files). Every corpus refresh (nightly and --light) writes it after the digest; nothing is published here
(`./p pub` exports it).

PUBLIC DATA LINE: paper fields come from index_public.jsonl only, projected to PAPER_FIELDS; notes appear as id, author
handle and date; attached formal proofs as link and file names. Never full text, note bodies, statements, triage labels or scores.
Paper-to-note entries are gated (principia/feed_judge.py): our own notes unless judged different/noise, other authors'
only when judged same/overlaps.
Records marked offtopic or claims-proof are left out, with no trace of the label.

"First seen" = the earliest of added.tsv, triage.json first_seen and, with --backfill, the first git commit of papers.tsv
that holds the record (the bulk build of 15 Dec is the baseline, not news). An entry keeps the date it was first
published with; the existing feed is the memory of what the run log has since trimmed.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
import subprocess
import urllib.parse
import xml.etree.ElementTree as ET
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from principia import feed_judge, fileio, ontopic, paths, publish_config

Record = dict[str, Any]
Git = Callable[[list[str]], str]

ATOM = "http://www.w3.org/2005/Atom"
MAX_ENTRIES = 300
ABSTRACT_CHARS = 400
PAPER_FIELDS = ("key", "citation", "year", "ids", "url", "abstract")
HIDDEN_STATES = ("offtopic", "claims-proof")
BASELINE = (
    "2026-12-15"  # the bulk corpus build: in the index that day is not a new find
)
FEED_URL = f"https://raw.githubusercontent.com/{publish_config.repo()}/main/work/feed/atom.xml"
SITE_URL = publish_config.repo_url()  # principia/publish_config.py; TAG below stays fixed (entry ids must not change)
TAG = "tag:makmanalp.github.io,2026-12-09:"
NOTE_URL = (
    "https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note="
)
_CITE = re.compile(r"^(?P<au>.*?)\s*\((?P<year>\d{4})\)\s*(?P<rest>.+)$", re.S)
_NOTE = re.compile(r"(n-[0-9a-f]{10}) @([\w.\-]+)")
_RELATED = re.compile(r"(n-[0-9a-f]{10}) by @([\w.\-]+)")
_XML_BAD = re.compile("[^\t\n\r\x20-\ud7ff\ue000-\ufffd\U00010000-\U0010ffff]")
_MARKUP = re.compile(r"</?(?:jats:[\w-]+|p|i|b|em|strong|sub|sup|title|br)\b[^<>]*>")
KINDS = ("paper", "resembles", "formal_attached")


@dataclass
class Entry:
    kind: str  # one of KINDS
    ident: str  # record key, or "<source>:<id>" for attached formal proofs
    key: str  # corpus record key (for the exclusion check)
    title: str
    link: str
    date: str  # YYYY-MM-DD first seen
    summary: str
    authors: str = ""
    related: list[str] = field(default_factory=list)

    @property
    def id(self) -> str:
        return f"{TAG}{self.kind}/{urllib.parse.quote(self.ident, safe='/:.-_')}"


def _clean(s: str) -> str:
    return re.sub(r"\s+", " ", _XML_BAD.sub("", s or "")).strip()


def trim(text: str, n: int = ABSTRACT_CHARS) -> str:
    t = _clean(_MARKUP.sub(" ", text or ""))
    if len(t) <= n:
        return t
    return t[:n].rsplit(" ", 1)[0].rstrip(" ,;:.") + "..."


@dataclass
class FormalAttached:
    """A work that comes with Lean, as any source reports it."""

    key: str  # corpus record key
    source: str  # "zenodo", later "github", "hexagon", "arxiv"
    ident: str  # the source's own id
    link: str
    files: list[str]
    found: str  # YYYY-MM-DD the files were first seen


Adapter = Callable[[Path, list[Record]], Iterable[FormalAttached]]


def zenodo_formal(cdir: Path, records: list[Record]) -> Iterable[FormalAttached]:
    """Deposits with .lean files (principia/zenodo_lean.py's store) that belong to one of `records`."""
    by_zen = {_zenodo_id(r): r for r in records if _zenodo_id(r)}
    for zid, dep in _json(cdir / "zenodo_lean.json", {}).items():
        if dep.get("files") and dep.get("checked") and zid in by_zen:
            yield FormalAttached(
                by_zen[zid]["key"],
                "zenodo",
                zid,
                f"https://zenodo.org/records/{zid}",
                dep["files"],
                dep["checked"],
            )


_GH_REPO = re.compile(r"github\.com/([\w.\-]+/[\w.\-]*[\w\-])", re.I)


def attached_formal(cdir: Path, records: list[Record]) -> Iterable[FormalAttached]:
    """Lean in a work's GitHub repo or arXiv ancillary files (principia/lean_attached.py's store, #558): a corpus record
    by its arXiv id, or by the repo its url points to."""
    store = _json(cdir / "lean_attached.json", {})
    if not store:
        return
    for r in records:
        keys = []
        ax = str((r.get("ids") or {}).get("arxiv") or "")
        if ax:
            keys.append("arxiv:" + re.sub(r"v\d+$", "", ax))
        m = _GH_REPO.search(str(r.get("url") or ""))
        if m:
            keys.append(f"github:{m.group(1)}")
        for k in keys:
            e = store.get(k) or {}
            if e.get("files") and e.get("checked"):
                src, _, ident = k.partition(":")
                yield FormalAttached(r["key"], src, ident, str(e.get("link") or ""), e["files"], e["checked"])
                break


FORMAL_ADAPTERS: tuple[Adapter, ...] = (zenodo_formal, attached_formal)


def public_fields(rec: Record) -> Record:
    return {k: rec.get(k) for k in PAPER_FIELDS}


def split_citation(citation: str) -> tuple[str, str]:
    """'Authors (year) Title. Venue' -> (authors, title)."""
    c = _clean(citation)
    m = _CITE.match(c)
    if not m:
        return "", c
    rest = m.group("rest")
    title = rest.rsplit(". ", 1)[0] if ". " in rest else rest
    return m.group("au"), title.rstrip(". ")


def _jsonl(path: Path) -> Iterable[Record]:
    if path.is_file():
        with open(path, encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    yield json.loads(line)


def _json(path: Path, default: Any) -> Any:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return default


def _aliases(rec: Record) -> list[str]:
    ids = rec.get("ids") or {}
    out = [rec["key"], (ids.get("doi") or "").lower(), ids.get("arxiv") or ""]
    return [a for a in out + [ids.get("openalex") or ""] if a]


def _zenodo_id(rec: Record) -> str:
    ids = rec.get("ids") or {}
    m = re.search(
        r"zenodo\.(\d+)", f"{ids.get('doi') or ''} {rec.get('key', '')}", re.I
    )
    return str(ids.get("zenodo") or (m.group(1) if m else ""))


def git_runner(repo: Path) -> Git:
    def run(args: list[str]) -> str:
        r = subprocess.run(
            ["git", "-C", str(repo), *args], capture_output=True, text=True, timeout=120
        )
        return r.stdout if r.returncode == 0 else ""

    return run


def git_first_seen(git: Git) -> dict[str, str]:
    """Record key -> date of the oldest commit whose papers.tsv holds it."""
    first: dict[str, str] = {}
    log = git(["log", "--reverse", "--format=%h %as", "--", "work/corpus/papers.tsv"])
    for line in log.splitlines():
        sha, _, day = line.partition(" ")
        tsv = git(["show", f"{sha}:work/corpus/papers.tsv"])
        for row in csv.DictReader(tsv.splitlines(), delimiter="\t"):
            first.setdefault(row["key"], day)
    return first


def first_seen(
    records: list[Record], cdir: Path, triage: Record, git: Git | None
) -> dict[str, str]:
    added: dict[str, str] = {}
    tsv = cdir / "added.tsv"
    if tsv.is_file():
        for line in tsv.read_text(encoding="utf-8").splitlines():
            k, _, day = line.partition("\t")
            if k and day:
                added[k] = min(day.strip(), added.get(k, day.strip()))
    history = git_first_seen(git) if git else {}
    out: dict[str, str] = {}
    for r in records:
        days = [added[a] for a in _aliases(r) if a in added]
        entry = triage.get(r["key"])
        if isinstance(entry, dict) and entry.get("first_seen"):
            days.append(entry["first_seen"])
        if history.get(r["key"], "") > BASELINE:
            days.append(history[r["key"]])
        if days:
            out[r["key"]] = min(days)
    return out


def resemblances(cdir: Path, log_dir: Path, by_link: dict[str, str]) -> Record:
    """key -> {date, notes: {id: author}} from the digest's run log and its PRIOR-NEW.md (ids and handles only)."""
    out: Record = {}

    def put(key: str, day: str, notes: Iterable[tuple[str, str]]) -> None:
        row = out.setdefault(key, {"date": day, "notes": {}})
        row["date"] = min(day, row["date"])
        row["notes"].update(dict(notes))

    for run in _json(log_dir / "prior_digest_runs.json", []):
        for r in run.get("paper_rows", []):
            found = [(h["id"], h["author"]) for h in r.get("notes", [])]
            put(r.get("key", ""), run["date"], found)
    md = cdir / "PRIOR-NEW.md"
    day = ""
    for line in md.read_text(encoding="utf-8").splitlines() if md.is_file() else []:
        if re.fullmatch(r"## \d{4}-\d\d-\d\d", line):
            day = line[3:]
        elif day and line.startswith("- ") and " <- n-" in line:
            head, _, tail = line.rpartition(" <- ")
            key = by_link.get(head.rsplit(" ", 1)[-1])
            if key:
                put(key, day, _NOTE.findall(tail))
    return out


def public_records(cdir: Path) -> list[Record]:
    """The records that may appear, projected to PAPER_FIELDS."""
    triage = _json(cdir / "triage.json", {})
    records: list[Record] = []
    for raw in _jsonl(cdir / "index_public.jsonl"):
        state = (triage.get(raw["key"]) or {}).get("state")
        if state in HIDDEN_STATES or raw.get("claims_full_proof"):
            continue
        records.append(public_fields(raw))
    return records


def candidates(
    cdir: Path, log_dir: Path, git: Git | None = None
) -> tuple[list[Entry], dict[str, Record]]:
    """-> (entries the data holds now, the records that may appear by key)."""
    triage = _json(cdir / "triage.json", {})
    records = public_records(cdir)
    byk = {r["key"]: r for r in records}
    seen = first_seen(records, cdir, triage, git)
    out: list[Entry] = []
    for r in records:
        kept = (triage.get(r["key"]) or {}).get("state") == "done"
        if r["key"] not in seen or not (kept or ontopic.on_topic_record(r)):
            continue
        out.append(paper_entry(r, seen[r["key"]]))
    by_link = {r["url"]: r["key"] for r in records if r.get("url")}
    verdicts = feed_judge.Verdicts(log_dir)
    for key, row in resemblances(cdir, log_dir, by_link).items():
        if key not in byk:
            continue
        for note, author in sorted(row["notes"].items()):
            verdict, judged = verdicts.get(byk[key], note)
            if feed_judge.publishable(author, verdict):
                day = max(row["date"], judged)
                out.append(resembles_entry(byk[key], day, note, author, verdict))
    for adapter in FORMAL_ADAPTERS:
        out += [formal_entry(f, byk[f.key]) for f in adapter(cdir, records)]
    return out, byk


def paper_entry(rec: Record, day: str) -> Entry:
    from principia.corpus_refresh import _source_of

    authors, title = split_citation(rec.get("citation") or "")
    ids = rec.get("ids") or {}
    parts = [f"{authors} ({rec.get('year') or 'n.d.'})." if authors else ""]
    parts.append(f"Source: {_source_of(rec)}.")
    if ids.get("doi"):
        parts.append(f"DOI: {ids['doi']}.")
    if ids.get("arxiv"):
        parts.append(f"arXiv: {ids['arxiv']}.")
    parts.append(trim(rec.get("abstract") or ""))
    link = _clean(rec.get("url") or "")
    return Entry(
        "paper",
        rec["key"],
        rec["key"],
        title or rec["key"],
        link,
        day,
        _clean(" ".join(parts)),
        authors,
    )


def resembles_entry(
    rec: Record, day: str, note: str, author: str, verdict: str
) -> Entry:
    title = split_citation(rec.get("citation") or "")[1] or rec["key"]
    judged = f", judged {verdict}" if verdict else ""
    return Entry(
        "resembles",
        f"{rec['key']}/{note}",
        rec["key"],
        f"May be related to a project note: {title}",
        _clean(rec.get("url") or ""),
        day,
        f"May be related to {note} by @{author} (automatic match{judged})",
        related=[NOTE_URL + note],
    )


def still_publishable(
    entry: Entry, records: dict[str, Record], verdicts: feed_judge.Verdicts
) -> bool:
    """An already published paper-to-note entry goes again when a later verdict no longer allows it."""
    if entry.kind != "resembles":
        return True
    m = _RELATED.search(entry.summary)
    if not m or entry.key not in records:
        return False
    note, author = m.groups()
    return feed_judge.publishable(
        author, verdicts.get(records[entry.key], note)[0]
    )


def formal_entry(found: FormalAttached, rec: Record) -> Entry:
    title = split_citation(rec.get("citation") or "")[1] or rec["key"]
    names = ", ".join(_clean(f) for f in found.files)
    return Entry(
        "formal_attached",
        f"{found.source}:{found.ident}",
        found.key,
        f"Comes with Lean: {title}",
        found.link,
        found.found,
        f"Comes with Lean (source: {found.source}; not checked by us). Files: {names}",
    )


def parse(path: Path) -> list[Entry]:
    """Entries of an existing feed; [] when there is none or it is unreadable."""
    try:
        root = ET.parse(path).getroot()
    except (OSError, ET.ParseError):
        return []
    out: list[Entry] = []
    for e in root.findall(f"{{{ATOM}}}entry"):
        ident = e.findtext(f"{{{ATOM}}}id") or ""
        kind, _, quoted = ident.removeprefix(TAG).partition("/")
        if not ident.startswith(TAG) or kind not in KINDS:
            continue
        links = {"alternate": "", "related": []}
        for ln in e.findall(f"{{{ATOM}}}link"):
            if ln.get("rel") == "related":
                links["related"].append(ln.get("href", ""))
            else:
                links["alternate"] = ln.get("href", "")
        cat = e.find(f"{{{ATOM}}}category")
        item = urllib.parse.unquote(quoted)
        out.append(
            Entry(
                kind,
                item,
                cat.get("label", item) if cat is not None else item,
                e.findtext(f"{{{ATOM}}}title") or "",
                str(links["alternate"]),
                (e.findtext(f"{{{ATOM}}}published") or "")[:10],
                e.findtext(f"{{{ATOM}}}summary") or "",
                e.findtext(f"{{{ATOM}}}author/{{{ATOM}}}name") or "",
                list(links["related"]),
            )
        )
    return out


def merge(old: list[Entry], new: list[Entry], allowed: set[str]) -> list[Entry]:
    """New content wins, the published date stays; old entries the data no longer holds stay while allowed."""
    out = {e.id: e for e in old if e.key in allowed}
    for e in new:
        if e.id in out:
            e.date = out[e.id].date
            e.related = sorted({*e.related, *out[e.id].related})
        out[e.id] = e
    ranked = sorted(out.values(), key=lambda e: e.id)
    ranked.sort(key=lambda e: e.date, reverse=True)
    return ranked[:MAX_ENTRIES]


def render(entries: list[Entry]) -> str:
    ET.register_namespace("", ATOM)

    def add(parent: ET.Element, tag: str, text: str = "", **attr: str) -> ET.Element:
        el = ET.SubElement(parent, f"{{{ATOM}}}{tag}", attr)
        if text:
            el.text = text
        return el

    def stamp(day: str) -> str:
        return f"{day}T00:00:00Z"

    feed = ET.Element(f"{{{ATOM}}}feed")
    add(feed, "id", TAG + "feed")
    add(feed, "title", "The Farmhand's Almanac")
    add(
        feed,
        "subtitle",
        "New Collatz finds from Farmhand, the Collatz literature index: papers, work that comes with Lean proofs, and papers related to project notes.",
    )
    add(feed, "updated", stamp(max((e.date for e in entries), default=BASELINE)))
    add(add(feed, "author"), "name", "Farmhand")
    add(feed, "link", rel="self", href=FEED_URL)
    add(feed, "link", rel="alternate", href=SITE_URL)
    for e in entries:
        el = add(feed, "entry")
        add(el, "id", e.id)
        add(el, "title", e.title)
        add(el, "published", stamp(e.date))
        add(el, "updated", stamp(e.date))
        if e.authors:
            add(add(el, "author"), "name", e.authors)
        if e.link:
            add(el, "link", rel="alternate", href=e.link)
        for href in e.related:
            add(el, "link", rel="related", href=href)
        add(el, "category", term=e.kind, label=e.key)
        add(el, "summary", e.summary, type="text")
    ET.indent(feed)
    return (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        + ET.tostring(feed, encoding="unicode")
        + "\n"
    )


def build(
    cdir: Path, log_dir: Path, out: Path, backfill: bool = False, git: Git | None = None
) -> str:
    """Write the feed -> a one-line summary."""
    new, records = candidates(cdir, log_dir, git if backfill else None)
    old = [] if backfill else parse(out)
    if not backfill and not old and out.is_file():
        raise ValueError(f"{out} is unreadable: rebuild it with --backfill")
    before = {e.id for e in old}
    verdicts = feed_judge.Verdicts(log_dir)
    old = [e for e in old if still_publishable(e, records, verdicts)]
    entries = merge(old, new, set(records))
    text = render(entries)
    out.parent.mkdir(parents=True, exist_ok=True)
    if not out.is_file() or out.read_text(encoding="utf-8") != text:
        fileio.atomic_write(out, text)
    n = {k: sum(e.kind == k for e in entries) for k in KINDS}
    return (
        f"{len(entries)} entries ({n['paper']} papers, {n['resembles']} paper-note links, {n['formal_attached']} with formal proofs), "
        f"{sum(e.id not in before for e in entries)} new -> {out.name}"
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="principia corpus feed")
    ap.add_argument(
        "--backfill", action="store_true", help="rebuild from scratch, with git history"
    )
    ap.add_argument("--out", type=Path, help="default: work/feed/atom.xml")
    a = ap.parse_args(argv)
    root = paths.data_root()
    if not (root / "work" / "corpus" / "index_public.jsonl").is_file():
        root = paths.ROOT
    out = a.out or root / "work" / "feed" / "atom.xml"
    git = git_runner(paths.ROOT)
    print(build(root / "work" / "corpus", root / "log", out, a.backfill, git))
    return 0

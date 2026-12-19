"""rediscovery: how often does a new note turn out to have prior art, and why was it missed? (backlog #379, step 1)

  principia prior rediscovery [--weeks N] [--json] [--out FILE] [--no-write] [--known-repeats FILE]

Offline, from outputs we already have (never writes note bodies; the TSV holds ids, dates, ranks and reason codes):
  log/prior_sweep.json              notes the literature sweep covered (the denominator)
  log/prior_sweep_candidates.tsv    best and second paper per surfaced note (gives the rank of a judged paper)
  log/prior_sweep_judged.jsonl      hand verdicts: same|special = confirmed, related/false = not counted
  work/prior-sweep/internal.tsv     note-vs-earlier-note sweep (one row per swept note; cited yes/no)
  note n-53fc48ca0e                 the hand-read list of internal repeats (confirmed pairs, parsed from its text)
  work/corpus/unified.sqlite        note dates/authors, who links what (read-only), paper years and text
Not covered yet: Lean landings (no sweep output exists), LLM labels (items without a verdict count as unconfirmed).
"""

from __future__ import annotations

import csv
import datetime as dt
import json
import re
import sqlite3
import statistics
import sys
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

KNOWN_REPEATS_NOTE = "n-53fc48ca0e"
CONFIRMED = ("same", "special")
TOP_K = 5  # "our tools ranked it top-5"
THIN_MIN_SWEPT = 50  # fewer swept notes than this in a week: thin
THIN_MIN_COVERAGE = 0.5  # swept share of that week's notes below this: thin
VOCAB_LOW = 0.12  # overlap of note and source term sets below this: different vocabulary (ROSETTA gap candidate)
BURIED_INDEG = 2  # an earlier note linked from at most this many notes: buried
TSV_FIELDS = [
    "later", "later_date", "later_author", "source_kind", "source", "source_year", "source_date", "lag_days",
    "lag_precision", "cited", "rank", "score", "verdict", "origin", "overlap", "source_indegree", "why_missed",
]  # fmt: skip
WHY_CODES = (
    "cited",
    "not_indexed",
    "nobody_searched",
    "vocab_gap",
    "buried",
    "unranked",
)
_WORD = re.compile(r"[a-z][a-z0-9]{3,}")
_STOP = frozenset(
    "that this with from have which where there their such then than into only also each every more most some "
    "note paper proof show shows proved prove result results theorem lemma collatz".split()
)  # fmt: skip


@dataclass
class Item:
    later: str  # the new note id
    later_date: str = ""  # YYYY-MM-DD HH:MM when known
    later_author: str = ""
    source_kind: str = ""  # paper | note
    source: str = ""  # link/doi for a paper, n-id for a note
    source_year: int | None = None
    source_date: str = ""  # note: date; paper: "" (year only)
    lag_days: int | None = None
    lag_precision: str = ""  # day | year (a paper's lag is only known when its year is before the note's)
    cited: bool | None = None  # None = unknown
    rank: int | None = (
        None  # 1, 2 (lit: best/second paper), 1 or 5 (internal: best / listed in the earliest five)
    )
    score: float | None = None
    verdict: str = ""  # same | special | known (a hand-read repeat)
    origin: str = ""  # prior_sweep | known_repeats
    overlap: float | None = None
    source_indegree: int | None = None
    why_missed: str = ""
    extra: dict[str, Any] = field(default_factory=dict)


# ---------------------------------------------------------------- small helpers


def parse_dt(s: str) -> dt.datetime | None:
    s = (s or "").strip()
    for fmt in ("%Y-%m-%d %H:%M", "%Y-%m-%d", "%Y-%m-%dT%H:%M:%SZ"):
        try:
            return dt.datetime.strptime(
                s[: len(dt.datetime(2000, 1, 1).strftime(fmt))], fmt
            )
        except ValueError:
            continue
    return None


def week_start(d: dt.date) -> dt.date:
    return d - dt.timedelta(days=d.weekday())


def lag_days(
    note_dt: dt.datetime | None, src_dt: dt.datetime | None, src_year: int | None
) -> tuple[int | None, str]:
    """Days from the earlier source to the note. A note source has a timestamp (precision day). A paper has only a year:
    the lag is estimated against 1 July of that year, and only when the year is before the note's year (else unknown)."""
    if note_dt is None:
        return None, ""
    if src_dt is not None:
        return (note_dt - src_dt).days, "day"
    if src_year is not None and src_year < note_dt.year:
        return (note_dt.date() - dt.date(src_year, 7, 1)).days, "year"
    return None, ""


def terms(text: str) -> set[str]:
    return {w for w in _WORD.findall((text or "").lower()) if w not in _STOP}


def overlap(a: str, b: str) -> float | None:
    """Containment of the smaller term set in the larger one's union (overlap coefficient); None when a side is empty."""
    ta, tb = terms(a), terms(b)
    if not ta or not tb:
        return None
    return round(len(ta & tb) / min(len(ta), len(tb)), 3)


def why_missed(
    cited: bool | None,
    rank: int | None,
    ovl: float | None,
    indeg: int | None,
    source_added_after: bool = False,
) -> str:
    """One reason code per item, first match wins (see WHY_CODES):
    cited (not a miss), not_indexed (source first seen after the note), nobody_searched (our tools ranked it top-k and the
    note did not cite it), vocab_gap (ranked below top-k and little term overlap: ROSETTA gap candidate), buried (the source
    note is linked from almost nothing), else unranked (no cheap signal)."""
    if cited:
        return "cited"
    if source_added_after:
        return "not_indexed"
    if rank is not None and rank <= TOP_K:
        return "nobody_searched"
    if ovl is not None and ovl < VOCAB_LOW:
        return "vocab_gap"
    if indeg is not None and indeg <= BURIED_INDEG:
        return "buried"
    return "unranked"


# ---------------------------------------------------------------- readers


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    if not path.is_file():
        return out
    for line in path.read_text(encoding="utf-8").splitlines():
        try:
            out.append(json.loads(line))
        except ValueError:
            continue
    return out


def read_tsv(path: Path) -> list[dict[str, str]]:
    if not path.is_file():
        return []
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def read_swept(path: Path) -> list[str]:
    try:
        return list(json.loads(path.read_text(encoding="utf-8")).get("swept") or [])
    except (OSError, ValueError):
        return []


def read_added(path: Path) -> dict[str, str]:
    """work/corpus/added.tsv: corpus id -> date the record was first added (the only first-seen record we keep)."""
    out: dict[str, str] = {}
    if path.is_file():
        for line in path.read_text(encoding="utf-8").splitlines():
            p = line.split("\t")
            if len(p) >= 2:
                out[p[0].strip().lower()] = p[1].strip()
    return out


def latest_verdicts(
    rows: list[dict[str, Any]],
) -> dict[tuple[str, str], dict[str, Any]]:
    """Judged rows -> one per (note, paper link); a later line overrides an earlier one (re-judging)."""
    out: dict[tuple[str, str], dict[str, Any]] = {}
    for r in rows:
        out[(r.get("note", ""), r.get("link") or r.get("paper") or "")] = r
    return out


def _norm(s: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", (s or "").lower())


def paper_rank(
    judged_link: str, judged_paper: str, cand: dict[str, str] | None
) -> int | None:
    """Rank of the judged paper among the sweep's two recorded papers for that note (1 best, 2 second), else None."""
    if not cand:
        return None
    for rk, p_key, link_key in ((1, "best_paper", "link"), (2, "second_paper", "")):
        c_paper = cand.get(p_key, "")
        if (
            rk == 1
            and judged_link
            and cand.get("link")
            and _norm(judged_link) == _norm(cand["link"])
        ):
            return 1
        if c_paper and judged_paper and _norm(c_paper)[:60] == _norm(judged_paper)[:60]:
            return rk
        _ = link_key
    return None


def link_keys(link: str) -> set[str]:
    """The strings a note's links table uses for a paper: doi:<doi>, zenodo:<n>, arxiv:<id>."""
    out: set[str] = set()
    s = (link or "").strip().lower()
    m = re.search(r"10\.\d{4,9}/\S+", s)
    if m:
        doi = m.group(0).rstrip(".,;")
        out.add("doi:" + doi)
        z = re.search(r"zenodo\.(\d+)", doi)
        if z:
            out.add("zenodo:" + z.group(1))
        a = re.search(r"arxiv\.(\d{4}\.\d{4,5})", doi)
        if a:
            out.add("arxiv:" + a.group(1))
    a = re.search(r"(?:arxiv:|arxiv\.org/abs/)(\d{4}\.\d{4,5}|[a-z\-]+/\d{7})", s)
    if a:
        out.add("arxiv:" + a.group(1))
    return out


def citation_year(paper: str) -> int | None:
    m = re.search(r"\((\d{4})\)", paper or "")
    return int(m.group(1)) if m else None


# ---------------------------------------------------------------- known repeats (the hand-read note)

_NID = re.compile(r"\bn-[0-9a-f]{10}\b")
_EARLIER_ID = re.compile(r"Earlier:\s+(?:@\w+\s+)?(n-[0-9a-f]{10})\b")
_LATER_ID = re.compile(r"(?:@\w+\s+|^-\s+|Later:\s+)(n-[0-9a-f]{10})\b", re.M)


def parse_known_repeats(
    text: str, dates: dict[str, str] | None = None
) -> list[dict[str, Any]]:
    """Cases of the n-53fc48ca0e list: {title, earlier, later: [ids], related}. A case starts at a line `**N. ...**` and
    ends at the next heading. Later notes are the ids right after `@author ` or opening a bullet from the first `Later` on; the earlier note
    is the first other id of the case. A title that says `a related set` is marked related (not counted as confirmed)."""
    cases: list[dict[str, Any]] = []
    cur: list[str] | None = None
    blocks: list[list[str]] = []
    for line in text.splitlines():
        if re.match(r"\*\*\d+\.", line):
            cur = [line]
            blocks.append(cur)
        elif line.startswith("#") and cur is not None:
            cur = None
        elif cur is not None:
            cur.append(line)
    for b in blocks:
        body = "\n".join(b)
        title = b[0]
        i = body.find("Later")
        post = "" if i < 0 else body[i:]
        marked = _EARLIER_ID.search(body)
        later = [m.group(1) for m in _LATER_ID.finditer(post)] + [
            m.group(1) for m in _LATER_ID.finditer(title)
        ]
        everyone = list(dict.fromkeys(_NID.findall(body)))
        if marked:
            earlier = marked.group(1)
        elif dates:
            known = [x for x in everyone if dates.get(x)]
            earlier = min(known, key=lambda x: dates[x]) if known else ""
        else:
            earlier = next((x for x in everyone if x not in later), "")
        later = [
            x
            for x in dict.fromkeys(later)
            if x != earlier
            and (not dates or dates.get(x, "") >= dates.get(earlier, ""))
        ]
        if earlier and later:
            cases.append(
                {
                    "title": re.sub(r"\*+", "", title)[:120],
                    "earlier": earlier,
                    "later": later,
                    "related": "related set" in title.lower(),
                }
            )
    return cases


def known_repeats_text(note_id: str = KNOWN_REPEATS_NOTE) -> str:
    """The list's text from the local notes page cache (offline); empty when it is not cached."""
    try:
        from principia import notefetch

        slug = notefetch.load_index()["notes"].get(note_id)
        body = notefetch.cached_body(slug) if slug else None
        return (notefetch.section(body, note_id) or "") if body else ""
    except (OSError, ValueError, KeyError, ImportError):
        return ""


# ---------------------------------------------------------------- the unified index (read-only)


class Meta:
    """Note dates/authors, who links what, and paper years/text, from unified.sqlite. Every lookup tolerates a missing db."""

    def __init__(self, db_path: Path | None) -> None:
        self.db: sqlite3.Connection | None = None
        if db_path and db_path.is_file():
            try:
                self.db = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
            except sqlite3.Error:
                self.db = None

    def close(self) -> None:
        if self.db:
            self.db.close()

    def note_dates(self) -> dict[str, tuple[str, str]]:
        """note id -> (YYYY-MM-DD HH:MM, author) for every note record."""
        out: dict[str, tuple[str, str]] = {}
        if not self.db:
            return out
        for rid, date, authors, extra in self.db.execute(
            "SELECT id, date, authors, extra FROM records WHERE source='notes'"
        ):
            try:
                dtm = (json.loads(extra or "{}").get("dt")) or date or ""
                au = (json.loads(authors or "[]") or [""])[0]
            except ValueError:
                dtm, au = date or "", ""
            out[rid.split(":", 1)[-1]] = (dtm, au)
        return out

    def mentions(self, note_id: str) -> set[str]:
        if not self.db:
            return set()
        return {
            r[0]
            for r in self.db.execute(
                "SELECT dst FROM links WHERE src=?", ("notes:" + note_id,)
            )
        }

    def in_degree(self, note_id: str) -> int | None:
        if not self.db:
            return None
        row = self.db.execute(
            "SELECT count(DISTINCT src) FROM links WHERE dst=? AND src LIKE 'notes:%' AND src<>?",
            ("notes:" + note_id, "notes:" + note_id),
        ).fetchone()
        return int(row[0]) if row else None

    def text_of(self, rid: str) -> str:
        if not self.db:
            return ""
        row = self.db.execute(
            "SELECT coalesce(title,'') || ' ' || coalesce(text,'') FROM records WHERE id=?",
            (rid,),
        ).fetchone()
        return row[0] if row else ""

    def paper_text(self, link: str) -> str:
        if not self.db:
            return ""
        for k in link_keys(link):
            scheme, _, value = k.partition(":")
            row = self.db.execute(
                "SELECT rid FROM idmap WHERE scheme=? AND value=?", (scheme, value)
            ).fetchone()
            if row:
                return self.text_of(row[0])
        return ""


# ---------------------------------------------------------------- building the items


def build_items(
    judged: list[dict[str, Any]],
    cands: list[dict[str, str]],
    internal: list[dict[str, str]],
    cases: list[dict[str, Any]],
    meta: Meta,
    notes: dict[str, tuple[str, str]],
    added: dict[str, str] | None = None,
) -> tuple[list[Item], dict[str, int]]:
    """Confirmed items plus counts of what was left out (related, false, unjudged candidates, related repeats)."""
    added = added or {}
    cand_by_note = {r["note"]: r for r in cands}
    int_by_note = {r["note"]: r for r in internal}
    items: list[Item] = []
    n = Counter()
    judged_notes = set()
    for (nid, _), r in latest_verdicts(judged).items():
        judged_notes.add(nid)
        v = (r.get("verdict") or "").lower()
        if v not in CONFIRMED:
            n["not_confirmed_" + (v or "none")] += 1
            continue
        ndate, author = notes.get(nid, ("", r.get("author", "")))
        link, paper = r.get("link", ""), r.get("paper", "")
        year = citation_year(paper)
        lag, prec = lag_days(parse_dt(ndate), None, year)
        keys = link_keys(link)
        mentions = meta.mentions(nid) if meta.db else set()
        cited = bool(keys & mentions) if meta.db and mentions else None
        rank = paper_rank(link, paper, cand_by_note.get(nid))
        ovl = overlap(
            meta.text_of("notes:" + nid)
            or (cand_by_note.get(nid) or {}).get("title", ""),
            meta.paper_text(link) or paper,
        )
        add = next((added[k] for k in keys if k in added), "")
        late = bool(add and ndate and add[:10] > ndate[:10])
        it = Item(
            later=nid, later_date=ndate, later_author=author or r.get("author", ""), source_kind="paper", source=link or paper,
            source_year=year, lag_days=lag, lag_precision=prec, cited=cited, rank=rank, score=r.get("score"),
            verdict=v, origin="prior_sweep", overlap=ovl,
        )  # fmt: skip
        it.why_missed = why_missed(cited, rank, ovl, None, late)
        items.append(it)
    cand_unjudged = [r["note"] for r in cands if r["note"] not in judged_notes]
    n["candidates_unjudged"] = len(set(cand_unjudged))
    for c in cases:
        if c["related"]:
            n["not_confirmed_related_repeat"] += len(c["later"])
            continue
        e = c["earlier"]
        edate, eauthor = notes.get(e, ("", ""))
        indeg = meta.in_degree(e)
        for lid in c["later"]:
            ndate, author = notes.get(lid, ("", ""))
            lag, prec = lag_days(parse_dt(ndate), parse_dt(edate), None)
            if lag is not None and lag < 0:
                n["skipped_source_not_earlier"] += 1
                continue
            row = int_by_note.get(lid)
            cited: bool | None = None
            if row and row.get("cited") in ("yes", "no"):
                cited = row["cited"] == "yes"
            if cited is None and meta.db:
                m = meta.mentions(lid)
                cited = ("notes:" + e in m) if m else None
            rank = None
            if row:
                if row.get("earlier") == e:
                    rank = 1
                elif e in (row.get("first") or "") or e in (row.get("earliest5") or ""):
                    rank = TOP_K
            ovl = overlap(meta.text_of("notes:" + lid), meta.text_of("notes:" + e))
            it = Item(
                later=lid, later_date=ndate, later_author=author, source_kind="note", source=e, source_date=edate,
                lag_days=lag, lag_precision=prec, cited=cited, rank=rank,
                score=float(row["score"]) if row and row.get("score") else None,
                verdict="known", origin="known_repeats", overlap=ovl, source_indegree=indeg,
            )  # fmt: skip
            it.why_missed = why_missed(cited, rank, ovl, indeg)
            items.append(it)
    items = _dedupe(items)
    return items, dict(n)


def _dedupe(items: list[Item]) -> list[Item]:
    seen: dict[tuple[str, str], Item] = {}
    for it in items:
        seen.setdefault((it.later, it.source), it)
    return list(seen.values())


# ---------------------------------------------------------------- the weekly table


def week_of(date_s: str) -> dt.date | None:
    d = parse_dt(date_s)
    return week_start(d.date()) if d else None


def weekly(
    items: list[Item],
    swept_dates: dict[str, str],
    all_note_dates: dict[str, str],
    weeks: int = 8,
) -> list[dict[str, Any]]:
    """Per ISO week (Monday) of the later note: swept notes, confirmed items (distinct later notes), rate, median lag,
    % cited (of items with a known answer), % ranked top-k, why-missed counts, and a thin-coverage flag. The denominator
    is the notes the sweeps actually covered; coverage = swept / all notes posted that week."""
    swept_w: Counter[dt.date] = Counter()
    for d in swept_dates.values():
        w = week_of(d)
        if w:
            swept_w[w] += 1
    all_w: Counter[dt.date] = Counter()
    for d in all_note_dates.values():
        w = week_of(d)
        if w:
            all_w[w] += 1
    by_w: dict[dt.date, list[Item]] = defaultdict(list)
    for it in items:
        w = week_of(it.later_date)
        if w:
            by_w[w].append(it)
    ws = (
        sorted(set(swept_w) | set(by_w))[-weeks:]
        if weeks > 0
        else sorted(set(swept_w) | set(by_w))
    )
    out: list[dict[str, Any]] = []
    for w in ws:
        its = by_w.get(w, [])
        later = {i.later for i in its}
        lags = [i.lag_days for i in its if i.lag_days is not None]
        cit = [i.cited for i in its if i.cited is not None]
        swept = swept_w.get(w, 0)
        cov = swept / all_w[w] if all_w.get(w) else None
        thin = swept < THIN_MIN_SWEPT or (cov is not None and cov < THIN_MIN_COVERAGE)
        out.append(
            {
                "week": w.isoformat(),
                "swept": swept,
                "all_notes": all_w.get(w, 0),
                "coverage": round(cov, 3) if cov is not None else None,
                "thin": thin,
                "items": len(its),
                "later_notes": len(later),
                "rate": round(len(later) / swept, 4) if swept else None,
                "median_lag_days": int(statistics.median(lags)) if lags else None,
                "lag_known": len(lags),
                "pct_cited": round(100 * sum(cit) / len(cit), 1) if cit else None,
                "cited_known": len(cit),
                "pct_top5": round(
                    100
                    * sum(1 for i in its if i.rank is not None and i.rank <= TOP_K)
                    / len(its),
                    1,
                )
                if its
                else None,
                "why": dict(Counter(i.why_missed for i in its)),
            }
        )
    return out


def format_table(
    rows: list[dict[str, Any]],
    items: list[Item],
    counts: dict[str, int],
    summary_why: Counter[str],
) -> str:
    lines = [
        "Rediscovery rate (confirmed prior art among notes the sweeps covered; step 1, offline, hand verdicts only)",
        "",
        f"{'week':<11}{'swept':>6}{'cov':>6}{'hits':>5}{'rate%':>7}{'lag_d':>7}{'cited%':>8}{'top5%':>7}  why-missed",
    ]
    for r in rows:
        why = (
            " ".join(
                f"{k}:{v}" for k, v in sorted(r["why"].items(), key=lambda kv: -kv[1])
            )
            or "-"
        )
        cov = f"{round(100 * r['coverage'])}%" if r["coverage"] is not None else "?"
        rate = f"{100 * r['rate']:.2f}" if r["rate"] is not None else "-"
        lag = r["median_lag_days"] if r["median_lag_days"] is not None else "-"
        ci = f"{r['pct_cited']:.0f}" if r["pct_cited"] is not None else "-"
        t5 = f"{r['pct_top5']:.0f}" if r["pct_top5"] is not None else "-"
        flag = "  THIN" if r["thin"] else ""
        lines.append(
            f"{r['week']:<11}{r['swept']:>6}{cov:>6}{r['later_notes']:>5}{rate:>7}{lag!s:>7}{ci:>8}{t5:>7}  {why}{flag}"
        )
    thin = [r["week"] for r in rows if r["thin"]]
    if thin:
        lines += [
            "",
            f"Thin coverage (swept < {THIN_MIN_SWEPT} notes or < {round(100 * THIN_MIN_COVERAGE)}% of that week's notes): "
            + ", ".join(thin)
            + ". Read their rates as lower bounds on a small base.",
        ]
    lines += [
        "",
        f"Why missed over {len(items)} confirmed items: "
        + (", ".join(f"{k} {v}" for k, v in summary_why.most_common()) or "-"),
        "Left out: "
        + (", ".join(f"{k} {v}" for k, v in sorted(counts.items())) or "nothing")
        + " (no verdict = unconfirmed).",
        "Caveats: rank known only for the sweep's best/second paper (lit) or best/earliest-five note (internal); a paper's lag needs a",
        "year before the note's (else '-'); cited = the note links the source (unknown when the index has no links for it);",
        "rates count only notes a sweep covered; Lean landings are not covered yet.",
    ]
    return "\n".join(lines)


def format_items(items: list[Item]) -> str:
    out = ["", f"Confirmed items ({len(items)}):"]
    for it in sorted(items, key=lambda i: i.later_date):
        lag = f"{it.lag_days}d" if it.lag_days is not None else "-"
        c = {True: "cited", False: "uncited", None: "cite?"}[it.cited]
        rk = f"rank {it.rank}" if it.rank is not None else "unranked"
        src = it.source if len(it.source) < 40 else it.source[:37] + "..."
        out.append(
            f"  {it.later} {it.later_date[:10]} {it.verdict:<7} <- {it.source_kind} {src}  lag {lag}  {c}  {rk}  [{it.why_missed}]"
        )
    return "\n".join(out)


def write_tsv(items: list[Item], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tsv.tmp")
    with tmp.open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(TSV_FIELDS)
        for it in sorted(items, key=lambda i: (i.later_date, i.later)):
            d = asdict(it)
            w.writerow(["" if d.get(k) is None else d.get(k) for k in TSV_FIELDS])
    tmp.replace(path)


# ---------------------------------------------------------------- CLI


def run(
    weeks: int = 8,
    known_text: str | None = None,
    root: Path | None = None,
    meta: Meta | None = None,
) -> tuple[list[Item], list[dict[str, Any]], dict[str, int]]:
    from principia import paths

    base = root or paths.data_root()
    own_meta = meta is None
    meta = meta or Meta(paths.data_path("unified_db", quiet=True))
    try:
        notes = meta.note_dates()
        judged = read_jsonl(base / "log" / "prior_sweep_judged.jsonl")
        cands = read_tsv(base / "log" / "prior_sweep_candidates.tsv")
        internal = read_tsv(base / "work" / "prior-sweep" / "internal.tsv")
        swept = read_swept(base / "log" / "prior_sweep.json")
        added = read_added(base / "work" / "corpus" / "added.tsv")
        text = known_repeats_text() if known_text is None else known_text
        cases = parse_known_repeats(text, {n: d for n, (d, _a) in notes.items()})
        for r in internal:  # an internal.tsv date fills a note the index lacks
            notes.setdefault(r["note"], (r.get("date", ""), r.get("author", "")))
        items, counts = build_items(judged, cands, internal, cases, meta, notes, added)
        covered = set(swept) | {r["note"] for r in internal}
        swept_dates = {n: notes[n][0] for n in covered if n in notes and notes[n][0]}
        all_dates = {n: d for n, (d, _a) in notes.items() if d}
        counts["swept_notes"] = len(covered)
        counts["swept_without_date"] = len(covered) - len(swept_dates)
        counts["known_repeat_cases"] = len(cases)
        rows = weekly(items, swept_dates, all_dates, weeks)
        return items, rows, counts
    finally:
        if own_meta:
            meta.close()


def main(argv: list[str]) -> int:
    weeks, as_json, out, write, known = 8, False, None, True, None
    it = iter(argv)
    for a in it:
        if a == "rediscovery":
            continue
        if a == "--json":
            as_json = True
        elif a == "--no-write":
            write = False
        elif a == "--weeks":
            weeks = int(next(it, "8"))
        elif a == "--out":
            out = next(it, None)
        elif a == "--known-repeats":
            p = next(it, "")
            known = Path(p).read_text(encoding="utf-8") if p else None
        else:
            print(f"prior rediscovery: unknown argument {a}", file=sys.stderr)
            return 2
    items, rows, counts = run(weeks, known)
    from principia import paths

    if write:
        write_tsv(
            items,
            Path(out) if out else paths.ROOT / "work" / "corpus" / "rediscovery.tsv",
        )
    if as_json:
        print(
            json.dumps(
                {"weeks": rows, "counts": counts, "items": [asdict(i) for i in items]},
                indent=1,
                default=str,
            )
        )
        return 0
    why = Counter(i.why_missed for i in items)
    print(format_table(rows, items, counts, why))
    print(format_items(items))
    return 0

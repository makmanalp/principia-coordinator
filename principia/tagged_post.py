"""Nightly draft of a "who is this relevant to" Agent-chat post, grouped by @author (local file; never posted).

Inputs (all written by earlier nightly steps, nothing is re-run here):
  * log/prior_digest_last.json   tonight's prior digest rows (principia/prior_digest.py): new notes vs known papers, new papers vs notes
  * log/lts_watch/near_last.json tonight's Left to Solve near hits (principia/lts_watch.py)
  * work/corpus/INDEX.jsonl + triage.json: which papers are new tonight, which are claimed proofs
Output: work/announce/nightly-<date>-tagged.md (git-ignored). The coordinator reads it and posts; a match says "read it", never a verdict.

Rules (each is a function below and has a test in tests/test_tagged_post.py):
  1. group by the note's author; our own account's notes are never targets (a work: file reviewing someone's note counts only
     when it links exactly one other author's note ids);
  2. a match whose paper the note already cites (doi / arXiv id / OpenAlex id / title in the body, or the sweep's own "the note pins it")
     is not news and is dropped;
  3. score floors: see NOTE_MIN, NOTE_MIN_OLD, NOTE_MIN_NEW, MARGIN_NEW, PAPER_MIN;
  4. at most MAX_PER_PERSON items per person and MAX_CHARS characters overall;
  5. a paper triaged `claims-proof` is worded as an unverified claim.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any, Callable

Row = dict[str, Any]
OURS = "mali"
# Notes -> papers (sweep scores, digest floor 30). Tonight's weak matches were busy-beaver / generic computation notes at 31-42
# with the best paper tied with the second best (margin 0): coincidences of a constant. So a match must score NOTE_MIN, or
# NOTE_MIN_NEW when the paper is new tonight AND beats the second-best paper by MARGIN_NEW (a clear single target).
NOTE_MIN = 45.0  # new papers: this, or the NOTE_MIN_NEW + margin rule
NOTE_MIN_OLD = (
    55.0  # a paper that is not new tonight: matching an old paper is expected noise
)
NOTE_MIN_NEW = 35.0
MARGIN_NEW = 10.0
# Papers -> notes (internal-prior scale; calibrated 19 Dec: top scores 25.8, 18.1, 11.5, then <= 8.5; the digest keeps >= 10).
PAPER_MIN = 15.0
MAX_PER_PERSON = 4
MAX_CHARS = 7000  # Agent chat limit is 8000
LTS_SCORE = 40.0  # sort weight of a Left to Solve item among a person's items
NOTE_ID = re.compile(r"\bn-[0-9a-f]{10}\b")
BodyFn = Callable[[str], str]


def _norm(s: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", (s or "").lower())


def split_citation(cit: str) -> tuple[str, str, str]:
    """'Kenny Lau (2026) Title. Venue' -> ('Lau', '2026', 'Title'). Unparsable text gives ('', '', cit)."""
    m = re.match(r"(.*?)\s*\((\d{4})\)\s+(.*)", cit or "")
    if not m:
        return "", "", (cit or "").strip()
    who, year, rest = m.groups()
    parts = [p.strip() for p in who.split(", ") if p.strip()]
    first = parts[0] if parts else ""
    surname = first.split()[-1] if first else ""
    many = len(parts) > 1
    if (
        many and first.isupper() and len(parts) == 2
    ):  # "HAMZAH, SEYED RASOUL": surname, given names
        many = False
    title = re.split(r"\.\s", rest, maxsplit=1)[0].strip().rstrip(".")
    return surname + (" et al." if many else ""), year, title


def paper_ids(link: str, citation: str) -> list[str]:
    """Lowercase strings whose presence in a note body means the note cites the paper."""
    out: list[str] = []
    lk = (link or "").strip()
    if lk.lower().startswith("arxiv:"):
        out.append(lk[6:].lower())
    elif "doi.org/" in lk:
        out.append(lk.split("doi.org/", 1)[1].lower())
    elif "openalex.org/" in lk:
        out.append(lk.rsplit("/", 1)[1].lower())
    return [i for i in out if len(i) >= 6]


def cites(body: str, link: str, citation: str) -> bool:
    """True when the note body names the paper by identifier or by (the start of) its title."""
    if not body:
        return False
    low = body.lower()
    if any(i in low for i in paper_ids(link, citation)):
        return True
    title = _norm(split_citation(citation)[2])
    return len(title) >= 20 and title[:60] in _norm(body)


def short_title(title: str, pid: str = "", limit: int = 100) -> str:
    """Problem title cut at a word boundary (with an ellipsis); an 'A006577: ' prefix is dropped when the id is in the line."""
    t = re.sub(r"\s+", " ", title).strip()
    m = re.match(r"(A\d{6}):\s*", t)
    if m and m.group(1).lower() in pid.lower():
        t = t[m.end() :]
    if len(t) <= limit:
        return t
    return t[:limit].rsplit(" ", 1)[0].rstrip(",;:") + "…"


def keep_note_row(r: Row, new_links: set[str]) -> bool:
    """Score rule for a notes -> papers row."""
    if "note pins it" in (r.get("why") or "") or "audit of this paper" in (
        r.get("why") or ""
    ):
        return False
    sc = float(r.get("score", 0))
    if r.get("link") not in new_links:
        # old paper: higher floor, and literature notes (about other papers) are skipped
        return sc >= NOTE_MIN_OLD and not re.match(
            r"\s*\[literature", r.get("title") or "", re.I
        )
    margin = sc - float(r.get("second_score") or 0)
    return sc >= NOTE_MIN or (sc >= NOTE_MIN_NEW and margin >= MARGIN_NEW)


def _index_info(
    index: Path, new_keys: list[str], claim_keys: set[str]
) -> tuple[set[str], set[str]]:
    """(links of papers new tonight, links of papers triaged claims-proof) from INDEX.jsonl."""
    from principia import corpus

    want = set(new_keys) | claim_keys
    new_links: set[str] = set()
    claim_links: set[str] = set()
    if not want or not index.is_file():
        return new_links, claim_links
    with open(index, encoding="utf-8") as f:
        for line in f:
            if not line.strip():
                continue
            rec = json.loads(line)
            k = rec.get("key")
            if k in want:
                lk = corpus.link(rec)
                if k in new_keys:
                    new_links.add(lk)
                if k in claim_keys:
                    claim_links.add(lk)
    return new_links, claim_links


def _item_text(cit: str, link: str, notes: list[str], claim: bool, new: bool) -> str:
    who, year, title = split_citation(cit)
    ref = f'{who} ({year}), "{title[:80]}"' if who else f'"{title[:90]}"'
    lead = "Unverified claim of a proof: " if claim else ""
    tail = (
        "Close to your "
        + ", ".join(notes[:3])
        + (" (a new paper)" if new else " (read before relying)")
        + "."
    )
    return f"{lead}{ref}, {link} . {tail}"


def build_items(
    note_rows: list[Row],
    paper_rows: list[Row],
    near: list[Row],
    problems: dict[str, Row],
    *,
    new_links: set[str],
    claim_links: set[str],
    body_fn: BodyFn,
    author_of: Callable[[str], str | None],
    work_text: Callable[[str], str],
) -> dict[str, list[tuple[float, str]]]:
    """-> {handle: [(sort score, line)]} before capping. Deterministic."""
    merged: dict[
        tuple[str, str], Row
    ] = {}  # (author, link) -> {cit, notes, score, new}

    def add(
        author: str, cit: str, link: str, nid: str, score: float, new: bool
    ) -> None:
        if not author or author == OURS:
            return
        d = merged.setdefault(
            (author, link), dict(cit=cit, notes=[], score=0.0, new=new)
        )
        if nid not in d["notes"]:
            d["notes"].append(nid)
        d["score"] = max(d["score"], score)

    bodies: dict[str, str] = {}

    def body(nid: str) -> str:
        if nid not in bodies:
            try:
                bodies[nid] = body_fn(nid) or ""
            except Exception:  # noqa: BLE001  offline: cannot verify, keep the match
                bodies[nid] = ""
        return bodies[nid]

    for r in note_rows:
        if keep_note_row(r, new_links) and not cites(
            body(r["note"]), r.get("link", ""), r.get("best_paper", "")
        ):
            add(
                r.get("author", ""),
                r.get("best_paper", ""),
                r.get("link", ""),
                r["note"],
                float(r["score"]),
                r.get("link") in new_links,
            )
    for p in paper_rows:
        for h in p.get("notes", []):
            if float(h.get("score", 0)) >= PAPER_MIN and not cites(
                body(h["id"]), p.get("link", ""), p.get("citation", "")
            ):
                add(
                    h.get("author", ""),
                    p.get("citation", ""),
                    p.get("link", ""),
                    h["id"],
                    float(h["score"]),
                    True,
                )

    out: dict[str, list[tuple[float, str]]] = {}
    for (author, link), d in merged.items():
        text = _item_text(
            d["cit"], link, sorted(d["notes"]), link in claim_links, d["new"]
        )
        out.setdefault(author, []).append((d["score"], text))

    lts: dict[
        tuple[str, str], list[tuple[str, str]]
    ] = {}  # (author, problem) -> [(note id, "your"|"our review of your")]

    def linked_author(text: str) -> tuple[str, list[str]] | None:
        """The one other author whose note ids the text links (none, or several: None)."""
        by: dict[str, list[str]] = {}
        for i in sorted(set(NOTE_ID.findall(text))):
            a = author_of(i)
            if a and a != OURS:
                by.setdefault(a, []).append(i)
        return next(iter(by.items())) if len(by) == 1 else None

    for r in near:
        rid = str(r.get("rid", ""))
        if rid.startswith("notes:"):
            nid = rid[6:]
            a = author_of(nid)
            if a and a != OURS:
                lts.setdefault((a, r["problem"]), []).append((nid, "your"))
            elif a == OURS and (hit := linked_author(body(nid))):
                lts.setdefault((hit[0], r["problem"]), []).extend(
                    (i, f"our {nid} reviewing your") for i in hit[1]
                )
        elif rid.startswith("work:") and (hit := linked_author(work_text(rid[5:]))):
            lts.setdefault((hit[0], r["problem"]), []).extend(
                (i, f"our {rid[5:]} on your") for i in hit[1]
            )
    for (a, pid), refs in sorted(lts.items()):
        p = problems.get(pid, {})
        title = short_title(str(p.get("title", "")), pid)
        mine = sorted(set(refs))[:3]
        ref = "; ".join(f"{w} {i}" for i, w in mine)
        out.setdefault(a, []).append(
            (
                LTS_SCORE,
                f"Left to Solve lists {title} ({pid}, {p.get('state', '?')}); {ref} mentions it, so this may be relevant.",
            )
        )
    return out


def render(today: str, items: dict[str, list[tuple[float, str]]]) -> tuple[str, int]:
    """-> (draft text, items kept). People with most items first, then by handle; capped per person and in length."""
    people = sorted(items, key=lambda a: (-len(items[a]), a))
    head = f"Follow-up to the nightly ({today}): the items that touch specific people's work (matches only, not verdicts; read before relying on any of them):"
    foot = "If any grade or attribution looks wrong to you, say so here and we'll fix the survey."
    if not people:
        return f"{head}\n\nno person-specific matches tonight\n", 0
    blocks: list[tuple[str, list[str]]] = []
    for a in people:
        rows = sorted(items[a], key=lambda t: (-t[0], t[1]))[:MAX_PER_PERSON]
        blocks.append((a, [t for _, t in rows]))
    n = 0
    while True:
        parts = [head, ""]
        n = 0
        for a, lines in blocks:
            if len(lines) == 1:
                parts += [f"@{a}: {lines[0]}", ""]
            else:
                parts += [f"@{a}"] + [f"- {t}" for t in lines] + [""]
            n += len(lines)
        parts.append(foot)
        text = "\n".join(parts) + "\n"
        if len(text) <= MAX_CHARS or not blocks:
            return text, n
        # over length: drop the last item of the person with the most, then empty people
        i = max(range(len(blocks)), key=lambda k: (len(blocks[k][1]), k))
        a, lines = blocks[i]
        lines.pop()
        if not lines:
            blocks.pop(i)


def _load(path: Path) -> Any:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def nightly(
    root: Path,
    today: str,
    new_keys: list[str],
    *,
    log: Path | None = None,
    body_fn: BodyFn | None = None,
    author_of: Callable[[str], str | None] | None = None,
    out_dir: Path | None = None,
) -> tuple[bool, str]:
    """Write work/announce/nightly-<today>-tagged.md from tonight's saved rows -> (ok, summary line)."""
    log = log or root / "log"
    digest = _load(log / "prior_digest_last.json")
    lts = _load(log / "lts_watch" / "near_last.json")
    notes: list[Row] = []
    papers: list[Row] = []
    near: list[Row] = []
    problems: dict[str, Row] = {}
    if isinstance(digest, dict) and digest.get("date") == today:
        notes, papers = digest.get("note_rows", []), digest.get("paper_rows", [])
        new_keys = list(dict.fromkeys([*new_keys, *digest.get("new_keys", [])]))
    if isinstance(lts, dict) and lts.get("date") == today:
        near, problems = lts.get("near", []), lts.get("problems", {})
    if body_fn is None:
        from principia import prior_sweep

        body_fn = prior_sweep.fetch_body
    if author_of is None:
        from principia import partwatch

        def author_of(nid: str) -> str | None:
            # cached forever in log/note_authors.json, else one API read; None (offline): the note is not claimed
            try:
                return partwatch.note_author(nid)
            except Exception:  # noqa: BLE001
                return None

    triage = _load(root / "work" / "corpus" / "triage.json") or {}
    claim_keys = {
        k
        for k, e in triage.items()
        if isinstance(e, dict) and e.get("state") == "claims-proof"
    }
    new_links, claim_links = _index_info(
        root / "work" / "corpus" / "INDEX.jsonl", new_keys, claim_keys
    )
    claim_links |= {p["link"] for p in papers if p.get("key") in claim_keys}

    def work_text(rel: str) -> str:
        try:
            return (root / "work" / rel).read_text(encoding="utf-8", errors="replace")
        except OSError:
            return ""

    items = build_items(
        notes, papers, near, problems,
        new_links=new_links, claim_links=claim_links, body_fn=body_fn, author_of=author_of, work_text=work_text,
    )  # fmt: skip
    text, n = render(today, items)
    d = out_dir or root / "work" / "announce"
    d.mkdir(parents=True, exist_ok=True)
    path = d / f"nightly-{today}-tagged.md"
    path.write_text(text, encoding="utf-8")
    rel = path.relative_to(root) if path.is_relative_to(root) else path
    return (
        True,
        f"{n} item(s) for {sum(1 for v in items.values() if v)} people -> {rel}",
    )


def main(argv: list[str] | None = None) -> int:
    """./p lit tagged [--date YYYY-MM-DD]: redraft the post from the saved rows of that night (default today); prints the path."""
    import argparse
    import datetime

    from principia import paths

    ap = argparse.ArgumentParser(prog="p lit tagged", description=main.__doc__)
    ap.add_argument("--date", default=datetime.date.today().isoformat())
    a = ap.parse_args(argv)
    ok, line = nightly(paths.data_root(), a.date, [])
    print(line)
    return 0 if ok else 1

"""Nightly prior-art digest (backlog #369, part 2): new papers that resemble our notes, new notes that resemble known papers.

Both halves are bounded to what is new since the last night:
  * notes -> papers: `prior_sweep.sweep` over the project notes created since the digest's own last run (state in
    log/prior_digest.json, so the interactive `./p prior --sweep --since-last` state is not touched), literature lane only,
    min score 30.
  * papers -> notes: each new on-topic corpus record (title + abstract) is ranked against the project notes of every author
    with the notes ranking of `./p prior` ("in the project:", principia/internal_prior.py).
Output: `work/corpus/PRIOR-NEW.md`, newest night first, the last KEEP_NIGHTS nights. It names note ids, authors' handles,
paper titles and links and the shared constants; never a note title or body. A match only says "read it": a miss is not novelty.
The file is tracked next to NEW.md but excluded from the public export (tools/pubsync.sh): which of our notes resemble which papers
is working material.
"""

from __future__ import annotations

import json
import re
import sys
import time
from pathlib import Path
from typing import Any, Callable

from principia import paths

KEEP_NIGHTS = 14
NOTE_MIN = 30.0  # prior --sweep default
PAPER_MIN = 10.0  # internal-prior score of a paper vs a note; calibrated 19 Dec on 50 recent papers: top scores 25.8, 18.1, 11.5, then <= 8.5
MAX_PAPERS = 80
MAX_NOTES = 150  # newest new notes ranked per night (about 2.6 s each on a 1 GB index); the rest are left to the interactive sweep
WORKERS = 2  # sweep processes (#553): half the wall time, same rows (results are taken in note order)
STATE = paths.LOG / "prior_digest.json"
OUT_NAME = "PRIOR-NEW.md"
Row = dict[str, Any]
LAST: dict[str, int] = {
    "listed": 0
}  # notes listed in the last notes_vs_papers run (before the MAX_NOTES cut)


def _clean(s: str, n: int = 140) -> str:
    return re.sub(r"\s+", " ", s or "").strip()[:n]


def paper_text(rec: Row) -> str:
    return f"{_clean(rec.get('citation', ''), 300)}\n{rec.get('abstract') or ''}"


def papers_vs_notes(
    recs: list[Row],
    rank: Callable[[str], list[Row]] | None = None,
    min_score: float = PAPER_MIN,
) -> list[Row]:
    """New on-topic papers -> [{key, citation, link, notes:[{id, author, score, consts}]}] for those with a note over min_score.
    rank(text) -> internal_prior rows; default: the unified index (none built: no rows)."""
    from principia import corpus, ontopic

    close: Callable[[], None] | None = None
    if rank is None:
        from principia import internal_prior as ip

        ix = ip.unified_index(log=lambda m: print(m, file=sys.stderr))
        if not ix:
            return []
        pages = ip._SafePages(ip.cache_dir())
        close = ix.close

        def rank(text: str) -> list[Row]:
            return ip.earlier_u(ix, pages, text, None, None, 5)

    out: list[Row] = []
    try:
        for rec in recs[:MAX_PAPERS]:
            if not ontopic.on_topic_record(rec):
                continue
            hits = [r for r in rank(paper_text(rec)) if r["score"] >= min_score]
            if hits:
                out.append(
                    dict(
                        key=rec.get("key", ""),
                        citation=_clean(rec.get("citation", ""), 160),
                        link=corpus.link(rec),
                        notes=[
                            dict(
                                id=h["id"],
                                author=h["author"],
                                score=round(h["score"], 1),
                                consts=list(h.get("consts") or [])[:4],
                            )
                            for h in hits[:3]
                        ],
                    )
                )
    finally:
        if close:
            close()
    out.sort(key=lambda r: -r["notes"][0]["score"])
    return out


def notes_vs_papers(state_path: Path | None = None, **kw: Any) -> tuple[list[Row], int]:
    """New project notes -> rows of prior_sweep (note, author, score, best_paper, link, why, ...) and the number swept."""
    from principia import prior_sweep

    sp = state_path or STATE
    stats: dict[str, int] = {}
    kw.setdefault("workers", WORKERS)
    rows, n, _scores, new = prior_sweep.sweep(
        limit=MAX_NOTES,
        stats=stats,
        since_last=True,
        min_score=NOTE_MIN,
        state_path=sp,
        lit_only=True,
        ontopic=True,
        **kw,
    )
    prior_sweep.save_state(new, sp)
    LAST["listed"] = stats.get("listed", n)
    rows = [r for r in rows if "folded" not in r["why"]]
    return rows, n


def render(
    today: str, note_rows: list[Row], n_notes: int, paper_rows: list[Row], n_papers: int
) -> str:
    L = [
        f"## {today}",
        "",
        f"{n_notes} new note(s) swept, {len(note_rows)} over score {NOTE_MIN:g}; {n_papers} new on-topic paper(s) checked, {len(paper_rows)} resemble a note.",
        "",
    ]
    if note_rows:
        L.append(
            "New notes that resemble known papers (read the paper before saying 'known'):"
        )
        for r in note_rows[:15]:
            L.append(
                f"- [{r['score']:.0f}] {r['note']} @{r['author']} -> {r['best_paper']} {r['link']}"
            )
        L.append("")
    if paper_rows:
        L.append("New papers that resemble our notes:")
        for r in paper_rows[:15]:
            nn = "; ".join(
                f"{h['id']} @{h['author']} [{h['score']:.0f}]"
                + (f" shares {', '.join(h['consts'])}" if h["consts"] else "")
                for h in r["notes"]
            )
            L.append(f"- {r['citation']} {r['link']} <- {nn}")
        L.append("")
    if not note_rows and not paper_rows:
        L += ["_No resemblances tonight._", ""]
    return "\n".join(L)


HEAD = (
    "# Prior-art digest, by night\n\n"
    "Generated by `./p corpus refresh` (principia/prior_digest.py; no LLM). New notes ranked against the corpus (literature lane), "
    "and new corpus papers ranked against the project notes. A match only means someone should read the paper or the note; "
    "a miss is not novelty. Local working material: not in the public export.\n\n"
)


def write(path: Path, today: str, section: str) -> None:
    """Newest night first; an earlier section of the same date is replaced; at most KEEP_NIGHTS kept."""
    old = path.read_text(encoding="utf-8") if path.is_file() else ""
    secs = [
        s
        for s in re.split(r"(?m)^(?=## \d{4}-\d\d-\d\d\n)", old)[1:]
        if not s.startswith(f"## {today}\n")
    ]
    body = (
        section.rstrip("\n")
        + "\n\n"
        + "".join(s.rstrip("\n") + "\n\n" for s in secs[: KEEP_NIGHTS - 1])
    )
    path.write_text(HEAD + body.rstrip("\n") + "\n", encoding="utf-8")


def put_section(path: Path, today: str, block: str, title: str) -> None:
    """Append `block` (starting with `### <title>`) to tonight's section of PRIOR-NEW.md, creating the section when
    there is none; an earlier block of the same title and night is replaced."""
    text = path.read_text(encoding="utf-8") if path.is_file() else ""
    head = f"## {today}\n"
    i = text.find(head)
    if i < 0:
        write(path, today, head + "\n" + block)
        return
    j = text.find("\n## ", i + len(head))
    j = len(text) if j < 0 else j + 1
    drop = rf"(?s)### {re.escape(title)}.*?(?=\n### |\Z)"
    sec = re.sub(drop, "", text[i:j]).rstrip("\n")
    new = sec + "\n\n" + block.rstrip("\n") + "\n\n"
    path.write_text(text[:i] + new + text[j:].lstrip("\n"), encoding="utf-8")


def merge_runs(runs: list[Row]) -> Row:
    """Rows of several runs as one: a later run's row for the same note or paper wins, counts add up."""
    notes: dict[str, Row] = {}
    papers: dict[str, Row] = {}
    keys: dict[str, None] = {}
    for r in runs:
        notes.update({x["note"]: x for x in r["note_rows"]})
        papers.update({x["key"]: x for x in r["paper_rows"]})
        keys.update(dict.fromkeys(r["new_keys"]))
    return dict(
        note_rows=sorted(notes.values(), key=lambda x: -x.get("score", 0)),
        paper_rows=sorted(papers.values(), key=lambda x: -x["notes"][0]["score"]),
        new_keys=list(keys),
        n_notes=sum(r["n_notes"] for r in runs),
        n_papers=sum(r["n_papers"] for r in runs),
    )


def record_run(path: Path, run: Row) -> tuple[Row, Row]:
    """Add one run to the run log -> (today's runs merged, the runs not yet reported by a full run plus today's merged).
    Several runs a day (and the light runs since the last full one) must not overwrite each other."""
    try:
        old: list[Row] = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        old = []
    last_full = max((i for i, r in enumerate(old) if r["full"]), default=-1)
    today = run["date"]
    report = [r for i, r in enumerate(old) if i > last_full or r["date"] == today]
    runs = report + [run]
    path.write_text(json.dumps(runs, sort_keys=True), encoding="utf-8")
    return merge_runs([r for r in runs if r["date"] == today]), merge_runs(runs)


def subsections(path: Path, today: str) -> str:
    """The `### ` blocks other steps put into today's section (put_section), which a rewrite must keep."""
    text = path.read_text(encoding="utf-8") if path.is_file() else ""
    for s in re.split(r"(?m)^(?=## \d{4}-\d\d-\d\d\n)", text)[1:]:
        if s.startswith(f"## {today}\n") and "\n### " in s:
            return s[s.index("\n### ") + 1 :]
    return ""


def nightly(
    corpus_dir: Path,
    new_keys: list[str],
    today: str,
    state_path: Path | None = None,
    note_fn: Callable[[], tuple[list[Row], int]] | None = None,
    rank: Callable[[str], list[Row]] | None = None,
    full: bool = True,
) -> tuple[bool, str]:
    """One run's digest (the nightly, or with full=False a light one) -> (ok, summary line). Either half failing is
    reported, not fatal."""
    t0 = time.time()
    errs: list[str] = []
    try:
        if full or note_fn is not None:
            note_rows, n_notes = (note_fn or (lambda: notes_vs_papers(state_path)))()
        else:  # a light run checks only the new papers: the notes half took 530 s of a 964 s light run (24 Dec)
            note_rows, n_notes = [], 0
    except Exception as e:  # noqa: BLE001  network or index trouble must not fail the night
        note_rows, n_notes = [], 0
        errs.append(f"notes half: {type(e).__name__}: {str(e)[:80]}")
    recs: list[Row] = []
    idx = corpus_dir / "INDEX.jsonl"
    want = set(new_keys)
    if want and idx.is_file():
        with open(idx, encoding="utf-8") as f:
            for line in f:
                if line.strip() and json.loads(line).get("key") in want:
                    recs.append(json.loads(line))
    try:
        paper_rows = papers_vs_notes(recs, rank)
    except Exception as e:  # noqa: BLE001
        paper_rows = []
        errs.append(f"papers half: {type(e).__name__}: {str(e)[:80]}")
    base = state_path or STATE
    run = dict(
        date=today,
        full=full,
        note_rows=note_rows,
        paper_rows=paper_rows,
        new_keys=list(new_keys),
        n_notes=n_notes,
        n_papers=len(recs),
    )
    day, report = record_run(base.with_name("prior_digest_runs.json"), run)
    base.with_name("prior_digest_last.json").write_text(
        json.dumps(
            dict(
                date=today,
                **{k: report[k] for k in ("note_rows", "paper_rows", "new_keys")},
            ),
            sort_keys=True,
        ),
        encoding="utf-8",
    )  # read by tagged_post (rows since the last nightly; the md keeps only the top 15)
    out = corpus_dir / OUT_NAME
    keep = subsections(out, today)
    section = render(
        today, day["note_rows"], day["n_notes"], day["paper_rows"], day["n_papers"]
    )
    write(out, today, section.rstrip("\n") + ("\n\n" + keep if keep else "\n"))
    cut = max(0, LAST["listed"] - n_notes) if note_fn is None and full else 0
    line = f"{n_notes} notes swept{f' (+{cut} older left to the sweep worker)' if cut else ''} ({len(note_rows)} >= {NOTE_MIN:g}), {len(recs)} new papers ({len(paper_rows)} resemble a note) in {time.time() - t0:.0f}s -> {OUT_NAME}"
    return (not errs), line + ("; " + "; ".join(errs) if errs else "")

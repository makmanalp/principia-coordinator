"""#257: every live fetch appends newly seen papers to work/corpus/seen.jsonl (local-only, gitignored, never pushed).

One row per paper not seen before (by DOI / arXiv id / normalised title, against earlier rows and the corpus index):
{ts, source, query, id, doi, arxiv, title, year, abstract}. The next corpus snowball run folds them into INDEX.jsonl;
nothing writes the index at fetch time. PRINCIPIA_SEEN overrides the path ("" or "0" turns it off).
"""
import json
import os
import threading
import time

from principia import flags, paths

PAPER_SOURCES = {"arxiv", "zbmath", "crossref", "s2", "openalex", "exa", "cites", "refs", "hex", "anon"}
_LOCK = threading.Lock()
_KNOWN = [None]  # lazily loaded set of keys


def path():
    """The seen.jsonl to append to, or None when PRINCIPIA_SEEN turns it off. Local data: a worktree appends to the main
    checkout's file (#614), or what its searches found would be deleted with it."""
    if flags.get("PRINCIPIA_SEEN") in ("", "0"):
        return None
    return str(paths.data_path("seen"))


def keys_of(h):
    """Dedup keys of a hit: doi:, arxiv: and t:<normalised title> (titles of 15 chars or fewer are too generic)."""
    from principia import lit
    out = []
    if h.get("doi"):
        out.append("doi:" + str(h["doi"]).lower())
    if h.get("arxiv"):
        out.append("arxiv:" + str(h["arxiv"]).lower())
    t = lit._norm_title(h.get("title"))
    if len(t) > 15:
        out.append("t:" + t)
    return out


def _load(p):
    """Keys already known: every row of seen.jsonl plus the DOIs and arXiv ids of the corpus index (a missing file is
    empty)."""
    known = set()
    try:
        with open(p, encoding="utf-8") as f:
            for line in f:
                try:
                    known.update(keys_of(json.loads(line)))
                except ValueError:
                    continue
    except OSError:
        pass
    try:
        from principia import corpus
        with open(corpus.index_path(), encoding="utf-8") as f:
            for line in f:
                try:
                    r = json.loads(line)
                except ValueError:
                    continue
                ids = r.get("ids") or {}
                known.update(keys_of({"doi": ids.get("doi"), "arxiv": ids.get("arxiv"), "title": None}))
    except (OSError, ImportError):
        pass
    return known


def hook(src, q, opts, result):
    """Result hook: append the new papers of one live search (never raises into the search)."""
    p = path()
    if not p or src.name not in PAPER_SOURCES or not result.items:
        return
    with _LOCK:
        if _KNOWN[0] is None or _KNOWN[0][0] != p:
            _KNOWN[0] = (p, _load(p))
        known = _KNOWN[0][1]
        rows = []
        for h in result.items:
            ks = keys_of(h)
            if not ks or any(k in known for k in ks):
                continue
            known.update(ks)
            rows.append({"ts": time.strftime("%Y-%m-%dT%H:%M:%S", time.gmtime()), "source": src.name, "query": q,
                         "id": h.get("id"), "doi": h.get("doi"), "arxiv": h.get("arxiv"), "title": h.get("title"),
                         "year": h.get("year"), "abstract": h.get("abstract") or ""})
        if rows:
            try:
                os.makedirs(os.path.dirname(p), exist_ok=True)
                with open(p, "a", encoding="utf-8") as f:
                    for r in rows:
                        f.write(json.dumps(r, ensure_ascii=False) + "\n")
            except OSError:
                pass

"""Build the public, bibliographic-only tables of the prior-art corpus.

Writes work/corpus/papers.tsv: one row per paper with ids, a link, citation string, year,
refereed flag, access kind, snowball hop, OpenAlex cited-by count, in-corpus in/out
degree and PageRank over work/corpus/graph.tsv; and work/corpus/index_public.jsonl:
the same plus the abstract (as published by OpenAlex/arXiv/Zenodo). Full text and the
theorem statements extracted from it stay in the local cache (INDEX.jsonl,
work/library/*/text.txt).

Cards (work/result-cards/cards.jsonl, paraphrased) go in as a `cards` array per paper and an n_cards column.

Ranking quality (#260): `pagerank` is evidence-weighted and self-citation-proof; `pagerank_plain` is the old
unweighted value over all edges. (1) Edges whose citing and cited papers share an author (normalised "surname
initial", authors from snow.json, else the first author parsed from the citation string) are dropped.
(2) `tier` A refereed (not a repository deposit or a low-bar publisher: column venue_flag), B preprint with
machine-checked artifacts (Lean/Coq/Isabelle/... in title or abstract), C other, D claims a full proof or disproof of
the conjecture (principia/credibility.py claims_full_proof, the unified index's rule; D overrides A/B/C). (3) Each paper passes only
TIER_WEIGHT[tier] of its mass along its citations (the rest teleports), and teleport probability is proportional
to the same weight. Columns machine_checked, claims_full_proof, in_corpus_cited_by_others (citers not sharing an
author) are added; in_corpus_cited_by / in_corpus_cites stay the raw degrees. Metadata only, nothing from full text.

Usage: python3 -I work/corpus/build_public.py
"""
import io
import pathlib
import ast
import csv
import json
import re
import unicodedata
from pathlib import Path

HERE = Path(__file__).resolve().parent
PUBLIC = ("key", "citation", "year", "refereed", "access", "hop", "seed",
          "cited_by_count", "seeds_citing_or_cited")


TIER_WEIGHT = {"A": 1.0, "B": 0.8, "C": 0.4, "D": 0.05}

MACHINE_RE = re.compile(r"\bLean ?[34]?\b|\bmathlib\b|(?i:\bcoq\b|\brocq\b|\bisabelle\b|formally[- ]verified|"
                        r"kernel[- ]checked|machine[- ]checked|formali[sz]ed in)")
_COLLATZ = r"(?:collatz|3 ?x ?\+ ?1|syracuse|hailstone)"
FULL_PROOF_RE = re.compile(
    r"\b(?:(?:full |complete |simple |elementary |short |new |direct )?proof of the " + _COLLATZ + r" (?:conjecture|problem)\b(?!(?: conjecture| problem)? (?:for|in|on|under)\b)"
    r"|(?:we|this paper|this article|paper) (?:prove|proves|settle|settles|solve|solves|resolve|resolves|establish|establishes) "
    r"(?:the |that the |that )?" + _COLLATZ + r" (?:conjecture|problem)"
    r"|" + _COLLATZ + r" (?:conjecture|problem) is (?:true|proved|proven|solved|false|disproved)"
    r"|(?:resolution|solution|disproof|proof) of the " + _COLLATZ + r"\b(?!(?: conjecture| problem)? (?:for|in|on|under)\b)"
    r"|" + _COLLATZ + r" conjectures? proof\b)", re.I)


def machine_checked(text):
    return bool(MACHINE_RE.search(text or ""))


# A phrase match does not count when the 70 characters before it hedge, negate, assume or merely discuss
# ("not a proof of the Collatz conjecture", "any proof of", "assuming the Collatz conjecture is true", "if ...",
# "a claimed disproof", "implies"), or when it is followed by a restriction ("is true for all n < 2^68").
HEDGE_RE = re.compile(r"\b(?:not|no|nor|never|neither|any|assum\w*|suppos\w*|if|whether|implies|imply|"
                      r"hypothes\w*|conditional\w*|claim\w*|alleged|purported|would|could|should|towards?|"
                      r"approach\w*|attempt\w*|critique|critical|flaw\w*|error\w*|retracted|unproven|unprovable|"
                      r"opposite|toward|so[- ]called|survey|review|partial|did we)\b|n't|\bwithout\b", re.I)
RESTRICT_RE = re.compile(r"\s*(?:for|up to|below|in|on|under|when|holds|if|provided)\b|\s*,? (?:then|and|which) ", re.I)


# Any of these anywhere in title or abstract vetoes D: the paper is partial, a critique, a question, or restricted.
VETO_RE = re.compile(r"\b(?:partial|special|subsets?|critique|note on|claimed|circular|refut\w*|unprovable|undecidab\w*|"
                     r"heuristics?|numerical\w*|verification up to|for some sets?|possible|pathway)\b|\?|\bfor (?:all )?n\s*(?:<|\\le|≤|of the form)|\bfor all n of the form",
                     re.I)


# In the abstract (not the title) a match counts only after an affirmative first-person cue.
CUE_RE = re.compile(r"\b(?:we|i|this (?:paper|article|work|manuscript|document|preprint|note|study)|paper|article|"
                    r"manuscript)\b[^.;]{0,40}$", re.I)


def claims_full_proof(text, title_len=None):
    """True for an affirmative full-proof claim: a title match, or an abstract match after 'we/this paper ...'.
    title_len = length of the title/citation prefix of text (None: all of text is title). VETO_RE kills it."""
    text = text or ""
    if VETO_RE.search(text):
        return False
    for m in FULL_PROOF_RE.finditer(text):
        in_title = title_len is None or m.start() < title_len
        before = text[max(0, m.start() - 70):m.start()]
        if not in_title and not (CUE_RE.search(before) or re.match(r"(?:we|this|paper)\b", m.group(0), re.I)):
            continue
        if HEDGE_RE.search(before):
            continue
        if re.search(r"is (?:true|false)$", m.group(0), re.I) and RESTRICT_RE.match(text[m.end():m.end() + 20]):
            continue
        return True
    return False


_CITE = re.compile(r"^(?P<au>.*?)\s*\((?P<y>\d{4})\)\s*(?P<t>.+)$")


def _credibility():
    """principia/credibility.py (the unified index's rule), importable when this file runs as a script with -I."""
    import sys
    root = str(HERE.parent.parent if (HERE.parent.parent / "principia").is_dir() else Path(__file__).resolve().parents[2])
    if root not in sys.path:
        sys.path.insert(0, root)
    from principia import credibility
    return credibility


def venue_flag(citation, doi=""):
    """'repository' / 'low-bar' / '' (principia/credibility.py venue_class) for a citation 'Authors (year) Title. Venue'."""
    cr = _credibility()
    return cr.venue_class(doi or "", cr.venue_of(citation or ""))


def tier_of(refereed, text, title_len=None, doi=""):
    """Same tier as the unified index (principia/unified.py work_credibility): D if the title or an affirmative
    abstract sentence claims a full (dis)proof (principia/credibility.py claims_full_proof), else A refereed at a real
    venue (not a repository deposit or a low-bar publisher), B machine-checked, C the rest. text = citation + abstract;
    title_len = length of the citation prefix (None: all of text is the title)."""
    cr = _credibility()
    head = text if title_len is None else text[:title_len]
    abstract = "" if title_len is None else text[title_len:]
    m = _CITE.match(head.strip())
    title = m.group("t") if m else head
    if m and ". " in title:
        title = title.rsplit(". ", 1)[0]
    title = cr.title_notice(title)[0]  # "RETRACTED ARTICLE: A proof of ..." is judged on "A proof of ..."
    if cr.claims_full_proof(title, abstract):
        return "D"
    if refereed == "y" and not cr.venue_class(doi or "", cr.venue_of(head.strip())):
        return "A"
    return "B" if machine_checked(text) else "C"


def norm_author(name):
    """'Jeffrey C. Lagarias' / 'Lagarias, J.' -> 'lagarias j' (lowercase, no accents, surname + first initial)."""
    name = unicodedata.normalize("NFKD", name or "")
    name = "".join(c for c in name if not unicodedata.combining(c)).lower().replace(".", " ").strip()
    if "," in name:
        last, _, first = name.partition(",")
    else:
        parts = name.split()
        if not parts:
            return ""
        last, first = parts[-1], " ".join(parts[:-1])
    last = " ".join(last.split())
    first = first.split()
    return f"{last} {first[0][0]}" if first else last


def author_set(authors, citation=""):
    """Normalised author names; with no list, the first author parsed from 'Name (year) title...'."""
    names = list(authors or [])
    if not names:
        m = re.match(r"\s*(.+?)\s*\(\d{4}\)", citation or "")
        if m:
            names = [re.split(r"\s+et al\.?|,| and | & ", m.group(1))[0]]
    return {n for n in map(norm_author, names) if n}


def load_cards():
    """work/result-cards/cards.jsonl as {paper_key: [card, ...]} (paraphrased cards, public); {} when absent."""
    p = HERE.parent / "result-cards" / "cards.jsonl"
    out = {}
    if p.is_file():
        for l in io.StringIO(pathlib.Path(p).read_text()):
            if l.strip():
                c = json.loads(l)
                out.setdefault(c["paper_key"], []).append(c)
    return out


def pagerank(nodes, edges, d=0.85, iters=100):
    out = {n: [] for n in nodes}
    for a, b in edges:
        out[a].append(b)
    n = len(nodes)
    pr = {k: 1 / n for k in nodes}
    for _ in range(iters):
        sink = sum(pr[k] for k in nodes if not out[k]) / n
        new = {k: (1 - d) / n + d * sink for k in nodes}
        for a in nodes:
            if out[a]:
                share = d * pr[a] / len(out[a])
                for b in out[a]:
                    new[b] += share
        pr = new
    return pr


def pagerank_weighted(nodes, edges, weight, d=0.85, iters=100):
    """PageRank where node a passes only weight[a] (0..1) of its mass along its citations and the rest, like a
    dangling node's, teleports; teleport probability is proportional to weight. Sums to 1."""
    out = {n: [] for n in nodes}
    for a, b in edges:
        out[a].append(b)
    tot = sum(weight[k] for k in nodes)
    tele = {k: weight[k] / tot for k in nodes}
    pr = dict(tele)
    for _ in range(iters):
        leak = sum(pr[k] * (1 - weight[k] if out[k] else 1) for k in nodes)
        new = {k: (1 - d) * tele[k] + d * leak * tele[k] for k in nodes}
        for a in nodes:
            if out[a]:
                share = d * pr[a] * weight[a] / len(out[a])
                for b in out[a]:
                    new[b] += share
        pr = new
    return pr


def link(k, ids):
    if ids.get("doi"):
        return "https://doi.org/" + ids["doi"]
    if ids.get("arxiv"):
        return "https://arxiv.org/abs/" + ids["arxiv"]
    if ids.get("zenodo"):
        return "https://zenodo.org/records/" + str(ids["zenodo"])
    return "https://openalex.org/" + k if k.startswith("W") else ""


def main():
    rows = [json.loads(l) for l in io.StringIO(pathlib.Path(HERE / "INDEX.jsonl").read_text())]
    keys = {r["key"] for r in rows}
    edges = []
    with open(HERE / "graph.tsv") as f:
        for e in csv.DictReader(f, delimiter="\t"):
            if e.get("relation", "cites") == "cites" and e["from"] in keys and e["to"] in keys:
                edges.append((e["from"], e["to"]))
    nodes = sorted(keys)
    pr_plain = pagerank(nodes, edges)
    snow = {}
    try:
        snow = json.load(open(HERE / "snow.json")).get("nodes", {})
    except (OSError, ValueError):
        pass
    byk = {r["key"]: r for r in rows}
    auth = {k: author_set((snow.get(k) or {}).get("authors"), byk[k].get("citation", "")) for k in nodes}
    text = {k: (byk[k].get("citation") or "") + " " + (byk[k].get("abstract") or "") for k in nodes}
    tlen = {k: len(byk[k].get("citation") or "") for k in nodes}
    def _doi(r):
        ids = r.get("ids") or {}
        if isinstance(ids, str):
            try:
                ids = ast.literal_eval(ids)
            except (ValueError, SyntaxError):
                ids = {}
        return ids.get("doi") or ""
    tier = {k: tier_of(byk[k].get("refereed"), text[k], tlen[k], _doi(byk[k])) for k in nodes}
    venue = {k: venue_flag(byk[k].get("citation") or "", _doi(byk[k])) for k in nodes}
    clean = [(a, b) for a, b in edges if not (auth[a] & auth[b])]
    pr = pagerank_weighted(nodes, clean, {k: TIER_WEIGHT[tier[k]] for k in nodes})
    citers_other = {k: 0 for k in nodes}
    for a, b in clean:
        citers_other[b] += 1
    cards = load_cards()
    for k in sorted(set(cards) - keys):
        print(f"warning: cards for unknown paper key {k}")
    indeg = {k: 0 for k in nodes}
    outdeg = {k: 0 for k in nodes}
    for a, b in edges:
        outdeg[a] += 1
        indeg[b] += 1
    rows.sort(key=lambda r: -pr[r["key"]])
    with open(HERE / "papers.tsv", "w", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["rank", *PUBLIC, "doi", "arxiv", "zenodo", "url", "in_corpus_cited_by",
                    "in_corpus_cites", "in_corpus_cited_by_others", "tier", "machine_checked",
                    "claims_full_proof", "venue_flag", "pagerank", "pagerank_plain", "n_cards"])
        pub = open(HERE / "index_public.jsonl", "w")
        for i, r in enumerate(rows, 1):
            ids = r.get("ids") or {}
            if isinstance(ids, str):
                try:
                    ids = ast.literal_eval(ids)
                except (ValueError, SyntaxError):
                    ids = {}
            k = r["key"]
            url = link(k, ids) or r.get("url", "")
            w.writerow([i, *[str(r.get(c, "")).replace("\t", " ") for c in PUBLIC],
                        ids.get("doi", ""), ids.get("arxiv", ""), ids.get("zenodo", ""), url,
                        indeg[k], outdeg[k], citers_other[k], tier[k], machine_checked(text[k]),
                        tier[k] == "D", venue[k], f"{pr[k]:.6f}", f"{pr_plain[k]:.6f}", len(cards.get(k, []))])
            rec = {"rank": i, **{c: r.get(c, "") for c in PUBLIC},
                   "ids": {a: b for a, b in ids.items() if a != "oa"}, "url": url,
                   "abstract": r.get("abstract", ""), "in_corpus_cited_by": indeg[k],
                   "in_corpus_cites": outdeg[k], "in_corpus_cited_by_others": citers_other[k], "tier": tier[k],
                   "machine_checked": machine_checked(text[k]), "claims_full_proof": tier[k] == "D", "venue_flag": venue[k],
                   "pagerank": round(pr[k], 6), "pagerank_plain": round(pr_plain[k], 6), "cards": cards.get(k, [])}
            pub.write(json.dumps(rec, ensure_ascii=False) + "\n")
        pub.close()
    print(f"papers.tsv: {len(rows)} papers, {len(edges)} in-corpus citation edges ({len(clean)} after dropping self-citations), {sum(map(len, cards.values()))} cards")


if __name__ == "__main__":
    main()

"""Read-only census for IDS-WORKS-CONCEPTS.md: how many works do our manifestations collapse to?

Run:  python3 -I work/lit-design/proto/works_census.py [--main /path/to/main/checkout] [--samples OUT.tsv]

Reads (never writes) <main>/work/corpus/unified.sqlite (kind=work records), <main>/work/corpus/seen.jsonl,
<main>/work/library/INDEX.md and the paper-source hits cached under <main>/log/lit_cache/. Builds manifestations,
clusters them in two passes (strong ids, then title/author/year scoring with blocking) and prints counts.
"""
import argparse
import collections
import difflib
import glob
import json
import os
import re
import sqlite3
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "..")))
from principia import idents, textfold  # noqa: E402

PAPER_LIVE = ("arxiv", "zbmath", "crossref", "openalex", "hex", "anon", "rst", "exa", "tc", "enrich", "palomar")
STOP = set("a an and the of on in for to with by from its is are as at via some new note remark remarks".split())
_CITE = re.compile(r"^(?P<au>.*?)\s*\((?P<y>\d{4})\)\s*(?P<t>.+)$")


def clean_title(t):
    t = re.sub(r"\$|\\[a-z]+|[{}]", " ", t or "")
    t = textfold.fold(t)
    t = re.sub(r"3\s*[xn]\s*\+\s*1", " 3x1 ", t)
    return " ".join(re.findall(r"[a-z0-9]+", t))


def toks(t):
    if (t or "").startswith("(title withheld"):
        return []
    return [w for w in clean_title(t).split() if w not in STOP]


def surname(a):
    a = textfold.fold(a or "").strip()
    if "," in a:
        a = a.split(",")[0]
    else:
        a = a.split()[-1] if a.split() else ""
    return re.sub(r"[^a-z]", "", a)


def strong(ids):
    out = []
    for k, v in idents.strong_ids(ids):
        out.append(f"{k}:{v}")
    return out


def load(main):
    ms = []
    db = sqlite3.connect(f"file:{main}/work/corpus/unified.sqlite?mode=ro", uri=True)
    for rid, src, title, year, au, ids, sub in db.execute(
            "SELECT id, source, title, year, authors, ids, subkind FROM records WHERE kind='work'"):
        au = json.loads(au or "[]")
        t = title or ""
        if src == "corpus":
            m = _CITE.match(t)
            if m:
                t = m.group("t").rsplit(". ", 1)[0] if ". " in m.group("t") else m.group("t")
                au = au or [x.strip() for x in m.group("au").split(",") if x.strip()]
        ms.append(dict(mid=rid, src=src, title=t, year=year, au=au, ids=json.loads(ids or "{}"), sub=sub))
    seen_ids = set()
    rows = []
    for line in open(f"{main}/work/corpus/seen.jsonl"):
        try:
            rows.append(json.loads(line))
        except ValueError:
            pass
    for f in glob.glob(f"{main}/log/lit_cache/*.json"):
        try:
            d = json.load(open(f))
        except (ValueError, OSError):
            continue
        if isinstance(d, dict) and d.get("source") in PAPER_LIVE:
            rows.extend(h for h in d.get("hits") or [] if isinstance(h, dict))
    for h in rows:
        key = (h.get("source"), h.get("id") or h.get("url"))
        if key in seen_ids or not h.get("title"):
            continue
        seen_ids.add(key)
        ids = {}
        idents.add(ids, "doi", h.get("doi"))
        idents.add(ids, "arxiv", h.get("arxiv"))
        p = idents.parse(str(h.get("id") or ""))
        if p:
            idents.add(ids, *p)
        au = h.get("authors") or []
        au = au if isinstance(au, list) else [au]
        try:
            y = int(str(h.get("year"))[:4])
        except ValueError:
            y = None
        ms.append(dict(mid=f"live:{h['source']}:{h.get('id') or h.get('url')}", src="live:" + h["source"], title=h["title"],
                       year=y, au=au, ids=ids, sub="live"))
    for line in open(f"{main}/work/library/INDEX.md"):
        c = [x.strip() for x in line.split("|")]
        if len(c) < 5 or c[1] in ("key", "---") or c[1].startswith("-"):
            continue
        m = re.match(r"(.*?)\s*\((\d{4})", c[2])
        if c[3] in ("yes", "no", "NO") or len(c) <= 7:  # short row: | key | Authors (year), Title, venue; ids | ok | stub |
            title = re.sub(r"^.*?\(\d{4}[^)]*\),?\s*", "", c[2]).split(", ")[0]
            idtext = c[2]
        else:
            title, idtext = c[3], c[4]
        ids = idents.find_all(idtext)
        p = idents.parse(idtext.split()[0]) if idtext and idtext.split() else None
        if p:
            idents.add(ids, *p)
        ms.append(dict(mid=f"library:{c[1]}", src="library", title=title, year=int(m.group(2)) if m else None,
                       au=[m.group(1).split(",")[0]] if m else [], ids={k: v for k, v in ids.items() if k in idents.STRONG},
                       sub="library"))
    return ms


class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.p[max(a, b)] = min(a, b)


_ROMAN = re.compile(r"^(?=[ivxl]+$)m{0,3}(cm|cd|d?c{0,3})(xc|xl|l?x{0,3})(ix|iv|v?i{0,3})$")
_NUMW = {"one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "first", "second", "third"}


def marks(ts):
    """Tokens that distinguish parts or variants: roman numerals, numbers, number words (3x1 and years excluded)."""
    return {w for w in ts if w != "3x1" and (_ROMAN.match(w) or w.isdigit() or w in _NUMW)} - {"1"}


def title_sim(a, b):
    ta, tb = toks(a), toks(b)
    if not ta or not tb:
        return 0.0
    if marks(ta) != marks(tb):
        return 0.0  # "Part I" vs "Part II", "Collatz XII" vs "Collatz IX", "up to 10^10" vs "10^11": never the same work
    sa, sb = " ".join(ta), " ".join(tb)
    r = difflib.SequenceMatcher(None, sa, sb).ratio()
    if len(sa) >= 30 and len(sb) >= 30 and (sa.startswith(sb) or sb.startswith(sa)):
        r = max(r, 0.95)  # truncated title (live cards cut titles)
    return r


COMPANION = re.compile(r"^\s*(code|data|code and data|software|supplement\w*|dataset|appendix|lean (code|files))\b.*\bfor\b", re.I)
_DOI_VER = re.compile(r"^(10\.20944/preprints\d+\.\d+|10\.22541/au\.\d+|10\.21203/rs\.3\.rs-\d+)[./]v\d+$")
REPO_PREFIX = ("10.5281/", "10.20944/", "10.22541/", "10.21203/", "10.31219/", "10.2139/ssrn", "10.13140/rg", "10.48550/",
               "10.24108/", "10.14293/", "10.36227/", "10.32388/")


def doi_work(d):
    """DOI with a version suffix of a versioned preprint registrant stripped (preprints.org .vN, Authorea, Research
    Square); None for arXiv DOIs (they are arXiv ids)."""
    if not d or d.startswith("10.48550/"):
        return None
    m = _DOI_VER.match(d)
    return m.group(1) if m else d


def is_repo_doi(d):
    return d.startswith(REPO_PREFIX)


def pair_score(a, b):
    """-> (decision, score, reason). decision: 'auto', 'review' or None."""
    s = title_sim(a["title"], b["title"])
    if s < 0.80:
        return None, s, ""
    if bool(COMPANION.match(a["title"])) != bool(COMPANION.match(b["title"])):
        return "review", s, "companion (code/data/supplement) vs work: link supplement_of, not same work"
    da = {doi_work(d) for d in a["ids"].get("doi", [])} - {None}
    db_ = {doi_work(d) for d in b["ids"].get("doi", [])} - {None}
    if da and db_ and not da & db_ and not (all(is_repo_doi(d) for d in da | db_)):
        return "review", s, f"different publisher DOIs {sorted(da)[0]} vs {sorted(db_)[0]}"
    sa = {surname(x) for x in a["au"][:3]} - {""}
    sb = {surname(x) for x in b["au"][:3]} - {""}
    au = "match" if sa & sb else ("unknown" if not sa or not sb else "clash")
    dy = abs(a["year"] - b["year"]) if a["year"] and b["year"] else None
    short = len(" ".join(toks(a["title"]))) < 25
    if au == "clash":
        return "review", s, f"author clash {sorted(sa)[:2]} vs {sorted(sb)[:2]}"
    if s >= 0.93 and au == "match" and (dy is None or dy <= 3) and not short:
        return "auto", s, f"title {s:.2f}, author, dy={dy}"
    if s >= 0.99 and au == "match" and dy is not None and dy <= 1:
        return "auto", s, f"short exact title, author, dy={dy}"
    if s >= 0.97 and au == "unknown" and (dy is not None and dy <= 1) and not short:
        return "auto", s, f"title {s:.2f}, one side no authors, dy={dy}"
    return "review", s, f"title {s:.2f}, author {au}, dy={dy}{', short title' if short else ''}"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--main", default="<repo>")
    ap.add_argument("--samples", default="")
    a = ap.parse_args(argv)
    ms = load(a.main)
    by = {m["mid"]: m for m in ms}
    print("manifestations", len(ms), dict(collections.Counter(m["src"].split(":")[0] if m["src"].startswith("live") else m["src"]
                                                               for m in ms)))
    live = collections.Counter(m["src"] for m in ms if m["src"].startswith("live"))
    print("  live by source", dict(live))
    noid = collections.Counter(m["src"] for m in ms if not strong(m["ids"]))
    tot = collections.Counter(m["src"] for m in ms)
    print("without a strong id:", {k: f"{noid[k]}/{tot[k]}" for k in tot})
    uf = UF()
    byid = collections.defaultdict(list)
    for m in ms:
        uf.find(m["mid"])
        for k in strong(m["ids"]):
            if k.startswith("doi:"):
                k = "doi:" + (doi_work(k[4:]) or k[4:])
            byid[k].append(m["mid"])
    for v in byid.values():
        for x in v[1:]:
            uf.union(v[0], x)
    pass1 = len({uf.find(m["mid"]) for m in ms})
    print("works after pass 1 (strong ids):", pass1)
    # id conflicts: strong-id clusters whose titles disagree
    groups = collections.defaultdict(list)
    for m in ms:
        groups[uf.find(m["mid"])].append(m)
    conflicts = []
    for g in groups.values():
        if len(g) > 1:
            base = g[0]
            for o in g[1:]:
                ta, tb = " ".join(toks(base["title"])), " ".join(toks(o["title"]))
                if "withheld" in ta + tb or (min(len(ta), len(tb)) >= 8 and (ta.startswith(tb) or tb.startswith(ta))):
                    continue  # zbMATH withholds titles; library stubs hold a cut title
                if title_sim(base["title"], o["title"]) < 0.5:
                    conflicts.append((base["mid"], base["title"][:70], o["mid"], o["title"][:70]))
                    break
    print("strong-id clusters with disagreeing titles (sim<0.5):", len(conflicts))
    multi_doi = [g for g in groups.values() if len({d for m in g for d in m["ids"].get("doi", [])
                                                     if not d.startswith(("10.48550", "10.5281"))}) > 1]
    print("strong-id clusters holding >1 non-arXiv/Zenodo DOI:", len(multi_doi))
    # pass 2: blocking by rare title tokens
    df = collections.Counter(w for m in ms for w in set(toks(m["title"])))
    blocks = collections.defaultdict(set)
    for m in ms:
        if m["src"] == "pa":
            continue  # ProofAtlas theorem pages are webpages, not papers: they join works only by id or URL
        rare = sorted(set(toks(m["title"])), key=lambda w: (df[w], w))[:2]
        for w in rare:
            if df[w] <= 60:
                blocks[w].add(m["mid"])
    cand = set()
    for b in blocks.values():
        b = sorted(b)
        for i in range(len(b)):
            for j in range(i + 1, len(b)):
                cand.add((b[i], b[j]))
    auto, review = [], []
    for x, y in cand:
        if uf.find(x) == uf.find(y):
            continue
        d, s, why = pair_score(by[x], by[y])
        if d == "auto":
            auto.append((x, y, s, why))
        elif d == "review":
            review.append((x, y, s, why))
    for x, y, s, why in auto:
        uf.union(x, y)
    works = collections.defaultdict(list)
    for m in ms:
        works[uf.find(m["mid"])].append(m)
    print(f"candidate pairs {len(cand)}; auto merges {len(auto)}; review queue {len(review)}")
    print("works after pass 2:", len(works))
    sz = collections.Counter(len(v) for v in works.values())
    print("cluster sizes:", sorted(sz.items()))
    local = [w for w in works.values() if any(not m["src"].startswith("live") for m in w)]
    print("works with at least one local (indexed or library) copy:", len(local),
          "of which multi-copy:", sum(1 for w in local if len(w) > 1))
    loc_only = [m for m in ms if not m["src"].startswith("live")]
    lw = len({uf.find(m["mid"]) for m in loc_only})
    print(f"local manifestations {len(loc_only)} -> works {lw} (today's grp: see unified --stats)")
    idx = [m for m in ms if m["src"] in ("corpus", "ccc", "oam", "pa")]
    iw = collections.defaultdict(list)
    for m in idx:
        iw[uf.find(m["mid"])].append(m)
    print(f"indexed work records only {len(idx)} -> works {len(iw)}; multi-copy {sum(len(v) > 1 for v in iw.values())}; "
          f"corpus-internal duplicates {sum(sum(m['src'] == 'corpus' for m in v) > 1 for v in iw.values())}; "
          f"ccc cards joined to a corpus paper {sum(any(m['src'] == 'ccc' for m in v) and any(m['src'] == 'corpus' for m in v) for v in iw.values())}")
    spread = collections.Counter()
    for w in works.values():
        ys = {m["year"] for m in w if m["year"]}
        if len(w) > 1 and ys:
            spread[min(max(ys) - min(ys), 3)] += 1
    print("multi-copy works by year spread (0,1,2,3+):", [spread[i] for i in range(4)])
    # versions that never merge today: local groups joined only by pass 2
    combos = collections.Counter(tuple(sorted({m['src'] for m in w})) for w in works.values() if len(w) > 1)
    print("top source combos:", combos.most_common(12))
    if a.samples:
        with open(a.samples, "w") as f:
            f.write("kind\tscore\twhy\ta\ttitle_a\tyear_a\tb\ttitle_b\tyear_b\n")
            for tag, rows in (("auto", auto), ("review", review)):
                for x, y, s, why in sorted(rows, key=lambda r: r[2]):
                    f.write(f"{tag}\t{s:.3f}\t{why}\t{x}\t{by[x]['title'][:90]}\t{by[x]['year']}\t{y}\t{by[y]['title'][:90]}\t{by[y]['year']}\n")
            for c in conflicts:
                f.write("idconflict\t\t\t" + "\t".join(map(str, (c[0], c[1], "", c[2], c[3], ""))) + "\n")
        print("samples ->", a.samples)


if __name__ == "__main__":
    main()

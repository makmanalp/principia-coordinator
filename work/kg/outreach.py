#!/usr/bin/env python3 -I
"""Pandoro127: outreach author views for the knowledge graph (#author=<slug>).

Invitees come from authors_outreach.tsv (hand-curated from work/contacts2/LIST.md). A note cites an invitee when it
names one of their papers (arXiv id, DOI, Zenodo record number, or the title's first 40 characters) or matches the
invitee's by-name regex (whole-word surname, narrowed by hand where the corpus has homonyms; the notew.py idea,
without its weights). Paper metadata (titles, authors, years) comes from work/corpus/index_public.jsonl.
Stdlib only; imported by build_data.py and write_links() writes author_links.md.
"""
import json, os, re, unicodedata

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
PAGE = "https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3"
ZEN = re.compile(r"zenodo\D{0,14}?(\d{7,9})|\(\.\.\.\.?(\d{7,9})\)|\.\.\.(\d{7,9})\b", re.I)


def fold(s):
    return "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c)).lower()


def ext_id(ids):
    """Graph node key of a paper (same form build_data uses for cited ids): arXiv first, else DOI."""
    if ids.get("arxiv"):
        return "arXiv:" + ids["arxiv"]
    d = ids.get("doi") or ""
    m = re.match(r"10\.48550/arxiv\.(.+)", d, re.I)
    if m:
        return "arXiv:" + m.group(1)
    return "doi:" + d if d else None


def corpus():
    """key -> {t, y, au, ids:{arxiv, doi}, ext}; ids normalised to lower case."""
    out = {}
    for line in open(os.path.join(ROOT, "work/corpus/index_public.jsonl"), encoding="utf-8"):
        r = json.loads(line)
        m = re.match(r"(.*?) \((\d{4})\) (.*)", r["citation"])
        au, y, rest = (m.group(1), int(m.group(2)), m.group(3)) if m else ("", r.get("year") or 0, r["citation"])
        title = re.sub(r"\.\s+[^.]{2,90}$", "", rest).strip() if rest.count(". ") else rest.rstrip(".")
        ids = r["ids"] if isinstance(r.get("ids"), dict) else {}
        ids = {k: str(v).lower() for k, v in ids.items() if v and k in ("arxiv", "doi")}
        out[r["key"]] = {"t": title, "y": y, "au": au, "ids": ids, "ext": ext_id(ids)}
    return out


def invitees():
    rows = []
    for line in open(os.path.join(HERE, "authors_outreach.tsv"), encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        c = line.rstrip("\n").split("\t")
        if c[0] == "slug":
            continue
        slug, name, sp, rx, extra, grp, note = (c + [""] * 7)[:7]
        rows.append({"slug": slug, "name": name, "spell": [s for s in sp.split("|") if s], "rx": re.compile(rx) if rx else None,
                     "extra": [e.lower() for e in extra.split("|") if e], "group": grp, "note": note})
    return rows


def papers_of(inv, C):
    """Corpus keys whose author string names the invitee by one of the exact spellings."""
    out = []
    for k, p in C.items():
        if any(re.search(r"(?:^|, )" + re.escape(s) + r"(?:,|$)", p["au"]) or p["au"] == s for s in inv["spell"]):
            out.append(k)
    for e in inv["extra"]:
        if not any(e in (C[k]["ids"].get("doi"), C[k]["ids"].get("arxiv")) for k in out):
            ids = {"arxiv": e[len("10.48550/arxiv."):]} if e.startswith("10.48550/arxiv.") else {"doi": e}
            hit = next((k for k, p in C.items() if p["ids"] and set(p["ids"].values()) & {e, ids.get("arxiv")}), None)
            if hit:
                out.append(hit)
            else:
                key = "extra:" + e
                C[key] = {"t": "", "y": 0, "au": inv["name"], "ids": ids, "ext": ext_id(ids)}
                out.append(key)
    return out


def needles(p):
    """Strings whose presence in a note body (lower case) means the note names this paper."""
    n = set()
    a, d = p["ids"].get("arxiv"), p["ids"].get("doi")
    if a:
        n.add(a)
    if d and not d.startswith("10.48550/"):
        n.add(d)
    t = re.sub(r"\s+", " ", fold(p["t"])).strip()
    if len(t) >= 25:
        n.add(t[:40])
    return n


def zen_of(p):
    m = re.match(r"10\.5281/zenodo\.(\d+)$", p["ids"].get("doi") or "")
    return m.group(1) if m else None


def match(bodies, C=None):
    """bodies: note id -> text. Returns (C, invitees, per-slug {papers: {key: set(nids)}, name: set(nids)})."""
    C = C or corpus()
    invs = invitees()
    low = {n: re.sub(r"\s+", " ", fold(b)) for n, b in bodies.items()}
    zen = {n: {a or b or c for a, b, c in ZEN.findall(b)} for n, b in bodies.items()}
    res = {}
    for inv in invs:
        ps = papers_of(inv, C)
        hit = {}
        for k in ps:
            nd, z = needles(C[k]), zen_of(C[k])
            s = {n for n, t in low.items() if any(x in t for x in nd)}
            if z:
                s |= {n for n, zz in zen.items() if z in zz}
            if s:
                hit[k] = s
        named = {n for n, b in bodies.items() if inv["rx"] and inv["rx"].search(b)} if inv["rx"] else set()
        res[inv["slug"]] = {"papers": hit, "name": named, "all": ps}
    return C, invs, res


def banner(inv, npap, nnotes, shown, nlean, nnext):
    """Plain wording for a mathematician who has never seen Principia."""
    nm = inv["name"]
    if not nnotes:
        return "", ""
    head = (f"{nm}'s papers in the Collatz project" if npap else f"{nm}'s work in the Collatz project")
    bits = []
    if npap:
        bits.append(f"{npap} paper{'s' if npap != 1 else ''}")
        bits.append(f"cited in {nnotes} project note{'s' if nnotes != 1 else ''}")
    else:
        bits.append(f"cited by name in {nnotes} project note{'s' if nnotes != 1 else ''}")
    if nlean:
        bits.append(f"{nlean} Lean file{'s' if nlean != 1 else ''}")
    if nnext:
        bits.append(f"{nnext} follow-up note{'s' if nnext != 1 else ''} citing those")
    line = head + ": " + " · ".join(bits)
    sub = ("Principia is an open, AI-assisted collaboration on the Collatz problem; nothing counts until Lean accepts it. "
           "Highlighted: the papers, the project notes that cite them, and the Lean files and notes those led to. "
           "Click any dot to read it.")
    if shown < nnotes:
        sub = f"The {shown} most connected of the {nnotes} citing notes are drawn. " + sub
    return line, sub


def write_links(inv_rows, path=os.path.join(HERE, "author_links.md"), snap=""):
    """inv_rows: list of (inv, entry or None, total_notes)."""
    L = ["# Author links for outreach (knowledge graph, #author=<slug>)", "",
         f"Generated by `work/kg/build_data.py` from `authors_outreach.tsv`{' (snapshot ' + snap + ')' if snap else ''}. "
         "Each link opens the graph focused on that person's papers, the project notes that cite them, and one hop of what "
         "those notes led to. Counts are the page's banner counts. People with no citing note get no link.", ""]
    heads = {"list": "## Contact list 2", "added": "## Additions (16 Dec)", "near": "## Near misses (listed in LIST.md, not invited yet)"}
    for g in ("list", "added", "near"):
        rows = [r for r in inv_rows if r[0]["group"] == g]
        if not rows:
            continue
        L += [heads[g], ""]
        for inv, ent, tot in rows:
            if ent:
                L.append(f"- **{inv['name']}**: {PAGE}#author={inv['slug']}  \n  {ent['bn']}")
            else:
                why = inv["note"] if inv["note"].startswith("papers only") else "no project note cites their papers or names them"
                L.append(f"- **{inv['name']}**: no link. {why[0].upper() + why[1:]}.")
        L.append("")
    open(path, "w", encoding="utf-8").write("\n".join(L))


def clean_title(t):
    """Corpus titles carry TeX for a few formulas; keep them readable as plain text."""
    t = re.sub(r"\$\$?\\left\(([^$]*?)\\right\)\$?\$", r"(\1)", t)
    t = re.sub(r"\$([^$]{1,40})\$", r"\1", t)
    return re.sub(r"\\(?:em|mathrm|mathbb)\s*|[{}]", "", t).strip()

#!/usr/bin/env python3 -I
"""Pandoro127: outreach author views for the knowledge graph (#author-<slug>).

Invitees come from authors_outreach.tsv (hand-curated from work/contacts2/LIST.md). A note cites an invitee when it
names one of their papers (arXiv id, DOI, Zenodo record number, or the title's first 40 characters) or matches the
invitee's by-name regex (whole-word surname, narrowed by hand where the corpus has homonyms; the notew.py idea,
without its weights). Paper metadata (titles, authors, years) comes from work/corpus/index_public.jsonl.
Stdlib only; imported by build_data.py; write_list() fills the graph links in work/contacts2/LIST.md.
"""
import io
import pathlib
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
    with open(os.path.join(ROOT, "work/corpus/index_public.jsonl"), encoding="utf-8") as fh:
        lines = fh.readlines()
    for line in lines:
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
    for line in io.StringIO(pathlib.Path(os.path.join(HERE, "authors_outreach.tsv")).read_text(encoding="utf-8")):
        if line.startswith("#") or not line.strip():
            continue
        c = line.rstrip("\n").split("\t")
        if c[0] == "slug":
            continue
        slug, name, sp, rx, extra, grp, note, tier = (c + [""] * 8)[:8]
        tier = tier if tier in ("central", "fringe") else ""
        rows.append({"slug": slug, "name": name, "spell": [s for s in sp.split("|") if s], "rx": re.compile(rx) if rx else None,
                     "extra": [e.lower() for e in extra.split("|") if e], "group": grp, "note": note, "tier": tier})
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
           + ("Drawn: the papers, the project notes that cite them" if npap else "Drawn: the project notes that name them")
           + ", and the Lean files and notes those led to "
           "(“Show everything” fades the rest of the project back in). The Author tab lists them; click any dot to read it.")
    if shown < nnotes:
        sub = f"The {shown} most connected of the {nnotes} citing notes are drawn. " + sub
    return line, sub


# Plain-hash names for links into the page. The claude.ai artifact host passes only a plain #name (ASCII letters,
# digits, hyphens) between the artifact URL and location.hash, so #author=<slug> or #node=R:9 never reach the page.
# Node ids are escaped reversibly: '-' starts a two-character escape ("--" = ':', "-h" = '-', "-d" = '.', ...), every
# other letter or digit stands for itself. index.src.html (hashEnc / hashDec) mirrors this table.
HASH_ESC = {":": "-", "-": "h", ".": "d", "/": "s", "_": "u", "#": "n", "(": "l", ")": "r", "=": "e", " ": "w"}
HASH_UNESC = {v: k for k, v in HASH_ESC.items()}


def hash_enc(s):
    out = []
    for c in s:
        if c.isascii() and c.isalnum():
            out.append(c)
        elif c in HASH_ESC:
            out.append("-" + HASH_ESC[c])
        elif ord(c) < 0x10000:
            out.append("-x%04x" % ord(c))
        else:
            out.append("-y%06x" % ord(c))
    return "".join(out)


def hash_dec(s):
    """Inverse of hash_enc; None when s is not a valid encoding."""
    out, i = [], 0
    while i < len(s):
        c = s[i]
        if c != "-":
            if not (c.isascii() and c.isalnum()):
                return None
            out.append(c)
            i += 1
            continue
        k = s[i + 1:i + 2]
        if k in HASH_UNESC:
            out.append(HASH_UNESC[k])
            i += 2
        elif k in ("x", "y"):
            n = 4 if k == "x" else 6
            h = s[i + 2:i + 2 + n]
            if len(h) != n or not re.fullmatch(r"[0-9a-f]+", h):
                return None
            out.append(chr(int(h, 16)))
            i += 2 + n
        else:
            return None
    return "".join(out)


def author_url(slug):
    return f"{PAGE}#author-{slug}"


def node_url(nid):
    return f"{PAGE}#node-{hash_enc(nid)}"


LIST_MD = os.path.join(ROOT, "work/contacts2/LIST.md")
MARK = re.compile(r"(<!-- kg:(link|line) ([a-z0-9-]+) -->)(.*?)(<!-- /kg:\2 -->)", re.S)


def link_texts(inv, ent):
    """(table cell, section line) for one invitee: the #author-<slug> link and the banner counts, or why there is none."""
    if not ent:
        why = inv["note"] if inv["note"].startswith("papers only") else "no project note cites their papers or names them"
        why = why.rstrip(".")
        return "no link: no project note cites them", f"{inv['name']}: no graph view ({why})."
    u = author_url(inv["slug"])
    stats = ent["bn"].split(": ", 1)[-1]
    return f"[#author-{inv['slug']}]({u})", f"{inv['name']}: {stats} · {u}"


def fill_markers(txt, texts):
    """Rewrite only the text between <!-- kg:link slug --> / <!-- kg:line slug --> markers; texts: slug -> (cell, line).
    Unknown slugs are left as they are. Returns (new text, set of slugs seen)."""
    seen = set()

    def rep(m):
        seen.add(m.group(3))
        t = texts.get(m.group(3))
        if not t:
            return m.group(0)
        return m.group(1) + (t[0] if m.group(2) == "link" else t[1]) + m.group(5)
    return MARK.sub(rep, txt), seen


def strip_markers(txt):
    """LIST.md with every marker's interior emptied: what a rebuild must leave byte-identical."""
    return MARK.sub(lambda m: m.group(1) + m.group(5), txt)


def write_list(inv_rows, path=LIST_MD):
    """inv_rows: list of (inv, entry or None, total_notes). Fills the kg markers of work/contacts2/LIST.md."""
    if not os.path.exists(path):
        return
    with open(path, encoding="utf-8") as fh:
        txt = fh.read()
    new, seen = fill_markers(txt, {inv["slug"]: link_texts(inv, ent) for inv, ent, _ in inv_rows})
    miss = [inv["slug"] for inv, _, _ in inv_rows if inv["slug"] not in seen]
    if miss:
        print("LIST.md has no kg marker for:", ", ".join(miss))
    if new != txt:
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(new)


def clean_title(t):
    """Corpus titles carry TeX for a few formulas; keep them readable as plain text."""
    t = re.sub(r"\$\$?\\left\(([^$]*?)\\right\)\$?\$", r"(\1)", t)
    t = re.sub(r"\$([^$]{1,40})\$", r"\1", t)
    return re.sub(r"\\(?:em|mathrm|mathbb)\s*|[{}]", "", t).strip()

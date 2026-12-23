#!/usr/bin/env python3
"""Rosetta terminology tool: read docs/ROSETTA.md in standard language.

  principia rosetta lookup <term> [--external] [--json] [--table FILE]
        fuzzy, case-insensitive match on the project term (and ALIASES); --external matches the external
        equivalent column instead (e.g. "Terras", "stopping time"). Shows up to 3 matches.
  principia rosetta dump [--md|--json|--csv] [--grade G] [--table FILE]
        the whole parsed table, normalized (grade: Same, Special case, Cousin, New, Internal, unverified)
  principia rosetta lint <file|-|n-id> [--json] [--table FILE]
        flag project terms used without a nearby gloss (external term or parenthetical in the same sentence,
        a definition line "X: ..." / "**X**"); exit 1 if anything is flagged. A term is checked only until
        its first glossed use; one flag per term unless --all; code spans, fenced code and URLs are skipped.

The table is parsed from docs/ROSETTA.md (rows of 5 cells; bold section rows, repeated headers, malformed
rows and prose bullets are tolerated). The term cell may add lines after <br>: "Plain: <text>" (a definition in
plain words) and "★ <label>" (a key term, pinned on the ideas page; label optional). Extend ALIASES below to teach lookup/lint new vocabulary.
"""
import csv
import difflib
import io
import json
import re
import sys

from principia import paths

ROSETTA = paths.ROOT / "docs" / "ROSETTA.md"

# canonical project term -> alternative names (lookup expands both ways; lint checks all of them).
ALIASES = {
    "price": ["rank", "fee", "old B", "weight"],
    "helper": ["cheaper caller", "donor"],
    "ticket": ["receipt", "book", "pre-certified helper"],
    "caller": ["buyer", "b"],
    "Shield": [],
    "Mark": ["marked", "Marked", "unmarked", "Discounted"],
    "owner": ["Residual owner"],
    "Source": [], "Live": [], "Guard": [], "Residual": [], "Paid": [],
    "Merge": ["Merged"],
    "ball": ["cylinder", "2-adic ball", "residue class"],
    "forest": ["leaf", "leaves"],
    "R_d": ["open balls", "R(d)"],
    "ray": ["line"],
    "pair state": ["pair-state", "pair walk", "pair coalescence"],
    "world": ["worlds", "3x+d"],
    "wallet": ["WalletPersistentCut"],
    "contact": ["clock", "arms"],
    "label": ["component"],
    "Stopping time": [],
}
# lint checks these (plus capitalised single-word pieces of the table's term cells). Capitalised => case-sensitive.
LINT_TERMS = ["Shield", "Mark", "Source", "Live", "Guard", "Residual", "Paid", "Purchased", "Funded", "Merge",
              "Merged", "helper", "price", "ticket", "buyer", "wallet", "forest", "R_d", "pair state", "world",
              "owner", "ball", "rung", "K partner", "thread point"]
LINT_STOP = {"Same", "Special", "Cousin", "New", "Internal", "Basic", "Pumps", "Barriers", "Reduction",
             "Forests", "Geometry", "Techniques"}
GRADES = ["Special case", "Same", "Cousin", "Internal", "New", "unverified"]


# ---------------- parsing ----------------
def clean(s):
    s = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", s)
    s = s.replace("**", "").replace("`", "")
    return re.sub(r"\s+", " ", s).strip()


TERM_BREAK = re.compile(r"\s*<br\s*/?>\s*", re.I)
PLAIN_TAG = re.compile(r"^(?:\*\*|\*|_)?Plain(?:\s+words)?:(?:\*\*|\*|_)?\s*", re.I)


CONCEPT_TAG = re.compile(r"^Concepts?:\s*", re.I)
SEARCH_TAG = re.compile(r"^Search:\s*", re.I)


def concepts_of(cell):
    """Concept slugs of a term cell's 'Concept: a, b' lines (work/lit/concepts.jsonl ids without the 'concept:' prefix)."""
    out = []
    for p in TERM_BREAK.split(cell.strip())[1:]:
        if CONCEPT_TAG.match(p):
            out += [x.strip().removeprefix("concept:") for x in CONCEPT_TAG.sub("", p).split(",") if x.strip()]
    return out


def search_groups(text: str | None = None) -> list[tuple[list[list[str]], list[str]]]:
    """Search synonym groups from the term cells' 'Search: a + b, c => x, y' lines: [(triggers, added words)].
    A trigger alternative (split at commas) fires when every one of its '+'-joined phrases is in the query."""
    if text is None:
        if not ROSETTA.is_file():
            return []
        text = ROSETTA.read_text(encoding="utf-8")
    out: list[tuple[list[list[str]], list[str]]] = []
    for line in text.splitlines():
        cells = split_cells(line)
        if not cells:
            continue
        for p in TERM_BREAK.split(cells[0])[1:]:
            left, sep, right = SEARCH_TAG.sub("", p).partition("=>")
            if not (SEARCH_TAG.match(p) and sep):
                continue
            alts = [[w.strip().lower() for w in a.split("+") if w.strip()] for a in left.split(",")]
            adds = [w.strip() for w in right.split(",") if w.strip()]
            if any(alts) and adds:
                out.append(([a for a in alts if a], adds))
    return out


_GROUPS: dict[tuple[str, float], list[tuple[list[list[str]], list[str]]]] = {}


def expand_query(q: str) -> str:
    """`q` with the other names of what it mentions appended (ROSETTA's Search: lines); unchanged when none fire."""
    try:
        key = (str(ROSETTA), ROSETTA.stat().st_mtime)
    except OSError:
        return q
    if key not in _GROUPS:
        _GROUPS.clear()
        _GROUPS[key] = search_groups()
    low = q.lower()

    def has(phrase: str) -> bool:
        return re.search(r"(?<![\w])" + re.escape(phrase) + r"(?![\w])", low) is not None

    add: list[str] = []
    for alts, words in _GROUPS[key]:
        if any(all(has(x) for x in a) for a in alts):
            add += [w for w in words if not has(w.lower()) and w not in add]
    return q + " " + " ".join(add) if add else q


def split_term(cell):
    """(term, key, plain) of a term cell 'term<br>★ label<br>Plain: text'. key is None for a non-key row, else
    its label (the term itself when the ★ line has no label). plain keeps its inline HTML (see plain_text)."""
    parts = TERM_BREAK.split(cell.strip())
    term, key, plain = parts[0], None, []
    for p in parts[1:]:
        if p.startswith("★"):
            key = p[1:].strip()
        elif CONCEPT_TAG.match(p) or SEARCH_TAG.match(p):
            continue  # a concept link (concepts_of) or a search synonym line (search_groups)
        elif PLAIN_TAG.match(p):
            plain.append(PLAIN_TAG.sub("", p))
        elif p:
            term += " " + p  # an unknown line stays part of the term
    term = term.strip()
    if key is not None and not key:
        key = clean(term)
    return term, key, " ".join(plain).strip()


def plain_text(s):
    """Plain words for a terminal: <sup>x</sup> -> ^x, <sub>x</sub> -> _x, other tags dropped, entities decoded."""
    import html
    for tag, mark in (("sup", "^"), ("sub", "_")):  # x<sup>j</sup>w -> x^(j)w, but 2<sup>k</sup> -> 2^k
        s = re.sub(r"<%s>([^<]*)</%s>(?=(\w?))" % (tag, tag),
                   lambda m: mark + (m.group(1) if len(m.group(1)) == 1 and not m.group(2) else "(" + m.group(1) + ")"), s)  # noqa: B023
    s = re.sub(r"<[^>]+>", "", s)
    return clean(html.unescape(s))


def split_cells(line):
    """Split a table line on pipes outside backticks; None if it is not a table line."""
    line = line.strip()
    if not line.startswith("|"):
        return None
    cells, cur, tick = [], [], False
    for ch in line[1:]:
        if ch == "`":
            tick = not tick
        if ch == "|" and not tick:
            cells.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if "".join(cur).strip():
        cells.append("".join(cur))
    return [c.strip() for c in cells]


def grades_in(status):
    """Grade words present in a status cell, in order of first appearance."""
    hits = []
    for g in GRADES:
        m = re.search(r"\b" + re.escape(g) + r"\b", status, re.I)
        if m:
            hits.append((m.start(), g))
    return [g for _, g in sorted(hits)]


def terms_of(term):
    """All lookup keys of a term cell: whole text, comma/slash pieces, parenthetical contents and heads."""
    t = clean(term)
    keys = [t]
    for m in re.finditer(r"\(([^()]*)\)", t):
        keys.append(m.group(1))
    head = re.sub(r"\([^()]*\)", " ", t)
    keys.append(head)
    for piece in re.split(r"\s*(?:,|/|;| ~ | = )\s*", head):
        keys.append(piece)
    for m in re.finditer(r"\(([^()]*)\)", t):
        keys.extend(re.split(r"\s*(?:,|/|;)\s*", m.group(1)))
    seen, out = set(), []
    for k in keys:
        k = k.strip(" .:\"'")
        if k and k.lower() not in seen:
            seen.add(k.lower())
            out.append(k)
    return out


def parse_text(text):
    """Return (rows, skipped). rows: dicts with id, section, term, keys, external, status, grade, grades,
    caveats, source_ours, source_external, kind ('row' or 'prose'), key (bool), key_label, plain."""
    rows, skipped, section = [], [], ""
    for ln, line in enumerate(text.splitlines(), 1):
        cells = split_cells(line)
        if cells is None:
            m = re.match(r"^\s*[-*]\s+\*\*([^*]+)\*\*\s*(.*)$", line)
            if m and (rows or section):
                name, rest = clean(m.group(1)).rstrip(".:"), clean(m.group(2))
                rows.append(dict(id=len(rows) + 1, line=ln, section=section, kind="prose", term=name,
                                 keys=terms_of(name), external=rest, status="", grade="", grades=[],
                                 caveats=[], source_ours="", source_external="", key=False, key_label="",
                                 plain="", concepts=[]))
            continue
        if len(cells) == 5 and all(re.fullmatch(r":?-{2,}:?", c) for c in cells):
            continue
        if len(cells) == 5 and cells[0].lower().startswith("project term"):
            continue
        if len(cells) == 5 and cells[0].startswith("**") and cells[0].endswith("**") and not any(cells[1:]):
            section = clean(cells[0])
            continue
        if 3 <= len(cells) < 5 and cells[0] and cells[1] and grades_in(cells[2]):
            cells = cells + [""] * (5 - len(cells))  # short row (sources folded into the status cell): keep it
        if len(cells) != 5 or not cells[0] or not cells[1]:
            skipped.append((ln, line.strip()[:80]))
            continue
        term, ext, status, ours, theirs = cells
        cons = concepts_of(term)
        term, key, plain = split_term(term)
        gl = grades_in(status)
        cav = []
        low = clean(status)
        first = re.match(r"^(Same|Special case|Cousin|Internal|New\??)\b[;,]?\s*(.*)$", low, re.I)
        if first and first.group(2):
            cav.append(first.group(2))
        for seg in re.split(r";\s+(?=Checked by|Graded by)", clean(theirs).lstrip("; ")):
            if re.match(r"(Checked|Graded) by", seg) or "unverified" in seg:
                cav.append(seg)
        rows.append(dict(id=len(rows) + 1, line=ln, section=section, kind="row", term=clean(term),
                         keys=terms_of(term), external=clean(ext), status=low, grade=gl[0] if gl else "",
                         grades=gl, caveats=cav, source_ours=clean(ours), source_external=clean(theirs),
                         key=key is not None, key_label=key or "", plain=plain_text(plain), concepts=cons))
    return rows, skipped


def load(path=None):
    p = path or ROSETTA
    with open(p, encoding="utf-8") as f:
        return parse_text(f.read())[0]


# ---------------- lookup ----------------
def norm(s):
    s = re.sub(r"[^a-z0-9_+]+", " ", clean(s).lower()).strip()
    return " ".join(w[:-1] if len(w) > 3 and w.endswith("s") and not w.endswith("ss") else w for w in s.split())


def expand(query):
    """Query variants: itself plus ALIASES in both directions."""
    q = norm(query)
    out = {q}
    for canon, alts in ALIASES.items():
        names = [norm(canon)] + [norm(a) for a in alts]
        if q in names:
            out.update(names)
    return {x for x in out if x}


def score_keys(variants, keys):
    best = 0.0
    for k in keys:
        nk = norm(k)
        if not nk:
            continue
        for v in variants:
            if v == nk:
                s = 1.0
            elif re.search(r"(?<![a-z0-9_])" + re.escape(v) + r"(?![a-z0-9_])", nk):
                s = 0.75 if len(v) >= 3 else 0.0
            elif len(v) >= 4 and (nk in v and len(nk) >= 4):
                s = 0.6
            else:
                s = difflib.SequenceMatcher(None, v, nk).ratio() * 0.7 if len(v) >= 3 else 0.0
            best = max(best, s)
    return best


def lookup(rows, query, external=False, limit=3, threshold=0.5):
    variants = expand(query)
    res = []
    for r in rows:
        if external:
            text = norm(r["external"] + " " + r["source_external"])
            s = 0.0
            for v in variants:
                if re.search(r"(?<![a-z0-9_])" + re.escape(v) + r"(?![a-z0-9_])", text):
                    s = max(s, 0.9 if re.search(r"(?<![a-z0-9_])" + re.escape(v), norm(r["external"])) else 0.7)
        else:
            s = score_keys(variants, r["keys"])
            if s < threshold:  # mention in the row text at all
                full = norm(" ".join([r["term"], r["external"]]))
                if any(re.search(r"(?<![a-z0-9_])" + re.escape(v) + r"(?![a-z0-9_])", full) for v in variants):
                    s = max(s, 0.45)
        if s >= (threshold if not external else 0.5) or (not external and s >= 0.45):
            res.append((s, r))
    res.sort(key=lambda x: (-x[0], x[1]["id"]))
    return res[:limit]


def fmt_row(r, score=None):
    out = [f"{r['term']}" + ("   ★ key term" if r.get("key") else "")
           + (f"   [match {score:.2f}]" if score is not None else "")]
    if r.get("plain"):
        out.append(f"  plain: {r['plain']}")
    if r.get("concepts"):
        out.append("  concepts: " + ", ".join("concept:" + c for c in r["concepts"]))
    out.append(f"  = {r['external']}")
    if r["kind"] == "row":
        out.append(f"  grade: {r['grade'] or '?'}" + (f"  (status: {r['status']})" if r["status"] != r["grade"] else ""))
        out.append(f"  ours: {r['source_ours']}")
        out.append(f"  theirs: {r['source_external']}")
    else:
        out.append("  (prose entry; no grade)")
    if r["section"]:
        out.append(f"  section: {r['section']}   (docs/ROSETTA.md line {r['line']})")
    for c in r["caveats"]:
        out.append(f"  caveat: {c}")
    return "\n".join(out)


# ---------------- dump ----------------
def dump(rows, fmt, grade=None):
    if grade:
        g = grade.lower()
        rows = [r for r in rows if r["grade"].lower() == g or g in [x.lower() for x in r["grades"]]]
    if fmt == "json":
        return json.dumps(rows, indent=1, ensure_ascii=False)
    cols = ["id", "section", "term", "key_label", "plain", "external", "grade", "source_ours", "source_external", "concepts"]
    if fmt == "csv":
        buf = io.StringIO()
        w = csv.writer(buf, lineterminator="\n")
        w.writerow(cols + ["caveats"])
        for r in rows:
            w.writerow([",".join(r[c]) if c == "concepts" else r[c] for c in cols] + [" || ".join(r["caveats"])])
        return buf.getvalue().rstrip("\n")
    esc = lambda s: str(s).replace("|", "\\|")
    lines = ["| " + " | ".join(cols) + " |", "|" + "---|" * len(cols)]
    for r in rows:
        lines.append("| " + " | ".join(esc(",".join(r[c]) if c == "concepts" else r[c]) for c in cols) + " |")
    return "\n".join(lines)


# ---------------- lint ----------------
ABBREV = re.compile(r"\b(e\.g|i\.e|cf|vs|et al|etc|Thm|Lem|Prop|Fig|approx|resp)\.", re.I)
GLOSS_MARKS = re.compile(r"\b(i\.e\.|e\.g\.|aka|a\.k\.a\.|known as|called|means|in other words|standard name|"
                         r"standard term|= )", re.I)


def lint_terms(rows):
    """{term: case_sensitive} from LINT_TERMS plus capitalised single-word pieces of the term cells."""
    terms = {}
    for t in LINT_TERMS:
        terms[t] = t[:1].isupper() or "_" in t
    for r in rows:
        if r["kind"] != "row":
            continue
        for k in r["keys"]:
            if re.fullmatch(r"[A-Z][a-z]{3,}", k) and k not in LINT_STOP:
                terms.setdefault(k, True)
    for canon, alts in ALIASES.items():
        for a in [canon] + alts:
            if a in LINT_TERMS:
                terms.setdefault(a, a[:1].isupper())
    return terms


def term_rows(rows, term):
    """Rows that list `term` (or an alias) as one of their own term keys. No substring/fuzzy/row-text matches:
    a flagged term must never borrow the text of a row that only mentions it in passing."""
    variants = expand(term)
    return [r for r in rows if r["kind"] == "row" and any(norm(k) in variants for k in r["keys"])]


def gloss_phrases(rs):
    ph = set()
    for r in rs:
        for part in re.split(r";|,|/|<->|=>|\bor\b|\(|\)|=|~", r["external"]):
            p = norm(part)
            if 5 <= len(p) <= 40 and not p.startswith("our "):
                ph.add(p)
    return ph


def mask(text):
    """Blank out code (fenced and inline), URLs and link targets, keeping offsets and newlines."""
    def blank(m):
        return re.sub(r"[^\n]", " ", m.group(0))
    text = re.sub(r"^(```|~~~).*?^\1[^\n]*$", blank, text, flags=re.S | re.M)
    text = re.sub(r"`[^`\n]*`", blank, text)
    text = re.sub(r"\]\([^)\n]*\)", lambda m: "]" + " " * (len(m.group(0)) - 1), text)
    text = re.sub(r"https?://\S+|\bn-[0-9a-f]{8,}\b", blank, text)
    return text


def sentence_spans(text):
    m = ABBREV.sub(lambda x: x.group(0).replace(".", "\x00"), text)
    spans, start = [], 0
    for b in re.finditer(r"[.!?](?=\s+[A-Z(*\[`])|\n\s*\n|\n(?=\s*(?:[-*]\s|#|\|))", m):
        spans.append((start, b.end()))
        start = b.end()
    spans.append((start, len(m)))
    return spans, m


def lint_text(text, rows):
    terms = lint_terms(rows)
    masked = mask(text)
    spans, mm = sentence_spans(masked)
    lows = mm.lower()
    cache = {}
    glossed_doc, flags = set(), []
    pats = []
    for t, cs in terms.items():
        body = re.escape(t).replace(r"\ ", r"[ \-]")
        suffix = "s?" if t[0].islower() and " " not in t else ""
        pat = re.compile(r"(?<![\w\-])" + body + suffix + r"(?![\w])", 0 if cs else re.I)
        pats.append((t, pat))
    occ = []
    for t, pat in pats:
        for m in pat.finditer(mm):
            occ.append((m.start(), m.end(), t))
    occ.sort()
    for s, e, t in occ:
        if t in glossed_doc:
            continue
        sp = next((a, b) for a, b in spans if a <= s < b or (b > s)) if spans else (0, len(mm))
        a, b = sp
        sent = lows[a:b].replace("\x00", ".")
        line_start = mm.rfind("\n", 0, s) + 1
        line_end = mm.find("\n", e)
        line = mm[line_start: line_end if line_end >= 0 else len(mm)]
        bare = re.sub(r"^[\s>#*\-+\d.)]+", "", line)
        deflike = re.match(r"^[\s>#\-*+\d.)]*\**\s*" + re.escape(t) + r"s?\**\s*(:|—|–| - |\*\*)", line, re.I if not terms[t] else 0) \
            or bare.startswith("**" + t) or re.match(r"^[\s>\-*+]*\*\*" + re.escape(t) + r"\*\*", line)
        if t not in cache:
            rs = term_rows(rows, t)
            cache[t] = (rs, gloss_phrases(rs))
        rs, phrases = cache[t]
        after = mm[e:e + 3]
        ok = bool(deflike)
        if not ok and re.match(r"\s?\(", after) or re.match(r"s?\s*\(", after):
            ok = True
        if not ok and GLOSS_MARKS.search(sent) and re.search(r"[\(=]|i\.e\.|called|known as|aka|means", sent):
            ok = True
        if not ok and any(re.search(r"(?<![a-z0-9_])" + re.escape(p) + r"(?![a-z0-9_])", norm(sent)) for p in phrases):
            ok = True
        if not ok and re.search(r"\(\s*(?:our|project)?\s*" + re.escape(t.lower()), sent):
            ok = True  # "standard term (our Shield)"
        if ok:
            glossed_doc.add(t)
            continue
        ln = text.count("\n", 0, s) + 1
        col = s - (text.rfind("\n", 0, s) + 1) + 1
        sug = rs[0]["external"] if rs else ""
        pl = rs[0].get("plain", "") if rs else ""
        if not rs:
            sug = "no Rosetta row yet: add one or gloss it inline"
        elif sug.startswith("(") and ("no external" in sug or "none found" in sug):
            sug = ("no outside name; in plain words: " + pl) if pl else \
                "project term with no external equivalent: define it in your own words"
        if rs:
            first = norm(re.split(r"\s*,\s*", re.sub(r"\([^()]*\)", " ", clean(rs[0]["term"])))[0])
            if first not in expand(t):
                sug = f"(shared row '{clean(rs[0]['term'])[:40]}'; text may be broader than this term) " + sug
        flags.append(dict(line=ln, col=col, term=text[s:e], canonical=t, suggestion=sug, plain=pl,
                          grade=rs[0]["grade"] if rs else "", row=rs[0]["term"] if rs else ""))
    return flags


def collapse(flags):
    """First flag per term, with `more` = number of later unglossed uses."""
    first = {}
    for f in flags:
        k = f["canonical"]
        if k in first:
            first[k]["more"] += 1
        else:
            first[k] = dict(f, more=0)
    return list(first.values())


def fmt_flags(flags, name):
    out = []
    for f in flags:
        sug = f["suggestion"]
        lim = 220 if f.get("plain") and f["plain"] in sug else 110  # plain words get room for a sentence
        if len(sug) > lim:
            sug = sug[:lim - 3] + "..."
        out.append(f"{name}:{f['line']}:{f['col']}: '{f['term']}' without gloss" + (f" -> say: {sug}" if sug else "")
                   + (f" [{f['grade']}]" if f["grade"] else "")
                   + (f" (+{f['more']} more)" if f.get("more") else ""))
    return out


# ---------------- CLI ----------------
def read_source(src):
    if src == "-":
        return sys.stdin.read(), "<stdin>"
    if re.fullmatch(r"n-[0-9a-f]{6,}", src):
        import contextlib
        from principia import notefetch
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            notefetch.main(["note", src, "--full"])
        return buf.getvalue(), src
    with open(src, encoding="utf-8", errors="replace") as f:
        return f.read(), src


def take(args, flag, default=None, has_value=True):
    if flag in args:
        i = args.index(flag)
        if not has_value:
            args.pop(i)
            return True
        v = args[i + 1]
        del args[i:i + 2]
        return v
    return default


def main(argv=None):
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    cmd, args = args[0], args[1:]
    table = take(args, "--table")
    as_json = take(args, "--json", False, False)
    rows = load(table)
    if cmd == "lookup":
        ext = take(args, "--external", False, False)
        if not args:
            print("usage: rosetta lookup <term> [--external] [--json]", file=sys.stderr)
            return 2
        q = " ".join(args)
        res = lookup(rows, q, external=ext)
        if as_json:
            print(json.dumps([dict(r, score=round(s, 3)) for s, r in res], indent=1, ensure_ascii=False))
        elif not res:
            print(f"no match for '{q}' in {'external terms' if ext else 'project terms'}"
                  + ("" if ext else " (try --external)"))
        else:
            if len(res) > 1 and res[0][0] < 1.0:
                print(f"{len(res)} possible matches for '{q}':\n")
            print("\n\n".join(fmt_row(r, s) for s, r in res))
        return 0 if res else 1
    if cmd == "dump":
        fmt = "json" if as_json else "csv" if take(args, "--csv", False, False) else "md"
        if fmt == "md" and take(args, "--md", False, False):
            fmt = "md"
        if "--md" in args:
            args.remove("--md")
        print(dump(rows, fmt, take(args, "--grade")))
        return 0
    if cmd == "lint":
        if not args:
            print("usage: rosetta lint <file|-|n-id> [--json]", file=sys.stderr)
            return 2
        text, name = read_source(args[0])
        flags = lint_text(text, rows)
        if not take(args, "--all", False, False):
            flags = collapse(flags)
        if as_json:
            print(json.dumps(flags, indent=1, ensure_ascii=False))
        else:
            for l in fmt_flags(flags, name):
                print(l)
            print(f"{len(flags)} flag(s)" if flags else "clean: every project term is glossed")
        return 1 if flags else 0
    print(f"unknown rosetta command '{cmd}' (lookup | dump | lint)", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())

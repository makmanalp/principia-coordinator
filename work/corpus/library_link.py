#!/usr/bin/env python3 -I
"""Keep INDEX.jsonl and work/library/ in step (stdlib only; backlog #286). Dry run by default, --apply writes.

  library_link.py link        join library folders that no corpus record points to (by arXiv id, DOI, then title)
  library_link.py statements  extract statements for journal/arXiv full-text records that have none (--refresh-all: every record)
  library_link.py abstracts   fill empty abstracts of important papers from OpenAlex, then Crossref (network, >= 1 s apart; most classics have none published, and none is invented)
  library_link.py extras      add the classic metadata-only records in EXTRAS (Everett 1977, Conway 1972, Allouche 1979, Bohm-Sontacchi 1978, Tao's 2011 blog post, Lagarias-Odlyzko 1985)
  library_link.py all         link + statements + extras (no network)

Options: --index PATH (default work/corpus/INDEX.jsonl), --library DIR (default work/library), --apply, --json.
Untrusted input: library files are read as text only. zbMATH review text is never fetched or stored here: abstracts
shipped in the public table must be what the publisher/OpenAlex/Crossref publish, nothing local-only."""
import argparse, json, os, re, sys, time, unicodedata, urllib.parse, urllib.request
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import extract  # noqa: E402

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
from principia.corpus import junk_statement  # noqa: E402
from principia.litkit import net  # noqa: E402


def good_statements(t):
    return [s for s in extract.statements(t) if not junk_statement(s["text"])]

HERE = os.path.dirname(os.path.abspath(__file__))
DOI = re.compile(r"\b(10\.\d{4,9}/[^\s\"'<>),;]+)", re.I)
ARX = re.compile(r"arxiv[:\s]*((?:[a-z\-]+(?:\.[A-Z]{2})?/)?\d{4}\.\d{4,5}|[a-z\-]+/\d{7})", re.I)
MIN_TEXT = 3000  # a text.txt shorter than this is a stub or a bot-block page, not a paper

# Classic papers the snowball never reached (no abstract in OpenAlex for these; zbMATH Open stubs carry no text).
# Each citation was checked against OpenAlex and the Lagarias annotated bibliography (library lagarias-bib-1963-1999).
EXTRAS = [
    {"key": "W2013547425", "year": 1977, "refereed": "y",
     "citation": "C. J. Everett (1977) Iteration of the number-theoretic function f(2n) = n, f(2n + 1) = 3n + 2. Advances in Mathematics 25(1), 42-45",
     "ids": {"doi": "10.1016/0001-8708(77)90087-1", "oa": "W2013547425"}, "cited_by_count": 116,
     "note": "OpenAlex lists the author as 'Cath Everett'; Lagarias bib I item 57 and MR 56#15552 give C. J. Everett"},
    {"key": "W7248892298", "year": 1972, "refereed": "n",
     "citation": "J. H. Conway (1972) Unpredictable iterations. Proc. 1972 Number Theory Conference, Univ. of Colorado, Boulder, pp. 49-52",
     "ids": {"oa": "W7248892298"}, "cited_by_count": 0,
     "note": "Lagarias bib I item 43 (MR 52 #13717); OpenAlex holds only a zbMATH Open stub"},
    {"key": "W7249337711", "year": 1979, "refereed": "n",
     "citation": "Jean-Paul Allouche (1979) Sur la conjecture de \"Syracuse-Kakutani-Collatz\". Seminaire de Theorie des Nombres de Bordeaux 1978-1979, expose 9, 15 pp.",
     "ids": {"oa": "W7249337711"}, "cited_by_count": 0,
     "note": "Lagarias bib I item 2 (MR 81g:10014); OpenAlex holds only a zbMATH Open stub"},
    {"key": "W7248939990", "year": 1978, "refereed": "y",
     "citation": "Corrado Böhm, Giovanna Sontacchi (1978) On the existence of cycles of given length in integer sequences like x_{n+1} = x_n/2 if x_n even, and x_{n+1} = 3x_n + 1 otherwise. Atti Accad. Naz. Lincei Rend. Cl. Sci. Fis. Mat. Natur. (8) 64, 260-264",
     "ids": {"oa": "W7248939990"}, "cited_by_count": 2,
     "abstract": "The cycle equation of the 3x+1 map: a cycle with m odd steps and k halvings satisfies n (2^k - 3^m) = sum over i of 3^(m-1-i) 2^(a_i), so 2^k - 3^m divides that sum (and n is determined by the parity word). Metadata-only record; this description is ours, from the Lagarias annotated bibliography (item 26, MR 83h:10030) and later citations; no abstract is published.",
     "note": "volume, pages and title checked against Lagarias bib I item 26 (MR 83h:10030), three later reference lists, and OpenAlex (W7248939990, a zbMATH Open stub)"},
    {"key": "web:tao-2011-collatz-littlewood-offord", "year": 2011, "refereed": "n", "kind": "blog",
     "citation": "Terence Tao (2011) The Collatz conjecture, Littlewood-Offord theory, and powers of 2 and 3. What's new (blog), 25 August 2011",
     "ids": {"url": "https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/"},
     "cited_by_count": 0,
     "abstract": "Blog post. A counterexample to the weak Collatz conjecture needs k >= 1 and exponents 0 = a_1 < ... < a_{k+1} with (2^{a_{k+1}} - 3^k) n = 3^{k-1} 2^{a_1} + ... + 2^{a_k}. Heuristically each of the binomial(a-1, k-1) choices of exponents is divisible by q = 2^a - 3^k with probability 1/q, so the expected number of counterexamples is sum over a, k of binomial(a-1, k-1)/(2^a - 3^k); with Baker's theorem (q >> 2^a / a^C) and Stirling the terms decay geometrically, so one expects finitely many, probably none. Also on Littlewood-Offord theory for these sums. Description by the project, from the page.",
     "note": "title, author and date read on the page (terrytao.wordpress.com, 25 Aug 2011); a blog post, not refereed"},
    {"key": "W2150780437", "year": 1985, "refereed": "y",
     "citation": "Jeffrey C. Lagarias, Andrew M. Odlyzko (1985) Solving low-density subset sum problems. Journal of the ACM 32(1), 229-246",
     "ids": {"doi": "10.1145/2455.2461", "oa": "W2150780437"}, "cited_by_count": 446,
     "note": "OpenAlex W2150780437 (JACM 32(1):229-246). Kept as the lattice-reduction (knapsack) reference for the question of knapsack methods on the cycle equation (findings note n-38afa4c760); it does not mention Collatz itself"},
    {"key": "bib:cadogan-2000-towards-a-solution", "year": 2000, "refereed": "y",
     "citation": "C. C. Cadogan (2000) The 3x+1 problem: towards a solution. Caribbean J. Math. Comput. Sci. 10, paper 2, 11 pp.",
     "ids": {}, "cited_by_count": 0,
     "note": "not in OpenAlex; MR 2005g:11032, Lagarias bib II (arXiv:math/0608208) entry 20; full text in library cadogan2000 (copy supplied by the user)"},
]


def read_jsonl(path):
    with open(path, encoding="utf-8") as f:
        return [json.loads(l) for l in f if l.strip()]


def write_jsonl(path, recs):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        for r in recs:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    os.replace(tmp, path)


def norm(s):
    s = unicodedata.normalize("NFKD", s or "").lower()
    s = "".join(c for c in s if not unicodedata.combining(c))
    return re.sub(r"[^a-z0-9]+", "", s)


def lib_text(lib, key):
    p = os.path.join(lib, key, "text.txt")
    try:
        with open(p, errors="ignore") as f:
            return f.read()
    except OSError:
        return ""


def folder_claims(lib, d):
    """Ids and title candidates a library folder states about itself (its name and the head of summary.md)."""
    arx, dois, titles = set(), set(), []
    m = re.fullmatch(r"arxiv-(.+)", d)
    if m:
        arx.add(re.sub(r"v\d+$", "", m.group(1).replace("_", "/", 1) if re.match(r"[a-z\-]+_\d{7}$", m.group(1)) else m.group(1)))
    try:
        with open(os.path.join(lib, d, "summary.md"), errors="ignore") as f:
            head = f.read(1200)
    except OSError:
        head = ""
    for a in ARX.findall(head):
        arx.add(re.sub(r"v\d+$", "", a))
    for x in DOI.findall(head):
        dois.add(x.lower().rstrip(".);,"))
    for q in re.findall(r"[\"“]([^\"”]{15,200})[\"”]", head):
        titles.append(q)
    flat = head.replace("\n", " ").replace("**Citation.**", "")
    m = re.search(r"\(\d{4}\)\s+(.+?)(?:\.\s|;|\s\[|$)", flat)
    if m:
        titles.append(m.group(1))
    first = re.sub(r"^#.*?\s{2,}", "", flat.strip())[:300]
    titles += [re.sub(r"\s*\(.*$", "", seg) for seg in re.split(r",\s+|;\s+|\.\s+", first) if len(seg) >= 14]  # "Authors, Title, Journal ..."
    return arx, dois, [t for t in titles if len(norm(t)) >= 14], flat[:300]


def surname_ok(r, head):
    """A title hit counts only if some author surname of the record also appears in the folder's own citation line."""
    au = (r.get("citation") or "").split(" (")[0]
    toks = {norm(t) for t in re.split(r"[\s,.]+", au) if len(t) >= 3}
    h = norm(head)
    return any(t and t in h for t in toks)


def rec_title(r):
    c = r.get("citation") or ""
    m = re.search(r"\((?:\d{4}|n\.d\.)\)\s+(.*)", c)
    return m.group(1) if m else c


def match_folders(recs, lib, only=None):
    """-> (matches {folder: (rec, how)}, unmatched [(folder, reason)], skipped [(folder, reason)], dups [(folder, rec)])."""
    linked = {r.get("library_key") for r in recs if r.get("library_key")}
    by_arx, by_doi, by_title = {}, {}, {}
    for r in recs:
        ids = r.get("ids") or {}
        if ids.get("arxiv"):
            by_arx.setdefault(re.sub(r"v\d+$", "", ids["arxiv"]), []).append(r)
        if ids.get("doi"):
            by_doi.setdefault(ids["doi"].lower(), []).append(r)
        by_title.setdefault(norm(rec_title(r)), []).append(r)
    folders = sorted(d for d in os.listdir(lib) if os.path.isdir(os.path.join(lib, d)))
    matches, unmatched, skipped, dups = {}, [], [], []
    taken = set()
    for d in folders:
        if d in linked or (only and d not in only):
            continue
        text = lib_text(lib, d)
        if len(text) < MIN_TEXT:
            skipped.append((d, f"text.txt is {len(text)} chars (stub or bot-block page): not linked"))
            continue
        arx, dois, titles, head = folder_claims(lib, d)
        cands, how = [], ""
        own = re.fullmatch(r"arxiv-(.+)", d)

        def confirmed(r, own=own, head=head):  # an id quoted in the summary may be a cross-reference: the record's title must be quoted too
            if own and (r.get("ids") or {}).get("arxiv", "").replace("/", "_") == own.group(1).replace("/", "_"):
                return True
            return norm(rec_title(r))[:24] in norm(head)
        for a in arx:
            cands += [r for r in by_arx.get(a, []) if confirmed(r)]
        how = "arxiv" if cands else ""
        if not cands:
            for x in dois:
                cands += [r for r in by_doi.get(x, []) if confirmed(r)]
            how = "doi" if cands else ""
        if not cands:
            for t in titles:
                nt = norm(t)
                # the record's title tail is "Title. Venue": accept the folder's title as its prefix, then guard on authors
                cands += [r for k, rs in by_title.items() if k.startswith(nt) and len(nt) >= 14 for r in rs if surname_ok(r, head)]
                if cands:
                    how = "title"
                    break
        uniq = {r["key"]: r for r in cands}
        if len(uniq) > 1:  # a preprint and its journal version: take the refereed one when exactly one is
            ref = [r for r in uniq.values() if r.get("refereed") == "y"]
            if len(ref) == 1:
                uniq = {ref[0]["key"]: ref[0]}
            else:  # two refereed twins (e.g. a reprint stub): the one with a DOI
                doi = [r for r in uniq.values() if (r.get("ids") or {}).get("doi")]
                if len(doi) == 1:
                    uniq = {doi[0]["key"]: doi[0]}
        if len(uniq) == 1:
            r = next(iter(uniq.values()))
            if r["key"] in taken or r.get("library_key"):
                dups.append((d, r))
                unmatched.append((d, f"duplicate folder: {r['key']} already has its text in {r.get('library_key') or 'another folder'}"))
                continue
            taken.add(r["key"])
            matches[d] = (r, how)
        elif uniq:
            unmatched.append((d, "ambiguous: " + ", ".join(sorted(uniq))))
        else:
            unmatched.append((d, "no record with that arXiv id, DOI or title"))
    return matches, unmatched, skipped, dups


def cmd_link(recs, a):
    matches, unmatched, skipped, dups = match_folders(recs, a.library)
    for d in [x for x in a.skip.split(",") if x]:
        if matches.pop(d, None):
            print(f"HELD   {d:39} left unlinked (--skip)")
    byk = {r["key"]: r for r in recs}
    for d, r in dups:  # a second folder of a paper we already hold: it still tells us the record's arXiv id
        m = re.fullmatch(r"arxiv-(.+)", d)
        if m and not (r.get("ids") or {}).get("arxiv"):
            ax = re.sub(r"v\d+$", "", re.sub(r"^([a-z\-]+)_(\d{7})$", r"\1/\2", m.group(1)))
            print(f"arxiv-id {r['key']:15} += {ax} (from duplicate folder {d})")
            if a.apply:
                byk[r["key"]].setdefault("ids", {})["arxiv"] = ax
    for d, (r, how) in sorted(matches.items()):
        print(f"link  {d:40} -> {r['key']:16} ({how}) {r['citation'][:70]}")
        if a.apply:
            t = lib_text(a.library, d)
            tgt = byk[r["key"]]
            tgt.update(library_key=d, fulltext="y", access="library", statements=good_statements(t), constants=extract.constants(t))
    for d, why in unmatched:
        print(f"NOLINK {d:39} {why}")
    for d, why in skipped:
        print(f"SKIP   {d:39} {why}")
    return len(matches)


REPO_DOI = ("10.5281/", "10.6084/", "10.17605/", "10.2139/", "10.20944/", "10.21203/", "10.13140/", "10.31219/", "10.36227/")


def wants_statements(r):
    """Statement rows are indexed as the paper's own words, so a deposit nobody reviewed (Zenodo, SSRN, ...) would out-rank
    the canonical papers it quotes: only journal papers and arXiv preprints get statements filled in."""
    ids = r.get("ids") or {}
    if ids.get("arxiv"):
        return True
    return r.get("refereed") == "y" and not (ids.get("doi") or "").lower().startswith(REPO_DOI)


def cmd_statements(recs, a):
    zero = more = total = 0
    for r in recs:
        if r.get("fulltext") != "y" or not r.get("library_key"):
            continue
        t = lib_text(a.library, r["library_key"])
        if not t:
            continue
        total += 1
        st = good_statements(t)
        old = r.get("statements") or []
        if old and not a.refresh_all:
            continue  # records that already have statements keep them (their ranks were tuned on those lists)
        if not old and not (a.refresh_all or wants_statements(r)):
            continue
        if r["key"] in a.skip.split(",") or r.get("library_key") in a.skip.split(","):
            continue
        if not old and st:
            zero += 1
        elif len(st) > len(old):
            more += 1
        if a.apply and (st != old):
            r["statements"] = st
    print(f"statements: {total} full-text records; {zero} gain statements from none, {more} gain more")
    return zero + more


# ------------------------------------------------------------------ abstracts
UA = "collatz-corpus-script/1.0"
_last = [0.0]


def get_json(url, headers=None):
    dt = time.time() - _last[0]
    if dt < 1.1:
        time.sleep(1.1 - dt)
    _last[0] = time.time()
    req = urllib.request.Request(url, headers=dict({"User-Agent": UA}, **(headers or {})))
    try:
        with net.urlopen(req, timeout=40) as resp:
            return json.load(resp)
    except Exception as e:  # noqa: BLE001
        return {"_error": str(e)}


def inverted(ii):
    pos = [(p, w) for w, ps in (ii or {}).items() for p in ps]
    return " ".join(w for _, w in sorted(pos))


def clean_jats(s):
    s = re.sub(r"<[^>]+>", " ", s or "")
    s = re.sub(r"^\s*abstract\s*[:.]?\s*", "", " ".join(s.split()), flags=re.I)
    return s.strip()


def important(r):
    """Papers worth a network call: a seed, well cited, or well connected in the kept citation graph."""
    return bool(r.get("seed")) or (r.get("cited_by_count") or 0) >= 10 or (r.get("seeds_citing_or_cited") or 0) >= 5


def fetch_abstract(r):
    """-> (text, source) or ('', why)."""
    key, ids = r["key"], r.get("ids") or {}
    if re.fullmatch(r"W\d+", key):
        d = get_json("https://api.openalex.org/works/" + key + "?select=abstract_inverted_index")
        t = inverted(d.get("abstract_inverted_index"))
        if t:
            return t, "openalex"
    doi = ids.get("doi")
    if doi and not doi.startswith("10.5281/zenodo"):
        d = get_json("https://api.crossref.org/works/" + urllib.parse.quote(doi, safe="/"))
        t = clean_jats(((d.get("message") or {}).get("abstract")))
        if len(t) >= 80:
            return t, "crossref"
    return "", "none published"


def cmd_abstracts(recs, a):
    todo = [r for r in recs if not r.get("abstract") and (a.all or important(r))]
    todo.sort(key=lambda r: -(r.get("cited_by_count") or 0))
    if a.limit:
        todo = todo[:a.limit]
    got = 0
    print(f"abstracts: {len(todo)} important records without one")
    for r in todo:
        if not a.apply:
            print(f"  would try {r['key']:14} {r['citation'][:80]}")
            continue
        t, src = fetch_abstract(r)
        print(f"  {r['key']:14} {src:15} {r['citation'][:70]}")
        if t:
            r["abstract"], r["abstract_src"] = t, src
            got += 1
    return got


def cmd_extras(recs, a):
    have_keys = {r["key"] for r in recs}
    have_doi = {((r.get("ids") or {}).get("doi") or "").lower() for r in recs} - {""}
    n = 0
    for e in EXTRAS:
        if e["key"] in have_keys or (e["ids"].get("doi") or "x").lower() in have_doi:
            print(f"extras: {e['key']} already present")
            continue
        rec = {"key": e["key"], "citation": e["citation"], "year": e["year"], "refereed": e["refereed"], "ids": e["ids"],
               "hop": 1, "seed": False, "cited_by_count": e["cited_by_count"], "seeds_citing_or_cited": 0, "abstract": "",
               "fulltext": "n", "access": "metadata-only", "statements": [], "constants": []}
        if e.get("abstract"):
            rec["abstract"], rec["abstract_src"] = e["abstract"], "curated description"
        if e.get("kind"):
            rec["kind"] = e["kind"]
        print(f"extras: add {e['key']} {e['citation'][:90]}")
        n += 1
        if a.apply:
            recs.append(rec)
    return n


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("cmd", choices=["link", "statements", "abstracts", "extras", "all"])
    ap.add_argument("--index", default=os.path.join(HERE, "INDEX.jsonl"))
    ap.add_argument("--library", default=os.path.join(HERE, "..", "library"))
    ap.add_argument("--apply", action="store_true", help="write the changes (default: dry run)")
    ap.add_argument("--all", action="store_true", help="abstracts: every record without one, not only the important ones")
    ap.add_argument("--refresh-all", action="store_true", help="statements: also re-extract records that already have statements")
    ap.add_argument("--skip", default="", help="link: comma list of library folders to leave unlinked")
    ap.add_argument("--limit", type=int, default=0, help="abstracts: at most N records")
    a = ap.parse_args(argv)
    recs = read_jsonl(a.index)
    cmds = ["link", "statements", "extras"] if a.cmd == "all" else [a.cmd]
    changed = 0
    for c in cmds:
        changed += {"link": cmd_link, "statements": cmd_statements, "abstracts": cmd_abstracts, "extras": cmd_extras}[c](recs, a)
    if a.apply and changed:
        write_jsonl(a.index, recs)
        print(f"wrote {a.index} ({len(recs)} records)")
    elif not a.apply:
        print("dry run: nothing written (add --apply)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

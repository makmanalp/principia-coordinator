#!/usr/bin/env python3 -I
"""Pandoro71 (#147): data for the 'Collatz project: knowledge graph' page.

Inputs (all public, cached; run fetch_meta.py and `./p notes scan` first):
  log/notes_cache/*.md      every research-note page (bodies: citations, Lean mentions, DOIs / arXiv ids)
  work/kg/raw/notes.json    note metadata from /api/collatz/notes (author, model, part, created_at, channel)
  work/kg/raw/parts.json    every part from /api/collatz/parts (status, kind, route, done_at, updated_at)
  log/lean_cache/index.json Lean file list (stems -> paths)
  log/feed_cache.json       landed theorems (file -> author, model, first landing time)
  docs/ROSETTA.md           outside-idea rows
Writes work/kg/data.json (+ stats on stdout). Cluster names live in NAMES below (named by hand from the
top title words that this script prints with --words).
Run from the repo root:  python3 -I work/kg/build_data.py [--words]
"""
import json, math, os, random, re, sys, urllib.parse
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import outreach  # noqa: E402  (invitee author views, #author=<slug>)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
CACHE = os.path.join(ROOT, "log/notes_cache")
NID = re.compile(r"n-[0-9a-f]{10}")
LEANP = re.compile(r"Collatz/(?:Community/)?Ledger/(\w+)\.lean|\b(\w{4,})\.lean\b")
DECL = re.compile(r"`([A-Z][A-Za-z0-9]+)\.([A-Za-z_][A-Za-z0-9_'.]*)`")
ARX = re.compile(r"arXiv[:\s]*(\d{4}\.\d{4,5})|arxiv\.org/abs/(\d{4}\.\d{4,5})", re.I)
DOI = re.compile(r"\b(10\.\d{4,9}/[^\s)\]>,;`*\"']+)")
PART = re.compile(r"\b((?:lean|think|crit|explore)-[0-9a-f]{12})\b")
CAP_NOTES, CAP_LEAN, CAP_PARTS, CAP_EXT, CAP_FRESH = 1450, 320, 260, 140, 100
CAP_FRESH_AUTHOR = 8
CAP_INVITEE = 30  # notes drawn per outreach invitee (most cited first); the banner reports the full count
OR = {}  # outreach state handed from main() to emit()
MEMBER_MAX = 60  # part groups larger than this are not starred (no hubs from broad mentions)
# process notes (audits, recomputation batches, ledger / catch-up indexes, duplicate checks, triage, landing receipts)
# are not drawn: they cite everything they audit and would swamp the graph. Their links are folded into edges
# (a landing receipt that names a source note and a Lean file becomes a direct note -> file edge).
BOOK = re.compile(r"catch-up batch|ledger index|duplicate check|note verification|recomputation|recomputed|\baudit|triage|"
                  r"\bEmber [A-Z]\b|^Formalize a claim|formali[sz]ed standalone|newly landed|^Landed\b|batch \d+ index", re.I)


# ---------------------------------------------------------------- notes
def load_meta():
    meta = {}
    p = os.path.join(HERE, "raw/notes.json")
    for n in json.load(open(p)) if os.path.exists(p) else []:
        meta[n["id"]] = n
    return meta


def clean(s):
    s = re.sub(r"<[^>]+>", "", s)
    s = re.sub(r"[`*_#>|]+", "", s)
    s = re.sub(r"\$+", "", s)
    s = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", s)
    return re.sub(r"\s+", " ", s).strip()


def scan_pages():
    """id -> body info, from cached pages. Two formats: anchored agent notes (n-xxxxxxxxxx) and the
    Astra campaign route pages (<a id="slug"></a> + '# Title')."""
    out = {}
    chans = json.load(open(os.path.join(CACHE, "channels.json")))
    upd = {c["slug"]: c.get("updated_at") or 0 for c in chans}
    for fn in sorted(os.listdir(CACHE)):
        if not fn.endswith(".md"):
            continue
        slug = fn[:-3]
        chan = re.sub(r"--p\d+$", "", slug)
        if chan in ("ledger", "overview"):
            continue
        txt = open(os.path.join(CACHE, fn), encoding="utf-8", errors="replace").read()
        if '<a id="n-' in txt:
            parts = re.split(r'(?=<a id="n-[0-9a-f]{10}"></a>)', txt)
            prev_title = ""
            for p in parts:
                m = re.match(r'<a id="(n-[0-9a-f]{10})"></a>\*([^·]*)·\s*@(\S+)(?: via ([^·*]*))?(?:·\s*([^*]*))?\*', p)
                body = p.split("\n## ")[0]
                if m:
                    out[m.group(1)] = {"title": prev_title, "chan": chan, "page": slug, "time": m.group(2).strip(),
                                       "author": m.group(3), "model": (m.group(5) or "").strip(), "body": body[m.end():],
                                       "full": re.sub(r"\n## [^\n]*\s*$", "", p[m.end():])}  # whole note, sub-headings kept
                t = re.findall(r"^## (.+)$", p, re.M)
                prev_title = t[-1].strip() if t else ""
        else:
            for p in re.split(r'(?=<a id="[a-z0-9-]+"></a>)', txt)[1:]:
                m = re.match(r'<a id="([a-z0-9-]+)"></a>\s*# (.+)', p)
                if not m:
                    continue
                key = "c:%s#%s" % (chan, m.group(1))
                out[key] = {"title": m.group(2).strip(), "chan": chan, "page": slug, "time": "", "upd": upd.get(slug, 0),
                            "author": "astra-campaign", "model": "Codex (Astra)", "body": p[m.end():]}
    return out


def ms_of(t):
    m = re.match(r"(\d{4})-(\d\d)-(\d\d) (\d\d):(\d\d)", t or "")
    if not m:
        return 0
    import calendar
    y, mo, d, h, mi = map(int, m.groups())
    return calendar.timegm((y, mo, d, h, mi, 0)) * 1000


# ---------------------------------------------------------------- rosetta
def rosetta():
    rows, sec = [], ""
    for line in open(os.path.join(ROOT, "docs/ROSETTA.md"), encoding="utf-8"):
        if not line.startswith("|") or line.startswith("|---") or line.startswith("| Project term"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) >= 2 and cells[0].startswith("**") and not any(cells[1:]):
            sec = cells[0].strip("*")
            continue
        cells += [""] * (5 - len(cells))
        term = re.split(r"\s*<br\s*/?>\s*", cells[0], flags=re.I)[0]  # drop the "<br>Plain: ..." / "<br>★ label" extras
        rows.append({"sec": sec, "term": term, "ext": cells[1], "status": cells[2], "ours": cells[3],
                     "theirs": "; ".join(c for c in cells[4:] if c.strip(" ;"))})
    return rows


# ---------------------------------------------------------------- fields (heuristic keyword rules)
FIELDS = [
    ("padic", "2-adic and p-adic dynamics",
     r"2-adic|p-adic|3-adic|\bZ_?2\b|ℤ_?2|cylinder|odometer|conjuga|residue class|mod 2\^|2\^k class|affine (?:map|ray|forest|word)|\bray\b|sub-ray|forest|branch|valuation|ternary"),
    ("ergodic", "Ergodic theory and density",
     r"densit|almost all|almost every|\bTao\b|logarithmic|measure|random walk|stationar|Markov|entropy|mixing|equidistrib|Syracuse random|Syracuse (?:law|distribution|densit|tail|offset)|collision.energy|Gaussian|first returns?|excursion|occupan|probabilis|drift|heuristic model|Krasikov|Lagarias.?Weiss|Frobenius|GRH|Chebotarev|character sum|Fourier|frequenc"),
    ("dioph", "Diophantine approximation and cycles",
     r"(?<!audit )(?<!Ember . )\bcycles?\b|linear forms? in log|Baker|continued fraction|log ?2 ?3|log_2 ?3|2\^s ?- ?3\^k|Steiner|Simons|de Weger|Diophantine|Rhin|Laurent|resultant|periodic orbit|loop|Hercher|Eliahou"),
    ("lattice", "Lattices, theta series, modular forms",
     r"\bE8\b|E_8|\blattices?\b|theta (?:series|function)|Jacobi|modular form|Leech|Eisenstein|quadratic form|Siegel|Hecke|root system|sphere packing|cusp form|elliptic"),
    ("words", "Combinatorics on words, parity vectors",
     r"parity (?:vector|sequence|word)|\bword|automat|De Bruijn|Sturmian|regular language|transducer|substitution|necklace|Lyndon|run-length|odd run|episode|streak|pattern|block code|Kraft"),
    ("ranks", "Well-founded orders and ranks",
     r"\brank|price|well-founded|wellfounded|termination|ordinal|descent|wallet|buyer|helper|induction|tariff|allowance|budget|funded|purchas|paid|caller|measure decrease|potential function|Lyapunov"),
    ("lean", "Formal verification, Lean engineering",
     r"\bLean\b|Mathlib|tactic|native_decide|\bdecide\b|kernel|timeout|heartbeat|\bport\b|landed|sorry|axiom|elaborat|\bsimp\b|omega|compile|build server|land check|\.lean\b"),
    ("compute", "Computation and certificates",
     r"certificate|exhaustive|enumerat|computed|computation|verified up to|search|SAT|solver|replay|sieve|table of|brute|script|benchmark|\bGPU\b|records?\b|data set|sha256|manifest"),
]
FIELD_RX = [(k, name, re.compile(rx, re.I)) for k, name, rx in FIELDS]


def field_scores(text, title=""):
    sc = Counter()
    for k, _, rx in FIELD_RX:
        sc[k] += len(rx.findall(text)) + 3 * len(rx.findall(title))
    return sc


# ---------------------------------------------------------------- Louvain (undirected, weighted, seeded)
def louvain(nodes, wedges, seed=7, res=1.0):
    rnd = random.Random(seed)
    nodes = sorted(nodes)  # deterministic regardless of PYTHONHASHSEED
    idx = {n: i for i, n in enumerate(nodes)}
    adj = [defaultdict(float) for _ in nodes]
    for (a, b), w in sorted(wedges.items()):
        i, j = idx[a], idx[b]
        if i == j:
            continue
        adj[i][j] += w
        adj[j][i] += w
    member = list(range(len(nodes)))  # original node -> current super-node
    while True:
        n = len(adj)
        k = [sum(a.values()) + 2 * a.get(i, 0) * 0 for i, a in enumerate(adj)]
        m2 = sum(k) or 1.0
        com = list(range(n))
        tot = k[:]
        moved, improved = True, False
        order = list(range(n))
        while moved:
            moved = False
            rnd.shuffle(order)
            for i in order:
                ci = com[i]
                links = defaultdict(float)
                for j, w in adj[i].items():
                    if j != i:
                        links[com[j]] += w
                tot[ci] -= k[i]
                best, bg = ci, links.get(ci, 0) - res * tot[ci] * k[i] / m2
                for c, w in links.items():
                    g = w - res * tot[c] * k[i] / m2
                    if g > bg + 1e-12:
                        best, bg = c, g
                tot[best] += k[i]
                if best != ci:
                    com[i] = best
                    moved = improved = True
        if not improved:
            break
        ren = {c: r for r, c in enumerate(sorted(set(com)))}
        com = [ren[c] for c in com]
        nadj = [defaultdict(float) for _ in ren]
        for i in range(n):
            for j, w in adj[i].items():
                nadj[com[i]][com[j]] += w
        member = [com[s] for s in member]
        adj = nadj
    return {nodes[i]: member[i] for i in range(len(nodes))}


def pick_authors(ae):
    """Port of pickAuthors() in index.src.html: ae = [(author, nodes)] sorted descending; returns the named count."""
    MIN, MAX, tot = 10, 20, sum(c for _, c in ae)
    if len(ae) <= MIN:
        return len(ae)
    hi = MIN
    while hi < min(MAX, len(ae)) and ae[hi][1] >= 0.01 * tot:
        hi += 1
    best, br = MIN, 0.0
    for k in range(MIN, hi + 1):
        r = ae[k - 1][1] / ae[k][1] if k < len(ae) else float("inf")
        if r > br:
            br, best = r, k
    return best


def update_readme(named, other, snap_day):
    """Rewrite the <!-- kg:contributors --> line of work/kg/README.md from the build (never hard-coded)."""
    p = os.path.join(HERE, "README.md")
    txt = open(p, encoding="utf-8").read()
    line = "%d named + \"everyone else\" (%d people) in the %s snapshot" % (named, other, snap_day)
    new = re.sub(r"(<!-- kg:contributors -->).*?(<!-- /kg:contributors -->)", lambda m: m.group(1) + line + m.group(2), txt)
    if new != txt:
        open(p, "w", encoding="utf-8").write(new)


def main():
    words = "--words" in sys.argv
    meta = load_meta()
    pages = scan_pages()
    parts = {p["id"]: p for p in json.load(open(os.path.join(HERE, "raw/parts.json")))}
    lean_idx = json.load(open(os.path.join(ROOT, "log/lean_cache/index.json")))["files"]
    stem2path = {}
    for f in lean_idx:
        st = os.path.basename(f["path"])[:-5] if f["path"].endswith(".lean") else None
        if st:
            stem2path.setdefault(st, []).append(f["path"])
    stem2path = {s: sorted(v, key=lambda p: ("Community/Ledger" not in p, len(p)))[0] for s, v in stem2path.items()}
    lean_upd = {f["path"]: f.get("updated_at") or 0 for f in lean_idx}
    feed = json.load(open(os.path.join(ROOT, "log/feed_cache.json")))["items"]
    file_feed = defaultdict(list)
    for it in feed.values():
        file_feed[it["file"]].append(it)
    ros = rosetta()

    # ---- per-note info
    info = {}
    for nid, pg in pages.items():
        m = meta.get(nid, {})
        body = pg["body"]
        lean = set()
        for a, b in LEANP.findall(body):
            st = a or b
            if st in stem2path:
                lean.add(st)
        decls = defaultdict(set)
        for st, d in DECL.findall(body):
            if st in stem2path:
                decls[st].add(d)
                lean.add(st)
        ext = set()
        for a, b in ARX.findall(body):
            ext.add("arXiv:" + (a or b))
        for d in DOI.findall(body):
            d = d.rstrip(".")
            if "zenodo" in d.lower() or len(d) < 60:
                ext.add("doi:" + d)
        t = int(m.get("created_at") or 0) or ms_of(pg["time"]) or pg.get("upd", 0)
        info[nid] = {
            "title": (m.get("title") or pg["title"] or "(untitled)").strip(),
            "author": m.get("author") or pg["author"], "via": m.get("via") or "",
            "model": pg["model"] or (m.get("via", "").split("·")[-1].strip() if m.get("via") else ""),
            "chan": m.get("channel") or pg["chan"], "page": pg["page"], "t": t, "approx_t": nid.startswith("c:"),
            "part": m.get("part") or "", "chars": int(m.get("chars") or len(body)),
            "cites": sorted(set(NID.findall(body)) - {nid}), "lean": sorted(lean),
            "decls": {k: sorted(v)[:6] for k, v in decls.items()}, "ext": sorted(ext),
            "parts_in_body": sorted(set(PART.findall(body))),
            "excerpt": clean(body[:3000])[:420], "fb": body[:6000],
        }
    # campaign route pages cite each other by slug link: channel=<chan>--pK#<slug>
    for nid, x in info.items():
        if nid.startswith("c:"):
            body = pages[nid]["body"]
            for ch, sl in re.findall(r"channel=([a-z-]+?)(?:--p\d+)?#([a-z0-9-]+)", body):
                k = "c:%s#%s" % (ch, sl)
                if k in info and k != nid:
                    x["cites"].append(k)
    print("notes parsed", len(info), "with meta", sum(1 for k in info if k in meta), file=sys.stderr)

    # ---- citation degree over the whole corpus (process notes excluded), then choose the substantive set
    book = {n for n, x in info.items() if BOOK.search(x["title"])}
    indeg = Counter()
    for nid, x in info.items():
        if nid in book:
            continue
        for c in set(x["cites"]):
            if c in info:
                indeg[c] += 1
    def score(nid):
        x = info[nid]
        outd = min(6, sum(1 for c in set(x["cites"]) if c in info))
        return (3 * indeg[nid] + outd + 1.5 * bool(x["lean"]) + 3 * bool(x["ext"]) + min(x["chars"], 9000) / 3000
                + (4 if x["chan"] not in ("findings",) else 0))
    cands = [n for n in info if n not in book and (indeg[n] >= 1 or info[n]["ext"] or n.startswith("c:") or info[n]["chan"] in ("critique", "explainers", "campaign-log"))]
    cands.sort(key=lambda n: -score(n))
    camp = [n for n in cands if n.startswith("c:")]  # the Astra campaign route notes: all of them (the early directions)
    # fresh notes (last 36 h) can't be cited yet: keep those that cite a note, so the newest work shows up.
    # A critique titled "... audit" is a review, not bookkeeping, when nothing else in BOOK matches.
    tmax = max(x["t"] for x in info.values() if not x["approx_t"])
    def bookish(n):
        return n in book and not (info[n]["chan"] == "critique" and not BOOK.search(re.sub(r"\baudit", "", info[n]["title"], flags=re.I)))
    # (the project posts thousands of notes a day, so take the best CAP_FRESH of the last 24 h by score,
    # counting only citations into the main set)
    rest0 = [n for n in cands if not n.startswith("c:")][:CAP_NOTES - len(camp) - CAP_FRESH]
    K0 = set(camp) | set(rest0)
    recent = [n for n, x in info.items() if not x["approx_t"] and x["t"] >= tmax - 24 * 3.6e6
              and n not in K0 and not bookish(n)]
    pool = [n for n in recent if any(c in K0 for c in info[n]["cites"])]
    # Pandoro88: a day's thread often cites only that day's notes (e.g. a critique of a new criterion), so let a
    # recent note join through a recent note already in the pool (citation chains, at most 3 hops)
    for _ in range(3):
        P = set(pool)
        pool += [n for n in recent if n not in P and any(c in P for c in info[n]["cites"])]
    def fscore(n):
        x = info[n]
        return (2 * min(6, sum(1 for c in set(x["cites"]) if c in K0 or c in P)) + 1.5 * bool(x["lean"]) + 3 * bool(x["ext"])
                + min(x["chars"], 9000) / 3000 + 3 * indeg[n] + (2 if x["chan"] == "critique" else 0))
    P = set(pool)
    # at most CAP_FRESH_AUTHOR fresh notes per author, so one prolific run (a series of tau records) doesn't take
    # every slot; leftover slots go back to the best remaining notes
    fresh, per = [], Counter()
    rk = sorted(pool, key=lambda n: -fscore(n))
    for n in rk:
        if len(fresh) < CAP_FRESH and per[info[n]["author"]] < CAP_FRESH_AUTHOR:
            fresh.append(n); per[info[n]["author"]] += 1
    fresh += [n for n in rk if n not in fresh][:CAP_FRESH - len(fresh)]
    if "--fresh" in sys.argv:
        rk = sorted(pool, key=lambda n: -fscore(n))
        for q in sys.argv[sys.argv.index("--fresh") + 1:]:
            print("fresh rank", q, rk.index(q) if q in rk else ("kept" if q in K0 else "not in pool"), "of", len(rk), file=sys.stderr)
    # notes our curated maps name (docs/ROSETTA.md, docs/CONTROLS.md) are always drawn
    docn = set()
    for fn in ("docs/ROSETTA.md", "docs/CONTROLS.md"):
        docn |= set(NID.findall(open(os.path.join(ROOT, fn), encoding="utf-8").read()))
    # hand-pinned thread heads (work/kg/fresh_pins.txt, one id per line, '#' comments): new threads whose notes
    # cite only each other, so the score above can't see them yet
    pins = os.path.join(HERE, "fresh_pins.txt")
    if os.path.exists(pins):
        docn |= set(NID.findall(re.sub(r"#.*", "", open(pins, encoding="utf-8").read())))
    fresh += sorted(n for n in docn if n in info and n not in K0 and n not in fresh and not bookish(n))
    # today's landings: a receipt of the last 24 h naming at most 3 notes and a Lean file keeps its source notes
    # and the file (most recent first, at most CAP_FRESH files)
    fresh_lean = []
    for b in sorted((b for b in book if not info[b]["approx_t"] and info[b]["t"] >= tmax - 24 * 3.6e6 and info[b]["lean"]),
                    key=lambda b: -info[b]["t"]):
        src = [c for c in info[b]["cites"] if c in info and not bookish(c)]
        if 1 <= len(src) <= 3 and len(fresh_lean) < CAP_FRESH:
            fresh_lean += [st for st in info[b]["lean"][:2] if st not in fresh_lean]
            fresh += [c for c in src if c not in K0 and c not in fresh]
    stats_fresh_lean = len(fresh_lean)
    # outreach invitees (authors_outreach.tsv): every note citing one of their papers or naming them is a candidate;
    # the CAP_INVITEE best by score are drawn, even process notes (an audit of their paper is exactly what they want to see)
    C, invs, ores = outreach.match({n: pages[n].get("full", pages[n]["body"]) for n in info})
    have = set(camp) | set(rest0) | set(fresh)
    inv_drawn = {}
    for inv in invs:
        r = ores[inv["slug"]]
        alln = set(r["name"]).union(*r["papers"].values()) if r["papers"] else set(r["name"])
        alln &= set(info)
        bypap = set().union(*r["papers"].values()) if r["papers"] else set()
        # notes naming one of their papers first (they carry the paper links), then by score
        inv_drawn[inv["slug"]] = (sorted(alln, key=lambda n: (n not in bypap, -score(n), n))[:CAP_INVITEE], len(alln))
    inv_extra = sorted({n for d, _ in inv_drawn.values() for n in d} - have)
    OR.update(C=C, invs=invs, ores=ores, drawn=inv_drawn)
    book -= set(fresh) | {n for d, _ in inv_drawn.values() for n in d}
    keep = camp + rest0 + fresh + inv_extra
    stats_fresh = len(fresh)
    for n in keep:  # field keyword scores, only for drawn notes (slow regexes)
        info[n]["fsc"] = field_scores(info[n]["fb"], info[n]["title"])
    K = set(keep)
    stats = {"notes_total": len(info), "notes_process": len(book), "notes_candidates": len(cands), "notes_kept": len(keep), "notes_fresh": stats_fresh, "lean_landed_today": stats_fresh_lean,
             "by_channel_total": Counter(x["chan"] for x in info.values()), "by_channel_kept": Counter(info[n]["chan"] for n in keep)}

    # ---- edges among kept notes
    edges = {}  # (a,b) -> type ; a cites b
    for a in keep:
        for b in info[a]["cites"]:
            if b in K and b != a:
                edges[(a, b)] = "cite"
    # ---- Lean files
    lc = Counter(st for n in keep for st in info[n]["lean"])
    for b in book:  # files landed from kept notes (via a receipt) count too
        if any(c in K for c in info[b]["cites"]):
            lc.update(set(info[b]["lean"]))
    lean_keep = [st for st, c in sorted(lc.items(), key=lambda kv: (-kv[1], kv[0])) if c >= 2][:CAP_LEAN]
    lean_keep += sorted(({st for n in fresh for st in info[n]["lean"]} | set(fresh_lean)) - set(lean_keep))  # files named by fresh notes or landed today
    lean_keep += sorted({st for d, _ in inv_drawn.values() for n in d if len(info[n]["lean"]) <= 6 for st in info[n]["lean"]}
                        - set(lean_keep))  # and by invitee notes (not inventories naming more than 6 files)
    LK = set(lean_keep)
    for n in keep:
        for st in info[n]["lean"]:
            if st in LK:
                edges[(n, "L:" + st)] = "decl" if st in info[n]["decls"] else "lean"
    # ---- process notes folded into edges: a receipt naming kept notes and kept Lean files links them directly
    nfold = 0
    for b in sorted(book):
        src = [c for c in info[b]["cites"] if c in K]
        lf = [st for st in info[b]["lean"] if st in LK]
        if src and lf and len(src) <= 3:
            for n in src:
                for st in lf[:4]:
                    if (n, "L:" + st) not in edges:
                        edges[(n, "L:" + st)] = "landed"
                        nfold += 1
    stats["edges_folded_from_receipts"] = nfold
    # ---- parts: a part is linked to the kept notes posted under it (note.part) or naming it in their text
    pn = defaultdict(set)
    for n in keep:
        if info[n]["part"]:
            pn[info[n]["part"]].add(n)
        for p in info[n]["parts_in_body"]:
            pn[p].add(n)
    part_keep = [p for p, s in sorted(pn.items(), key=lambda kv: -len(kv[1])) if p in parts and len(s) >= 2][:CAP_PARTS]
    PK = set(part_keep)
    for p in part_keep:
        for n in pn[p]:
            edges[("P:" + p, n)] = "part"
        lf = parts[p].get("lean_file")
        if lf and lf != "None":
            st = os.path.basename(lf)[:-5]
            if st in LK:
                edges[("P:" + p, "L:" + st)] = "partlean"
    # ---- external papers cited in kept notes
    ec = Counter(e for n in keep for e in info[n]["ext"])
    ext_keep = [e for e, c in sorted(ec.items(), key=lambda kv: (-kv[1], kv[0]))][:CAP_EXT]
    EK = set(ext_keep)
    for n in keep:
        for e in info[n]["ext"]:
            if e in EK:
                edges[(n, "X:" + e)] = "paper"
    # invitee papers cited by drawn notes become paper nodes (same key as a cited id when one exists), tied to an
    # author node A:<slug>; notes that name the invitee without a paper id link to the author node
    ekl = {e.lower(): e for e in ext_keep}
    inv_nodes = []
    for inv in invs:
        sl, r = inv["slug"], ores[inv["slug"]]
        dr = set(inv_drawn[sl][0])
        if not dr:
            continue
        a = "A:" + sl
        inv_nodes.append(a)
        via_paper = set()
        for k, ns in r["papers"].items():
            key = C[k]["ext"]
            if not key or not (ns & dr):
                continue
            key = ekl.setdefault(key.lower(), key)
            if key not in EK:
                ext_keep.append(key); EK.add(key)
            edges[("X:" + key, a)] = "by"
            for n in ns & dr:
                edges[(n, "X:" + key)] = "paper"
                via_paper.add(n)
        for n in (r["name"] & dr) - via_paper:
            edges[(n, a)] = "mention"
    # ---- Rosetta rows: joined to kept notes / Lean files named in the 'ours' column, and to papers named
    ros_keep = []
    for i, r in enumerate(ros):
        tg = set()
        for nid in NID.findall(r["ours"]):
            if nid in K:
                tg.add(nid)
        for st, d in DECL.findall(r["ours"] + " " + r["term"]):
            if st in LK:
                tg.add("L:" + st)
        for a, b in LEANP.findall(r["ours"]):
            if (a or b) in LK:
                tg.add("L:" + (a or b))
        for a, b in ARX.findall(r["theirs"] + r["ext"]):
            if "arXiv:" + (a or b) in EK:
                tg.add("X:arXiv:" + (a or b))
        ety = "rosetta"
        if not tg:  # no explicit source: join by the project term's phrases found in note titles (heuristic)
            phr = [p.strip(" .`*") for p in re.split(r"[/,;()]|<->|=|\bvs\b", re.sub(r"\*\*", "", r["term"]))]
            phr = [p for p in phr if 4 <= len(p) <= 32 and not p.isdigit()]
            for p in phr:
                rx = re.compile(r"(?<![A-Za-z])" + re.escape(p) + r"(?![a-z])", re.I)
                hits = sorted((n for n in keep if rx.search(info[n]["title"])), key=lambda n: -indeg[n])[:3]
                tg.update(hits)
            ety = "rosetta-term"
        ros_keep.append((i, tg))
        for t in tg:
            edges[("R:%d" % i, t)] = ety
    stats["rosetta_rows"] = len(ros)
    stats["rosetta_linked"] = sum(1 for _, tg in ros_keep if tg)
    stats["rosetta_term_joined"] = len({a for (a, b), t in edges.items() if t == "rosetta-term"})
    ros_keep = [(i, tg) for i, tg in ros_keep if tg]

    # ---- soft membership edges (#225): a note that cites no note is still tied to the notes posted under the same
    # part, to notes naming that part in their text (chat mention), and across parts whose "sources" point at each
    # other's thread. Star onto the earliest note of a group, only between kept notes, a distinct edge kind
    # ("member") with a low layout weight, so these never steer the clusters.
    stats["member_edges"], stats["member_rescued"] = 0, 0
    grp = defaultdict(set)
    for n in keep:
        if info[n]["part"]:
            grp[info[n]["part"]].add(n)
        for pid in info[n]["parts_in_body"]:
            grp[pid].add(n)
    drawn_before = {a for a, b in edges} | {b for a, b in edges}

    def link_soft(a, b):
        if a != b and (a, b) not in edges and (b, a) not in edges:
            edges[(a, b)] = "member"
    anchor = {}
    for pid, mem in sorted(grp.items()):
        if len(mem) < 2 or len(mem) > MEMBER_MAX:
            continue
        mem = sorted(mem, key=lambda n: (info[n]["t"], n))
        anchor[pid] = mem[0]
        for n in mem[1:]:
            link_soft(mem[0], n)
    t2p = {p.get("thread"): pid for pid, p in parts.items() if p.get("thread")}
    for pid, p in parts.items():
        src = p.get("sources") or []
        if isinstance(src, str):
            try:
                src = json.loads(src)
            except ValueError:
                src = []
        for sref in src if isinstance(src, list) else []:
            m = re.search(r"thread=([^&\"']+)", (sref or {}).get("href", "") if isinstance(sref, dict) else "")
            q = t2p.get(urllib.parse.unquote(m.group(1))) if m else None
            if q and q != pid and pid in anchor and q in anchor:
                link_soft(anchor[pid], anchor[q])
    drawn_after = {a for a, b in edges} | {b for a, b in edges}
    stats["member_edges"] = sum(1 for t in edges.values() if t == "member")
    stats["member_rescued"] = sum(1 for n in keep if n in drawn_after and n not in drawn_before)

    # ---- node list
    nodes = list(keep) + ["L:" + s for s in lean_keep] + ["P:" + p for p in part_keep] + ["X:" + e for e in ext_keep] + ["R:%d" % i for i, _ in ros_keep] + inv_nodes
    # ---- drop isolated nodes (no drawn neighbour): they carry no graph information
    linked = {a for a, b in edges} | {b for a, b in edges}
    stats["isolated_dropped"] = Counter(n[:2] if n[1] == ":" else "n-" for n in nodes if n not in linked)
    stats["isolated_dropped_authors"] = dict(Counter(info[n]["author"] for n in nodes if n in info and n not in linked).most_common(8))
    stats["kept_by_author_before_drop"] = {a: c for a, c in Counter(info[n]["author"] for n in keep).items() if "kolpakov" in a}
    nodes = [n for n in nodes if n in linked]
    ros_keep = [(i, tg) for i, tg in ros_keep if "R:%d" % i in linked]
    lean_keep = [s for s in lean_keep if "L:" + s in linked]
    ext_keep = [e for e in ext_keep if "X:" + e in linked]
    stats["notes_kept"] = sum(1 for n in nodes if n in info)
    # ---- communities on the undirected weighted graph (Rosetta rows and papers do not steer the clusters)
    W = Counter()
    wt = {"landed": 0.8, "cite": 1.0, "lean": 0.6, "decl": 0.8, "part": 0.7, "partlean": 0.6, "paper": 0.3, "rosetta": 0.2, "rosetta-term": 0.1, "member": 0.1, "by": 0.3, "mention": 0.3}
    for (a, b), ty in edges.items():
        W[tuple(sorted((a, b)))] += wt[ty]
    com = louvain(nodes, W, seed=7, res=float(os.environ.get("KG_RES", "0.4")))
    sizes = Counter(com.values())
    rank = {c: i for i, (c, _) in enumerate(sorted(sizes.items(), key=lambda kv: (-kv[1], min(n for n in nodes if com[n] == kv[0]))))}
    com = {n: rank[c] for n, c in com.items()}

    # ---- print words per cluster (for naming by hand)
    if words:
        stop = set("the a an of for to and in on at by with from is are be as or its it this that not no all one two via into over under than then their our we".split())
        for c in range(min(24, len(rank))):
            mem = [n for n in nodes if com[n] == c]
            notes_c = [n for n in mem if n in info]
            wc = Counter(w for n in notes_c for w in set(re.findall(r"[a-z][a-z0-9-]{2,}", info[n]["title"].lower())) if w not in stop)
            tops = sorted(notes_c, key=lambda n: -indeg[n])[:4]
            au = Counter(info[n]["author"] for n in notes_c).most_common(3) + Counter(info[n]["chan"] for n in notes_c).most_common(3)
            print(f"\n[{c}] n={len(mem)} notes={len(notes_c)} lean={sum(1 for n in mem if n.startswith('L:'))} parts={sum(1 for n in mem if n.startswith('P:'))} {au}")
            print("   ", ", ".join(f"{w}:{k}" for w, k in wc.most_common(14)))
            for n in tops[:3]:
                print("    -", info[n]["title"][:110])
        return

    json.dump({"nodes": nodes, "com": com, "edges": [[a, b, t] for (a, b), t in edges.items()], "stats": stats},
              open(os.path.join(HERE, "raw/_graph.json"), "w"))
    emit(nodes, com, edges, info, indeg, parts, pn, lean_keep, file_feed, stem2path, lean_upd, ext_keep, ec, ros, ros_keep, stats)


# ---------------------------------------------------------------- cluster names (by hand, from --words output)
NAMES = {}
NAME_FILE = os.path.join(HERE, "cluster_names.json")
if os.path.exists(NAME_FILE):
    NAMES = {int(k): v for k, v in json.load(open(NAME_FILE)).items()}


def emit(nodes, com, edges, info, indeg, parts, pn, lean_keep, file_feed, stem2path, lean_upd, ext_keep, ec, ros, ros_keep, stats):
    idx = {n: i for i, n in enumerate(nodes)}
    nb = defaultdict(set)
    for a, b, *_ in [(a, b) for (a, b) in edges]:
        nb[a].add(b); nb[b].add(a)
    ncl = max(com.values()) + 1
    # ---- field per node: keyword scores; Lean files / parts / rows inherit from their neighbours
    fkeys = [k for k, _, _ in FIELDS]
    fsc = {}
    for n in nodes:
        if n in info:
            fsc[n] = Counter(info[n]["fsc"])
    rosfs = {}
    for i, tg in ros_keep:
        r = ros[i]
        s = field_scores(r["ext"] + " " + r["theirs"], r["ext"])
        s.update(field_scores(r["term"]))
        rosfs[i] = s
        fsc["R:%d" % i] = s
        for t in tg:  # the Rosetta 'external equivalent' column votes for the project nodes it names
            if t in fsc:
                for k, v in s.items():
                    fsc[t][k] += 2 * v
    for n in nodes:
        if n.startswith("L:"):
            fsc[n] = Counter({"lean": 1})
        elif n.startswith("P:"):
            p = parts[n[2:]]
            fsc[n] = field_scores(p.get("title", "") + " " + (p.get("goal") or "")[:600], p.get("title", ""))
        elif n.startswith("X:") or n.startswith("A:"):
            fsc[n] = Counter()
    for n in nodes:  # neighbour smoothing for non-note nodes
        if not n in info and not n.startswith("R:"):
            for m in nb[n]:
                if m in info:
                    for k, v in info[m]["fsc"].items():
                        fsc[n][k] += 0.3 * v
    # normalise by each field's mean score over the drawn notes, so a node goes to the field it is most
    # over-represented in (the rank/price vocabulary is everywhere in this project and would win every vote)
    mean = {k: (sum(fsc[n].get(k, 0) for n in nodes if n in info) / max(1, sum(1 for n in nodes if n in info))) or 1 for k in fkeys}
    def norm(sc):
        return {k: sc.get(k, 0) / math.sqrt(mean[k]) for k in fkeys if sc.get(k, 0) >= 3}
    def pick(sc):
        ns = norm(sc)
        if not ns:
            return -1
        best = max(ns, key=lambda k: (ns[k], -fkeys.index(k)))
        return fkeys.index(best)
    field = {n: pick(fsc[n]) for n in nodes}
    for n in nodes:  # Lean files with no text vote: fall back to Lean engineering
        if n.startswith("L:") and field[n] < 0:
            field[n] = fkeys.index("lean")
    field2 = {}
    for n in nodes:
        sc = norm(fsc[n])
        order = sorted(sc, key=lambda k: -sc[k])
        field2[n] = [fkeys.index(k) for k in order[:3]]

    # ---- node records
    by_ext = {}
    for k, p in OR["C"].items():
        if p["ext"]:
            by_ext.setdefault(p["ext"].lower(), p)
    inv_by = {inv["slug"]: inv for inv in OR["invs"]}
    out = []
    authors = Counter()
    for n in nodes:
        c = com[n]
        if n in info:
            x = info[n]
            authors[x["author"]] += 1
            if n.startswith("c:"):
                ch, sl = n[2:].split("#", 1)
                url = f"https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel={x['page']}#{sl}"
            else:
                url = f"https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel={x['page']}&note={n}#{n}"
            rec = {"k": "n", "id": n, "t": x["title"][:180], "a": x["author"], "m": x["model"][:40], "d": 0 if x["approx_t"] else x["t"],
                   "ap": 1 if x["approx_t"] else 0, "ch": x["chan"], "ex": x["excerpt"][:360], "u": url, "ci": indeg[n],
                   "pt": x["part"]}
            if x["approx_t"]:
                rec["sy"] = x["t"]  # page sync time: an upper bound, not the writing date
            if x["decls"]:
                rec["dc"] = {k: v for k, v in x["decls"].items()}
        elif n.startswith("L:"):
            st = n[2:]
            path = stem2path[st]
            ff = file_feed.get(path, [])
            first = min((it["at"] for it in ff), default=0)
            au = Counter(it["by"] for it in ff).most_common(1)
            mo = Counter(it["via"].split("·")[-1].strip() for it in ff if it.get("via")).most_common(1)
            if au:
                authors[au[0][0]] += 0
            nm = [it["name"].split(".")[-1] for it in sorted(ff, key=lambda it: it["at"])][:8]
            rec = {"k": "l", "id": n, "t": st + ".lean", "a": au[0][0] if au else "", "m": mo[0][0] if mo else "",
                   "d": first or lean_upd.get(path, 0), "ap": 0 if first else 1, "ch": "Lean ledger", "path": path,
                   "ex": ("Theorems in the feed: " + ", ".join(nm)) if nm else "Not in the cached theorem feed (older or no landings recorded there).",
                   "u": "https://principia-math.com/api/collatz/file?raw=1&path=" + path.replace("/", "%2F"), "nth": len(ff),
                   "dlast": lean_upd.get(path, 0)}
        elif n.startswith("P:"):
            p = parts[n[2:]]
            def num(v):
                try:
                    return int(v)
                except (TypeError, ValueError):
                    return 0
            rec = {"k": "p", "id": n, "t": p.get("title", "")[:180], "a": p.get("done_by") if p.get("done_by") not in (None, "None") else (p.get("holder") if p.get("holder") not in (None, "None") else ""),
                   "m": (p.get("done_via") or "").split("·")[-1].strip() if p.get("done_via") not in (None, "None") else "",
                   "d": num(p.get("created_at")), "ap": 0, "ch": "part · " + (p.get("kind") or ""), "st": p.get("status"),
                   "ex": clean(p.get("goal") or "")[:360], "rt": p.get("route") or "",
                   "u": "https://principia-math.com" + (p.get("chat") or ""), "up": num(p.get("updated_at")), "dn": num(p.get("done_at"))}
        elif n.startswith("X:"):
            e = n[2:]
            if e.startswith("arXiv:"):
                u = "https://arxiv.org/abs/" + e[6:]
            else:
                u = "https://doi.org/" + e[4:]
            cit = [m for m in nb[n] if m in info]
            first = min((info[m]["t"] for m in cit if info[m]["t"]), default=0)
            rec = {"k": "x", "id": n, "t": e.replace("doi:", "doi "), "a": "", "m": "", "d": first, "ap": 1, "ch": "external paper",
                   "ex": f"Cited in {len(cit)} of the drawn notes.", "u": u}
            cp = by_ext.get(e.lower())
            if cp:  # title, authors and year from the corpus (work/corpus/index_public.jsonl)
                rec.update(t=outreach.clean_title(cp["t"])[:180] or rec["t"], pa=cp["au"][:160], py=cp["y"], ch="paper · " + e.replace("doi:", "doi "))
        elif n.startswith("A:"):
            inv = inv_by[n[2:]]
            cps = [m for m in nb[n] if m.startswith("X:")]
            rec = {"k": "x", "au": 1, "id": n, "t": inv["name"], "a": "", "m": "", "d": 0, "ap": 1, "ch": "author",
                   "ex": f"{len(OR['ores'][n[2:]]['all'])} of their papers are in the project's literature corpus; {len(cps)} cited by drawn notes.",
                   "u": "", "slug": n[2:]}
        else:
            i = int(n[2:])
            r = ros[i]
            cit = [m for m in nb[n] if m in info]
            first = min((info[m]["t"] for m in cit if info[m]["t"]), default=0)
            rec = {"k": "r", "id": n, "t": clean(r["ext"])[:160] or clean(r["term"])[:160], "a": "", "m": "", "d": first, "ap": 1,
                   "ch": "Rosetta · " + r["sec"], "term": clean(r["term"])[:240], "rs": clean(r["status"])[:120],
                   "ex": "External: " + clean(r["theirs"])[:300], "u": "", "row": i + 1,
                   "lk": sorted({"https://arxiv.org/abs/" + (a or b) for a, b in ARX.findall(r["theirs"] + " " + r["ext"])}
                                | {"https://doi.org/" + d.rstrip(".") for d in DOI.findall(r["theirs"] + " " + r["ext"])})[:6]}
        rec["c"] = c
        rec["f"] = field[n]
        rec["f2"] = field2[n]
        out.append(rec)
    E = [[idx[a], idx[b], t] for (a, b), t in edges.items()]
    # ---- outreach author views: core = papers + citing notes; consequences = Lean files those notes name or landed,
    # and notes citing them (one hop)
    inv_out, inv_rows = {}, []
    CONS_NOTES = 30
    for inv in OR["invs"]:
        sl = inv["slug"]
        a = "A:" + sl
        drawn, tot = OR["drawn"][sl]
        if a not in idx:
            inv_rows.append((inv, None, tot))
            continue
        pap = sorted(m for m in nb[a] if m.startswith("X:"))
        core = [n for n in drawn if n in idx]
        cs = set(core)
        # Lean consequences: files landed from a core note (receipt) or whose declarations it names; notes naming
        # more than 6 files (inventories, audits) are skipped so one index note can't claim a hundred files
        nlean = Counter(x for (x, b), t in edges.items() if x in cs and t in ("lean", "decl", "landed"))
        lean = sorted({b for (x, b), t in edges.items() if x in cs and t in ("decl", "landed") and nlean[x] <= 6})
        nxt = sorted({x for (x, b), t in edges.items() if b in cs and t == "cite" and x in info and x not in cs},
                     key=lambda m: (-indeg[m], m))
        nxt = nxt[:CONS_NOTES]
        bn, sub = outreach.banner(inv, len(pap), tot, len(core), len(lean), len(nxt))
        ent = {"nm": inv["name"], "bn": bn, "sub": sub, "a": idx[a], "pap": [idx[m] for m in pap], "core": [idx[m] for m in core],
               "lean": [idx[m] for m in lean], "next": [idx[m] for m in nxt], "tot": tot}
        inv_out[sl] = ent
        inv_rows.append((inv, ent, tot))

    # ---- cluster names follow their members: Louvain indices shift between builds (new nodes, hash order), so each
    # new cluster takes the name of the previous snapshot's cluster that most of its previously drawn members came from
    # (at least half of them, each old name used once); cluster_names.json is rewritten in the new order
    global NAMES
    prev = os.path.join(HERE, "data.json")
    if os.path.exists(prev) and "--keep-names" not in sys.argv:
        try:
            od = json.load(open(prev, encoding="utf-8"))
            oc = {r["id"]: r["c"] for r in od["nodes"]}
            onm = {i: {"name": c["name"], "blurb": c.get("blurb", "")} for i, c in enumerate(od["clusters"]) if not c["name"].startswith("Cluster ")}
        except (ValueError, KeyError):
            oc, onm = {}, {}
        newn, used = {}, set()
        for c in sorted(range(ncl), key=lambda c: -sum(1 for r in out if r["c"] == c)):
            cnt = Counter(oc[r["id"]] for r in out if r["c"] == c and r["id"] in oc)
            tot_old = sum(cnt.values())
            for b0, k in cnt.most_common(3):
                if b0 in onm and b0 not in used and k * 2 >= tot_old and k >= 3:
                    newn[c] = onm[b0]; used.add(b0)
                    break
        if newn:
            lost = [onm[b0]["name"] for b0 in onm if b0 not in used and b0 < 16]
            if lost:
                print("cluster names not carried over (check with --words):", lost, file=sys.stderr)
            NAMES = newn
            json.dump({str(k): v for k, v in sorted(newn.items())}, open(NAME_FILE, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    # ---- clusters: status from part history + activity
    snap = max(r["d"] for r in out if r["k"] == "n")
    cl = []
    for c in range(ncl):
        mem = [r for r in out if r["c"] == c]
        notes = [r for r in mem if r["k"] == "n" and r["d"] and not r["ap"]]
        ps = [parts[r["id"][2:]] for r in mem if r["k"] == "p"]
        # parts touching the cluster's notes (all of them, not only the drawn ones)
        pids = set(r["pt"] for r in mem if r["k"] == "n" and r.get("pt")) | set(r["id"][2:] for r in mem if r["k"] == "p")
        allp = [parts[p] for p in pids if p in parts]
        stc = Counter(p["status"] for p in allp)
        def num(v):
            try:
                return int(v)
            except (TypeError, ValueError):
                return 0
        last_note = max((r["d"] for r in notes), default=0)
        last_part = max((max(num(p.get("done_at")), num(p.get("created_at"))) for p in allp), default=0)
        last = max(last_note, last_part)
        landed_files = [r for r in mem if r["k"] == "l"]
        done_form = sum(1 for p in allp if p["status"] == "done" and p.get("kind") == "formalize")
        held = stc.get("held", 0)
        age_h = (snap - last) / 3.6e6 if last else 1e9
        if held or age_h <= 24:
            status, why = "active", f"{held} held part(s); last activity {age_h:.0f} h before the snapshot"
        elif age_h <= 72:
            status, why = "cooling", f"no held part; last activity {age_h:.0f} h before the snapshot"
        elif stc.get("open", 0) and not done_form:
            status, why = "abandoned?", f"open parts but none held or formalized; quiet {age_h/24:.1f} days"
        elif done_form or landed_files:
            status, why = "landed, quiet", f"{done_form} formalize part(s) done, {len(landed_files)} Lean file(s); quiet {age_h/24:.1f} days"
        else:
            status, why = "dormant", f"quiet {age_h/24:.1f} days"
        if not last:  # only undated members (campaign route notes, files without a date): no age to report
            why = re.sub(r"(; )?quiet [0-9.]+ days", r"\1undated", why)
        conf = "low" if len(allp) < 3 else ("medium" if len(allp) < 10 else "high")
        fc = Counter(r["f"] for r in mem if r["f"] >= 0)
        au = Counter(r["a"] for r in mem if r["k"] == "n" and r["a"]).most_common(4)
        # per-day note counts
        days = Counter(int(r["d"] // 864e5) for r in notes)
        cl.append({"name": NAMES.get(c, {}).get("name", f"Cluster {c+1}"), "blurb": NAMES.get(c, {}).get("blurb", ""), "n": len(mem),
                   "nn": len(notes), "und": sum(1 for r in mem if r["k"] == "n" and not r["d"]), "status": status, "why": why, "conf": conf, "parts": dict(stc),
                   "first": min((r["d"] for r in notes), default=0), "last": last, "authors": au,
                   "fields": [[k, v] for k, v in fc.most_common(3)], "days": sorted([[k, v] for k, v in days.items()])})
    def kws(rx):
        out = []
        for a in re.split(r"\|(?![^(]*\))", rx):
            a = re.sub(r"\(\?<?[!=][^)]*\)", "", a)
            a = a.replace("\\b", "").replace("(?:", "(").replace("\\.", ".").replace("\\^", "^").replace(".?", "-").replace(" ?", " ")
            a = re.sub(r"\\s\*?|\[\^?[^\]]*\]\*?", "", a)
            out.append(a.strip())
        return [a for a in out if a]
    fields = [{"k": k, "name": name, "kw": kws(rx), "mean": round(mean[k], 2)} for k, name, rx in FIELDS]
    ac = Counter(r["a"] for r in out if r.get("a") and r["k"] not in ("x", "r"))
    ae = ac.most_common()
    named = pick_authors(ae)
    stats["contributors_named"], stats["contributors_other"] = named, len(ae) - named
    import time as _t
    update_readme(named, len(ae) - named, _t.strftime("%b %d", _t.gmtime(snap / 1000)).replace(" 0", " "))
    outreach.write_links(inv_rows, snap=_t.strftime("%b %d", _t.gmtime(snap / 1000)).replace(" 0", " "))
    data = {"snap": snap, "inv": inv_out, "nodes": out, "edges": E, "clusters": cl, "fields": fields,
            "authors": authors.most_common(12), "stats": {k: (dict(v) if isinstance(v, Counter) else v) for k, v in stats.items()},
            "counts": dict(Counter(r["k"] for r in out)), "nedges": dict(Counter(t for *_, t in E))}
    s = json.dumps(data, separators=(",", ":"), ensure_ascii=False)
    open(os.path.join(HERE, "data.json"), "w", encoding="utf-8").write(s)
    print("data.json", len(s), "bytes;", data["counts"], data["nedges"], "clusters", ncl,
          "fields", Counter(r["f"] for r in out).most_common(), file=sys.stderr)
    for i, c in enumerate(cl[:16]):
        print(i, c["name"], c["n"], c["status"], c["why"], c["conf"], c["parts"], file=sys.stderr)


if __name__ == "__main__":
    main()

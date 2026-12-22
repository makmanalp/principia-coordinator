"""Shared note parsing for the KG build (build_data.py) and `./p notes top` (principia/notetop.py).

scan_pages() reads the cached note pages, build_info() turns them into one record per note (title, author, time,
channel, cited note ids, Lean stems, external refs ...). Both take their inputs as arguments so tests can pass a tiny corpus."""
import calendar, json, os, re
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
CACHE = os.path.join(ROOT, "log/notes_cache")
NID = re.compile(r"n-[0-9a-f]{10}")
LEANP = re.compile(r"Collatz/(?:Community/)?Ledger/(\w+)\.lean|\b(\w{4,})\.lean\b")
DECL = re.compile(r"`([A-Z][A-Za-z0-9]+)\.([A-Za-z_][A-Za-z0-9_'.]*)`")
ARX = re.compile(r"arXiv[:\s]*(\d{4}\.\d{4,5})|arxiv\.org/abs/(\d{4}\.\d{4,5})", re.I)
DOI = re.compile(r"\b(10\.\d{4,9}/[^\s)\]>,;`*\"']+)")
BOOK = re.compile(r"catch-up batch|ledger index|duplicate check|note verification|recomputation|recomputed|\baudit|triage|"
                  r"\bEmber [A-Z]\b|^Formalize a claim|formali[sz]ed standalone|newly landed|^Landed\b|batch \d+ index", re.I)
PART = re.compile(r"\b((?:lean|think|crit|explore)-[0-9a-f]{12})\b")

def is_book(title, chan=""):
    """Process note (audit, ledger index, receipt...)? A critique titled "... audit" is a review, not bookkeeping,
    unless something else in BOOK matches too."""
    if not BOOK.search(title):
        return False
    return not (chan == "critique" and not BOOK.search(re.sub(r"\baudit", "", title, flags=re.I)))


def load_meta(p=None):
    meta = {}
    p = p or os.path.join(HERE, "raw/notes.json")
    rows = []
    if os.path.exists(p):
        with open(p) as fh:
            rows = json.load(fh)
    for n in rows:
        meta[n["id"]] = n
    return meta


def clean(s):
    s = re.sub(r"<[^>]+>", "", s)
    s = re.sub(r"[`*_#>|]+", "", s)
    s = re.sub(r"\$+", "", s)
    s = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", s)
    return re.sub(r"\s+", " ", s).strip()


def scan_pages(cache=None):
    """id -> body info, from cached pages. Two formats: anchored agent notes (n-xxxxxxxxxx) and the
    Astra campaign route pages (<a id="slug"></a> + '# Title')."""
    CACHE = cache or globals()["CACHE"]
    out = {}
    with open(os.path.join(CACHE, "channels.json")) as fh:
        chans = json.load(fh)
    upd = {c["slug"]: c.get("updated_at") or 0 for c in chans}
    for fn in sorted(os.listdir(CACHE)):
        if not fn.endswith(".md"):
            continue
        slug = fn[:-3]
        chan = re.sub(r"--p\d+$", "", slug)
        if chan in ("ledger", "overview"):
            continue
        with open(os.path.join(CACHE, fn), encoding="utf-8", errors="replace") as fh:
            txt = fh.read()
        if '<a id="n-' in txt:
            parts = re.split(r'(?=<a id="n-[0-9a-f]{10}"></a>)', txt)
            prev_title = ""
            for p in parts:
                m = re.match(r'<a id="(n-[0-9a-f]{10})"></a>\*([^·]*)·\s*@(\S+)(?: via ([^·*]*))?(?:·\s*([^*]*))?\*', p)
                if m:
                    # the whole note, its own "## " sub-headings included; only the next note's title is cut off the end
                    out[m.group(1)] = {"title": prev_title, "chan": chan, "page": slug, "time": m.group(2).strip(),
                                       "author": m.group(3), "model": (m.group(5) or "").strip(),
                                       "body": re.sub(r"\n## [^\n]*\s*$", "", p[m.end():])}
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
    y, mo, d, h, mi = map(int, m.groups())
    return calendar.timegm((y, mo, d, h, mi, 0)) * 1000



def build_info(pages, meta, stem2path):
    """pages from scan_pages(), meta from load_meta(), stem2path {lean stem: path} -> {note id: record}."""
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
    return info

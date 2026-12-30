"""./p corpus seed <id>...: add known papers to the corpus by id (backlog #298).

  ./p corpus seed <id>... [--dry-run] [--keep-stage]
      id = arXiv id (2105.14697, arxiv:2105.14697v2, an arxiv.org/abs URL), DOI (10.1234/x, doi.org URL), or a Zenodo
      record id / Zenodo DOI (10.5281/zenodo.123, zenodo.org/records/123, zenodo:123), or a Hexagon preprint
      (hexagon:2612.05621, hexagonmath.org/2612.05621; record as the nightly's `hex` source makes it: key hexagon:<id>,
      unreviewed, with the AI-provenance labels).

Metadata comes from OpenAlex (DOI filter; for arXiv ids the 10.48550/arxiv.<id> DOI), falling back to the arXiv API,
the Zenodo API or Crossref. A new record is a hop-4 node of snow.json (as merge_fresh.py makes them), marked
`untriaged` in triage.json. Citation edges are re-derived through OpenAlex: its references and its citing works, kept
when the other end is already in the snowball (new nodes are not hop-expanded; refresh's hop3 does that later).
Then the same staged chain as `./p corpus refresh` runs: open-access PDF + ingest (fetch.py/ingest.py), build_index,
build_public, new_digest, install, corpus FTS, ./p lit index. All data work happens in a staging copy; if the index or
public tables fail, nothing is installed and the real files stay as they were. Idempotent: an id already in INDEX.jsonl or
snow.json is reported and changes nothing. (Nodes already in snow.json but not yet indexed, e.g. after an interrupted refresh, are indexed too.) Generic User-Agent, no email. --dry-run resolves the ids (network) and
reports, writing nothing.
"""
import argparse
import datetime
import importlib.util
import json
import os
import re
import shutil
import sys
import tempfile
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

from principia import corpus, corpus_refresh as cr, fileio, hexagon, id_aliases, paths  # noqa: F401
from principia.litkit import net

UA = "collatz-corpus-script/1.0"
ARX = re.compile(r"^(\d{4}\.\d{4,5}|[a-z\-]+(?:\.[a-z]{2})?/\d{7})(?:v\d+)?$")
INSTALL = ("snow.json", "added.tsv", "INDEX.jsonl", "graph.tsv", "papers.tsv", "index_public.jsonl", "triage.json", "NEW.md")


def classify(s):
    """(kind, canonical) with kind arxiv|zenodo|doi|hexagon; arxiv canonical has no version, doi is lower case."""
    t = (s or "").strip().lower()
    m = re.match(r"^(?:hexagon:\s*|https?://(?:www\.)?hexagonmath\.org/(?:works/)?)([\w.\-]+?)(?:v\d+)?/?$", t)
    if m:
        return "hexagon", re.sub(r"v\d+$", "", m.group(1))
    t = re.sub(r"^https?://(?:www\.)?(?:dx\.)?doi\.org/", "", t)
    t = re.sub(r"^doi:\s*", "", t)
    m = re.match(r"^https?://(?:www\.)?arxiv\.org/(?:abs|pdf)/(.+?)(?:\.pdf)?$", t)
    t = m.group(1) if m else re.sub(r"^arxiv:\s*", "", t)
    if ARX.match(t):
        return "arxiv", re.sub(r"v\d+$", "", t)
    m = re.match(r"^10\.48550/arxiv\.(.+?)(?:v\d+)?$", t)
    if m and ARX.match(m.group(1)):
        return "arxiv", m.group(1)
    m = (re.match(r"^10\.5281/zenodo\.(\d+)$", t) or re.match(r"^https?://(?:www\.)?zenodo\.org/records?/(\d+)", t)
         or re.match(r"^zenodo[:.](\d+)$", t) or re.match(r"^(\d{6,10})$", t))
    if m:
        return "zenodo", m.group(1)
    if re.match(r"^10\.\d{4,9}/\S+$", t):
        return "doi", t.rstrip(".")
    raise ValueError(f"not an arXiv id, DOI, Zenodo id or Hexagon id (hexagon:<id>): {s!r}")


def doi_of(kind, canon):
    return {"arxiv": "10.48550/arxiv." + canon, "zenodo": "10.5281/zenodo." + canon, "doi": canon, "hexagon": ""}[kind]


def _norm(t):
    return re.sub(r"[^a-z0-9]", "", (t or "").lower())[:60]


def known_ids(index_path, snow_nodes):
    """identifier (lower case: W-key, doi, arxiv id, ax:<id>, zenodo number) -> (key, where)."""
    out = {}

    def add(k, where, doi="", arxiv="", title=""):
        ids = [k.lower()]
        if doi:
            d = doi.lower().replace("https://doi.org/", "")
            ids.append(d)
            m = re.match(r"10\.5281/zenodo\.(\d+)", d)
            if m:
                ids.append(m.group(1))
            if d.startswith("10.48550/arxiv."):
                arxiv = arxiv or d[15:]
        if arxiv:
            a = re.sub(r"v\d+$", "", arxiv.lower())
            ids += [a, "10.48550/arxiv." + a, "ax:" + a]
        for i in ids:
            out.setdefault(i, (k, where))
    for k, w in snow_nodes.items():
        add(k, "snow.json", w.get("doi") or "", w.get("arxiv") or "", "")
    if index_path and Path(index_path).is_file():
        with open(index_path, encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    i = r.get("ids") or {}
                    add(r["key"], "INDEX.jsonl", i.get("doi", ""), i.get("arxiv", ""))
    return out


def lookup(known, kind, canon, node=None, aliases=None):
    if kind == "hexagon":
        k = hexagon.PREFIX + canon
        if k in known:
            return known[k]
        alias = (aliases or {}).get(("hexagon", canon))
        return (alias[0], "id_aliases") if alias else None
    cands = {canon, doi_of(kind, canon)} | ({"ax:" + canon} if kind == "arxiv" else set())
    if node:
        cands |= {x.lower() for x in (node.get("oa"), node.get("doi"), node.get("arxiv")) if x}
        if node.get("arxiv"):
            cands.add("10.48550/arxiv." + node["arxiv"].lower())
    for c in cands:
        if c in known:
            return known[c]
    # the work's other names (#594): an alias row (a Zenodo version DOI of a record held under its concept DOI, ...), and the
    # concept/version DOIs Zenodo itself names for the resolved deposit
    for d in sorted({c for c in cands if c.startswith("10.")} | {x.lower() for x in (node or {}).get("alt_dois") or []}):
        if d in known:
            return known[d]
        alias = (aliases or {}).get(("doi", d))
        if alias:
            return alias[0], "id_aliases"
        m = re.fullmatch(r"10\.5281/zenodo\.(\d+)", d)
        if m and m.group(1) in known:
            return known[m.group(1)]
    if kind == "arxiv":
        alias = (aliases or {}).get(("arxiv", canon))
        if alias:
            return alias[0], "id_aliases"
    return None


# ------------------------------------------------------------------ metadata
def default_get(url, tries=3, key=None):
    """(bytes, err): err '' on success. Generic UA; an OpenAlex key (if configured) is sent but never printed."""
    err = ""
    for i in range(tries):
        try:
            h = {"User-Agent": UA}
            if key and "api.openalex.org" in url:
                h["Authorization"] = "Bearer " + key
            with net.urlopen(urllib.request.Request(url, headers=h), timeout=40) as r:
                return r.read(), ""
        except Exception as e:  # noqa: BLE001
            err = str(e)[:80]
            if "404" in err:
                break
            time.sleep(4 * (i + 1) * (3 if "429" in err else 1))
    return b"", err


def from_hexagon(get, ident):
    """(node, "") or (None, reason): one Hexagon work as the nightly's hex source records it (merge_fresh.py shape).
    Tries the single-work endpoint, then the nightly's own Collatz queries (hexagon.list_works) for that identifier."""
    reason = "not found on hexagonmath.org (or the network failed)"
    work = None
    for url in (f"{hexagon.API}/{urllib.parse.quote(ident)}", f"{hexagon.API}?" + urllib.parse.urlencode({"q": ident, "limit": 20})):
        d = _json(get, url)
        cands = [d.get("work") or d] if isinstance(d, dict) and "works" not in d else (d or {}).get("works") or []
        work = next((w for w in cands if isinstance(w, dict) and w.get("identifier") == ident), None)
        if work:
            break
    if not work:
        work = next((w for w in hexagon.list_works(lambda u: _json(get, u)) if w.get("identifier") == ident), None)
    if not work:
        return None, reason
    try:
        c = hexagon.candidate(work)
    except (KeyError, TypeError, ValueError):
        return None, "Hexagon record lacks an identifier or title"
    return (dict(oa=c["id"], title=c["title"], year=c["year"], doi=c["doi"], arxiv=c["arxiv"], authors=c["authors"], venue=c["venue"],
                 type="preprint", cited=0, pdf="", oa_url=c["url"], is_oa=True, abstract=c["abstract"], refs=[], hop=4,
                 url=c["url"], provenance=c["provenance"], links=c["links"], unreviewed=True), "")


def _json(get, url):
    b, err = get(url)
    if err or not b:
        return None
    try:
        return json.loads(b)
    except ValueError:
        return None


def _oa_mod():
    p = Path(__file__).resolve().parent.parent / "work" / "corpus" / "oa.py"
    spec = importlib.util.spec_from_file_location("corpus_oa_seed", p)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def from_openalex(oa, get, doi):
    u = "https://api.openalex.org/works?" + urllib.parse.urlencode(
        {"filter": "doi:https://doi.org/" + doi, "per-page": 3, "select": oa.SEL})
    d = _json(get, u)
    rs = (d or {}).get("results") or []
    return oa.short(rs[0]) if rs else None


def from_arxiv(get, aid):
    b, err = get("https://export.arxiv.org/api/query?" + urllib.parse.urlencode({"id_list": aid, "max_results": 1}))
    if err or not b:
        return None
    ns = {"a": "http://www.w3.org/2005/Atom"}
    try:
        es = ET.fromstring(b).findall("a:entry", ns)
    except ET.ParseError:
        return None
    if not es or es[0].find("a:title", ns) is None:
        return None
    e = es[0]
    t = " ".join(e.find("a:title", ns).text.split())
    if t.lower() == "error":
        return None
    return dict(oa="ax:" + aid, title=t, year=int(e.find("a:published", ns).text[:4]), doi="", arxiv=aid,
                authors=[a.find("a:name", ns).text for a in e.findall("a:author", ns)], venue="arXiv", type="preprint",
                cited=0, pdf="", oa_url="", is_oa=True, abstract=" ".join(e.find("a:summary", ns).text.split()), refs=[])


def from_zenodo(get, rid):
    d = _json(get, "https://zenodo.org/api/records/" + rid)
    m = (d or {}).get("metadata")
    if not m:
        return None
    doi = (d.get("doi") or "").lower()
    alt = [x.lower() for x in (doi, d.get("conceptdoi") or "") if x]  # this version's DOI and the concept DOI (all versions)
    dsc = re.sub(r"<[^>]+>", " ", m.get("description") or "")
    return dict(oa="doi:" + doi, title=m.get("title") or "", year=int((m.get("publication_date") or "0")[:4]), doi=doi, arxiv="",
                authors=[c.get("name", "") for c in m.get("creators", [])], venue="Zenodo", type="preprint", cited=0,
                pdf="", oa_url="", is_oa=True, abstract=" ".join(dsc.split()), refs=[], alt_dois=alt)


def from_crossref(get, doi):
    d = _json(get, "https://api.crossref.org/works/" + urllib.parse.quote(doi))
    m = (d or {}).get("message")
    if not m or not m.get("title"):
        return None
    yr = ((m.get("issued") or {}).get("date-parts") or [[0]])[0][0] or 0
    au = [(a.get("given", "") + " " + a.get("family", "")).strip() for a in m.get("author", [])]
    ab = " ".join(re.sub(r"<[^>]+>", " ", m.get("abstract") or "").split())
    return dict(oa="doi:" + doi, title=" ".join(m["title"][0].split()), year=yr, doi=doi, arxiv="", authors=au,
                venue=(m.get("container-title") or [""])[0], type=m.get("type") or "", cited=m.get("is-referenced-by-count", 0),
                pdf="", oa_url="", is_oa=False, abstract=ab, refs=[])


def resolve(oa, get, kind, canon):
    """-> (node, source) or (None, reason). OpenAlex first, then the source's own API."""
    if kind == "hexagon":
        node, reason = from_hexagon(get, canon)
        return (node, "hexagon") if node else (None, reason)
    doi = doi_of(kind, canon)
    fb = {"arxiv": lambda: from_arxiv(get, canon), "zenodo": lambda: from_zenodo(get, canon),
          "doi": lambda: from_crossref(get, canon)}[kind]
    node = from_openalex(oa, get, doi)
    if node:
        if kind == "zenodo":  # one polite call for the deposit's concept and version DOIs: either may be what we hold
            z = fb()
            node["alt_dois"] = (z or {}).get("alt_dois", [])
        if kind == "arxiv" and not node.get("arxiv"):
            node["arxiv"] = canon
        if not node.get("abstract"):
            alt = fb()
            if alt and alt.get("abstract"):
                node["abstract"] = alt["abstract"]
        node["hop"] = 4
        return node, "openalex"
    node = fb()
    if node:
        if kind == "arxiv":
            node["oa"] = "ax:" + canon
        elif not node.get("doi"):
            node["doi"] = doi
        node["hop"] = 4
        return node, {"arxiv": "arxiv", "zenodo": "zenodo", "doi": "crossref"}[kind]
    return None, "not found in OpenAlex or its own API (or the network failed)"


def derive_edges(oa, get, node, known_nodes, existing):
    """Edges (a, b, 'cites') between this OpenAlex work and nodes already in the snowball. Returns the new ones."""
    k = node["oa"]
    if not re.match(r"^W\d+$", k):
        return []
    out = []
    for r in node.get("refs") or []:
        if r in known_nodes and (k, r) not in existing:
            out.append((k, r, "cites"))
            existing.add((k, r))
    for page in (1, 2):
        d = _json(get, "https://api.openalex.org/works?" + urllib.parse.urlencode(
            {"filter": "cites:" + k, "per-page": 200, "page": page, "select": "id"}))
        rs = (d or {}).get("results") or []
        for w in rs:
            c = w["id"].split("/")[-1]
            if c in known_nodes and (c, k) not in existing:
                out.append((c, k, "cites"))
                existing.add((c, k))
        if len(rs) < 200:
            break
    return out


# ------------------------------------------------------------------ the run
def seed(root, ids, today=None, run=cr.default_run, get=None, free_gb=None, dry_run=False, keep_stage=False,
         tmp_base=None, oa=None):
    """Returns a summary dict: seeded / present / unresolved / failed / installed."""
    root = Path(root)
    today = today or datetime.date.today().isoformat()
    free = free_gb() if free_gb else shutil.disk_usage(root).free / 1e9
    s = {"date": today, "dry_run": dry_run, "seeded": [], "present": [], "unresolved": [], "failed": [], "installed": []}
    if free < cr.MIN_FREE_GB:
        print(f"refused: {free:.2f} GB free disk < {cr.MIN_FREE_GB} GB")
        s["refused"] = "disk"
        return s
    cdir = root / "work" / "corpus"
    if not (cdir / "snow.json").is_file():
        print(f"refused: {cdir}/snow.json not found (run from the main checkout's data)")
        s["refused"] = "no-data"
        return s
    oa = oa or _oa_mod()
    get = get or (lambda u: default_get(u, key=getattr(oa, "KEY", None)))
    snow = json.loads((cdir / "snow.json").read_text(encoding="utf-8"))
    known = known_ids(cdir / "INDEX.jsonl", snow["nodes"])
    aliases = id_aliases.load(root / id_aliases.TABLE)  # works held under another key (OpenAlex)
    todo = []
    for raw in ids:
        try:
            kind, canon = classify(raw)
        except ValueError as e:
            print(f"unresolved: {e}")
            s["unresolved"].append(raw)
            continue
        hit = lookup(known, kind, canon, aliases=aliases)
        if hit:
            print(f"already there: {raw} = {hit[0]} (in {hit[1]}); nothing changed")
            s["present"].append(raw)
            continue
        node, src = resolve(oa, get, kind, canon)
        if not node:
            print(f"unresolved: {raw}: {src}")
            s["unresolved"].append(raw)
            continue
        hit = lookup(known, kind, canon, node, aliases)
        if hit:
            print(f"already there: {raw} = {hit[0]} (in {hit[1]}, matched by the resolved ids); nothing changed")
            s["present"].append(raw)
            continue
        node.pop("alt_dois", None)  # only for the lookup above; not part of the stored record
        if any(n["oa"] == node["oa"] for _, n, _ in todo):
            print(f"duplicate in this call: {raw}")
            continue
        todo.append((raw, node, src))
        print(f"resolved: {raw} -> {node['oa']} via {src}: {(node.get('title') or '')[:90]} ({node.get('year')})")
    if not todo or dry_run:
        if dry_run and todo:
            print(f"dry-run: would seed {len(todo)} record(s); nothing written")
        s["seeded"] = [] if dry_run else s["seeded"]
        s["would_seed"] = [n["oa"] for _, n, _ in todo]
        return s
    stage = Path(tempfile.mkdtemp(prefix="corpus-seed-", dir=tmp_base or tempfile.gettempdir()))
    ctx = cr.Ctx(root, stage, today, None, run, free_gb)
    try:
        cr.stage_dir(ctx)
        sp = ctx.cor / "snow.json"
        st = json.loads(sp.read_text(encoding="utf-8"))
        nodes = st["nodes"]
        edges = {(a, b) for a, b, _ in st["edges"]}
        added = []
        for raw, node, src in todo:
            nodes[node["oa"]] = node
            added.append(node.get("arxiv") or (node.get("doi") or "").lower() or node["oa"])
        new_edges = 0
        for raw, node, src in todo:
            es = derive_edges(oa, get, node, nodes, edges)
            st["edges"].extend(list(e) for e in es)
            new_edges += len(es)
        sp.write_text(json.dumps(st), encoding="utf-8")
        with open(ctx.cor / "added.tsv", "a", encoding="utf-8") as f:
            for k in added:
                f.write(f"{k}\t{today}\n")
        print(f"[snow] ok: {len(todo)} node(s), {new_edges} citation edge(s) derived")
        cr.step(ctx, "fetch", cr.s_fetch, hard=False)
        cr.step(ctx, "ingest", cr.s_ingest, hard=False)
        ok = cr.step(ctx, "index", cr.s_index) and cr.step(ctx, "public", cr.s_public)
        if ok:
            cr.step(ctx, "digest", cr.s_digest, hard=False)
        okset = {n for n, r in ctx.res.items() if r["status"] == "ok"}
        if ok:
            install = [n for n in INSTALL if (ctx.cor / n).is_file() and (n != "NEW.md" or "digest" in okset)]
            s["installed"] = _install(ctx, install)
            print(f"installed {len(s['installed'])} file(s): {', '.join(s['installed'])}")
            cr.step(ctx, "fts", cr.s_fts, hard=False)
            cr.step(ctx, "unified", cr.s_unified, hard=False)
        else:
            print("not installed: index/public failed, the real files are unchanged")
        s["seeded"] = [raw for raw, _, _ in todo] if ok else []
        s["failed"] = [n for n, r in ctx.res.items() if r["status"] == "FAILED"]
        s["stats"] = dict(ctx.stats, new_edges=new_edges)
    finally:
        if keep_stage:
            print(f"stage kept: {stage}")
        else:
            shutil.rmtree(stage, ignore_errors=True)
    print(f"summary: seeded {len(s['seeded'])}, already there {len(s['present'])}, unresolved {len(s['unresolved'])}"
          + (f"; FAILED: {', '.join(s['failed'])}" if s["failed"] else ""))
    try:
        ld = root / "log" / "corpus_refresh"
        ld.mkdir(parents=True, exist_ok=True)
        (ld / f"{today}-seed.json").write_text(json.dumps(dict(s, steps=ctx.res), indent=1, default=str))
    except OSError:
        pass
    return s


def _install(ctx, names):
    done = []
    dst = ctx.root / "work" / "corpus"
    for n in names:
        tmp = dst / (n + ".stagetmp")
        shutil.copy2(ctx.cor / n, tmp)
        os.replace(tmp, dst / n)
        done.append(n)
    return done


def main(argv):
    ap = argparse.ArgumentParser(prog="principia corpus seed", description="Add known papers to the corpus by arXiv id, DOI, Zenodo id or Hexagon id (hexagon:<id>).")
    ap.add_argument("ids", nargs="+", metavar="ID")
    ap.add_argument("--dry-run", action="store_true", help="resolve the ids and report; write nothing")
    ap.add_argument("--keep-stage", action="store_true")
    a = ap.parse_args(argv)
    root = paths.data_root()
    if not (Path(root) / "work" / "corpus" / "snow.json").is_file():
        root = paths.ROOT
    if a.dry_run:
        s = seed(root, a.ids, dry_run=True, keep_stage=a.keep_stage)
    else:  # never install over a running corpus refresh
        with fileio.locked(cr.lock_path(root), timeout=cr.LOCK_WAIT_S):
            s = seed(root, a.ids, keep_stage=a.keep_stage)
    return 1 if s.get("refused") or s["unresolved"] or s["failed"] else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

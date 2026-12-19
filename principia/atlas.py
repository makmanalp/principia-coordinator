"""atlas: anton's searchable atlas of sufficient conditions for Collatz (PrincipiaMathOrg/collatz-approach-rating).

Data, not code: CSVs from the repo's latest GitHub release, parsed only (never run). The repo has no licence file yet;
anton gave permission to index it (Principia human chat, 17 Dec 2026), so the public snapshot carries the statement text
with credit (unified_export TEXT_OK, LICENCES).

  sync()      latest release tag -> ~/.cache/principia/atlas/<tag>/ (atomic rename); same tag again = nothing downloaded
  load()      -> {"tag", "rows", "families", "ratings"}  (cached parse of the newest local tag, no network)
  records()   -> unified-index records (see principia/litsrc/local.py: Atlas)
  search()    -> hits for `./p lit atlas <query>`

Site anchors (read statically from the atlas page's JS, #record/<id>, #score/<S..>, #family/<key>) give record urls.
"""
import csv
import hashlib
import json
import os
import re
import shutil
import time
import urllib.error  # noqa: F401
from pathlib import Path

REPO = "PrincipiaMathOrg/collatz-approach-rating"
SITE = "https://principiamathorg.github.io/collatz-approach-rating/"
API = f"https://api.github.com/repos/{REPO}/releases/latest"
CREDIT = "PrincipiaMathOrg/collatz-approach-rating by anton; indexed with the author's permission (Principia human chat, 17 Dec 2026); no licence file yet"
FILES = ("All-Z.csv", "Criteria.csv", "Families.csv", "Ratings.csv")  # Estimates.csv is a column subset of All-Z
MAX_FILE = 40_000_000  # refuse a single asset beyond this (the real ones are 5 MB at most)
LABEL = "atlas (anton's sufficient-condition atlas; indexed with his permission)"


def root():
    from principia import lit
    return Path(lit.ext_dir()) / "atlas"


def _latest_file():
    return root() / "latest.json"


def _sha(b):
    return hashlib.sha256(b).hexdigest()


def current():
    """{"tag", "t", "sha"} of the synced snapshot, or None."""
    try:
        d = json.loads(_latest_file().read_text())
        return d if (root() / d["tag"] / "All-Z.csv").is_file() else None
    except (OSError, ValueError, KeyError):
        return None


def sync(say=lambda m: None, force=False):
    """-> (tag, n_downloaded_bytes, changed). Raises lit.Unavailable / URLError on failure; local data stays as it was."""
    from principia import lit
    meta = json.loads(lit.fetch(API, pace="api.github.com", timeout=30))
    tag = meta.get("tag_name") or ""
    if not re.fullmatch(r"[\w.\-]+", tag):
        raise lit.Unavailable(f"atlas: unusable release tag {tag!r}", "site-changed")
    assets = {a["name"]: a for a in meta.get("assets") or []}
    missing = [f for f in FILES if f not in assets]
    if missing:
        raise lit.Unavailable(f"atlas: release {tag} lacks {', '.join(missing)} (layout changed?); see {SITE}", "site-changed")
    cur = current()
    if cur and cur["tag"] == tag and not force:
        cur["t"] = time.time()
        _write_latest(cur)
        say(f"atlas: {tag} already synced")
        return tag, 0, False
    sums = {}
    if "SHA256SUMS" in assets:  # optional integrity check
        for ln in lit.fetch(assets["SHA256SUMS"]["browser_download_url"], pace="github.com", timeout=30).decode().splitlines():
            p = ln.split()
            if len(p) == 2:
                sums[p[1]] = p[0]
    dest = root() / tag
    tmp = root() / f".{tag}.tmp"
    shutil.rmtree(tmp, ignore_errors=True)
    tmp.mkdir(parents=True)
    total = 0
    try:
        for f in FILES:
            a = assets[f]
            if a.get("size", 0) > MAX_FILE:
                raise lit.Unavailable(f"atlas: {f} is {a['size']} bytes (> {MAX_FILE}); refusing", "site-changed")
            b = lit.fetch(a["browser_download_url"], pace="github.com", timeout=120, headers={"Accept": "*/*"})
            if f in sums and _sha(b) != sums[f]:
                raise lit.Unavailable(f"atlas: {f} fails its SHA256SUMS entry; not installed", "other")
            (tmp / f).write_bytes(b)
            total += len(b)
            say(f"atlas: {f} {len(b) // 1024} KB")
        shutil.rmtree(dest, ignore_errors=True)
        os.replace(tmp, dest)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    _write_latest({"tag": tag, "t": time.time(), "sha": _sha((dest / "All-Z.csv").read_bytes())[:16]})
    for d in root().iterdir():  # older tags
        if d.is_dir() and d.name != tag and not d.name.startswith("."):
            shutil.rmtree(d, ignore_errors=True)
    return tag, total, True


def _write_latest(d):
    root().mkdir(parents=True, exist_ok=True)
    tmp = str(_latest_file()) + ".tmp"
    Path(tmp).write_text(json.dumps(d))
    os.replace(tmp, _latest_file())


# ---------------------------------------------------------------------- parsing
def _csv(path):
    csv.field_size_limit(1 << 30)
    try:
        with open(path, encoding="utf-8-sig", newline="") as f:
            return list(csv.DictReader(f))
    except OSError:
        return []


_CACHE = {}


def load():
    cur = current()
    if not cur:
        return None
    key = (cur["tag"], cur.get("sha"))
    if _CACHE.get("key") != key:
        d = root() / cur["tag"]
        z = _csv(d / "All-Z.csv")
        have = {r["id"] for r in z}
        extra = [r for r in _csv(d / "Criteria.csv") if r["id"] not in have and r.get("scope") not in (None, "", "full")]
        _CACHE.clear()
        _CACHE.update(key=key, data={"tag": cur["tag"], "rows": z + extra, "families": _csv(d / "Families.csv"),
                                     "ratings": _csv(d / "Ratings.csv"), "t": cur.get("t")})
    return _CACHE["data"]


def _num(v):
    try:
        return float(v)
    except (TypeError, ValueError):
        return None


def _join(*parts):
    return "\n".join(p.strip() for p in parts if p and p.strip())


def records():
    """Yield unified records (dicts from litsrc.base.record, plus `mentions`)."""
    from principia import idents
    from principia.litsrc.base import record
    d = load()
    if not d:
        return
    ids = {r["id"] for r in d["rows"]} | {r["key"] for r in d["ratings"]}
    fams = {f["group_key"] for f in d["families"]}
    prov = {"tag": d["tag"], "repo": REPO, "synced": d.get("t")}

    def link_refs(text, me):
        return [("refs", "atlas:" + t) for t in dict.fromkeys(re.split(r"[\s,;]+", text or "")) if t in ids and t != me]

    def finish(rec, *texts):
        rec["mentions"] = idents.find_all("\n".join(texts), ("principia", "doi", "arxiv", "oeis", "github"))
        return rec

    for r in d["rows"]:
        rid = r["id"]
        est = r.get("assessment_level") == "Individual estimate"
        scope = r.get("scope") or "full"
        title = r.get("title") or rid
        hosted_lean = (r.get("path") or "").endswith(".lean") and re.fullmatch(r"[\w.']+", title) and "." in title
        qty = _join(r.get("quantity") and f"Quantity: {r['quantity']}", r.get("threshold") and f"Threshold: {r['threshold']}",
                    r.get("domain") and f"Domain: {r['domain']}")
        text = _join(r.get("statement"), r.get("dependencies") and "Uses: " + r["dependencies"],
                     r.get("obstruction") and "Obstruction: " + r["obstruction"], qty, r.get("reason"), r.get("family"),
                     r.get("group"), r.get("lean_header"))
        links = link_refs(r.get("refs"), rid)
        if r.get("parent") in ids:
            links.append(("part_of", "atlas:" + r["parent"]))
        if r.get("group_key") in fams:
            links.append(("member_of", "atlas:fam:" + r["group_key"]))
        src = r.get("source") or ""
        extra = {"label": rid, "scope": scope, "group_key": r.get("group_key") or None, "line": r.get("line") or None,
                 "prospect": _num(r.get("prospect")), "module": r.get("path") or None,
                 "lean_name": title if hosted_lean else None}
        rec = record("atlas", rid, "statement", "estimate" if est else "sufficient-condition", trust="curated",
                     status=(r.get("status") or "n/a").lower(), title=title, text=text, url=f"{SITE}#record/{rid}",
                     alt_urls={"source": src} if src.startswith("http") else {},
                     tags=[x for x in (rid, r.get("layer"), r.get("group"), r.get("kind"), None if scope == "full" else scope) if x],
                     links=links, provenance=prov, extra=extra)
        yield finish(rec, r.get("refs", ""), r.get("links", ""), r.get("dependencies", ""), r.get("statement", ""))
    for f in d["families"]:
        k = f["group_key"]
        text = _join(f.get("approach"), f.get("reason"))
        yield finish(record("atlas", "fam:" + k, "statement", "family", trust="curated", status="n/a",
                            title=f.get("family") or k, text=text, url=f"{SITE}#family/{k}", tags=[k],
                            links=link_refs(f.get("criteria"), None), provenance=prov,
                            extra={"label": k, "prospect": _num(f.get("prospect")), "n_statements": _num(f.get("records"))}),
                     f.get("criteria", ""), text)
    for s in d["ratings"]:
        k = s["key"]
        text = _join(s.get("statement"), s.get("lean_reason"), s.get("local_reason"), s.get("paper_reason"))
        yield finish(record("atlas", k, "statement", "rated-step", trust="curated", status="rated",
                            title=s.get("title") or k, text=text, url=f"{SITE}#score/{k}", tags=[k],
                            links=link_refs(s.get("criteria"), k), provenance=prov,
                            extra={"label": k, "prospect": _num(s.get("mean")), "line": s.get("rank")}),
                     s.get("criteria", ""), text)


# ---------------------------------------------------------------------- lit atlas <query>
def search(q, n, o):
    """Rank records by terms in title (x3) and text; an exact record id (D88, S46, L-..., fam:A03) comes first."""
    from principia import lit
    recs = list(records())
    if not recs:
        raise lit.Unavailable("atlas: not synced (run: ./p lit sync --only atlas)", "not-synced")
    qs = q.strip()
    want = (o.get("status") or "").lower()
    by_id = [r for r in recs if r["id"].split(":", 1)[1].lower() == qs.lower() or r["id"].lower() == qs.lower()]
    terms = lit.terms_of(q) if qs else []
    need = lit._need(terms) if terms else 0
    scored = []
    for r in recs:
        if want and want not in (r["status"] + " " + r["subkind"]).lower():
            continue
        ttl, body = r["title"].lower(), r["text"].lower()
        found = {t for t in terms if t in ttl or t in body}
        if terms and len(found) < need:
            continue
        sc = sum((3 if t in ttl else 0) + min(body.count(t), 5) ** 0.5 for t in found)
        scored.append((-len(found), -sc, r["id"], r))
    scored.sort(key=lambda x: x[:3])
    out, seen = [], set()
    for r in by_id + [x[3] for x in scored]:
        if r["id"] in seen:
            continue
        seen.add(r["id"])
        h = lit.hit("atlas", r["title"], id=r["id"], url=r["url"], snippet=r["text"], abstract=r["text"])
        h.update(label=LABEL, kind=r["subkind"], status=r["status"], tags=r["tags"], tag=(r["provenance"] or {}).get("tag"))
        out.append(h)
        if len(out) >= n:
            break
    return out


def fmt(h, width=100, snip=110):
    s = (h.get("snippet") or "").replace("\n", " ")[:snip]
    return (f"[atlas] {h['id'].split(':', 1)[1]} {h.get('kind') or ''} | {h.get('status') or '-'} | {h['title'][:width]}"
            + (f" | {s}" if s else "") + f"  {h.get('url') or ''}")


def index_path():
    """For lit_cover.footprint: latest.json (touched by every sync, so its mtime is the age)."""
    return _latest_file()

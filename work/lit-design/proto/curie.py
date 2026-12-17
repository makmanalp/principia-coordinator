"""Prototype of the canonical id grammar in IDS-WORKS-CONCEPTS.md section 1 (read-only; not wired into anything).

  python3 -I work/lit-design/proto/curie.py --selftest          # the examples of the doc, round-tripped
  python3 -I work/lit-design/proto/curie.py --idmap [--main DIR] # round-trip every id in unified.sqlite's idmap
  python3 -I work/lit-design/proto/curie.py 'arXiv:1909.03562v2' 'https://doi.org/10.1017/FMP.2022.8' n-ad11718588

Grammar:  curie := prefix ":" local          prefix := [a-z][a-z0-9]*(":"[a-z]+)?   (one optional sub-prefix)
Every prefix has: a local-id pattern, a normalizer (reused from principia/idents.py), a URL template, input aliases,
and a 'kind' (manifestation id, work id, concept id, internal id, formal id). decode(text) -> Curie or None;
encode(Curie) -> canonical string; decode(encode(c)) == c for every c.
"""
import argparse
import os
import re
import sqlite3
import sys
from collections import Counter, namedtuple

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "..")))
from principia import idents  # noqa: E402

Curie = namedtuple("Curie", "prefix local version")  # version: arXiv vN, DOI .vN of versioned preprint servers, '' else
Prefix = namedtuple("Prefix", "name pattern norm url aliases kind")


def _re(p):
    return re.compile(rf"^(?:{p})$")


def _lower(v):
    return v.strip().lower()


def _same(v):
    return v.strip()


_DOI_VER = re.compile(r"^(10\.20944/preprints\d+\.\d+|10\.22541/au\.\d+)\.(v\d+)$|^(10\.21203/rs\.3\.rs-\d+)/(v\d+)$")

REGISTRY = [
    # external manifestation ids (a copy of a work, as some registry names it)
    Prefix("doi", _re(r"10\.\d{4,9}/\S+"), idents.norm_doi, "https://doi.org/{}", ("DOI",), "manifestation"),
    Prefix("arxiv", _re(rf"{idents._AX_NEW}|{idents._AX_OLD}"), idents.norm_arxiv, "https://arxiv.org/abs/{}",
           ("arXiv", "ax"), "manifestation"),
    Prefix("openalex", _re(r"[WACSIF]\d{4,12}"), lambda v: v.strip().upper(), "https://openalex.org/{}",
           ("oa", "OpenAlex"), "manifestation"),
    Prefix("zbl", _re(r"\d{4}\.\d{5}"), idents.norm_zbmath, "https://zbmath.org/?q=an:{}", ("zbmath", "Zbl"), "manifestation"),
    Prefix("mr", _re(r"\d{5,8}"), idents.norm_mr, "https://mathscinet.ams.org/mathscinet-getitem?mr=MR{}", ("MR",), "manifestation"),
    Prefix("zenodo", _re(r"\d{4,9}"), idents.norm_zenodo, "https://zenodo.org/records/{}", (), "manifestation"),
    Prefix("hal", _re(r"[a-z]+-\d{8}"), idents.norm_hal, "https://hal.science/{}", (), "manifestation"),
    Prefix("isbn", _re(r"97[89]\d{10}"), idents.norm_isbn, None, ("ISBN",), "manifestation"),
    Prefix("hexagon", _re(r"\d{4}\.\d{5}"), _same, "https://hexagonmath.org/{}", ("hex",), "manifestation"),
    Prefix("ccc", _re(r"[A-Za-z][A-Za-z0-9]*\d{4}[a-z]?"), _same, None, (), "manifestation"),
    Prefix("oam", _re(r"[A-Za-z0-9][\w.\-]*"), _same, "https://github.com/openai/math/tree/main/preprints/{}", (), "manifestation"),
    Prefix("palomar", _re(r"\d{4}-\d{2}-\d{2}-\d{6}"), _same, None, ("PALOMAR",), "manifestation"),
    Prefix("rst", _re(r"[a-z]+_\d+"), _same, "https://rstation.ai/papers/{}", (), "manifestation"),
    Prefix("library", _re(r"[a-z0-9][a-z0-9_.\-]*"), _lower, None, ("lib",), "manifestation"),
    Prefix("url", _re(r"https://\S+"), idents.norm_url, "{}", (), "manifestation"),
    # statements, formal objects, problems
    Prefix("stacks", _re(r"0[0-9A-Z]{3}"), idents.norm_stacks, "https://stacks.math.columbia.edu/tag/{}", ("tag",), "statement"),
    Prefix("oeis", _re(r"A\d{6}"), idents.norm_oeis, "https://oeis.org/{}", (), "statement"),
    Prefix("atlas", _re(r"[A-Z][\w\-]*"), _same, "https://principiamathorg.github.io/collatz-approach-rating/#record/{}", (),
           "statement"),
    Prefix("lean", _re(r"[a-z][a-z0-9\-]*:[^\s:]+"), _same, None, (), "formal"),  # lean:<package>:<Decl.Name>
    Prefix("gh", _re(r"[a-z0-9][\w.\-]*/[\w.\-]+"), lambda v: idents.norm_github("github.com/" + v.strip()), "https://github.com/{}",
           ("github",), "formal"),
    # our own
    Prefix("principia:note", _re(r"n-[0-9a-f]{10}"), _same, "https://principia-math.com/notes/{}", ("n",), "internal"),
    Prefix("principia:part", _re(r"(?:m|lean|think)-[0-9a-f]{12}"), _same, None, (), "internal"),
    Prefix("principia:file", _re(r"[\w./\-]+"), _same, None, ("work",), "internal"),
    Prefix("work", _re(r"[0-9a-hjkmnp-tv-z]{7}"), _lower, None, (), "work"),
    Prefix("concept", _re(r"[a-z0-9]+(?:-[a-z0-9]+)*"), _lower, None, (), "concept"),
    Prefix("wikidata", _re(r"Q\d+"), lambda v: v.strip().upper(), "https://www.wikidata.org/wiki/{}", ("wd",), "concept"),
]
BY = {p.name: p for p in REGISTRY}
ALIAS = {a.lower(): p.name for p in REGISTRY for a in p.aliases + (p.name,)}
ALIAS.update({"oa": "openalex", "n": "principia:note"})


def _split_version(prefix, local):
    if prefix == "arxiv":
        r = idents.arxiv_split(local)
        return (r[0], r[1]) if r else (None, "")
    if prefix == "doi":
        m = _DOI_VER.match(local)
        if m:
            return (m.group(1), m.group(2)) if m.group(1) else (m.group(3), m.group(4))
    return local, ""


def decode(text):
    """Anything we accept (CURIE in any alias/case, URL, bare n-/part id, DOI, arXiv DOI) -> Curie or None."""
    t = (text or "").strip().strip("`<>")
    if not t:
        return None
    if re.match(r"^(n-[0-9a-f]{10})$", t):
        return Curie("principia:note", t, "")
    if re.match(r"^(?:m|lean|think)-[0-9a-f]{12}$", t):
        return Curie("principia:part", t, "")
    m = re.match(r"^([A-Za-z][A-Za-z0-9]*)(?::([a-z]+))?:\s*(\S.*)$", t)
    if m and not t.lower().startswith(("http:", "https:")):
        pre = m.group(1).lower() + (":" + m.group(2) if m.group(2) else "")
        name = ALIAS.get(pre)
        local = m.group(3)
        if name is None and m.group(2):  # 'zbl:0820.11006' has no sub-prefix; 'principia:note:n-..' has one
            name, local = ALIAS.get(m.group(1).lower()), m.group(2) + ":" + m.group(3)
        if name is None:
            return None
        if name == "palomar" and local.upper().startswith("PALOMAR-"):
            local = local[8:]
        return _make(name, local)
    if t.upper().startswith("PALOMAR-"):
        return _make("palomar", t[8:])
    p = idents.parse(t)  # URLs, bare DOIs, bare arXiv ids, ORCID ...
    if p:
        sch, v = p
        sch = {"zbmath": "zbl", "github": "gh", "principia": "principia:note"}.get(sch, sch)
        if sch == "principia:note" and not v.startswith("n-"):
            sch = "principia:part"
        if sch == "doi" and v.startswith("10.48550/arxiv."):
            return _make("arxiv", v[len("10.48550/arxiv."):])
        if sch in BY:
            return _make(sch, v)
    return None


def _make(name, local):
    if name == "doi" and local.strip().lower().startswith("10.48550/arxiv."):
        name, local = "arxiv", local.strip()[len("10.48550/arxiv."):]  # the arXiv DOI is the arXiv id
    p = BY[name]
    local, ver = _split_version(name, local.strip())
    if local is None:
        return None
    v = p.norm(local)
    if not v or not p.pattern.match(v):
        return None
    return Curie(name, v, ver)


def encode(c, version=False):
    return f"{c.prefix}:{c.local}" + ((("" if c.prefix == "arxiv" else ".") + c.version) if version and c.version else "")


def url(c):
    u = BY[c.prefix].url
    return u.format(c.local) if u else None


def selftest():
    cases = {
        "arXiv:1909.03562v2": "arxiv:1909.03562",
        "https://arxiv.org/pdf/1909.03562v3.pdf": "arxiv:1909.03562",
        "doi:10.48550/arXiv.1909.03562": "arxiv:1909.03562",
        "https://doi.org/10.1017/FMP.2022.8": "doi:10.1017/fmp.2022.8",
        "10.20944/preprints202503.0929.v7": "doi:10.20944/preprints202503.0929",
        "oa:W2972077893": "openalex:W2972077893",
        "zbl:0820.11006": "zbl:0820.11006",
        "Zbl 0820.11006": "zbl:0820.11006",
        "n-ad11718588": "principia:note:n-ad11718588",
        "principia:note:n-ad11718588": "principia:note:n-ad11718588",
        "think-0123456789ab": "principia:part:think-0123456789ab",
        "stacks:01zm": "stacks:01ZM",
        "hexagon:2612.03291": "hexagon:2612.03291",
        "PALOMAR-2026-12-13-000034": "palomar:2026-12-13-000034",
        "lean:fc:collatz_conjecture": "lean:fc:collatz_conjecture",
        "concept:Collatz-Conjecture": "concept:collatz-conjecture",
        "wd:q837314": "wikidata:Q837314",
        "ccc:Tao2022": "ccc:Tao2022",
    }
    bad = 0
    for i, want in cases.items():
        c = decode(i)
        got = encode(c) if c else None
        rt = decode(got) if got else None
        ok = got == want and rt == c._replace(version="") if c else False
        bad += not ok
        print(f"{'ok ' if ok else 'BAD'} {i!r:45} -> {got}{'  version ' + c.version if c and c.version else ''}")
    for junk in ("2611.39424", "0.84", "W", "foo:bar", "1234"):
        c = decode(junk)
        print(f"{'ok ' if c is None or junk == '2611.39424' else 'BAD'} {junk!r:45} -> {encode(c) if c else None}")
    return bad


def idmap(main):
    db = sqlite3.connect(f"file:{main}/work/corpus/unified.sqlite?mode=ro", uri=True)
    stat = Counter()
    fail = Counter()
    conv = {"zbmath": "zbl", "github": "gh"}
    for sch, v in db.execute("SELECT scheme, value FROM idmap"):
        if sch == "lean":
            stat["lean (needs a package: not round-tripped here)"] += 1
            continue
        if sch == "principia":
            text = v
        else:
            text = f"{conv.get(sch, sch)}:{v}"
        c = decode(text)
        if c is None or decode(encode(c)) != c._replace(version=""):
            fail[sch] += 1
            if fail[sch] <= 3:
                print("fail", sch, v)
        else:
            stat[sch] += 1
    print("round-trip ok:", dict(stat))
    print("failed:", dict(fail))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("ids", nargs="*")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--idmap", action="store_true")
    ap.add_argument("--main", default="<repo>")
    a = ap.parse_args()
    if a.selftest:
        sys.exit(1 if selftest() else 0)
    if a.idmap:
        idmap(a.main)
    for i in a.ids:
        c = decode(i)
        print(i, "->", encode(c, version=True) if c else None, url(c) if c else "")

"""Local and cached sources: clones, card files and downloaded indexes. All answer offline (`lit local`).

records() reads what is on disk with no network (an expired cache is read as it is) and yields unified records with a
shallow `text`; #276 loads them into the typed index.
"""
import json
import os

from principia.litsrc.base import CachedIndex, CardFile, CloneGrep, _lit, _Synced, record


def _rows(path, key="rows"):
    """A cached index file's rows, whatever its age (records() never fetches)."""
    try:
        return json.loads(path.read_text())[key]
    except (OSError, ValueError, KeyError):
        return None


def _added(path):
    """added.tsv: key (DOI, arXiv id, OpenAlex id, ...) -> the day it first entered the corpus."""
    out = {}
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                k, _, day = line.strip().partition("\t")
                if k and day:
                    k = k.lower().removeprefix("doi:")
                    out[k] = min(day, out.get(k, day))
    except OSError:
        pass
    return out


def _jsonl(path):
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    yield json.loads(line)
    except OSError:
        return


# ---------------------------------------------------------------------- corpus
def _corpus_url(r, ids, blog, open_review):
    """A corpus record's address: its DOI page; else a blog post's own url, an open-review (Hexagon) record's url,
    or the arXiv abstract page; else None."""
    if ids.get("doi"):
        return "https://doi.org/" + ids["doi"]
    if blog:
        return ids.get("url")
    if open_review:
        return r.get("url")
    if ids.get("arxiv"):
        return "https://arxiv.org/abs/" + ids["arxiv"]
    return None


class Corpus(_Synced):
    """Local prior-art index work/corpus/INDEX.jsonl (abstracts, numbered statements, constants), searched with FTS5
    (work/corpus/fts.sqlite, built on first use when missing or its signature changed; PRINCIPIA_CORPUS_AUTOBUILD=0
    stops it). In a worktree without INDEX.jsonl the main checkout's is used. Hop 2 of the snowball is incomplete:
    a miss is not evidence of novelty. Paper bodies and extracted statements are local-only."""
    peak_mb, resident_mb, big = 320, 160, False
    name, family, kind = "corpus", "corpus-index", "local"
    holds = "Collatz prior-art papers: abstracts, statements, constants, full text"
    record_kinds = ("work/paper", "work/preprint", "statement/theorem")
    trust = "refereed / preprint"
    ttl_days = 2
    licence = "mixed (full text local-only)"

    def records(self):
        from principia import corpus, credibility
        added = _added(corpus.corpus_file("added.tsv"))
        for r in _jsonl(corpus.index_path()):
            ids = r.get("ids") or {}
            keys = [str(k).lower().removeprefix("doi:") for k in (r.get("key"), ids.get("doi"), ids.get("arxiv"), ids.get("oa"), ids.get("openalex")) if k]
            first = min((added[k] for k in keys if k in added), default=None)
            # OpenAlex calls figshare/OSF/Zenodo/institutional repositories "sources": a deposit there is not refereed
            refereed = r.get("refereed") == "y" and credibility.venue_class(
                ids.get("doi") or "", credibility.venue_of(r.get("citation") or "")) != "repository"
            nid = r.get("key")
            sts = r.get("statements") or []
            blog = r.get("kind") == "blog"
            open_review = bool(r.get("unreviewed"))  # Hexagon: no peer review
            yield record("corpus", nid, "work", "webpage" if blog else "paper" if refereed else "preprint",
                         trust="unreviewed" if open_review else "refereed" if refereed else "preprint", title=r.get("citation", ""),
                         text=r.get("abstract", ""), date=str(r["year"]) if r.get("year") else None,
                         url=_corpus_url(r, ids, blog, open_review),
                         links=[("same_as", f"{k}:{v}") for k, v in sorted(ids.items()) if k in ("doi", "arxiv", "oa")],
                         extra={"doi": ids.get("doi"), "arxiv": ids.get("arxiv"), "openalex": ids.get("oa"),
                                "has_fulltext": r.get("fulltext") == "y", "library_key": r.get("library_key"),
                                "cited_by_count": r.get("cited_by_count"), "n_statements": len(sts), "hop": r.get("hop"),
                                **({"first_seen": first} if first else {}),
                                **({"provenance": r["provenance"]} if r.get("provenance") else {})})
            for i, s in enumerate(sts):
                if corpus.junk_statement(s.get("text")):
                    continue  # OCR garbage (fraction bars, glued words): not a statement anyone could match honestly
                sub = (s.get("kind") or "theorem").lower()
                yield record("corpus", f"{nid}#{s.get('num') or i}", "statement",
                             sub if sub in ("theorem", "lemma", "proposition", "definition", "conjecture", "remark")
                             else "theorem", trust="refereed" if refereed else "preprint",
                             title=f"{s.get('kind', '')} {s.get('num', '')}".strip(), text=s.get("text", ""),
                             links=[("part_of", f"corpus:{nid}")], local_only=True,
                             extra={"label": s.get("num"), "statement_type": s.get("kind")})


# ---------------------------------------------------------------------- clones
class Fc(CloneGrep):
    """google-deepmind/formal-conjectures: grep over declaration names + docstrings of a local snapshot (tarball, only
    .lean/.md/.tex/text.txt, no .git) in ~/.cache/principia/formal-conjectures (PRINCIPIA_EXT_DIR overrides; ~11 MB;
    snapshot.json records commit and date). Refreshed only by `lit sync`; a snapshot past its 7-day TTL prints one stale
    note. Without a snapshot, one `gh` code-search call on the upstream repo instead. Not cached."""
    peak_mb, resident_mb, net_mb = 22, 11, 6
    name = "fc"
    holds = "formalized conjectures (Erdos problems, Wikipedia conjectures, ...) in Lean"
    record_kinds, trust = ("formal/decl", "statement/conjecture"), "curated"
    licence = "Apache-2.0"
    in_all = "always"

    def records(self):
        lit = _lit()
        root = lit.fc_dir()
        if not os.path.isdir(root):
            return
        for rel, line, name, doc in lit._fc_units(root):
            if rel.startswith("FormalConjecturesTest/"):
                continue  # the repo's own test fixtures (a_solved_problem, ...): not content
            yield record("fc", f"{rel}:{name}", "formal", "decl", trust="curated", title=name, text=doc,
                         url=f"{lit.FC_REPO}/blob/{lit.FC_BRANCH}/{rel}#L{line}",
                         extra={"lean_name": name, "module": rel, "repo": "google-deepmind/formal-conjectures"})


class Oam(CloneGrep):
    """openai/math (OpenAI model-written manuscripts, unrefereed): grep over a local md+tex snapshot
    (~/.cache/principia/openai-math, ~150 MB; never PDFs, lean/ or verification/). BIG only for the first sync: that streams the ~1 GB
    tarball (nothing of it kept but md/tex), so `lit sync` skips it by default then (--big, --only oam, --rotate-big);
    later refreshes fetch just the changed md/tex files (compare API), a few MB, and run in the default sync.
    history.md / CONTENTS.md hits name the manuscript. Stale note and gh fallback as for fc."""
    peak_mb, resident_mb, net_mb = 300, 148, 1000
    name = "oam"

    def is_big(self):
        """Big only when a full ~1 GB tarball is needed (no usable snapshot, or forced); refreshes are incremental."""
        from principia import ghsnap
        lit = _lit()
        return not ghsnap.can_update(lit.oam_dir(), "openai/math")

    holds = "AI-written manuscripts (md + tex)"
    record_kinds, trust = ("work/manuscript",), "ai-written"
    in_all = "always"

    def records(self):
        lit = _lit()
        root = lit.oam_dir()
        if not os.path.isdir(root):
            return
        seen = set()
        for p in lit._oam_files(root):
            unit, title, date = lit._oam_unit(os.path.relpath(p, root))
            if unit in seen or not unit.startswith("preprints/"):
                continue
            seen.add(unit)
            yield record("oam", unit, "work", "manuscript", trust="ai-written", title=title, date=date or None,
                         url=f"{lit.OAM_REPO}/tree/{lit.OAM_BRANCH}/{unit}", extra={"lab": "OpenAI"})


class Fm(CloneGrep):
    """anthropics/formal-math (Apache-2.0; Lean projects with paper-to-Lean docs, e.g. vp-vnp): grep over a local md+tex
    snapshot (~/.cache/principia/formal-math, a few MB; the Lean and pdfs are not kept). Records are one per project
    folder, metadata only in the public index (full text stays local)."""
    peak_mb, resident_mb, net_mb = 60, 10, 32
    name = "fm"
    holds = "Lean formalisation projects (README/docs text)"
    record_kinds, trust = ("work/webpage",), "curated"
    in_all = "always"

    def records(self):
        lit = _lit()
        root = lit.fm_dir()
        if not os.path.isdir(root):
            return
        seen = set()
        for p in lit._fm_files(root):
            unit, title = lit._fm_unit(os.path.relpath(p, root))
            if unit in seen or unit == "README.md":
                continue
            seen.add(unit)
            yield record("fm", unit, "work", "webpage", trust="curated", title=title,
                         url=f"{lit.FM_REPO}/tree/{lit.FM_BRANCH}/{unit}", extra={"lab": "Anthropic"})


# ---------------------------------------------------------------------- card files
class Aac(CardFile):
    """Alpoge-Anonymous-Claude Lean results (math.mit.edu/~drew/alpoge-anon-claude; verified by Sutherland;
    Apache-2.0). Cards: 41 published statements, further theorems, ~30 most-referenced structures, Formal Conjectures
    bridges, with field/topic tags. Lean-checked with the standard axioms, but statement fidelity is not settled.
    CAUTION: the readable edition's names collide across namespaces (LogRadicalBoundAbove is a LOWER bound): prefer
    the published statement names. `--sync` refetches the pages (>= 1 s apart, ~6 s)."""
    peak_mb, resident_mb, net_mb = 20, 9, 1
    name, host = "aac", "aac"
    holds = "Lean-checked statements, further theorems, structures, bridges"
    record_kinds = ("statement/theorem", "formal/decl", "formal/file")
    trust = "lean-claimed (Sutherland-verified; fidelity unsettled)"
    licence = "Apache-2.0"

    def records(self):
        lit = _lit()
        for c in _jsonl(lit.AAC_CARDS):
            k = c.get("kind")
            kind, sub = {"structure": ("formal", "decl"), "bridge": ("formal", "file")}.get(k, ("statement", "theorem"))
            links = [("uses", f"aac:further:{u}") for u in c.get("uses") or []]
            if k == "bridge":
                links = [("bridges", f"aac:further:{u}") for u in c.get("uses") or []]
            if c.get("project") and k in ("statement", "further"):
                links.append(("part_of", f"aac-project:{c['project']}"))
            lk = c.get("links") or {}
            url = next(iter(lk.values()), None) if isinstance(lk, dict) else None
            yield record("aac", c["id"].split(":", 1)[1], kind, sub, trust="lean-claimed", title=c.get("name", ""),
                         text=c.get("statement", ""), url=url, alt_urls=lk if isinstance(lk, dict) else {},
                         tags=(c.get("fields") or []) + (c.get("tags") or []), links=links,
                         extra={"aac_kind": k, "project": c.get("project"), "parts": c.get("parts")})


class Stacks(CardFile):
    """Stacks Project (de Jong et al., GFDL) with the AxiomMath Lean formalization: one card per tag (statement,
    chapter, field, Lean declarations with module and Core/Frontier, file dates). Core = human-reviewed, Frontier =
    AI-written, unreviewed. Statement text is GFDL: cards stay local-only. `--sync` streams both repos (~400 MB
    download, ~35 s, nothing cloned) and writes work/corpus/stacks_new.md. Links pin the commits of the last sync."""
    peak_mb, resident_mb, net_mb, big = 110, 54, 400, True
    name, host = "stacks", "codeload.github.com"
    holds = "Stacks tags (statements) and their Lean declarations"
    record_kinds = ("statement/lemma", "statement/theorem", "statement/definition", "statement/section", "formal/decl")
    trust = "reviewed (text, Lean Core) / unreviewed (Lean Frontier)"
    licence = "GFDL (text), Apache-2.0 (Lean)"
    local_only = True

    def records(self):
        lit = _lit()
        sub_ok = ("theorem", "lemma", "proposition", "definition", "remark", "section")
        seen = set()
        for c in _jsonl(lit.STACKS_CARDS):
            tag = c["tag"]
            lean = c.get("lean") or []
            t = (c.get("type") or "section").lower()
            yield record("stacks", tag, "statement", t if t in sub_ok else "remark", trust="reviewed",
                         title=c.get("name", ""), text=c.get("statement", ""),
                         url=f"https://stacks.math.columbia.edu/tag/{tag}", date=c.get("first_added"),
                         updated=c.get("last_modified"), tags=[x for x in (c.get("chapter"), c.get("field")) if x],
                         links=[("formalized_by", f"stacks:lean:{d[0]}") for d in lean], local_only=True,
                         extra={"label": tag, "chapter": c.get("chapter"), "formal_status": c.get("status") or "none",
                                "line": c.get("ln")})
            for d in lean:
                if d[0] in seen:
                    continue
                seen.add(d[0])
                core = len(d) > 2 and d[2] == "C"
                yield record("stacks", "lean:" + d[0], "formal", "decl", trust="reviewed" if core else "unreviewed",
                             title=d[0], text=d[5] if len(d) > 5 else "", links=[("formalizes", f"stacks:{tag}")],
                             extra={"lean_name": d[0], "module": d[1] if len(d) > 1 else None,
                                    "core_or_frontier": "Core" if core else "Frontier",
                                    "decl_type": d[3] if len(d) > 3 else None, "line": d[4] if len(d) > 4 else None,
                                    "repo": "AxiomMath/Stacks"})


# ---------------------------------------------------------------------- cached indexes
class Sc(CachedIndex):
    """solved-conjectures (1337isnot1337/solved-conjectures, itsdavis.com/solved-conjectures; curated by OpenAI Codex
    and Cinna Davis; AI-curated, UNREFEREED). Index parsed from the repo's CONTENTS.md alone (one ETag-conditional
    GET; no clone, no page scraping); auto-refresh after 12 h. `--show <slug>` prints one README (cached 7 d)."""
    peak_mb, resident_mb = 2, 1
    name, host = "sc", "sc"
    holds = "catalogue of AI-claimed solved conjectures (verdict, Lean column)"
    record_kinds, trust = ("statement/conjecture",), "ai-written (curated)"
    ttl_days = 0.5
    in_all = "always"

    def records(self):
        lit = _lit()
        d = lit.sc_load() or {}
        for r in (d.get("records") or {}).values():
            v = r.get("verdict") or ""
            yield record("sc", r["slug"], "statement", "conjecture", trust="ai-written",
                         status="claimed" if v in ("solved", "partial") else "n/a", title=r.get("title", ""),
                         text=r.get("statement", ""), url=r.get("url"), tags=[r["area"]] if r.get("area") else [],
                         extra={"verdict": v, "lean": r.get("lean"), "repo_url": r.get("repo_url")})


class Pa(CachedIndex):
    """ProofAtlas (proofatlas.ai; AI-first formal math site; AI-produced, claims unrefereed). No API: `--sync` reads
    sitemap.xml into a URL+slug index (7 days); pages are fetched on demand (>= 1 s apart) and cached as cleaned text;
    `--crawl` fetches all (~13 min). Page HTML is untrusted data: parsed only."""
    peak_mb, resident_mb = 20, 17
    name, host = "pa", "proofatlas"
    holds = "conjecture pages, research workspaces, Lean pages"
    record_kinds, trust = ("work/webpage", "statement/conjecture"), "ai-written"

    def records(self):
        lit = _lit()
        for row in _rows(lit._pa_index_path()) or []:
            url, title = row[0], row[1] if len(row) > 1 else lit._pa_title_of(row[0])
            yield record("pa", url.replace(lit.PA, "").strip("/") or "home", "work", "webpage", trust="ai-written",
                         title=title, url=url)


class Ccc(CachedIndex):
    """ccchallenge.org (Collatz Conjecture Challenge, ~420 papers): one fetch of the index page. robots.txt
    disallows /api/ and /htmx/, so per-paper formalisation records are NOT indexed. "audited" only for status
    Formalised; other statuses are as listed there."""
    peak_mb, resident_mb = 1, 1
    name, host = "ccc", "ccchallenge"
    holds = "Collatz papers with formalisation status"
    record_kinds, trust = ("work/paper",), "curated"

    def records(self):
        from principia import ccc_ids
        lit = _lit()
        resolved = ccc_ids.read_ids()  # verified title+author+year matches for cards without ids (#567)
        for r in _rows(lit._ccc_index_path()) or []:
            doi = (r.get("doi") or "").replace("https://doi.org/", "") or None
            ax = (r.get("arxiv") or "").rstrip("/").rsplit("/", 1)[-1] or None
            links = [("same_as", f"doi:{doi}")] * bool(doi) + [("same_as", f"arxiv:{ax}")] * bool(ax)
            if not links:
                links = ccc_ids.links_for(r["key"], resolved)
            yield record("ccc", r["key"], "work", "paper", trust="curated", title=r.get("title", ""),
                         date=str(r["year"]) if r.get("year") else None, authors=r.get("authors") or [],
                         url=r.get("url") or r.get("doi") or r.get("arxiv"),
                         links=links,
                         extra={"formalisation_status": r.get("status"), "repos": r.get("repos"),
                                "formalisations": r.get("formalisations")})


class Md(CachedIndex):
    """mathdiscoveries.org (Tyler B. Hughes' gallery, ~130 results; AI-generated, Lean-backed, UNREFEREED; statuses as
    the site states them). `--sync` reads sitemap.xml then each result page (0.5 s apart, robots.txt allows all);
    incremental, auto after 12 h. A hit sharing a Palomar id with a palomar hit is merged into it."""
    peak_mb, resident_mb = 2, 1
    name, host = "md", "mathdiscoveries"
    holds = "AI-generated Lean-backed results (statement, status badges, repo, preprint)"
    record_kinds, trust = ("statement/theorem", "formal/repo"), "ai-written (Lean-backed)"
    ttl_days = 0.5

    def records(self):
        lit = _lit()
        d = lit.md_load() or {}
        for r in (d.get("records") or {}).values():
            links = [("formalized_by", r["repo"])] if r.get("repo") else []
            if r.get("palomar_id"):
                links.append(("same_as", "palomar:" + r["palomar_id"]))
            yield record("md", r["slug"], "statement", "theorem", trust="ai-written", status="claimed",
                         title=r.get("title", ""), text=r.get("statement", ""), url=r.get("url"), date=r.get("date"),
                         authors=r.get("authors") or [], tags=r.get("tags") or [], links=links,
                         alt_urls={k: r[k] for k in ("pdf", "repo", "blueprint") if r.get(k)},
                         extra={"status_text": r.get("status_text"), "badges": r.get("status")})


class Atlas(CachedIndex):
    """anton's atlas of sufficient conditions for Collatz (PrincipiaMathOrg/collatz-approach-rating, site
    principiamathorg.github.io/collatz-approach-rating; built from the project's Lean files, papers, notes and discussions;
    curated, ratings are AI reviews). PrincipiaMathOrg/collatz-approach-rating by anton; indexed with the author's permission (Principia human chat, 17 Dec 2026); no licence file yet
    (anton agreed in the human chat; the public snapshot carries the statement text, with that credit). `--sync` reads the latest GitHub release tag (one API call), then All-Z.csv,
    Criteria.csv, Families.csv, Ratings.csv (~10 MB, SHA256SUMS checked) into ~/.cache/principia/atlas/<tag>/
    (atomic rename; the same tag again downloads nothing; older tags are removed). Records: statement/sufficient-condition
    (3,173 'All-Z' rows plus the 453 other-scope rows of Criteria.csv, scope in tags), statement/estimate (the 859
    Individual estimates, quantity/threshold/prospect in the text), statement/family (254), statement/rated-step (the 50
    reviewed next steps S01..); ids atlas:<atlas id>, atlas:fam:<key>. refs between records become `refs`/`part_of`/
    `member_of` links; note, DOI and arXiv ids in the rows become `mentions` links. Lean rows carry the Lean name as
    lean_name. Estimates.csv and Print-locations.csv add nothing (column subsets); the 39 MB zip and the PDFs are skipped.
    Cell text is untrusted data, parsed only. Pace 1 s."""
    peak_mb, resident_mb, net_mb = 22, 11, 10
    name, host = "atlas", "api.github.com"
    holds = "sufficient conditions for Collatz (statements, estimates, families, rated next steps)"
    record_kinds = ("statement/sufficient-condition", "statement/estimate", "statement/family", "statement/rated-step")
    trust = "curated (ratings are AI reviews)"
    licence = "no licence file yet (indexed with the author's permission)"
    ttl_days = 7
    in_all = "no"

    def records(self):
        from principia import atlas
        yield from atlas.records()


class Reservoir(CachedIndex):
    """Lean package registry (reservoir.lean-lang.org). No search API: the package list is baked into the site's JS
    bundle, so the first use downloads it (~50 MB) and keeps a slim index (~800 packages) for 7 days. `owner/name`
    queries use the small per-package JSON API. Descriptions are untrusted data."""
    peak_mb, resident_mb = 1, 1
    name = "reservoir"
    holds = "Lean packages (name, description, keywords, stars)"
    record_kinds, trust = ("formal/package",), "unreviewed"

    def records(self):
        lit = _lit()
        for row in _rows(lit._reservoir_index_path()) or []:
            full, desc = row[0], row[1] if len(row) > 1 else ""
            yield record("reservoir", full, "formal", "package", trust="unreviewed", title=full, text=desc,
                         url=f"{lit.RESERVOIR}/@{full}", tags=row[2] if len(row) > 2 else [],
                         extra={"stars": row[3] if len(row) > 3 else None})


SOURCES = [Corpus, Fc, Oam, Fm, Reservoir, Pa, Ccc, Md, Atlas, Sc, Aac, Stacks]

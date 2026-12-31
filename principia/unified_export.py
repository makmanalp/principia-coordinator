"""unified_export: the public snapshot of the unified index (#282). A fresh clone gets every public record offline.

  ./p lit index --export-public OUT.jsonl.gz    write the snapshot + OUT's manifest (unified_public.manifest.json)
  ./p lit index --import-public [FILE|URL]      import a snapshot into unified.sqlite (default: the release asset)
  ./p lit index --no-snapshot ...               (and PRINCIPIA_NO_SNAPSHOT=1) never download or import one

Export: one gzip JSONL, one record per line, sorted by id, keys sorted, gzip mtime 0, so the same index gives
byte-identical output (the nightly publish compares sha256 and uploads only on change). The manifest carries the
format, built_at, per-source counts, sha256, size and the licence of each source.

Field policy (docs/LIT-SEARCH.md "Fresh clone: the public snapshot"): METADATA ships for every source (id, source, kind,
subkind, trust, status, title, url, date, authors, tags, links, ids without email, signals, quality, whitelisted extra
keys). CONTENT (`text`) ships only where the source's licence allows it: TEXT_OK. Never: corpus statements extracted
from full text, body chunks, Stacks statement text (GFDL), note bodies beyond a 300-character lead, emails. scan() checks a file against this
policy; export() runs it and refuses to write a file that fails. Every record is also checked against the JSON Schema
docs/dataset/record.schema.json (validate(), a small stdlib validator for the subset the schema uses); a record that
fails it stops the export too. Dataset documentation (fields, cleaning, the SQLite side): docs/DATASET.md.

Import (first use): engine() in unified.py calls ensure() when no local index exists. It downloads the manifest and the
blob from the GitHub release `index-latest` (plain HTTPS, sha256 checked, atomic write into the cache dir) and inserts
the records flagged from_snapshot=1. Local data wins: import skips ids the local index already has, and a later local
sync of a source replaces its snapshot records of the same id (Builder.clear_source). A source with no local data keeps
its snapshot records. A snapshot-seeded index checks for a newer snapshot at most once a day (maybe_refresh); an index
built entirely from local sources is never touched automatically. When the download fails, search falls back to the
repo's own files (the pre-#276 path: work/corpus/index_public.jsonl, aac cards, result cards) and says so in one line.
"""
import gzip
import hashlib  # noqa: F401
import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

from principia import flags, idents, index_release, paths, publish_config, unified
from principia.litkit import curie, net
from principia.litkit import snapshot_db as sdb
from principia.litkit.snapshot_db import read_records, sha256_file  # one reader / hash for the snapshot (the standalone module)

FORMAT = "3"  # 3: `parent` is a cid, not a record id (record.schema.json also gains route/steer rules); 2: link targets are CURIEs (cid), not record ids (docs/DATASET.md "Ids and links"); 1: record ids
REPO = publish_config.repo()  # one table of publishing identity (principia/publish_config.py)
TAG = "index-latest"
BLOB = "unified_public.jsonl.gz"
MANIFEST = "unified_public.manifest.json"
BASE_URL = f"https://github.com/{REPO}/releases/download/{TAG}/"
UA = "principia-cli (index snapshot)"
CHECK_EVERY = 86400  # seconds between "is there a newer snapshot?" checks of a snapshot-seeded index

# content (record text) ships only for these sources; every other source ships metadata only
TEXT_OK = {"corpus": "abstract (paper records only)", "fc": "Lean docstring", "aac": "our own card text",
           "sc": "entry summary", "oam": "manuscript text (mostly empty)",
           "atlas": "statement text (shared with the author's permission)",
           "erd": "page text (CC-BY-4.0, with attribution)",
           "fringe": "abstract (OpenAlex, on the corpus source's terms)",
           "github": "abstract of a paper PDF committed to a repo (preprint records only, principia/ghdocs.py)"}


def _text_ok(src, kind, subkind):
    """May a record of this source/kind ship its `text`? (TEXT_OK, narrowed for corpus and github)."""
    if src not in TEXT_OK:
        return False
    if src == "corpus":
        return kind == "work"
    if src == "github":
        return kind == "work" and subkind == "preprint"
    return True
LICENCES = {
    "corpus": dict(licence="metadata; abstracts as already published in work/corpus/index_public.jsonl",
                   content="abstracts of paper records; extracted statements and full text are not included"),
    "fringe": dict(licence="metadata and abstracts from OpenAlex (metadata CC0), on the same terms as the corpus source's abstracts",
                   content="abstracts; title, authors, year, doi/arxiv/openalex ids, citation count, what the paper hangs off "
                           "(fringe_of) and why (fringe_reason); no PDFs or full text"),
    "aac": dict(licence="our own paraphrase cards (this repo's licence)", content="card text"),
    "fc": dict(licence="Apache-2.0", url="https://github.com/google-deepmind/formal-conjectures",
               attribution="formal-conjectures, Copyright Google DeepMind, Apache License 2.0", content="Lean docstrings"),
    "oam": dict(licence="Apache-2.0", url="https://github.com/openai/math",
                attribution="openai/math, Copyright OpenAI, Apache License 2.0", content="manuscript text (mostly empty)"),
    "fm": dict(licence="Apache-2.0", url="https://github.com/anthropics/formal-math",
               attribution="anthropics/formal-math, Apache License 2.0", content="none: project folder names, links only"),
    "stacks": dict(licence="Stacks Project text GFDL (not included); AxiomMath/Stacks Lean Apache-2.0",
                   url="https://github.com/AxiomMath/Stacks", attribution="AxiomMath/Stacks, Apache License 2.0",
                   content="none: tag, title, chapter, status and Lean declaration names only"),
    "sc": dict(licence="MIT", url="https://github.com/1337isnot1337/solved-conjectures",
               attribution="solved-conjectures, MIT License", content="entry summaries"),
    "erd": dict(licence="CC-BY-4.0 (writing under wiki/ and library/; code Apache-2.0, not included)", url="https://github.com/plasma-ai/erdos",
                attribution="erdosproblems.ai / plasma-ai/erdos, Creative Commons Attribution 4.0 International; pages shortened and re-keyed",
                content="Collatz-relevant library cards, problem pages and claim pages (text capped at 12,000 characters)"),
    "md": dict(licence="no stated licence", content="none (metadata only)"),
    "github": dict(licence="each repository's own", content="repository, file path, title (first heading) and link; for a paper "
                   "PDF committed to a repo, the opening of its first page (abstract) as text, up to about 1,500 characters, "
                   "attributed and linked to the file; never the file itself"),
    "pa": dict(licence="no stated licence", content="none (metadata only)"),
    "ccc": dict(licence="no stated licence", content="none (metadata only)"),
    "atlas": dict(licence="no licence file yet; indexed with the author's permission", url="https://github.com/PrincipiaMathOrg/collatz-approach-rating",
                  attribution="PrincipiaMathOrg/collatz-approach-rating by anton; indexed with the author's permission (Principia human chat, 17 Dec 2026); no licence file yet",
                  content="statement text, title, status, links to project ids, atlas url"),
    "reservoir": dict(licence="no stated licence", content="none (metadata only)"),
    "missing": dict(licence="OpenAlex (CC0) ids and metadata", content="stub records of papers cited or named by the project but not held: ids, title, authors, year, open-access status, citation counts; no text"),
    "parts": dict(licence="Principia project parts (public list)", content="stub records only: id, title, status, track, route, dates, holder handle, links; no goal, steer or result text"),
    "rst": dict(licence="rStation terms: readers may cite public work, no licence to republish", url="https://rstation.ai",
                content="stub records only: id and url (no title, abstract, authors or text), so links to rStation papers resolve"),
    "oeis": dict(licence="OEIS, CC BY-SA 4.0 (A-number, sequence name and link only; no terms, comments or formulas)", url="https://oeis.org",
                 attribution="OEIS Foundation Inc., The On-Line Encyclopedia of Integer Sequences, https://oeis.org, CC BY-SA 4.0",
                 content="stub records only: A-number, name where known, url"),
    "notes": dict(licence="Principia project notes", content="id, author, date, channel, title (120 characters), links, key_terms, "
                  "and a lead: the first one or two sentences of the body, at most 300 characters, linked to the note; "
                  "never the rest of the body"),
    "work": dict(licence="this repo", content="none: a pointer path into the repo (the files ship with the clone)"),
}
# The public/private line is default-closed for a source (31 Dec review, handover blocker 5): a record ships only when its
# source has a LICENCES entry above AND a PUBLIC_FIELDS rule here (the record keys it may carry). A new adapter fails the
# export (public_record raises, scan() refuses) until someone writes both. TEXT_OK, EXTRA_OK and the scan rules still
# narrow further; this is the outer fence. Keep the two tables' keys equal (tests/test_unified_export.py checks).
META_FIELDS = frozenset({"id", "cid", "source", "kind", "subkind", "trust", "status", "title", "url", "date", "authors",
                         "tags", "links", "ids", "signals", "quality", "extra", "parent"})
_WITH_TEXT = META_FIELDS | {"text"}
_THIN_STUB = frozenset({"id", "cid", "source", "kind", "subkind", "trust", "status", "title", "url", "quality", "extra", "stub"})
PUBLIC_FIELDS: dict[str, frozenset] = {
    "corpus": _WITH_TEXT, "fringe": _WITH_TEXT, "aac": _WITH_TEXT, "fc": _WITH_TEXT, "oam": _WITH_TEXT,
    "sc": _WITH_TEXT, "erd": _WITH_TEXT, "atlas": _WITH_TEXT, "github": _WITH_TEXT,
    "fm": META_FIELDS, "stacks": META_FIELDS, "md": META_FIELDS, "pa": META_FIELDS, "ccc": META_FIELDS,
    "reservoir": META_FIELDS, "work": META_FIELDS,
    "notes": META_FIELDS | {"lead"},
    "missing": META_FIELDS | {"stub"}, "parts": META_FIELDS | {"stub"},
    "rst": _THIN_STUB, "oeis": _THIN_STUB,
}


def public_rule(src):
    """The record keys source `src` may ship; ValueError when it has no LICENCES entry or no PUBLIC_FIELDS rule."""
    missing = [t for t, tab in (("LICENCES", LICENCES), ("PUBLIC_FIELDS", PUBLIC_FIELDS)) if src not in tab]
    if missing:
        raise ValueError(f"export refused: source {src!r} has no {' or '.join(missing)} entry in principia/unified_export.py; "
                         "decide its licence and which fields are public before it ships")
    return PUBLIC_FIELDS[src]


TABLE_LICENCES = {
    "works": dict(licence="this repo (ids and metadata of the public records)", content="work id, heading title/authors/date, merged ids, member record ids"),
    "concepts": dict(licence="this repo (CC0 for the labels; sources cited per row)", content="concept id, label, aliases, status, links to papers and Lean names, ROSETTA project terms"),
}
RECORD_KEYS = ("id", "cid", "source", "kind", "subkind", "trust", "status", "title", "text", "url", "date", "authors", "tags",
               "links", "ids", "signals", "quality", "extra", "parent", "stub", "lead")
EXTRA_OK = {"stub_note", "doi", "openalex", "arxiv", "zenodo", "isbn", "cited_by_count", "cited_by_corpus", "mentioned_by_notes", "oa", "n_statements", "has_fulltext", "hop",
            "label", "chapter", "formal_status", "lean_name", "module", "core_or_frontier", "decl_type", "line", "repo",
            "aac_kind", "project", "parts", "lab", "verdict", "lean", "repo_url", "badges", "formalisation_status",
            "formalisations", "repos", "stars", "channel", "key_terms", "scope", "group_key", "prospect",
            "claim", "evidence", "problem", "published", "year", "track", "route", "work_type", "updated", "done_at", "lean_file", "outcome",
            "tier", "fringe_of", "fringe_reason", "first_seen", "has_lean"}
# the corpus fringe tier (principia/fringe.py, #260): the only extra keys a `fringe` record ships, and the only source that
# may carry the tier keys (scan() checks both)
FRINGE_EXTRA = frozenset({"tier", "fringe_of", "fringe_reason", "doi", "arxiv", "openalex", "cited_by_count", "has_lean"})
TIER_KEYS = frozenset({"tier", "fringe_of", "fringe_reason"})
REVIEW_OK = {"stacks", "aac", "sc"}  # signals.review is our own wording there; md's is the site's status text
NOTE_TITLE_MAX = 120
LEAD_MAX = 300  # a note's lead: its first one or two sentences, at most this long (user, 24 Dec); nothing more of the body
_SENTENCE_END = re.compile(r"(?<=[.!?])\s+")


def note_lead(body):
    """The first one or two sentences of a note body, whitespace collapsed, at most LEAD_MAX characters, cut at a sentence
    or word boundary, with an ellipsis when anything of the body is left out."""
    text = " ".join((body or "").split())
    if not text:
        return ""
    sentences = _SENTENCE_END.split(text)
    lead = sentences[0]
    if len(sentences) > 1 and len(lead) + 1 + len(sentences[1]) <= LEAD_MAX - 2:
        lead += " " + sentences[1]
    if len(lead) > LEAD_MAX - 2:
        head = lead[:LEAD_MAX - 1]
        lead = (head.rsplit(" ", 1)[0] if " " in head else lead[:LEAD_MAX - 2]).rstrip(" ,;:")
    return lead if len(lead) == len(text) else lead + " \u2026"
EMAIL = re.compile(r"[\w.+\-]+@[\w\-]+(?:\.[\w\-]+)*\.[A-Za-z]{2,}")
# work/ paths that tools/pubsync.sh keeps out of the public repo (fnmatch on the path under work/; keep in step).
# work/private/ is the default-closed home for new private material: pubsync, pubcheck and this export all refuse it.
WORK_PRIVATE = ("private/*", "data/*", "kg/raw/*", "*strategy*", "*memo*", "anton-platform-suggestions.md", "ultra-decision.md",
                "review-*", "critic-anton-bounds/src/*", "library/*/text*.txt", "corpus/stacks_cards.jsonl")


# Local-only sources that still ship thin stubs, so links to them resolve (#399): source -> (url pattern, licence note).
# rst: id + url only (its terms give no licence to republish); oeis: A-number + name + url (CC BY-SA, attributed in the manifest).
STUB_ONLY = ("parts", "missing", "rst", "oeis")
STUB_NOTES = {"rst": "stub: id and url only; rStation grants no licence to republish its papers",
              "oeis": "stub: A-number, name and url; OEIS is CC BY-SA 4.0, https://oeis.org"}
OEIS_ID = re.compile(r"A\d{6}\Z")


def stub_record(src, native, title="", cid=None, quality=0):
    """A text-free stub for a local-only source: no abstract, authors, date, links or text."""
    if src == "rst":
        rec = {"id": f"rst:{native}", "cid": cid or f"rst:{native}", "source": "rst", "kind": "work", "subkind": "paper",
               "trust": "ai-written", "status": "n/a", "title": f"rStation paper {native}",
               "url": f"https://rstation.ai/papers/{native}"}
    else:
        rec = {"id": f"oeis:{native}", "cid": cid or f"oeis:{native}", "source": "oeis", "kind": "statement", "subkind": "sequence",
               "trust": "curated", "status": "n/a", "title": title or f"OEIS {native}", "url": f"https://oeis.org/{native}"}
    rec.update(quality=quality or 0, stub=True, extra={"stub_note": STUB_NOTES[src]})
    return rec


SCHEMA_FILE = paths.ROOT / "docs" / "dataset" / "record.schema.json"
from principia.litkit.jsonschema_lite import _JTYPES, validate  # noqa: F401  (moved; same names)


def record_schema():
    return json.loads(SCHEMA_FILE.read_text(encoding="utf-8"))


def say(msg):
    print(msg, file=sys.stderr, flush=True)


# ---------------------------------------------------------------------- export
def work_public(rel):
    """True when work/<rel> is in the public repo (mirror of pubsync.sh's excludes; top-level patterns stay top-level)."""
    from fnmatch import fnmatchcase
    for pat in WORK_PRIVATE:
        if "/" in pat or not pat.startswith("*"):
            if fnmatchcase(rel, pat):
                return False
        elif "/" not in rel and fnmatchcase(rel, pat):
            return False
    return True


def _redact(s):
    return EMAIL.sub("[email]", s) if s and "@" in s else s


_PART_TARGET = re.compile(rf"principia:({curie.PART_ID})\Z")
_NOTE_TARGET = re.compile(rf"(?:principia|notes):({curie.NOTE_ID})\Z")


def public_target(dst, cidmap=None):
    """A link target of the index (a record id `notes:n-…`, or an external id in any spelling: `principia:lean-…`, `oa:W…`,
    `github:…`) -> its canonical CURIE, the one id outsiders join on: a record's own cid (`cidmap`: record id -> cid, else
    litsrc.base.cid_of), `principia:part:<harness id>`, the registry's spelling for everything else. A target no prefix of
    litkit/curie.py covers is returned as it is."""
    if cidmap and dst in cidmap:
        return cidmap[dst]
    m = _NOTE_TARGET.fullmatch(dst)
    if m:
        return "principia:note:" + m.group(1)
    m = _PART_TARGET.fullmatch(dst)
    if m:
        return "principia:part:" + m.group(1)
    c = curie.decode(dst)
    if c:
        return curie.encode(c)
    src, _, native = dst.partition(":")
    if native and src in _SOURCES:
        from principia.litsrc.base import cid_of
        return cid_of(src, native) or dst
    return dst


_SOURCES = frozenset(LICENCES) | {"corpus", "work", "notes", "atlas", "stacks"}
_LEGACY_PREFIX = {"openalex": "oa", "gh": "github"}  # the spellings the index keeps for external targets


def _resolve_parents(db):
    """Format 3 writes `parent` as the parent's cid; the index keeps the parent's record id (a format-2 value already is one)."""
    c2r = {}
    for rid, cid in db.execute("SELECT id, cid FROM records WHERE cid IS NOT NULL"):
        c2r.setdefault(cid, rid)
    rows = [(c2r[p], p) for (p,) in db.execute("SELECT DISTINCT parent FROM records WHERE parent IS NOT NULL") if p in c2r and c2r[p] != p]
    db.executemany("UPDATE records SET parent=? WHERE parent=? AND from_snapshot=1", rows)


def index_target(cid, cid2rid):
    """The inverse of public_target for the importer: a CURIE that names a record of the index -> that record's id; the
    external CURIEs -> the spelling the local build uses (`principia:part:lean-…` -> `principia:lean-…`, `openalex:` -> `oa:`,
    `gh:` -> `github:`), so a snapshot-seeded index links the way a locally built one does."""
    if cid in cid2rid:
        return cid2rid[cid]
    m = re.fullmatch(rf"principia:part:({curie.PART_ANY})", cid)
    if m:
        return "principia:" + m.group(1)
    m = re.fullmatch(rf"principia:note:({curie.NOTE_ID})", cid)
    if m:
        return "notes:" + m.group(1)
    pre, _, rest = cid.partition(":")
    return f"{_LEGACY_PREFIX[pre]}:{rest}" if pre in _LEGACY_PREFIX else cid


# CURIE prefixes of things the snapshot should hold as records: a target with one of them that is not a record is dangling
OWN_PREFIXES = frozenset({"rst", "oeis", "stacks", "atlas", "aac", "sc", "md", "pa", "ccc", "oam", "fm", "fc", "principia:note", "principia:file"})


def link_stats(edges, cids):
    """The manifest's `links` object from the exported edges (rel, target CURIE, src): per relation total, resolved (target is a
    record's cid), external (anything else outside our own namespaces), dangling (names one of our own records that is absent)."""
    out = {}
    for rel, dst, _ in edges:
        c = out.setdefault(rel, dict(total=0, resolved=0, external=0, dangling=0))
        c["total"] += 1
        pre = dst.split(":", 1)[0]
        pre2 = ":".join(dst.split(":", 2)[:2])
        c["resolved" if dst in cids else "dangling" if pre in OWN_PREFIXES or pre2 in OWN_PREFIXES else "external"] += 1
    return dict(sorted(out.items()))


# Local triage state (work/corpus/triage.json, never published) reaches records as signals.triage and, through it, as a
# red flag, a claim flag, tier D and a quality penalty. The public projection rebuilds all of those without it.
def strip_triage(sig: dict) -> dict:
    """signals without the triage key and label (the derived claim/tier/quality are redone by public_overrides)."""
    sig.pop("triage", None)
    if sig.get("red_flags"):
        sig["red_flags"] = [f for f in sig["red_flags"] if not str(f).startswith("triaged")]
    return sig


def _without_triage(row: sqlite3.Row) -> dict:
    """A record's own signals as they would be had it never been triaged."""
    sig = {k: v for k, v in json.loads(row["signals"] or "{}").items() if not k.startswith("grp_")}
    rec = {"kind": row["kind"], "source": row["source"], "title": row["title"], "text": row["text"],
           "trust": row["trust"], "extra": json.loads(row["extra"] or "{}")}
    if sig.pop("triage", None) and row["kind"] == "work":
        if "tier_build" in sig:
            sig["tier"] = sig.pop("tier_build")
        unified.work_credibility(rec, sig)  # the claim flag and tier from the record's own title and abstract
    sig["red_flags"] = unified.red_flags(rec, sig)
    return sig


def public_overrides(db: sqlite3.Connection, cols: set) -> dict:
    """{record id: (signals json, quality)} for every record triage touched, directly or through its same_as group."""
    touched = db.execute("SELECT * FROM records WHERE signals LIKE '%\"triage\":%'").fetchall()
    groups = {}
    for row in touched:
        if "grp" in cols and row["grp"] and row["kind"] == "work":
            groups[row["grp"]] = db.execute("SELECT * FROM records WHERE grp=? AND kind='work' ORDER BY id",
                                            (row["grp"],)).fetchall()
        else:
            groups[row["id"]] = [row]
    out = {}
    for rows in groups.values():
        mem = [(r["id"], r["kind"], r["trust"], r["source"], _without_triage(r)) for r in rows]
        if len(mem) > 1:
            done = unified.group_member_signals(mem)
        else:
            rid, kind, trust, _, sig = mem[0]
            done = [(rid, sig, unified.quality({"kind": kind, "trust": trust}, sig))]
        out.update({rid: (json.dumps(sig), q) for rid, sig, q in done})
    return out


_ALIASES: dict[str, dict[str, list[str]]] | None = None


def alias_ids(native: str) -> dict[str, list[str]]:
    """The other names of a corpus work from work/lit/id-aliases.tsv (a Zenodo concept or version DOI, its DOI on another
    repository, its arXiv id): {scheme: [values]}, so a search for any of them finds the one record (#594). Read once."""
    global _ALIASES
    if _ALIASES is None:
        from principia import id_aliases

        _ALIASES = {}
        for (scheme, value), keys in id_aliases.load().items():
            if scheme in ("doi", "arxiv") and len(keys) == 1:
                _ALIASES.setdefault(keys[0], {}).setdefault(scheme, []).append(value)
                m = re.fullmatch(r"10\.5281/zenodo\.(\d+)", value)
                if scheme == "doi" and m:
                    _ALIASES[keys[0]].setdefault("zenodo", []).append(m.group(1))
    return _ALIASES.get(native, {})


def with_aliases(ids: dict[str, list[str]], native: str) -> dict[str, list[str]]:
    """ids plus the aliases of `native`; each scheme's list sorted and duplicate-free, other schemes untouched."""
    out = dict(ids)
    for scheme, vals in alias_ids(native).items():
        cur = out.get(scheme) or []
        cur = [cur] if isinstance(cur, str) else list(cur)
        out[scheme] = sorted({*cur, *vals}, key=lambda v: (v not in cur, v))
    return out


def public_record(row, links, key_terms=None, cidmap=None):
    """A records row (sqlite3.Row or dict) -> the exported dict, or None when the record never ships. Link targets are
    CURIEs (public_target). Raises ValueError for a shipping record whose source has no licence or public-fields rule."""
    rec = _public_record(row, links, key_terms, cidmap)
    if rec is not None:
        public_rule(rec["source"])
    return rec


def _public_record(row, links, key_terms=None, cidmap=None):
    src, kind, rid = row["source"], row["kind"], row["id"]
    if src in ("rst", "oeis"):
        native = rid.split(":", 1)[1]
        if src == "oeis" and not OEIS_ID.match(native):
            return None
        rec = stub_record(src, native, _redact(row["title"] or "") if src == "oeis" else "", row["cid"] if "cid" in row.keys() else None, row["quality"])
        if src == "rst" and row["url"]:
            rec["url"] = row["url"]
        return rec
    if row["local_only"] and src not in ("stacks", "notes", "parts", "missing"):
        return None  # corpus statements from full text (and anything else marked local_only)
    if src == "corpus" and kind != "work":
        return None
    if src in ("notes", "oam", "work") and kind == "statement":
        return None  # statement children (principia/children.py, #523) are local only: they carry the text
    if src == "github" and EMAIL.search(rid):
        return None  # a repo file name that reads as an email address (id and url would carry it)
    if src == "work" and not work_public(rid.split(":", 1)[1]):
        return None
    extra = {k: v for k, v in json.loads(row["extra"] or "{}").items() if k in EXTRA_OK and v not in (None, "", [], {})}
    if src == "fringe":  # public since 20 Dec (#260): metadata, ids, tier, fringe_of/reason and the OpenAlex abstract only
        if kind != "work":
            return None
        extra = {k: v for k, v in extra.items() if k in FRINGE_EXTRA}
    else:
        extra = {k: v for k, v in extra.items() if k not in TIER_KEYS}
    if key_terms:
        extra["key_terms"] = key_terms
    if extra.get("key_terms"):  # no raw parity strings or other run-ons (31 Dec: 1,500-char o/e words)
        extra["key_terms"] = unified.clean_key_terms(extra["key_terms"])
    sig = strip_triage(json.loads(row["signals"] or "{}"))
    if "review" in sig and src not in REVIEW_OK:
        sig.pop("review")
    text = row["text"] or ""
    lead = note_lead(text) if src == "notes" and row["subkind"] == "note" else ""
    if src == "github":  # a repo paper's abstract from page 1, never the file (ghdocs.paper_meta)
        text = str(json.loads(row["extra"] or "{}").get("abstract") or "")
    if not _text_ok(src, kind, row["subkind"]):
        text = ""
    title = row["title"] or ""
    if src == "notes" and len(title) > NOTE_TITLE_MAX:
        title = title[:NOTE_TITLE_MAX - 3].rstrip() + "..."
    from principia.litsrc.base import cid_of
    cid = (row["cid"] if "cid" in row.keys() else None) or cid_of(src, rid.split(":", 1)[1])  # every record has a cid (31 Dec)
    rec = {"id": rid, "cid": cid, "source": src, "kind": kind, "subkind": row["subkind"], "trust": row["trust"],
           "status": row["status"], "title": _redact(title), "text": _redact(text), "url": row["url"], "date": row["date"],
           "authors": [a for a in json.loads(row["authors"] or "[]") if not EMAIL.search(str(a))],
           "tags": json.loads(row["tags"] or "[]"),
           "links": sorted({(rel, dst) for rel, dst in links if not (rel == "mentions" and dst.startswith("email:"))}),
           "ids": _ids_of(row, src), "signals": sig, "quality": row["quality"],
           "extra": extra, "parent": row["parent"] and ((cidmap or {}).get(row["parent"]) or row["parent"]),
           "lead": _redact(lead)}
    rec["links"] = [{"rel": r, "target": t} for r, t in sorted({(r, public_target(t, cidmap)) for r, t in rec["links"]})]
    if src in ("parts", "missing"):
        rec["stub"] = True  # every exported part is thin, whatever the local record holds (principia/partstubs.py)
    return {k: v for k, v in rec.items() if v not in (None, "", [], {})}


def _ids_of(row, src):
    ids = idents.exportable(json.loads(row["ids"] or "{}"))
    return with_aliases(ids, row["id"].split(":", 1)[1]) if src == "corpus" else ids


def _key_terms(row, cols):
    if "key_terms" in cols and row["key_terms"]:
        v = row["key_terms"]
        try:
            v = json.loads(v)
        except (TypeError, ValueError):
            pass
        return v if isinstance(v, list) else [x.strip() for x in str(v).split(",") if x.strip()]
    kt = json.loads(row["extra"] or "{}").get("key_terms")
    return kt or None


def iter_public(path=None):
    """Exported dicts of an index, in id order."""
    db = sqlite3.connect(f"file:{path or unified.db_path()}?mode=ro", uri=True)
    db.row_factory = sqlite3.Row
    try:
        links = {}
        for src, rel, dst in db.execute("SELECT src, rel, dst FROM links"):
            links.setdefault(src, []).append((rel, dst))
        cols = {r[1] for r in db.execute("PRAGMA table_info(records)")}
        cidmap = {r[0]: r[1] for r in db.execute("SELECT id, cid FROM records WHERE cid IS NOT NULL")} if "cid" in cols else {}
        have, want = set(), set()
        clean = public_overrides(db, cols)
        from principia import lean_attached
        lean = lean_attached.predicate()  # extra.has_lean: the work comes with Lean files (Zenodo, GitHub, arXiv; #558)
        for row in db.execute("SELECT * FROM records ORDER BY id"):
            if row["id"] in clean:
                sig, q = clean[row["id"]]
                row = {**dict(row), "signals": sig, "quality": q}
            rec = public_record(row, links.get(row["id"], ()), _key_terms(row, cols), cidmap)
            if rec:
                if rec.get("kind") == "work" and lean(rec):
                    rec["extra"] = {**rec.get("extra", {}), "has_lean": True}
                have.add(rec.get("cid") or rec["id"])
                want.update(l["target"] for l in rec.get("links") or [] if l["target"].startswith("oeis:"))
                yield rec
        for t in sorted(want - have):  # sequences named by a link but absent from the index (OEIS is unreachable from here)
            if OEIS_ID.match(t[5:]):
                yield stub_record("oeis", t[5:])
    finally:
        db.close()


def line_of(rec):
    return json.dumps(rec, sort_keys=True, ensure_ascii=False, separators=(",", ":")) + "\n"


def code_commit():
    """HEAD of the checkout that builds the snapshot ('' when unknown). Written to the manifest as code_commit and
    min_code (conservative: the building commit certainly reads its own snapshot); clients decide on the numbers
    format/unified_schema and use the commit only to say what to pull.
    PRINCIPIA_CODE_COMMIT overrides: we build in the private repo, whose hashes the public clones never see, so
    tools/publish_index.sh passes the public repo's main HEAD (push the pubsync first, then publish)."""
    env = flags.get("PRINCIPIA_CODE_COMMIT").strip()
    if env:
        return env
    try:
        r = subprocess.run(["git", "-C", str(paths.ROOT), "rev-parse", "HEAD"], capture_output=True, text=True,
                           timeout=5)
        return r.stdout.strip() if r.returncode == 0 else ""
    except (OSError, subprocess.SubprocessError):
        return ""


class Incompatible(ValueError):
    """The snapshot's data model differs from this code's. kind: 'newer' (code too old: git pull) or 'older'."""
    def __init__(self, kind, msg):
        super().__init__(msg)
        self.kind = kind


def _ver(v):
    try:
        return int(str(v))
    except ValueError:
        return None


def compat(man):
    """None when this code can import the manifest's snapshot, else an Incompatible. Checks format, then the unified
    schema (absent in very old manifests: accepted)."""
    for field, mine, what in (("format", FORMAT, "snapshot format"), ("unified_schema", unified.SCHEMA_VERSION, "index schema")):
        theirs = man.get(field)
        if theirs is None or str(theirs) == str(mine):
            continue
        a, b = _ver(theirs), _ver(mine)
        kind = "older" if a is not None and b is not None and a < b else "newer"  # unparseable: assume the future
        return Incompatible(kind, f"{what} {theirs} (this code reads {mine})")
    return None


def explain(inc, man=None, have=None):
    """The one clear line for an Incompatible. have: built_at of the snapshot already in the index, if any."""
    if inc.kind == "newer":
        from principia import update_check
        pub = update_check.is_public_checkout()
        n = update_check.commits_behind((man or {}).get("code_commit") or "main") if pub else None
        c = (man or {}).get("code_commit")
        detail = ", ".join(x for x in ((f"{n} commit{'s' * (n != 1)} behind" if n else ""),
                                       (f"needs {c[:10]}" if c else "")) if x)
        return (f"index: the index can't update until you `git pull`" + (f" in {paths.ROOT}" if pub else " (update this checkout)")  # noqa: F541
                + (f" ({detail})" if detail else "") + f" [{inc}]" + (f"; keeping the one from {have[:10]}" if have else ""))
    return (f"index: the public snapshot is older than this code expects [{inc}]; "
            + (f"keeping your index from {have[:10]}; the next nightly snapshot will replace it."
               if have else "using the repo's own files until the next nightly snapshot (or build locally: ./p lit index --build)."))


def verify_sha(blob, man):
    """Raise ValueError when the manifest's sha256 is not the blob's (no manifest or no sha256: nothing to check)."""
    sdb.verify_sha256(str(blob), man)


def manifest_path(blob):
    return Path(blob).with_name(MANIFEST)


def export(out, path=None, log=say):
    """Write the snapshot to `out` (+ the manifest next to it). Deterministic; refuses a file scan() rejects."""
    t0 = time.time()
    out = Path(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    counts, n, invalid = {}, 0, []
    edges, rids = [], set()  # the exported graph (targets are cids), for the dangling count in the manifest
    from principia import works as _works
    mem = _works.membership()
    wrecs = {}  # exported records that belong to a work, for the works table
    sch = record_schema()
    tmp = out.with_name(out.name + ".tmp")
    with open(tmp, "wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=9) as gz:
            for rec in iter_public(path):
                errs = validate(rec, sch)
                if errs:
                    invalid.append(f"{rec.get('id')}: {errs[0]}")
                gz.write(line_of(rec).encode())
                rids.add(rec.get("cid") or rec["id"])
                if mem.work_of(rec["id"]):
                    wrecs[rec["id"]] = rec
                edges += [(l["rel"], l["target"], rec["id"]) for l in rec.get("links") or []]
                key = f"{rec['kind']}/{rec['subkind']}"
                counts.setdefault(rec["source"], {}).setdefault(key, 0)
                counts[rec["source"]][key] += 1
                n += 1
    if invalid:
        os.remove(tmp)
        raise ValueError(f"export refused: {len(invalid)} records fail {SCHEMA_FILE.name} (docs/DATASET.md), "
                         f"e.g. {invalid[:3]}")
    problems = scan(tmp)
    if problems:
        os.remove(tmp)
        raise ValueError(f"export refused: {len(problems)} policy violations, e.g. {problems[:3]}")
    from principia import unified_tables
    tables = unified_tables.export_tables(out, wrecs)  # raises (nothing replaced yet) when a row fails its schema
    bad_t = [f"{n}: {p}" for n, t in tables.items() for p in scan_table(out.with_name(t["file"]))]
    if bad_t:
        os.remove(tmp)
        raise ValueError(f"export refused: {len(bad_t)} policy violations in the works/concepts tables, e.g. {bad_t[:3]}")
    os.replace(tmp, out)
    commit = code_commit()
    graph = link_stats(edges, rids)
    man = {"format": FORMAT, "unified_schema": unified.SCHEMA_VERSION, "code_commit": commit, "min_code": commit,
           "version": flags.get("PRINCIPIA_INDEX_VERSION").strip() or index_release.next_version(FORMAT, [])[0],
           "release": flags.get("PRINCIPIA_INDEX_RELEASE").strip(), "code_clean": index_release.code_clean(),
           "source_commit": index_release.head(),
           "built_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "file": out.name, "records": n,
           "bytes": out.stat().st_size, "sha256": sha256_file(out),
           "sources": {s: {"records": sum(c.values()), "by_kind": dict(sorted(c.items())), **LICENCES[s]}
                       for s, c in sorted(counts.items())},
           "links": graph, "prefixes": curie.prefix_table(),
           "tables": {n: {**t, "url": BASE_URL + t["file"]} for n, t in sorted(tables.items())},
           "policy": "metadata for every source; text only for " + ", ".join(sorted(TEXT_OK)) +
                     "; notes ship a lead of at most 300 characters; never: full text, extracted statements, Stacks statement "
                     "text, note bodies beyond the lead, emails",
           "url": BASE_URL + BLOB}
    stale = unified.stale_sources(path or unified.db_path())
    if stale:  # sources that failed or shrank: the snapshot carries their last good rows, marked here
        man["stale"] = stale
    tmpm = manifest_path(out).with_name(MANIFEST + ".tmp")
    tmpm.write_text(json.dumps(man, indent=1, sort_keys=True) + "\n")
    os.replace(tmpm, manifest_path(out))
    log(f"export: {n} records, {man['bytes'] / 1e6:.1f} MB gz, sha256 {man['sha256'][:12]}, {time.time() - t0:.1f}s -> {out}")
    return man



def _keys_named(obj, names):
    """True when a dict anywhere inside obj has a key in names."""
    if isinstance(obj, dict):
        return any(k in names for k in obj) or any(_keys_named(v, names) for v in obj.values())
    if isinstance(obj, list):
        return any(_keys_named(v, names) for v in obj)
    return False

def scan_table(path):
    """Policy check of a works / concepts sidecar -> problems: no emails, no body/chunk/statement keys, only public member ids."""
    bad = []
    with gzip.open(path, "rt", encoding="utf-8") as f:
        for i, line in enumerate(f, 1):
            r = json.loads(line)
            if EMAIL.search(line):
                bad.append(f"line {i} {r.get('id')}: email-like string")
            if _keys_named(r, ("body", "chunks", "statements", "text")):
                bad.append(f"line {i} {r.get('id')}: body/text field")
            for m in r.get("members") or []:
                if m["id"].startswith("work:") and not work_public(m["id"].split(":", 1)[1]):
                    bad.append(f"line {i} {r.get('id')}: non-public member {m['id']}")
    return bad


def scan(path):
    """Policy check of a snapshot file -> ['line N id: problem', ...] (empty when clean)."""
    bad = []
    with gzip.open(path, "rt", encoding="utf-8") as f:
        for i, line in enumerate(f, 1):
            r = json.loads(line)
            rid, src = r.get("id", "?"), r.get("source")
            where = f"line {i} {rid}"
            extra_keys = set(r) - set(RECORD_KEYS)
            if extra_keys:
                bad.append(f"{where}: unexpected fields {sorted(extra_keys)}")
            if src not in LICENCES or src not in PUBLIC_FIELDS:
                bad.append(f"{where}: source {src!r} has no LICENCES entry or PUBLIC_FIELDS rule")
            elif set(r) - PUBLIC_FIELDS[src] - extra_keys:
                bad.append(f"{where}: fields outside {src}'s public-fields rule {sorted(set(r) - PUBLIC_FIELDS[src] - extra_keys)}")
            if EMAIL.search(line):
                bad.append(f"{where}: email-like string")
            if "email" in (r.get("ids") or {}):
                bad.append(f"{where}: email id")
            if r.get("text") and not _text_ok(src, r.get("kind"), r.get("subkind")):
                bad.append(f"{where}: text from a metadata-only source")
            if (src == "corpus" and (r.get("kind") != "work" or "#" in rid)) or (
                    src in ("notes", "oam", "work") and r.get("kind") == "statement"):
                bad.append(f"{where}: extracted statement")
            ex = r.get("extra") or {}
            if src == "fringe":
                if r.get("kind") != "work" or ex.get("tier") != "fringe" or set(ex) - FRINGE_EXTRA:
                    bad.append(f"{where}: fringe record outside its whitelist (work, extra.tier=fringe, {sorted(FRINGE_EXTRA)})")
            elif set(ex) & TIER_KEYS:
                bad.append(f"{where}: tier keys on a non-fringe record")
            if "lead" in r and (src != "notes" or r.get("subkind") != "note"):
                bad.append(f"{where}: a lead on a record that is not a note")
            if len(r.get("lead") or "") > LEAD_MAX:
                bad.append(f"{where}: note lead longer than {LEAD_MAX}")
            if src == "notes" and r.get("text"):
                bad.append(f"{where}: note body text (only a lead may ship)")
            if src == "notes" and len(r.get("title") or "") > NOTE_TITLE_MAX:
                bad.append(f"{where}: note title longer than {NOTE_TITLE_MAX}")
            bk = set(r.get("extra") or {}) - EXTRA_OK
            if bk:
                bad.append(f"{where}: extra keys not whitelisted {sorted(bk)}")
            if src == "work" and not work_public(rid.split(":", 1)[1]):
                bad.append(f"{where}: private work file")
            if src in ("rst", "oeis") and set(r) & {"authors", "date", "links", "tags", "signals", "ids", "parent"}:
                bad.append(f"{where}: {src} stub carries more than id, title and url")
            if src in STUB_ONLY and (r.get("stub") is not True or r.get("text")):
                bad.append(f"{where}: {src} record is not a text-free stub")
            sig = r.get("signals") or {}
            if "triage" in sig or any(str(f).startswith("triaged") for f in sig.get("red_flags") or []):
                bad.append(f"{where}: local triage state")
            if _keys_named(r, ("body", "chunks", "statements")):  # as keys, not as words (a key term can be "chunks")
                bad.append(f"{where}: body/chunk/statement field")
    return bad


# ---------------------------------------------------------------------- import
def _has_col(db, col):
    return col in {r[1] for r in db.execute("PRAGMA table_info(records)")}


def ensure_column(db):
    if not _has_col(db, "from_snapshot"):
        db.execute("ALTER TABLE records ADD COLUMN from_snapshot INT DEFAULT 0")
    db.execute("CREATE INDEX IF NOT EXISTS rec_snap ON records(from_snapshot)")  # counted on every CLI call


def _work_file(rid):
    """This checkout's own copy of a work record's file (the snapshot ships only the path), or None."""
    p = unified.work_root() / rid.split(":", 1)[1]
    return p if p.is_file() else None


def _drop_wal(p):
    for suf in ("-wal", "-shm"):
        try:
            os.remove(str(p) + suf)
        except OSError:
            pass


def _prepare(path):
    """A scratch copy of the index next to it (empty when there is none yet) for an all-or-nothing import."""
    tmp = Path(str(path) + ".importing")
    _drop_wal(tmp)
    if tmp.exists():
        tmp.unlink()
    if path.is_file():
        try:
            c = sqlite3.connect(str(path))
            c.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            c.close()
        except sqlite3.Error:
            pass
        shutil.copyfile(path, tmp)
    return tmp


def import_snapshot(blob, path=None, manifest=None, log=say, parts=True):
    """Insert a snapshot's records into the unified index (ids the index already has from local data are skipped;
    earlier snapshot records are replaced). parts: build the partitioned v2 tables too (an index that already
    has them keeps them either way); ~+70 s and +10% disk on the full snapshot, so the automatic paths pass False.
    -> dict(records, skipped, seconds)."""
    import fcntl
    t0 = time.time()
    inc = compat(manifest) if manifest else None
    if inc:
        inc.manifest = manifest
        raise inc
    if manifest and manifest.get("sha256") and sha256_file(blob) != manifest["sha256"]:
        raise ValueError("snapshot sha256 does not match its manifest")
    from principia import unified_parts
    path = Path(path or unified.db_path())
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(str(path) + ".lock", "a") as lf:
        fcntl.flock(lf, fcntl.LOCK_EX)
        tmp = _prepare(path)  # all work happens on a copy; the old index stays until the copy is complete
        b = unified.Builder(tmp, log)
        try:
            db = b.db
            ensure_column(db)
            b.delete_where("from_snapshot=1", ())
            if parts and not b.parts and not db.execute("SELECT 1 FROM records LIMIT 1").fetchone():
                # a clone with no local records yet: build the partitioned (v2) tables as we import, so it scores like the
                # source index. With local records already in a plain index they would be invisible to v2: stay plain.
                unified_parts.schema(db)
                b.parts = True
            have = {r[0] for r in db.execute("SELECT id FROM records")}
            pending_links = []  # (src, rel, target CURIE): resolved to record ids once every record is in
            n = skipped = 0
            fold = unified.fold
            for r in read_records(blob):
                if r["id"] in have:
                    skipped += 1
                    continue
                have.add(r["id"])
                ex = r.get("extra") or {}
                if r.get("stub"):
                    ex = dict(ex, stub=True)
                text = r.get("text") or ""
                body = _work_file(r["id"]) if r["source"] == "work" else None
                if body:  # snippet text from the local file; the file itself goes to body chunks, not fts (see below)
                    text = body.read_text(encoding="utf-8", errors="replace")[:unified.STORE_MAX]
                kt = " ".join(map(str, ex.get("key_terms") or []))
                date = r.get("date")
                yr = sdb.year_of(date)
                cur = db.execute(
                    "INSERT INTO records(id,source,kind,subkind,trust,status,title,text,url,date,year,authors,tags,ids,signals,"
                    "quality,local_only,extra,parent,grp,from_snapshot,cid) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,0,?,?,?,1,?)",
                    (r["id"], r["source"], r["kind"], r.get("subkind"), r.get("trust"), r.get("status", "n/a"),
                     r.get("title", ""), text[:unified.STORE_MAX], r.get("url"), date, yr, json.dumps(r.get("authors") or []),
                     json.dumps(r.get("tags") or []), json.dumps(r["ids"]) if r.get("ids") else None,
                     json.dumps(r["signals"]) if r.get("signals") else None, r.get("quality"), json.dumps(ex),
                     r.get("parent"), r["id"], r.get("cid")))
                if r.get("cid"):
                    db.executemany("INSERT OR IGNORE INTO xref VALUES(?,?,?)", unified.xref_rows(r["cid"], r.get("ids")))
                # FTS5's bm25 normalises by the whole row's length, and most snapshot rows are short (metadata only):
                # a memo's full text in fts would bury its title match, so a work file is searched through body chunks
                if not r.get("stub"):  # stubs are in no search table (unified.Builder.insert)
                    db.execute("INSERT INTO fts(rowid,title,text,statements,tags) VALUES(?,?,?,?,?)",
                               (cur.lastrowid, fold(r.get("title", "")), fold("" if body else (text + " " + kt).strip()), "",
                                fold(" ".join(map(str, r.get("tags") or [])))))
                    if b.parts:
                        ft = fold("" if body else (text + " " + kt).strip())
                        unified_parts.add(db, cur.lastrowid, r, fold(r.get("title", "")), ft, "",
                                          fold(" ".join(map(str, r.get("tags") or []))), "", ft)
                if body and b.add_body(r["id"], str(body)) is not None:
                    db.execute("UPDATE records SET has_body=1 WHERE rowid=?", (cur.lastrowid,))
                pending_links += sdb.link_rows(r)
                rows = sdb.id_rows(r)
                if rows:
                    db.executemany("INSERT INTO idmap VALUES(?,?,?)", rows)
                n += 1
            if pending_links:
                cid2rid: dict[str, str] = {}
                for rid, cid in db.execute("SELECT id, cid FROM records WHERE cid IS NOT NULL"):
                    cid2rid.setdefault(cid, rid)
                db.executemany("INSERT INTO links VALUES(?,?,?)", [(a, b, unified.norm_target(index_target(c, cid2rid))) for a, b, c in pending_links])
            _resolve_parents(db)
            meta = {"snapshot_built_at": (manifest or {}).get("built_at") or "unknown", "snapshot_records": str(n),
                    "snapshot_sha256": (manifest or {}).get("sha256") or sha256_file(blob),
                    "snapshot_imported_at": time.strftime("%Y-%m-%d %H:%M:%S")}
            db.executemany("INSERT OR REPLACE INTO meta VALUES(?,?)", list(meta.items()))
            db.commit()
            b.regroup()
            db.execute("INSERT INTO fts(fts) VALUES('optimize')")
            if b.parts:
                unified_parts.optimize(db)
            b.close()
            os.replace(tmp, path)
            _drop_wal(path)
        except BaseException:
            try:
                b.db.close()
            except sqlite3.Error:
                pass
            _drop_wal(tmp)
            if os.path.exists(tmp):
                os.remove(tmp)
            raise
    out = dict(records=n, skipped=skipped, seconds=round(time.time() - t0, 1), path=str(path), **meta)
    log(f"import: {n} snapshot records (built {meta['snapshot_built_at']})" +
        (f", {skipped} already local" if skipped else "") + f", {out['seconds']}s -> {path}")
    return out


def info(path=None):
    """{built_at, records, imported_at} of the snapshot in an index, or None (no snapshot / no index)."""
    p = Path(path or unified.db_path())
    if not p.is_file():
        return None
    try:
        db = sqlite3.connect(f"file:{p}?mode=ro", uri=True)
        try:
            m = dict(db.execute("SELECT k, v FROM meta WHERE k LIKE 'snapshot_%'").fetchall())
            if not m.get("snapshot_built_at"):
                return None
            live = db.execute("SELECT count(*) FROM records WHERE from_snapshot=1").fetchone()[0] \
                if _has_col(db, "from_snapshot") else 0
        finally:
            db.close()
    except sqlite3.Error:
        return None
    return {"built_at": m["snapshot_built_at"], "records": live, "imported_at": m.get("snapshot_imported_at")}


def info_line(path=None):
    s = info(path)
    if not s:
        return ""
    return (f"index: public snapshot built {s['built_at'][:10]}, {s['records']} records from it "
            f"(./p lit index --build adds your local data)")


# ---------------------------------------------------------------------- download
def cache_dir():
    e = flags.get("PRINCIPIA_SNAPSHOT_DIR")
    if e:
        return Path(e)
    return Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "principia" / "snapshot"


def base_url():
    return flags.get("PRINCIPIA_SNAPSHOT_URL") or BASE_URL


def disabled():
    return flags.get("PRINCIPIA_NO_SNAPSHOT")


def _get(url, dest=None, timeout=30):
    """GET url -> bytes, or streamed into dest (atomic: a temp file in the same directory, then rename)."""
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with net.urlopen(req, timeout=timeout) as r:
        if dest is None:
            return r.read()
        dest = Path(dest)
        dest.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp = tempfile.mkstemp(dir=dest.parent, prefix=dest.name + ".")
        try:
            with os.fdopen(fd, "wb") as f:
                shutil.copyfileobj(r, f, 1 << 20)
            return tmp
        except BaseException:
            os.remove(tmp)
            raise


def fetch_manifest(base=None):
    base = base or base_url()
    return json.loads(_get(base.rstrip("/") + "/" + MANIFEST))


def fetch(base=None, manifest=None):
    """Download the release snapshot into cache_dir() -> (blob path, manifest). Raises on any failure, including a
    sha256 that does not match the manifest (the partial file is removed; the old cached copy stays)."""
    base = base or base_url()
    man = manifest or fetch_manifest(base)
    inc = compat(man)
    if inc:
        inc.manifest = man
        raise inc
    dest = cache_dir() / BLOB
    tmp = _get(base.rstrip("/") + "/" + BLOB, dest, timeout=120)
    if sha256_file(tmp) != man.get("sha256"):
        os.remove(tmp)
        raise ValueError("downloaded snapshot sha256 does not match the manifest")
    os.replace(tmp, dest)
    (cache_dir() / MANIFEST).write_text(json.dumps(man, indent=1, sort_keys=True) + "\n")
    return dest, man


def load_source(src):
    """FILE or URL (of the blob or of its directory) -> (blob path, manifest or None)."""
    if src.startswith(("http://", "https://")):
        base = src.rsplit("/", 1)[0] + "/" if src.endswith(".gz") else src
        return fetch(base)
    p = Path(src)
    mp = manifest_path(p)
    return p, (json.loads(mp.read_text()) if mp.is_file() else None)


_STATE = {}


def seeded_stale(p):
    """True for an index that came purely from a snapshot but has an older schema than this code (after a `git pull`
    that changed the data model): safe to replace by a fresh import. Never true for an index with local records."""
    s = info(p)
    if not s:
        return False
    try:
        db = sqlite3.connect(f"file:{p}?mode=ro", uri=True)
        try:
            v = db.execute("SELECT v FROM meta WHERE k='schema'").fetchone()
            local = db.execute("SELECT count(*) FROM records WHERE from_snapshot=0").fetchone()[0] if _has_col(db, "from_snapshot") else 1
        finally:
            db.close()
    except sqlite3.Error:
        return False
    return bool(v and v[0] != unified.SCHEMA_VERSION and not local)


HINT = ("index: plain (v1) scoring; for the v2 scoring of the main index run `./p lit index --import-public` "
        "(~2 min, +10% disk).")


def _why_unusable(p):
    """Short reason a local index file is not usable: old schema, or no records (an interrupted build)."""
    try:
        db = sqlite3.connect(f"file:{p}?mode=ro", uri=True)
        try:
            v = db.execute("SELECT v FROM meta WHERE k='schema'").fetchone()
        finally:
            db.close()
    except sqlite3.Error:
        v = None
    if v and v[0] != unified.SCHEMA_VERSION:
        return f"from older code (index schema {v[0]}, this code needs {unified.SCHEMA_VERSION})"
    return "incomplete (no records; an interrupted build?)"


def ensure(log=say):
    """First use: import the public snapshot when there is no local index file. True when the unified index is usable."""
    p = unified.db_path()
    if unified.available(p):
        maybe_refresh(p, log)
        return True
    if disabled() or "tried" in _STATE:
        return False
    if p.exists() and not seeded_stale(p):  # an old-schema or half-built local build is the local build's business
        if "stale_said" not in _STATE:  # ...but say so once, or searches quietly lose the index
            _STATE["stale_said"] = True
            log(f"index: {p} is {_why_unusable(p)}; searching without it until you run `./p lit index --build` "
                f"(rebuilds it, a few minutes)")
        return False
    _STATE["tried"] = True
    try:
        man = fetch_manifest()
        inc = compat(man)
        if inc:  # say so before announcing a download that will not happen
            inc.manifest = man
            raise inc
        log("index: no local index yet: downloading the public snapshot (one time; --no-snapshot to skip)..."
            if not p.exists() else "index: the code's data model changed since your snapshot was imported: re-importing...")
        first = not p.exists()
        blob, man = fetch(manifest=man)
        import_snapshot(blob, p, man, log, parts=False)
        if first:
            log(HINT)
        return unified.available(p)
    except Incompatible as e:
        from principia import update_check
        update_check.report_incompatible(e, log)
        return False
    except Exception as e:  # noqa: BLE001  any failure -> the repo's own files
        log(f"index: public snapshot unavailable ({type(e).__name__}: {str(e)[:120]}); searching the repo's own files "
            f"(work/corpus/index_public.jsonl, aac cards, result cards)")
        return False


def maybe_refresh(path=None, log=say):
    """A snapshot-seeded index: re-import when the release has a newer snapshot. Uses the shared once-a-day check
    (update_check.daily); a snapshot this code cannot read is not imported and the old index stays."""
    from principia import update_check
    if disabled() or "refresh" in _STATE:
        return False
    _STATE["refresh"] = True
    s = info(path)
    if not s:
        return False  # built locally: never touched automatically
    try:
        r = update_check.daily()
        if not r or not r["manifest"]:
            return False
        man = r["manifest"]
        if r["incompatible"]:
            update_check.report_incompatible(r["incompatible"], log, s["built_at"])
            return False
        if man.get("built_at", "") <= s["built_at"]:
            return False
        log(f"index: newer public snapshot ({man['built_at'][:10]}): importing...")
        blob, man = fetch(manifest=man)
        import_snapshot(blob, path, man, log, parts=False)
        return True
    except Incompatible as e:
        update_check.report_incompatible(e, log, s["built_at"])
        return False
    except Exception as e:  # noqa: BLE001
        log(f"index: snapshot refresh skipped ({type(e).__name__}); using the one from {s['built_at'][:10]}")
        return False


# ---------------------------------------------------------------------- CLI (from `./p lit index`)
FLAGS = ("--export-public", "--import-public", "--export-hf", "--export-web")


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(prog="principia lit index", description="public snapshot of the unified index (#282)")
    ap.add_argument("--export-public", metavar="OUT.jsonl.gz", help="write the public snapshot + its manifest")
    ap.add_argument("--import-public", nargs="?", const="", metavar="FILE|URL",
                    help="import a snapshot (default: the latest release asset; what is in it: docs/DATASET.md)")
    ap.add_argument("--export-hf", metavar="OUTDIR", help="write a Hugging Face dataset folder (card, per-source configs, "
                    "croissant.json); local only, nothing is uploaded (docs/DATASET.md)")
    ap.add_argument("--export-web", metavar="OUTDIR", help="write the search page's range-readable SQLite + bootstrap.json "
                    "(principia/webindex.py, docs/LIT-SEARCH.md); local only")
    ap.add_argument("--from-snapshot", metavar="FILE", help="with --export-hf / --export-web: read this snapshot instead of "
                    "the local index")
    ap.add_argument("--no-snapshot", action="store_true", help="never download or import a snapshot")
    ap.add_argument("--json", action="store_true")
    a, _ = ap.parse_known_args(argv)
    if a.export_hf:
        from principia import unified_hf
        res = unified_hf.export_hf(a.export_hf, a.from_snapshot)
        print(json.dumps(res) if a.json else "\n".join(f"  {s:10s} {n:6d}" for s, n in res.items()))
        return 0
    if a.export_web:
        from principia import webindex
        with tempfile.TemporaryDirectory() as d:
            src = a.from_snapshot
            if not src:
                src = str(Path(d) / BLOB)
                export(src)
            boot = webindex.build(src, a.export_web)
        if a.json:
            print(json.dumps(boot, ensure_ascii=False))
        return 0
    if a.export_public:
        res = export(a.export_public)
        m = res
    else:
        try:
            blob, man = load_source(a.import_public) if a.import_public else fetch()
            res = import_snapshot(blob, None, man)
        except Incompatible as e:
            print(explain(e, getattr(e, "manifest", None)), file=sys.stderr)
            return 1
        m = man or {}
    if a.json:
        print(json.dumps(res, ensure_ascii=False))
    elif m.get("sources"):
        for s, v in m["sources"].items():
            print(f"  {s:10s} {v['records']:6d}  " + ", ".join(f"{k} {n}" for k, n in v["by_kind"].items()))
    return 0


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main(sys.argv[1:]))

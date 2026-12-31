"""The Source interface: one class per `./p lit` source, results instead of exceptions.

Every source has metadata (class attributes, rendered by `./p lit sources --md`), a docstring of quirks, and four
methods it may override:

  search(q, n, opts, refresh) -> SourceResult   never raises; hits in .items, failure in code/reason/fix, .elapsed set
  sync()                      -> SyncResult     refresh local data (local/cache sources); live sources: nothing to do
  status()                    -> Status         available | stale | missing, with reason and fix (no network)
  records()                   -> iter[dict]     unified index records (work/lit-design/RECORDS.md core fields)

Family mixins (LiveApi, CloneGrep, CardFile, CachedIndex) set the defaults for each kind of source. The actual fetching
and parsing still lives in principia/lit.py (the `src_*` functions in lit.SOURCES, which tests monkeypatch);
Source.fetch_hits() is the one place that calls it, so a class can override it to move its implementation here.
"""
import dataclasses
import inspect
import sys
import time
from urllib.parse import quote

from principia.lit_cover import SourceResult  # noqa: F401  (re-exported: the one per-source result record)

# the allowed values of Source.kind and Source.in_all (tests/test_litsrc.py checks every source against them)
KINDS = ("live", "local", "cache")
IN_ALL = ("default", "keyed", "if-synced", "always", "no")
RESULT_HOOKS = []  # f(source, q, opts, result): called after every search (seen.jsonl, #257); a hook never fails a search
_HOOK_WARNED = set()  # (hook, error type) already reported on stderr in this process


def _lit():
    from principia import lit
    return lit


@dataclasses.dataclass
class SyncResult:
    source: str
    ok: bool
    message: str = ""
    seconds: float = 0.0
    skipped: bool = False  # nothing to sync (live sources)


@dataclasses.dataclass
class Status:
    source: str
    state: str            # available | stale | missing
    reason: str = ""
    fix: str = ""
    code: str = None      # the lit.REASONS / coverage code when not available
    age_days: float = None
    ttl_days: float = None

    def available(self):
        return self.state != "missing"


CORE = ("id", "cid", "source", "kind", "subkind", "trust", "status", "title", "text", "url", "alt_urls", "date", "updated",
        "authors", "tags", "links", "local_only", "provenance", "extra")


def cid_of(source, native_id):
    """The record's own canonical id (a CURIE, litkit.curie) from its source and native id, or None when the native id is not
    one the registry knows. Pure and stable: a record's cid never depends on the other records. A paper's numbered
    statement keeps its paper's id plus `#label`; Lean declarations name their package (`lean:stacks-axiom:...`)."""
    from principia.litkit import curie
    n = str(native_id)
    if source == "corpus":
        head, _, frag = n.partition("#")
        pre, _, rest = head.partition(":")
        scheme = {"doi": "doi", "ax": "arxiv", "hal": "hal", "oa": "openalex", "hexagon": "hexagon"}.get(pre)
        c = (f"{scheme}:{rest}" if scheme else f"openalex:{head}") + (f"#{frag}" if frag else "")
        if not (rest if scheme else head) or curie.decode(c) is None:  # bib:/title:/web: keys, an empty hal: (#B 31 Dec)
            c = f"principia:corpus:{n}"
    elif source == "notes":
        c = f"principia:note:{n}"
    elif source == "work":
        c = f"principia:file:{n}"
    elif source == "fringe":
        c = f"openalex:{n}"  # the fringe store is keyed by OpenAlex W id (principia/fringe.py)
    elif source == "missing":
        c = n  # the native id is the stub's own CURIE (doi:/arxiv:/openalex:W...)
    elif source == "parts":
        c = f"principia:part:{n}"
    elif source == "fm":
        c = "fm:" + n.split("/")[0].split(":")[0]
    elif source == "oam":
        c = "oam:" + n.removeprefix("preprints/")
    elif source == "stacks":
        c = "lean:stacks-axiom:" + n[5:] if n.startswith("lean:") else f"stacks:{n}"
    elif source == "fc":
        rel, _, name = n.partition(":")
        c = f"lean:fc:{rel.removesuffix('.lean')}#{name}" if name else None
    elif source == "reservoir":
        c = f"gh:{n}"
        if curie.decode(c) is None:  # a Reservoir package name with spaces ("Seasawher/Lean Book") is no GitHub repo name
            owner, _, name = n.partition("/")
            c = f"url:https://reservoir.lean-lang.org/@{owner}/{quote(name)}"
    elif source == "github" and n.count("/") >= 2:
        # a file of a repo (owner/repo/path): gh: names the repo, so every file would share it (#591: one repo's README and
        # two PDFs were three cards with one permalink). The file's own CURIE is its blob URL, the same address the record shows.
        owner, repo, path = n.split("/", 2)
        c = f"url:https://github.com/{owner}/{repo}/blob/HEAD/{quote(path)}"
    else:
        c = f"{source}:{n}"
    d = curie.decode(c) if c else None
    return curie.encode(d) if d else None


def record(source, native_id, kind, subkind, *, trust="", status="n/a", title="", text="", url=None, alt_urls=None,
           date=None, updated=None, authors=(), tags=(), links=(), local_only=False, provenance=None, extra=None):
    """One unified-index record (RECORDS.md core fields; every key always present)."""
    return {"id": f"{source}:{native_id}", "cid": cid_of(source, native_id), "source": source, "kind": kind, "subkind": subkind, "trust": trust,
            "status": status, "title": title or "", "text": text or "", "url": url, "alt_urls": dict(alt_urls or {}),
            "date": date, "updated": updated, "authors": list(authors or ()), "tags": list(tags or ()),
            "links": [{"rel": r, "target": t} for r, t in links], "local_only": bool(local_only),
            "provenance": dict(provenance or {}), "extra": dict(extra or {})}


class Source:
    """Base class. The docstring of each subclass is its list of quirks (shown in the generated docs table)."""

    name = ""
    family = "live-api"
    kind = "live"            # live (network at query time) | local (files on disk) | cache (downloaded index, refreshed)
    holds = ""               # one line: what it holds
    record_kinds = ()        # "kind/subkind" per RECORDS.md
    trust = ""               # RECORDS.md trust axis (free text where it is mixed)
    key = None               # lit.KEYS name when an API key is needed
    host = None              # lit.PACE key (per-host pacing)
    ttl_days = 7
    licence = ""
    local_only = False       # never exported or pushed
    in_all = "default"       # default | keyed | if-synced | always | no
    can_sync = False
    # disk footprint of a sync (MB; measured, see docs/LIT-SEARCH.md): worst case during the sync incl. temp data, what stays,
    # what is downloaded. big=None derives from them (lit_cover.BIG_MB); True/False forces it.
    peak_mb = 0
    resident_mb = 0
    net_mb = 0
    big = None

    def is_big(self):
        from principia import lit_cover
        if self.big is not None:
            return bool(self.big)
        return max(self.peak_mb, self.net_mb) >= lit_cover.BIG_MB

    # ------------------------------------------------------------------ metadata helpers
    @classmethod
    def quirks(cls):
        return inspect.cleandoc(cls.__doc__ or "")

    @property
    def pace(self):
        return _lit().PACE.get(self.host) if self.host else None

    def meta(self):
        return {"name": self.name, "family": self.family, "kind": self.kind, "holds": self.holds,
                "record_kinds": list(self.record_kinds), "trust": self.trust, "key": self.key, "host": self.host,
                "pace": self.pace, "ttl_days": self.ttl_days, "licence": self.licence, "local_only": self.local_only,
                "in_all": self.in_all, "sync": self.can_sync, "peak_mb": self.peak_mb,
                "resident_mb": self.resident_mb, "net_mb": self.net_mb, "big": self.is_big(), "quirks": self.quirks()}

    # ------------------------------------------------------------------ search
    def fetch_hits(self, q, n, opts, refresh):
        """The raw call (may raise). Default: lit.search(), i.e. the src_* function with key check and cache."""
        return _lit().search(self.name, q, n, opts, refresh)

    def _replayed(self, q, n):
        """PRINCIPIA_LIT_REPLAY: a live source answers from the recorded file (raises Unavailable when it has no row)."""
        from principia.litsrc import replay
        path = replay.replay_path()
        if not path or self.kind != "live":
            return None
        hits = replay.lookup(path, self.name, q, n)
        if hits is None:
            raise _lit().Unavailable(f"{self.name}: not in the replay file", code="not-cached", text="not in the replay file")
        return hits

    def _recorded(self, q, hits):
        from principia.litsrc import replay
        path = replay.record_path()
        if path and self.kind == "live":
            replay.record(path, self.name, q, hits)

    def search(self, q, n=8, opts=None, refresh=False):
        """-> SourceResult (never raises). items = hit dicts; on failure code/reason/fix and exc (not serialised)."""
        lit = _lit()
        t0 = time.monotonic()
        try:
            hits = self._replayed(q, n)
            if hits is None:
                hits = self.fetch_hits(q, n, opts or {}, refresh)
                self._recorded(q, hits)
            r = SourceResult(self.name, len(hits), items=hits)
        except Exception as e:  # noqa: BLE001  one source must never sink the caller
            code, text = lit.classify(self.name, e)
            from principia import lit_cover
            r = SourceResult(self.name, None, code, text, lit_cover.fix_for(self.name, code), exc=e)
        r.elapsed = round(time.monotonic() - t0, 3)
        for hook in RESULT_HOOKS:
            try:
                hook(self, q, opts or {}, r)
            except Exception as e:  # noqa: BLE001  hooks are best effort, but not silent: one stderr line per kind
                k = (getattr(hook, "__qualname__", repr(hook)), type(e).__name__)
                if k not in _HOOK_WARNED:
                    _HOOK_WARNED.add(k)
                    print(f"lit: result hook {k[0]} failed ({k[1]}: {e}); search unaffected", file=sys.stderr)
        return r

    # ------------------------------------------------------------------ sync / status / records
    def sync(self, say=lambda m: None):
        return SyncResult(self.name, True, f"{self.name}: nothing to sync (queried live)", skipped=True)

    def status(self):
        lit = _lit()
        nr = lit.not_ready(self.name)
        if nr:
            from principia import lit_cover
            return Status(self.name, "missing", nr[1], lit_cover.fix_for(self.name, nr[0]), nr[0])
        return Status(self.name, "available")

    def records(self):
        raise NotImplementedError(f"{self.name}: records() not implemented yet (live source: records come from "
                                  f"fetches via work/corpus/seen.jsonl, #257)" if self.kind == "live" else
                                  f"{self.name}: records() not implemented yet")


# ---------------------------------------------------------------------- family mixins
class LiveApi(Source):
    """Network API queried at search time; results cached 7 days in log/lit_cache."""
    family = "live-api"
    kind = "live"


class _Synced(Source):
    can_sync = True

    def sync(self, say=lambda m: None):
        from principia import lit_cover
        t0 = time.monotonic()
        ok, msg = lit_cover._run_step(_lit(), self.name, say)
        return SyncResult(self.name, ok, msg, round(time.monotonic() - t0, 1))

    def status(self):
        from principia import lit_cover
        st = lit_cover.status(_lit(), self.name)
        fix = lit_cover.fix_for(self.name)
        if st["state"] == "missing":
            return Status(self.name, "missing", "not synced", fix, "not-synced", None, st["ttl_days"])
        if st["state"] == "stale":
            return Status(self.name, "stale", f"older than {st['ttl_days']} d", fix, None, st["age_days"], st["ttl_days"])
        return Status(self.name, "available", "", "", None, st["age_days"], st["ttl_days"])


class CloneGrep(_Synced):
    """Plain-text grep over a local shallow git clone (refreshed at search time when older than 12 h)."""
    family = "clone-grep"
    kind = "local"


class CardFile(_Synced):
    """Cards file in work/corpus, rebuilt by --sync; searched offline."""
    family = "card-file"
    kind = "local"
    in_all = "always"


class CachedIndex(_Synced):
    """A downloaded index kept in log/lit_cache and refreshed when older than its TTL."""
    family = "cached-index"
    kind = "cache"
    in_all = "if-synced"

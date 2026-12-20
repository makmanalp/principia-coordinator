"""lit: coverage footer (what a search scanned, what it could have, what is stale), `lit sync`, JSON hit normalising.

Everything here is a thin layer over principia.lit (imported lazily: lit imports this module's callers, not the reverse).
Staleness TTLs are in days; a source "needs sync" when its local data is missing, "stale" when older than its TTL.
"""
import contextlib
import dataclasses
import io
import os
import shutil
import sys
import time

from principia import flags, paths

STALE_DAYS = 7
CORPUS_DAYS = 2  # the corpus index is refreshed nightly
FLOOR_GB = 1.0  # AGENTS.md: nothing syncs below this much free disk
MARGIN_GB = 1.0  # default free space kept beyond a source's peak (env PRINCIPIA_SYNC_MARGIN_GB, --margin-gb)
BIG_MB = 300  # a source whose peak disk or download reaches this is "big": skipped by default, opt in

REMOTE = ["arxiv", "zbmath", "mo", "crossref", "s2", "openalex", "exa", "hex", "rst", "tc", "axiom", "ghrepo", "palomar", "lts"]
LOCAL_GREP = ["library", "work", "notes"]  # always available (work/library, work/ memos, fetched notes)
LOCAL_INDEXED = ["corpus", "fc", "oam", "fm", "sc", "aac", "stacks", "reservoir", "pa", "ccc", "md", "atlas"]  # need a sync
SYNC_ORDER = ["fc", "oam", "fm", "sc", "pa", "ccc", "md", "atlas", "reservoir", "aac", "stacks", "corpus"]
REMOTE_NEEDS_KEY = {"s2", "openalex", "exa"}


# ---------------------------------------------------------------- local data: where it lives, how old it is
def footprint(lit, s):
    """(paths to measure/age, stamp getter or None) for a locally synced source."""
    c = lit.CACHE
    if s in ("fc", "oam", "fm"):
        from principia import ghsnap
        d = {"fc": lit.fc_dir, "oam": lit.oam_dir, "fm": lit.fm_dir}[s]()
        return [d], lambda: (lambda a: float("inf") if a is None else a)(ghsnap.age_days(d))
    if s == "sc":
        return [c / "sc"], None
    if s == "pa":
        return [lit._pa_index_path(), c / "_pa_pages"], None
    if s == "ccc":
        return [lit._ccc_index_path()], None
    if s == "md":
        return [lit._md_dir()], None
    if s == "atlas":
        from principia import atlas
        return [atlas.index_path()], None
    if s == "reservoir":
        return [lit._reservoir_index_path()], None
    if s == "aac":
        return [lit.AAC_CARDS, lit._aac_dir()], None
    if s == "stacks":
        return [lit.STACKS_CARDS, lit._stacks_dir()], None
    if s == "corpus":
        from principia import corpus
        ip = corpus.index_path()
        return [ip, corpus.fts_path()], None
    return [], None


def _size(p):
    p = str(p)
    if os.path.isdir(p):
        t = 0
        for dp, _, fns in os.walk(p):
            for fn in fns:
                with contextlib.suppress(OSError):
                    t += os.lstat(os.path.join(dp, fn)).st_size
        return t
    with contextlib.suppress(OSError):
        return os.stat(p).st_size
    return 0


def _mtime(p):
    with contextlib.suppress(OSError):
        return os.stat(str(p)).st_mtime
    return None


def _exists(lit, s):
    if s == "fc":
        return os.path.isdir(lit.fc_dir())
    if s == "oam":
        return os.path.isdir(lit.oam_dir())
    if s == "fm":
        return os.path.isdir(lit.fm_dir())
    ps, _ = footprint(lit, s)
    return bool(ps) and os.path.exists(str(ps[0]))


def status(lit, s, now=None):
    """{state: ok|missing|stale, age_days, ttl_days} for a locally synced source."""
    ttl = CORPUS_DAYS if s == "corpus" else STALE_DAYS
    if not _exists(lit, s):
        return {"state": "missing", "age_days": None, "ttl_days": ttl}
    ps, stamp = footprint(lit, s)
    age = None
    if stamp:
        a = stamp()
        age = None if a == float("inf") else a
    if age is None:
        mt = [m for m in (_mtime(p) for p in ps) if m]
        # stacks/aac: the sync state file beats the cards file's checkout time
        if s == "stacks":
            m2 = _mtime(lit._stacks_dir() / "state.json")
            mt = [m2] if m2 else mt
        age = ((now or time.time()) - max(mt)) / 86400 if mt else None
    return {"state": "stale" if age is not None and age > ttl else "ok", "age_days": None if age is None else round(age, 1),
            "ttl_days": ttl}


# ---------------------------------------------------------------- per-source result record
@dataclasses.dataclass
class SourceResult:
    """What one source reported for one command: hits (None = it did not answer), why not (code/reason/fix),
    whether its local data is stale, and how long it took. The footer and --json are both built from these."""
    source: str
    hits: int = None
    code: str = None      # e.g. no-key, not-synced, rate-limited, timeout, not-in-set
    reason: str = None
    fix: str = None
    stale: dict = None    # {age_days, ttl_days}
    elapsed: float = None
    items: list = dataclasses.field(default=None, repr=False, compare=False)  # the hit dicts (not serialised)
    exc: BaseException = dataclasses.field(default=None, repr=False, compare=False)  # the failure, for messages

    def answered(self):
        return self.hits is not None

    def to_dict(self):
        """The documented --json `results` row: {source, hits, code, reason, fix, stale, elapsed}."""
        return {f: getattr(self, f) for f in ("source", "hits", "code", "reason", "fix", "stale", "elapsed")}

    def entry(self):
        """The older {source, code, text} skipped-entry shape (lit all's `skipped:` line)."""
        return {"source": self.source, "code": self.code, "text": self.reason}


def records(ran, failed=(), timings=None):
    """{source: hits} + [{source, code, text}] (the shapes lit.main already has) -> [SourceResult].
    timings: {source: elapsed seconds} from the dispatcher."""
    t = timings or {}
    out = [SourceResult(s, n, elapsed=t.get(s)) for s, n in ran.items()]
    out += [SourceResult(e["source"], None, e.get("code"), e.get("text"), fix_for(e["source"], e.get("code")),
                         elapsed=t.get(e["source"])) for e in failed if e["source"] not in ran]
    return out


# ---------------------------------------------------------------- coverage
def fix_for(s, code=None):
    if code == "no-key":
        return "add the key to principia.toml [lit] or env"
    if code == "rate-limited":
        return "retry with --slow"
    if code == "timeout":
        return "retry with --slow or --deadline N"
    if code in ("no-gh", "gh-auth"):
        return "install / log in to gh"
    if s in LOCAL_INDEXED:
        return f"./p lit sync --only {s}"
    return ""


def coverage(lit, results, scope="all", now=None):
    """results: [SourceResult], one per source that answered or failed; scope: 'single'|'local'|'all'.
    -> {scanned:[{source,hits}], not_scanned:[{source,reason,fix}], stale:[{source,age_days,ttl_days,fix}]}"""
    ran = {r.source: r.hits for r in results if r.answered()}
    fail = {r.source: r for r in results if not r.answered()}
    ns = [{"source": s, "reason": r.reason, "fix": r.fix or fix_for(s, r.code), "code": r.code} for s, r in fail.items()]
    st = {s: status(lit, s, now) for s in LOCAL_INDEXED}
    for s in LOCAL_GREP + LOCAL_INDEXED + REMOTE:
        if s in ran or s in fail:
            continue
        if s in REMOTE_NEEDS_KEY and not lit.key_for(s):
            ns.append({"source": s, "reason": "no key", "fix": fix_for(s, "no-key"), "code": "no-key"})
        elif s in st and st[s]["state"] == "missing":
            why = "clone missing" if s in ("fc", "oam", "fm") else "not synced"
            ns.append({"source": s, "reason": why, "fix": fix_for(s), "code": "not-synced"})
        else:
            local = s in LOCAL_GREP or s in LOCAL_INDEXED
            ns.append({"source": s, "reason": "not in this command's set",
                       "fix": "./p lit local" if local else "./p lit all", "code": "not-in-set"})
    stale = [{"source": s, "age_days": v["age_days"], "ttl_days": v["ttl_days"], "fix": fix_for(s)}
             for s, v in st.items() if v["state"] == "stale"]
    snaps = []
    for s in ("fc", "oam", "fm"):
        if st[s]["state"] != "missing":
            snaps.append({"source": s, "age_days": st[s]["age_days"]})
    out = {"scanned": [{"source": s, "hits": n} for s, n in ran.items()], "not_scanned": ns, "stale": stale,
           "snapshots": snaps, "results": [r.to_dict() for r in results]}
    if scope in ("local", "all"):
        try:
            from principia import unified_export
            snap = unified_export.info()
        except Exception:  # noqa: BLE001  the footer never fails a search
            snap = None
        if snap:
            out["index_snapshot"] = snap
    return out


def _group(rows, key):
    g = {}
    for r in rows:
        g.setdefault(key(r), []).append(r["source"])
    return g


def footer_lines(cov, brief=False, hide=()):
    """hide: sources already named on the `skipped:` line (lit all) are left out of the not-scanned text."""
    sc, st = cov["scanned"], cov["stale"]
    ns = [r for r in cov["not_scanned"] if r["source"] not in hide]
    if brief:
        need = [r for r in ns if r["code"] in ("not-synced", "no-key", "rate-limited", "timeout", "no-gh", "gh-auth")]
        bits = [f"scanned {len(sc)}"]
        if ns:
            bits.append(f"not scanned {len(ns)}" + (f" ({len(need)} fixable)" if need else ""))
        if st:
            bits.append("stale " + ",".join(r["source"] for r in st))
        fixes = []
        if any(r["code"] in ("not-synced",) for r in ns) or st:
            fixes.append("./p lit sync")
        return ["coverage: " + " | ".join(bits) + (f" -> {'; '.join(fixes)}" if fixes else "")]
    out = ["scanned: " + (", ".join(f"{r['source']} {r['hits']}" for r in sc) or "nothing")]
    if ns:
        g = _group(ns, lambda r: (r["reason"], r["fix"] if r["code"] != "not-synced" and r["reason"] != "clone missing" else "sync"))
        parts = []
        for (why, fix), names in g.items():
            if fix == "sync":
                fix = "./p lit sync --only " + ",".join(names)
            if why == "not in this command's set":
                shown = ", ".join(names) if len(names) <= 4 else f"{len(names)} others"
                parts.append(f"{shown} (not in this command's set: {fix})")
            elif fix:
                parts.append(f"{', '.join(names)} ({why}: {fix})")
            else:
                parts.append(f"{', '.join(names)} ({why})")
        out.append("not scanned: " + " · ".join(parts))
    if st:
        out.append("stale: " + ", ".join(f"{r['source']} {r['age_days']:.0f} d (TTL {r['ttl_days']})" for r in st)
                   + ": run ./p lit sync --only " + ",".join(r["source"] for r in st))
    if cov.get("index_snapshot"):
        z = cov["index_snapshot"]
        out.append(f"index: public snapshot built {z['built_at'][:10]}, {z['records']} records from it "
                   "(./p lit index --build adds your local data)")
    snaps = [r for r in cov.get("snapshots", []) if r["source"] in {x["source"] for x in sc}]
    if snaps:
        out.append("snapshots: " + ", ".join(f"{r['source']} snapshot " + ("age unknown" if r["age_days"] is None
                                              else f"{r['age_days']:.0f} d old") for r in snaps))
    return out


# ---------------------------------------------------------------- JSON hit normalising
def norm_hit(h):
    """Fill the documented keys so parsers can rely on them (existing keys are kept as they are)."""
    h.setdefault("id", None)
    h.setdefault("url", None)
    h.setdefault("year", None)
    h.setdefault("snippet", "")
    h.setdefault("score", None)
    if "kind" not in h:
        h["kind"] = None
    if "status" not in h:
        h["status"] = None
    h.setdefault("links", {})
    return h


# ---------------------------------------------------------------- lit sync
def _run_step(lit, s, say):
    """-> (ok, one-line message). Exceptions become failures."""
    import tarfile
    import urllib.error
    try:
        if s in ("fc", "oam", "fm"):
            msg = {"fc": lit.fc_sync, "oam": lit.oam_sync, "fm": lit.fm_sync}[s]()
            return not any(w in msg for w in ("refusing", "aborted", "failed", "not found")), msg
        if s == "sc":
            recs, changed = lit.sc_sync(say=say)
            return True, f"sc: {len(recs)} entries" + ("" if changed else " (unchanged)")
        if s == "pa":
            return True, f"pa: indexed {len(lit.pa_sync())} pages"
        if s == "ccc":
            return True, f"ccc: indexed {len(lit.ccc_sync())} papers"
        if s == "atlas":
            from principia import atlas
            tag, nbytes, changed = atlas.sync(say=say)
            return True, f"atlas: {tag}, {len(atlas.load()['rows'])} statements" + (f" ({nbytes // 1024} KB)" if changed else " (unchanged)")
        if s == "md":
            recs, stt = lit.md_sync(say=say)
            return True, f"md: indexed {len(recs)} results ({stt['fetched']} fetched, {stt['failed']} failed)"
        if s == "reservoir":
            return True, f"reservoir: {len(lit.reservoir_index(load=True))} packages"
        if s == "aac":
            cards = lit.aac_sync(say=say)
            return True, f"aac: {len(cards)} cards"
        if s == "stacks":
            cards, allc = lit.stacks_sync(say=say)
            return True, f"stacks: {len(cards)} cards of {len(allc)} tags"
        if s == "corpus":
            from principia import corpus
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = corpus.build_fts(quiet=True)
            return not rc, "corpus: FTS " + ("built" if not rc else "build failed (index missing?)")
    except lit.Unavailable as e:
        return False, str(e)
    except (urllib.error.URLError, OSError, tarfile.TarError, ValueError) as e:
        return False, f"{s}: {type(e).__name__}: {getattr(e, 'reason', e)}"
    return False, f"{s}: unknown"


def margin_gb(margin=None):
    if margin is not None:
        return float(margin)
    try:
        return flags.get("PRINCIPIA_SYNC_MARGIN_GB")
    except ValueError:
        return MARGIN_GB


def need_gb(s, margin=None):
    """Free disk a source's sync needs: its peak + the margin, never below the AGENTS.md floor."""
    from principia import litsrc
    return max(litsrc.get(s).peak_mb / 1000 + margin_gb(margin), FLOOR_GB)


def disk_refusal(s, margin=None):
    """None when there is room to sync s, else the one-line refusal."""
    free = shutil.disk_usage(paths.ROOT).free / 1e9
    need = need_gb(s, margin)
    if free < need:
        return f"{s}: refusing to sync, {free:.1f} GB free < {need:.1f} GB needed (peak ~{need_gb(s, 0):.2f} GB + margin)"
    return None


def big_sources(names):
    from principia import litsrc
    return [s for s in names if litsrc.get(s).is_big()]


def _stalest(lit, names):
    """The big source with the oldest data (never synced counts as oldest)."""
    def age(s):
        a = status(lit, s)["age_days"]
        return float("inf") if a is None else a
    return max(names, key=age) if names else None


def sync_all(lit, only=None, skip=None, as_json=False, out=None, big=False, rotate_big=False, margin_gb=None):
    """Sync local sources one after another. Big ones (peak disk or download >= BIG_MB) are skipped unless --big, --only
    names them, or --rotate-big picks the stalest one. Each source re-checks free disk first (peak + margin).
    Failures are reported, never fatal. Returns (exit code, result dict)."""
    bad = [s for s in (list(only or []) + list(skip or [])) if s not in SYNC_ORDER]
    if bad:
        print(f"lit sync: unknown source(s) {bad}; one of: {', '.join(SYNC_ORDER)}", file=sys.stderr)
        return 2, {}
    names = [s for s in SYNC_ORDER if (not only or s in only) and s not in (skip or ())]
    bigs = big_sources(names)
    skipped = []
    if not only:
        if rotate_big and not big:
            pick = _stalest(lit, bigs)
            skipped = [s for s in bigs if s != pick]
            names = [s for s in names if s not in skipped]
        elif not big:
            skipped = bigs
            names = [s for s in names if s not in skipped]
    # small ones first, big ones last, one at a time
    names = [s for s in names if s not in bigs] + [s for s in names if s in bigs]
    from principia import litsrc

    out = out or sys.stdout

    def say(m):
        print("  " + m, file=sys.stderr if as_json else out, flush=True)

    free0 = shutil.disk_usage(paths.ROOT).free / 1e9
    res = {"free_gb_before": round(free0, 2), "sources": [], "skipped_big": [
        {"source": s, "peak_mb": litsrc.get(s).peak_mb, "net_mb": litsrc.get(s).net_mb} for s in skipped]}
    p = (lambda m: None) if as_json else (lambda m: print(m, file=out, flush=True))
    p(f"lit sync: {len(names)} sources ({', '.join(names)}); {free0:.1f} GB free")
    if skipped:
        show = ", ".join(f"{s} ~{max(litsrc.get(s).peak_mb, litsrc.get(s).net_mb)} MB" for s in skipped)
        p(f"skipped (big): {show} - opt in: ./p lit sync --big, or ./p lit sync --only {skipped[0]}"
          + ("" if rotate_big else ", or --rotate-big (one per run)"))
    if free0 < FLOOR_GB:
        p(f"lit sync: refusing, only {free0:.1f} GB free (< {FLOOR_GB} GB)")
        res.update(refused=True, free_gb_after=round(free0, 2))
        return 1, res
    for i, s in enumerate(names, 1):
        ps, _ = footprint(lit, s)
        before = sum(_size(x) for x in ps)
        p(f"[{i}/{len(names)}] {s} ...")
        t0 = time.time()
        msg = disk_refusal(s, margin_gb)
        ok = msg is None
        if ok:
            ok, msg = _run_step(lit, s, say)
        after = sum(_size(x) for x in footprint(lit, s)[0])
        row = {"source": s, "ok": ok, "seconds": round(time.time() - t0, 1), "size_mb": round(after / 1e6, 1),
               "delta_mb": round((after - before) / 1e6, 1), "message": msg}
        res["sources"].append(row)
        p(f"[{i}/{len(names)}] {s}: {'ok' if ok else 'FAILED'} in {row['seconds']:.0f} s, {row['size_mb']:.1f} MB "
          f"({row['delta_mb']:+.1f}); {msg}")
    free1 = shutil.disk_usage(paths.ROOT).free / 1e9
    res["free_gb_after"] = round(free1, 2)
    nbad = [r["source"] for r in res["sources"] if not r["ok"]]
    p(f"lit sync: {len(names) - len(nbad)}/{len(names)} ok" + (f", failed: {', '.join(nbad)}" if nbad else "")
      + f"; free disk {free0:.2f} -> {free1:.2f} GB")
    return 0, res

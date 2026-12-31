"""./p corpus refresh | triage: the free (no LLM) nightly corpus refresh and the untriaged-record queue (#284).

  ./p corpus refresh [--light] [--dry-run] [--since YYYY-MM-DD] [--sources a,b,..] [--keep-stage] [--fringe]
      fresh.py (arXiv, Zenodo, HAL, OpenAlex, zbMATH, Crossref, Semantic Scholar [needs key], OSF, figshare, Hexagon, rStation Collatz papers (rst: new papers and versions, local store); --sources picks, one status line each)
      -> merge_fresh.py -> snow.py hop3 --since -> author refresh (no script yet: noted) -> OA fetch + ingest of
      the NEW nodes only -> build_index.py -> build_public.py -> new_digest.py -> corpus FTS -> ./p lit index --build.
      All data steps run in a staging copy of work/corpus (a failed step never half-writes the real files); the staged
      files of the steps that succeeded are then moved into place. One status line per step; a failing hard step stops
      the dependent ones; fetch/ingest failures are warnings (records stay abstract-only). Refuses below 1 GB free disk.
      Records first seen here are written to work/corpus/triage.json as "untriaged" (never dropped, search shows the tag).
      Writes log/corpus_refresh/<date>.json. A step over 2x the median of its last 7 runs (and over 30 s) gets a
      "slow:" line, printed and appended to the summary line.
      --light (every ~8 h, between the nightlies; local only): LIGHT_SOURCES, merge, citation hop, fetch/ingest, index,
      FTS, unified index, prior digest; then, as in every run, Zenodo-attached Lean names, the Atom feed and the Lean
      ledger file list.
      It leaves fresh_state.json alone, so the nightly's search windows do not move; the next nightly reports its digest rows.
      Log: <date>-light-<HHMM>.json. One run at a time (flock): a light run skips when busy, the nightly waits.
  ./p corpus feed [--backfill] [--out PATH]   Atom feed of new finds, work/feed/atom.xml (principia/atom_feed.py)
  ./p corpus judge --pending [--json] | --set <key> <n-id> same|overlaps|different|noise --reason TEXT   gate of the feed's paper-note entries (principia/feed_judge.py)
./p corpus zenodo-lean <DOI|id>... | --backfill [--limit N]   which Zenodo deposits come with .lean files (principia/zenodo_lean.py)
./p corpus lean-attached --github | --arxiv [--limit N] | <owner/repo | arXiv id>...   Lean attached to GitHub repos and arXiv ancillary files (principia/lean_attached.py)
./p corpus ccc-ids [--limit N]   DOIs for ccchallenge cards without ids, verified title+author+year matches (principia/ccc_ids.py)
  ./p corpus seed <arXiv id | DOI | Zenodo id>... [--dry-run]   add known papers (principia/corpus_seed.py)
  ./p corpus fringe --core | --from <id>... | --retag <id>... [--dry-run]   metadata-only fringe tier (principia/fringe.py)
  ./p corpus latex run|import|status   theorem statements and constants from arXiv LaTeX (ar5iv pages; hand-fetched source archives) into latex_statements.jsonl (principia/latex_stmts.py)
  ./p corpus triage --list [--json] [--limit N]
  ./p corpus triage --mark <id...> --as done|offtopic|claims-proof [--note TEXT]
"""
import pathlib
import re
import argparse
import datetime
import json
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from principia import corpus, fileio, paths

MIN_FREE_GB = 1.0
LIGHT_SOURCES = "arxiv,zenodo,hal,openalex,crossref,osf,figshare,hex,rst"  # zbMATH, ERD, GitHub, S2: nightly only
LOCK_WAIT_S = 3600  # the nightly (and seed) wait this long for a running refresh; a light run does not wait
TRIAGE_STATES = ("untriaged", "done", "offtopic", "claims-proof")
SCRIPTS = ("fresh", "merge_fresh", "snow", "snow_new", "corerx", "oa", "fetch", "ingest", "build_index", "build_public",
           "new_digest", "extract", "ids")
# staged data file -> the step whose success lets it be installed
DATA = {"snow.json": "hop3", "added.tsv": "fresh", "fresh_state.json": "fresh", "INDEX.jsonl": "index",
        "graph.tsv": "index", "papers.tsv": "public", "index_public.jsonl": "public", "NEW.md": "digest",
        "triage.json": "index", "fringe_pool.jsonl": "hop3", "fringe.jsonl": "fringe"}  # fringe: only with --fringe


# ------------------------------------------------------------------ triage store (work/corpus/triage.json)
def triage_path(write=False):
    return corpus.index_path().with_name("triage.json") if write else corpus.corpus_file("triage.json")


def load_triage(path=None):
    p = Path(path) if path else triage_path()
    try:
        d = json.loads(p.read_text(encoding="utf-8"))
        return d if isinstance(d, dict) else {}
    except (OSError, ValueError):
        return {}


def save_triage(d, path=None):
    p = Path(path) if path else triage_path(write=True)
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(json.dumps(d, indent=0, sort_keys=True), encoding="utf-8")
    os.replace(tmp, p)


def triage_signal(key, store=None):
    """(state, note) of a corpus key from triage.json; None when it has no entry."""
    e = (store if store is not None else load_triage()).get(key)
    return e.get("state") if isinstance(e, dict) else None


def _source_of(rec):
    k = rec.get("key", "")
    doi = (rec.get("ids") or {}).get("doi") or ""
    if k.startswith("ax:") or (rec.get("ids") or {}).get("arxiv"):
        return "arxiv"
    if k.startswith("hal:"):
        return "hal"
    if k.startswith("hexagon:"):
        return "hexagon"
    if doi.startswith("10.5281/zenodo") or "zenodo" in k:
        return "zenodo"
    return "openalex"


def list_untriaged(index=None, store=None):
    store = load_triage() if store is None else store
    want = {k for k, e in store.items() if isinstance(e, dict) and e.get("state") == "untriaged"}
    out = []
    if not want:
        return out
    with open(index or corpus.index_path(), encoding="utf-8") as f:
        for line in f:
            if not line.strip():
                continue
            r = json.loads(line)
            if r["key"] in want:
                ab = (r.get("abstract") or "").strip().split("\n")[0]
                out.append({"id": r["key"], "title": (r.get("citation") or "")[:200], "year": r.get("year"),
                            "source": _source_of(r), "first_seen": store[r["key"]].get("first_seen"),
                            "abstract": ab[:300]})
    out.sort(key=lambda x: (x["first_seen"] or "", x["id"]))
    return out


def mark(keys, state, note="", store=None, today=None):
    """Record decisions for keys; returns (done, unknown). Unknown = not in the index."""
    keys = [k.split(":", 1)[1] if k.startswith("corpus:") else k for k in keys]
    known = set()
    with open(corpus.index_path(), encoding="utf-8") as f:
        for line in f:
            if line.strip():
                known.add(json.loads(line)["key"])
    store = load_triage() if store is None else store
    done, unknown = [], []
    for k in keys:
        if k not in known:
            unknown.append(k)
            continue
        e = dict(store.get(k) or {})
        e.update(state=state, decided=today or datetime.date.today().isoformat())
        if note:
            e["note"] = note
        store[k] = e
        done.append(k)
    return done, unknown, store


def triage_main(argv):
    ap = argparse.ArgumentParser(prog="principia corpus triage")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--mark", nargs="+", metavar="ID")
    ap.add_argument("--as", dest="state", choices=("done", "offtopic", "claims-proof"))
    ap.add_argument("--note", default="")
    a = ap.parse_args(argv)
    if a.mark:
        if not a.state:
            ap.error("--mark needs --as done|offtopic|claims-proof")
        done, unknown, store = mark(a.mark, a.state, a.note)
        if done:
            save_triage(store)
        print(f"marked {len(done)} as {a.state}" + (f"; unknown ids: {' '.join(unknown)}" if unknown else ""))
        return 0 if done or not unknown else 1
    rows = list_untriaged()
    if a.limit:
        rows = rows[:a.limit]
    if a.json:
        print(json.dumps(rows, indent=1, ensure_ascii=False))
    else:
        print(f"{len(rows)} untriaged")
        for r in rows:
            print(f"{r['id']} | {r['year']} | {r['source']} | {r['title'][:110]}\n    {r['abstract'][:160]}")
    return 0


# ------------------------------------------------------------------ the refresh
class Ctx:
    def __init__(self, root, stage, today, since, run, free_gb):
        self.root, self.stage, self.today, self.since = Path(root), Path(stage), today, since
        self.run, self.free_gb = run, free_gb
        self.cor = self.stage / "work" / "corpus"
        self.res = {}          # step -> dict(status, line)
        self.stats = {"new_papers": 0, "new_edges": 0, "pdfs": 0, "indexed": 0, "fetch_attempted": 0}
        self.new_keys = []


def default_run(cmd, cwd, timeout=3600):
    """Run a command in cwd; (returncode, combined output tail)."""
    try:
        p = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, timeout=timeout)
        return p.returncode, (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired:
        return 124, "timeout"


def _py(script, *args):
    return [sys.executable, "-I", f"work/corpus/{script}.py", *args]


def stage_dir(ctx):
    """Staging copy of work/corpus (scripts + small data files), with symlinks to the shared trees."""
    src = ctx.root / "work" / "corpus"
    ctx.cor.mkdir(parents=True, exist_ok=True)
    for n in SCRIPTS:
        f = src / f"{n}.py"
        if f.is_file():
            shutil.copy2(f, ctx.cor / f.name)
    for n in list(DATA) + ["seed.json", "authors.tsv"]:
        if (src / n).is_file():
            shutil.copy2(src / n, ctx.cor / n)
    for rel in ("principia", "p", "principia.py", "work/library", "work/result-cards", "principia.toml"):
        s = ctx.root / rel
        if s.exists():
            d = ctx.stage / rel
            d.parent.mkdir(parents=True, exist_ok=True)
            if not d.exists():
                d.symlink_to(s)


def _read_index_keys(path):
    ks = {}
    if Path(path).is_file():
        with open(path, encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    ks[r["key"]] = r
    return ks


def step(ctx, name, fn, hard=True):
    t0 = time.time()
    try:
        ok, line = fn(ctx) if fn.__name__.startswith('s_') and fn.__code__.co_argcount else fn()
    except Exception as e:  # noqa: BLE001  one step failing must not traceback the whole night
        ok, line = False, f"error: {type(e).__name__}: {str(e)[:160]}"
    st = "ok" if ok else ("FAILED" if hard else "warn")
    ctx.res[name] = {"status": st, "line": line, "seconds": round(time.time() - t0, 1), "hard": hard}
    print(f"[{name}] {st}: {line}", flush=True)
    return ok


def _say_skipped(out):
    """Scripts' output is captured: repeat their refusals (principia/corpus_keys.py) on ours."""
    for x in out.splitlines():
        if x.startswith("SKIPPED "):
            print("  " + x, flush=True)


def s_fresh(ctx):
    args = ["--index", "work/corpus/INDEX.jsonl"] + (["--since", ctx.since] if ctx.since else []) + (["--sources", ctx.sources] if getattr(ctx, "sources", None) else [])
    rc, out = ctx.run(_py("fresh", str(ctx.stage / "fresh.json"), *args), ctx.stage)
    if rc:
        return False, f"rc={rc} {out[-200:].strip()}"
    _say_skipped(out)
    last = [x for x in out.strip().splitlines() if "fresh candidates" in x]
    ctx.fresh_line = last[-1] if last else ""
    ctx.fresh_sources = [x.strip() for x in out.splitlines() if re.match(r"\w+\s+(ok|timeout|error|budget|skipped)\s+\d+ new hits", x)]
    for x in ctx.fresh_sources:
        print("  fresh source:", x, flush=True)
    for x in out.splitlines():
        if x.startswith("since "):
            ctx.since = x.split()[1]
    return True, ctx.fresh_line or "done"


def _keep_retagged_out(ctx) -> str:
    """A search or hop may return a hand-retagged paper again: take it back out of the staged snow.json."""
    from principia import fringe
    n = len(fringe.drop_retagged(ctx.cor))
    return f" ({n} retagged kept out)" if n else ""


def s_merge(ctx):
    nodes0 = len(json.loads(pathlib.Path(ctx.cor / "snow.json").read_text())["nodes"])
    rc, out = ctx.run(_py("merge_fresh", str(ctx.stage / "fresh.json"), "work/corpus/snow.json"), ctx.stage)
    if rc:
        return False, f"rc={rc} {out[-200:].strip()}"
    _say_skipped(out)
    kept_out = _keep_retagged_out(ctx)
    n1 = len(json.loads(pathlib.Path(ctx.cor / "snow.json").read_text())["nodes"])
    return True, f"snow.json {nodes0} -> {n1} nodes{kept_out}"


def s_hop3(ctx):
    since = ctx.since or (datetime.date.fromisoformat(ctx.today) - datetime.timedelta(days=14)).isoformat()
    n0 = len(json.loads(pathlib.Path(ctx.cor / "snow.json").read_text())["nodes"])
    rc, out = ctx.run(_py("snow", "hop3", "--since", since), ctx.stage)
    if rc:
        return False, f"rc={rc} {out[-200:].strip()}"
    kept_out = _keep_retagged_out(ctx)
    n1 = len(json.loads(pathlib.Path(ctx.cor / "snow.json").read_text())["nodes"])
    return True, f"hop3 since {since}: +{n1 - n0} nodes{kept_out}"


def s_nohop(ctx):
    """--no-hop (a source backfill): no citation expansion, snow.json is installed as merge left it."""
    return True, "skipped (--no-hop)"


def s_fringe(ctx):
    """Core fringe (#260, principia/fringe.py) into the staged fringe.jsonl; installed only when this step is on."""
    from principia import fringe
    return fringe.run_step(ctx.cor, get=getattr(ctx, "fringe_get", None))


def s_authors(ctx):
    return True, "skipped: no author-refresh script exists yet (authors.tsv is read-only here)"


def _rebuild_state(ctx):
    """fetch status + library map for the nodes already in INDEX.jsonl (the originals are not kept on disk)."""
    old = _read_index_keys(ctx.root / "work" / "corpus" / "INDEX.jsonl")
    fs, lm = [], {}
    for k, r in old.items():
        acc = r.get("access") or ("library" if r.get("library_key") else "not-attempted")
        fs.append(f"{k}\t{acc}\t")
        if r.get("library_key"):
            lm[k] = f"work/library/{r['library_key']}/text.txt"
    return old, fs, lm


def s_fetch(ctx):
    old, fs, lm = _rebuild_state(ctx)
    ctx.old_keys = set(old)
    ctx.libmap = lm
    (ctx.stage / "libmap.json").write_text(json.dumps(lm))
    ctx.fs_old = fs
    nodes = json.loads(pathlib.Path(ctx.cor / "snow.json").read_text())["nodes"]
    new = {k: w for k, w in nodes.items() if k not in old}
    (ctx.stage / "nodes.json").write_text(json.dumps(new))
    (ctx.stage / "fetch.tsv").write_text("")
    ctx.stats["fetch_attempted"] = len(new)
    if not new:
        return True, "no new nodes to fetch"
    rc, out = ctx.run(_py("fetch", str(ctx.stage / "nodes.json"), str(ctx.stage / "scratch"), str(ctx.stage / "fetch.tsv")), ctx.stage)
    got = [x for x in (ctx.stage / "fetch.tsv").read_text().splitlines() if x.split("\t")[1:2] and x.split("\t")[1].startswith("pdf")]
    ctx.stats["pdfs"] = len(got)
    if rc:
        return False, f"rc={rc} after {len(got)} PDFs: {out[-160:].strip()}"
    return True, f"{len(got)} open-access PDFs of {len(new)} new nodes"


def s_ingest(ctx):
    if not ctx.stats["pdfs"]:
        return True, "nothing to ingest"
    rc, out = ctx.run(_py("ingest", str(ctx.stage)), ctx.stage)
    lm = json.load(open(ctx.stage / "libmap.json"))
    added = len(lm) - len(ctx.libmap)
    ctx.libmap = lm
    if rc:
        return False, f"rc={rc} {out[-200:].strip()}"
    return True, f"{added} text(s) added to the library"


def s_index(ctx):
    old_idx = ctx.root / "work" / "corpus" / "INDEX.jsonl"
    old = _read_index_keys(old_idx)
    fs = list(getattr(ctx, "fs_old", [])) or _rebuild_state(ctx)[1]
    fs += [x for x in (ctx.stage / "fetch.tsv").read_text().splitlines() if x] if (ctx.stage / "fetch.tsv").is_file() else []
    (ctx.stage / "fs.tsv").write_text("\n".join(fs) + "\n")
    lmp = ctx.stage / "libmap.json"
    if not lmp.is_file():
        lmp.write_text(json.dumps(_rebuild_state(ctx)[2]))
    rc, out = ctx.run(_py("build_index", "work/corpus/snow.json", str(ctx.stage / "fs.tsv"), str(lmp), "work/corpus/"), ctx.stage)
    if rc:
        return False, f"rc={rc} {out[-200:].strip()}"
    _say_skipped(out)
    new = _read_index_keys(ctx.cor / "INDEX.jsonl")
    # keep every existing record exactly as it was; only the new ones come from the rebuild
    merged = dict(old)
    ctx.new_keys = [k for k in new if k not in old]
    for k in ctx.new_keys:
        merged[k] = new[k]
    # a rebuild that lost old nodes (snow.json shrank) must not silently drop records
    with open(ctx.cor / "INDEX.jsonl", "w", encoding="utf-8") as f:
        for r in merged.values():
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    g0 = _count_lines(ctx.root / "work" / "corpus" / "graph.tsv")
    g1 = _count_lines(ctx.cor / "graph.tsv")
    ctx.stats.update(new_papers=len(ctx.new_keys), new_edges=max(0, g1 - g0), indexed=len(merged))
    store = load_triage(ctx.cor / "triage.json") if (ctx.cor / "triage.json").is_file() else load_triage(triage_path())
    for k in ctx.new_keys:
        store.setdefault(k, {"state": "untriaged", "first_seen": ctx.today})
    save_triage(store, ctx.cor / "triage.json")
    return True, f"{len(ctx.new_keys)} new records ({len(merged)} total), {max(0, g1 - g0)} new edges, marked untriaged"


def _count_lines(p):
    try:
        with open(p, encoding="utf-8") as f:
            return sum(1 for _ in f)
    except OSError:
        return 0


def s_public(ctx):
    rc, out = ctx.run(_py("build_public"), ctx.stage)
    return (rc == 0), (out.strip().splitlines()[-1][:160] if out.strip() else f"rc={rc}") if rc == 0 else f"rc={rc} {out[-200:].strip()}"


def s_digest(ctx):
    rc, out = ctx.run(_py("new_digest"), ctx.stage)
    return (rc == 0), "NEW.md regenerated" if rc == 0 else f"rc={rc} {out[-200:].strip()}"


def install(ctx, ok_steps, skip=()):
    """Move staged data files into the real work/corpus (tmp + rename each). Returns the list installed."""
    done = []
    dst = ctx.root / "work" / "corpus"
    for n, stepname in DATA.items():
        s = ctx.cor / n
        if stepname in ok_steps and s.is_file() and n not in skip:
            tmp = dst / (n + ".stagetmp")
            shutil.copy2(s, tmp)
            os.replace(tmp, dst / n)
            done.append(n)
    return done


def s_fts(ctx):
    rc, out = ctx.run([str(ctx.root / "p"), "lit", "corpus", "--build-fts"], ctx.root)
    return (rc == 0), (out.strip().splitlines()[-1][:160] if out.strip() else "built") if rc == 0 else f"rc={rc} {out[-200:].strip()}"


def s_parts(ctx):
    """Harness parts for the unified index's `parts` source: incremental fetch of the public parts list (principia/partstubs.py)."""
    rc, out = ctx.run([str(ctx.root / "p"), "lit", "parts"], ctx.root)
    return (rc == 0), (out.strip().splitlines()[-1][:160] if out.strip() else "refreshed") if rc == 0 else f"rc={rc} {out[-200:].strip()}"


def s_missing(ctx):
    """Stub records of papers we lack, for the unified index's `missing` source (principia/missing.py); looks titles up in OpenAlex."""
    rc, out = ctx.run([str(ctx.root / "p"), "lit", "missing", "--write-stubs", "--resolve"], ctx.root)
    return (rc == 0), (out.strip().splitlines()[-1][:160] if out.strip() else "written") if rc == 0 else f"rc={rc} {out[-200:].strip()}"


def s_aliases(ctx):
    """Rebuild work/lit/id-aliases.tsv (principia/id_aliases.py): the other ids of the corpus works, from OpenAlex."""
    rc, out = ctx.run([sys.executable, "-m", "principia.id_aliases", "--write"], ctx.root)
    return (rc == 0), (out.strip().splitlines()[-1][:160] if out.strip() else "written") if rc == 0 else f"rc={rc} {out[-200:].strip()}"


def s_zenodo_lean(ctx):
    """Names in the .lean files of the new records' Zenodo deposits (principia/zenodo_lean.py); read as data, never built."""
    from principia import zenodo_lean

    cdir = ctx.root / "work" / "corpus"
    ids = zenodo_lean.index_ids(cdir / "INDEX.jsonl", set(ctx.new_keys)) if ctx.new_keys else []
    done, lean, failed = zenodo_lean.scan(ids, cdir / "zenodo_lean.json", get_json=ctx.zenodo_get, today=ctx.today)
    return True, f"{done} deposit(s) looked up, {lean} with Lean" + (f", {failed} failed (retried next run)" if failed else "")


def s_ledger(ctx):
    """Refresh the Lean ledger file list, so the name lookup (principia/ledgersearch.py) finds same-day landings (#551)."""
    rc, out = ctx.run([str(ctx.root / "p"), "lean", "index", "--refresh"], ctx.root)
    stale = "refresh failed" in out
    last = out.strip().splitlines()[-1][:160] if out.strip() else "refreshed"
    return (rc == 0 and not stale), last if rc == 0 and not stale else f"rc={rc} {out[-200:].strip()}"


def s_unified(ctx):
    rc, out = ctx.run([str(ctx.root / "p"), "lit", "index", "--build"], ctx.root)
    return (rc == 0), (out.strip().splitlines()[-1][:160] if out.strip() else "built") if rc == 0 else f"rc={rc} {out[-200:].strip()}"


def s_history(ctx):
    """#364: diff the unified index's kind/trust/status against last night's snapshot (log/record_history/)."""
    from principia import record_history

    return record_history.nightly(ctx.root / "work" / "corpus" / "unified.sqlite", ctx.root / "log" / "record_history", ctx.today)


def s_prior_digest(ctx):
    """#369 part 2: new notes vs known papers, new papers vs notes -> work/corpus/PRIOR-NEW.md."""
    from principia import prior_digest

    if not (ctx.root / "work" / "corpus" / "unified.sqlite").is_file():
        return True, "skipped: no unified index under this root"
    state = ctx.root / "log" / "prior_digest.json"
    return prior_digest.nightly(ctx.root / "work" / "corpus", list(ctx.new_keys), ctx.today, state, full=not ctx.light)


def s_rediscovery(ctx):
    """#379 step 2: refresh work/corpus/rediscovery.tsv, report the weekly rediscovery line (soft; needs the unified index)."""
    from principia import rediscovery

    if not (ctx.root / "work" / "corpus" / "unified.sqlite").is_file():
        return True, "skipped: no unified index under this root"
    ok, line = rediscovery.nightly(ctx.root, ctx.today)
    return ok, line


def s_lts_watch(ctx):
    """#383: Left to Solve Collatz problems: nightly sync, state diff, near hits -> a section of PRIOR-NEW.md (local only)."""
    from principia import lts_watch

    db = ctx.root / "work" / "corpus" / "unified.sqlite"
    return lts_watch.nightly(ctx.root / "work" / "corpus", ctx.today, db, ctx.root / "log" / "lts_watch")


def s_fringe_review(ctx):
    """#465: top fringe promotion candidates -> a section of PRIOR-NEW.md (lists only, local only)."""
    from principia import fringe
    return fringe.review_nightly(ctx.root / "work" / "corpus", ctx.today)


def s_tagged(ctx):
    """Draft the tagged "who is this relevant to" Agent-chat post from tonight's digest rows -> work/announce/ (never posted)."""
    from principia import tagged_post

    return tagged_post.nightly(ctx.root, ctx.today, list(ctx.new_keys))


def s_feed(ctx):
    """Atom feed of new finds (principia/atom_feed.py) -> work/feed/atom.xml; local only, `./p pub` exports it."""
    from principia import atom_feed

    out = ctx.root / "work" / "feed" / "atom.xml"
    return True, atom_feed.build(ctx.root / "work" / "corpus", ctx.root / "log", out)


SLOW_FACTOR, SLOW_MIN_S, SLOW_RUNS = 2.0, 30.0, 7


def slow_steps(log_dir: Path, steps: dict, light: bool, run_id: str) -> list[str]:
    """One "slow:" line per step taking more than twice its median of the last SLOW_RUNS runs of the same kind (and over
    SLOW_MIN_S seconds). Seed runs are not compared; neither is the log this run is about to (over)write."""
    kind = re.compile(r"\d{4}-\d\d-\d\d-light-\d{4}" if light else r"\d{4}-\d\d-\d\d")
    past: list[dict] = []
    for p in sorted((q for q in log_dir.glob("*.json") if kind.fullmatch(q.stem) and q.stem != run_id), reverse=True):
        try:
            past.append(json.loads(p.read_text(encoding="utf-8"))["steps"])
        except (OSError, ValueError, KeyError, TypeError):
            continue
        if len(past) == SLOW_RUNS:
            break
    out = []
    for name, res in steps.items():
        sec = res.get("seconds")
        old = [r[name]["seconds"] for r in past if isinstance(r.get(name, {}).get("seconds"), (int, float))]
        if sec is None or sec <= SLOW_MIN_S or not old:
            continue
        med = statistics.median(old)
        if sec > SLOW_FACTOR * med:
            out.append(f"slow: {name} {sec:.0f} s (median of last {len(old)} runs {med:.0f} s)")
    return out


def refresh(root, today=None, since=None, dry_run=False, run=default_run, free_gb=None, keep_stage=False, tmp_base=None, sources=None,
            fringe=False, fringe_get=None, hop=True, light=False, now=None, lock_wait=None, zenodo_get=None, no_index=False):
    """Run the nightly refresh, or with `light` the in-between one. Returns the summary dict (also written to
    log/corpus_refresh/<today>.json, a light run to <today>-light-<HHMM>.json). One run at a time."""
    root = Path(root)
    kw = dict(today=today, since=since, dry_run=dry_run, run=run, free_gb=free_gb, keep_stage=keep_stage, tmp_base=tmp_base,
              sources=sources, fringe=fringe, fringe_get=fringe_get, hop=hop, light=light, now=now, zenodo_get=zenodo_get,
              no_index=no_index)
    if light:
        kw.update(sources=sources or LIGHT_SOURCES, fringe=False)  # the hop is cheap (0-31 s, +0..13 nodes a night): kept
    low = (free_gb() if free_gb else shutil.disk_usage(root).free / 1e9) < MIN_FREE_GB
    if dry_run or low or not (root / "work" / "corpus" / "snow.json").is_file():  # refusals write nothing, not even a lock
        return _refresh(root, **kw)
    wait = lock_wait if lock_wait is not None else 0 if light else LOCK_WAIT_S
    held = False
    try:
        with fileio.locked(lock_path(root), timeout=wait):
            held = True
            return _refresh(root, **kw)
    except TimeoutError:
        if held:
            raise
        print(f"{'skipped' if light else 'refused'}: another corpus refresh holds {lock_path(root)}.lock")
        return {"date": today or datetime.date.today().isoformat(), "light": light, "skipped" if light else "refused": "locked",
                "steps": {}, "stats": {}}


def lock_path(root):
    return Path(root) / "log" / "corpus_refresh" / "refresh"


def _refresh(root, today, since, dry_run, run, free_gb, keep_stage, tmp_base, sources, fringe, fringe_get, hop, light, now,
             zenodo_get, no_index=False):
    today = today or datetime.date.today().isoformat()
    free = free_gb() if free_gb else shutil.disk_usage(root).free / 1e9
    summary = {"date": today, "light": light, "dry_run": dry_run, "free_gb": round(free, 2), "steps": {}, "stats": {}}
    if free < MIN_FREE_GB:
        print(f"refused: {free:.2f} GB free disk < {MIN_FREE_GB} GB")
        summary["refused"] = "disk"
        return summary
    if not (root / "work" / "corpus" / "snow.json").is_file():
        print(f"refused: {root}/work/corpus/snow.json not found (run from the main checkout's data)")
        summary["refused"] = "no-data"
        return summary
    state = {}
    try:
        state = json.loads(pathlib.Path(root / "work" / "corpus" / "fresh_state.json").read_text())
    except (OSError, ValueError):
        pass
    last_ok = state.get("last_ok")
    if sources:  # a partial run starts from the named sources' own dates (work/corpus/fresh.py next_state)
        own = state.get("sources") or {}
        got = [own.get(n, {}).get("last_ok") or last_ok for n in sources.split(",")]
        last_ok = min(got) if all(got) else None
    if since is None and last_ok:
        d = datetime.date.fromisoformat(last_ok) - datetime.timedelta(days=3)
        eff = d.isoformat()
    else:
        eff = since
    if dry_run:
        store = load_triage(root / "work" / "corpus" / "triage.json")
        print(f"dry-run (no network, nothing written): data {root}/work/corpus, free disk {free:.1f} GB")
        print(f"  last_ok {state.get('last_ok')}, last_run {state.get('last_run')}; fresh would run since {eff or 'default (14 days ago)'}")
        plan = ["fresh.py (arXiv, Zenodo, HAL, OpenAlex, zbMATH, Crossref, Semantic Scholar, OSF, figshare, Hexagon since-date, rStation poll) -> merge_fresh.py into the staged snow.json",
                f"snow.py hop3 --since {eff or '<14 days ago>'} (new nodes only)",
                "author refresh: skipped (no script yet)",
                "fetch.py + ingest.py for new nodes only (open access; ./p lib add)",
                "build_index.py (existing records kept verbatim, new ones appended as untriaged), build_public.py, new_digest.py",
                "install staged files; corpus FTS (./p lit corpus --build-fts); harness parts cache (./p lit parts); ./p lit index --build",
                "record status/trust/kind history (log/record_history/); prior-art digest (work/corpus/PRIOR-NEW.md); Left to Solve watchlist (log/lts_watch/); fringe promotion candidates"]
        plan.append("Zenodo-attached Lean names of the new records; Atom feed (work/feed/atom.xml); Lean ledger file list (./p lean index --refresh)")
        if light:
            plan = [f"fresh.py --sources {sources} -> merge_fresh.py (fresh_state.json not moved) -> snow.py hop3",
                    "fetch.py + ingest.py for new nodes, build_index.py, build_public.py, new_digest.py; install",
                    "corpus FTS; ./p lit index --build; prior-art digest", plan[-1]]
        for i, p in enumerate(plan, 1):
            print(f"  step {i}: {p}")
        rc, out = run(_py("snow", "hop3", "--since", eff or today, "--dry-run"), root)
        print("  hop3 candidates now: " + (out.strip().splitlines()[0] if out.strip() else f"rc={rc}"))
        n_un = sum(1 for e in store.values() if isinstance(e, dict) and e.get("state") == "untriaged")
        print(f"  triage.json: {len(store)} entries, {n_un} untriaged")
        if fringe:
            print("  fringe (--fringe): " + fringe_dry_run(root / "work" / "corpus"))
        summary["dry_run_plan"] = plan
        return summary
    base = tmp_base or tempfile.gettempdir()
    stage = Path(tempfile.mkdtemp(prefix="corpus-refresh-", dir=base))
    ctx = Ctx(root, stage, today, eff, run, free_gb)
    ctx.fresh_line = ""
    ctx.sources = sources
    ctx.light = light
    ctx.zenodo_get = zenodo_get
    ctx.fresh_sources = []
    try:
        stage_dir(ctx)
        chain = [("fresh", s_fresh), ("merge", s_merge), ("hop3", s_hop3 if hop else s_nohop)]
        ok = True
        for name, fn in chain:
            if not ok:
                print(f"[{name}] skipped: an earlier step failed")
                ctx.res[name] = {"status": "skipped", "line": "earlier step failed", "hard": True}
                continue
            ok = step(ctx, name, fn)
        step(ctx, "authors", s_authors, hard=False)
        if ok and fringe:
            ctx.fringe_get = fringe_get
            step(ctx, "fringe", s_fringe, hard=False)
        if ok:
            step(ctx, "fetch", s_fetch, hard=False)
            step(ctx, "ingest", s_ingest, hard=False)
            ok = step(ctx, "index", s_index) and step(ctx, "public", s_public) and step(ctx, "digest", s_digest)
            if not ctx.res.get("index", {}).get("status") == "ok":
                pass
        else:
            for n in ("fetch", "ingest", "index", "public", "digest"):
                print(f"[{n}] skipped: an earlier step failed")
                ctx.res[n] = {"status": "skipped", "line": "earlier step failed", "hard": True}
        okset = {n for n, r in ctx.res.items() if r["status"] == "ok"}
        if "index" in okset and "public" not in okset:
            okset.discard("index")   # keep INDEX/graph consistent with papers.tsv: install both or neither
        installed = install(ctx, okset, skip=("fresh_state.json",) if light else ())
        print(f"installed {len(installed)} file(s): {', '.join(installed) or 'none'}")
        after = (("fts", s_fts), ("parts", s_parts), ("missing", s_missing), ("aliases", s_aliases), ("unified", s_unified))
        on_unified = (("history", s_history), ("prior_digest", s_prior_digest), ("rediscovery", s_rediscovery),
                      ("lts_watch", s_lts_watch), ("tagged", s_tagged), ("fringe_review", s_fringe_review))
        if light:
            after, on_unified = (("fts", s_fts), ("unified", s_unified)), (("prior_digest", s_prior_digest),)
        if no_index:  # the caller builds the unified index itself, then runs `--after-index`
            after = tuple(x for x in after if x[0] != "unified")
        if "index" in okset and "public" in okset:
            built = False
            for name, fn in after:
                built = step(ctx, name, fn, hard=False)
            if built and not no_index:  # unified is last
                for name, fn in on_unified:
                    step(ctx, name, fn, hard=False)
            step(ctx, "zenodo_lean", s_zenodo_lean, hard=False)
            if no_index:
                defer_after_index(root, today, ctx.new_keys, light)
                print("[unified] deferred (--no-index): the digests and the feed run with --after-index")
            else:
                step(ctx, "feed", s_feed, hard=False)  # after the digest and the Lean names it reports
        else:
            for n, _ in (*after, *on_unified, ("zenodo_lean", None), ("feed", None)):
                ctx.res[n] = {"status": "skipped", "line": "index/public not installed"}
                print(f"[{n}] skipped: index/public not installed")
        step(ctx, "ledger", s_ledger, hard=False)
        summary["installed"] = installed
    finally:
        if keep_stage:
            print(f"stage kept: {stage}")
        else:
            shutil.rmtree(stage, ignore_errors=True)
    summary["steps"] = ctx.res
    summary["stats"] = ctx.stats
    summary["since"] = ctx.since
    summary["fresh_sources"] = getattr(ctx, "fresh_sources", [])
    failed = [n for n, r in ctx.res.items() if r["status"] == "FAILED"]
    summary["failed"] = failed
    line = (f"summary: {ctx.stats['new_papers']} new papers, {ctx.stats['new_edges']} new edges, {ctx.stats['pdfs']} PDFs fetched, "
            f"{ctx.stats['indexed']} records indexed" + (f"; prior digest: {ctx.res['prior_digest']['line']}" if ctx.res.get("prior_digest", {}).get("line", "")[:1].isdigit() else "") + (f"; rediscovery: {ctx.res['rediscovery']['line']}" if ctx.res.get("rediscovery", {}).get("status") == "ok" and ctx.res["rediscovery"]["line"].startswith("week ") and datetime.date.fromisoformat(str(today)).weekday() == 0 else "") + (f"; FAILED: {', '.join(failed)}" if failed else ""))
    ld = root / "log" / "corpus_refresh"
    run_id = f"{today}-light-{(now or datetime.datetime.now()).strftime('%H%M')}" if light else today
    summary["slow"] = slow_steps(ld, ctx.res, light, run_id)
    if summary["slow"]:
        line += "; " + "; ".join(summary["slow"])
        for x in summary["slow"]:
            print(x)
    summary["summary"] = line
    print(line)
    try:
        ld.mkdir(parents=True, exist_ok=True)
        (ld / f"{run_id}.json").write_text(json.dumps(summary, indent=1, default=str))
    except OSError as e:
        print(f"(could not write the log: {e})")
    return summary


def deferred_path(root: Path) -> Path:
    return Path(root) / "log" / "corpus_refresh" / "deferred.json"


def _load_deferred(root: Path) -> dict | None:
    try:
        return json.loads(deferred_path(root).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def defer_after_index(root: Path, today: str, new_keys: list, light: bool) -> None:
    """Remember what the post-index steps need; keys of an earlier run that never got its --after-index are kept."""
    old = _load_deferred(root) or {}
    keys = list(dict.fromkeys([*old.get("new_keys", []), *new_keys]))
    deferred_path(root).parent.mkdir(parents=True, exist_ok=True)
    fileio.atomic_write(deferred_path(root), json.dumps({"date": today, "new_keys": keys, "light": light and old.get("light", True)}))


def after_index(root: Path, lock_wait: float | None = None) -> int:
    """The steps a `--no-index` refresh left out, now that the unified index is built. Soft: a failing one only warns."""
    root = Path(root)
    if _load_deferred(root) is None:
        print("after-index: nothing deferred")
        return 0
    with fileio.locked(lock_path(root), timeout=LOCK_WAIT_S if lock_wait is None else lock_wait):
        d = _load_deferred(root)
        if d is None:
            return 0
        light = bool(d.get("light"))
        ctx = Ctx(root, root, d["date"], None, default_run, None)
        ctx.new_keys, ctx.light = list(d.get("new_keys", [])), light
        steps = [("history", s_history), ("prior_digest", s_prior_digest), ("rediscovery", s_rediscovery),
                 ("lts_watch", s_lts_watch), ("tagged", s_tagged), ("fringe_review", s_fringe_review)]
        if light:
            steps = [("prior_digest", s_prior_digest)]
        for name, fn in [*steps, ("feed", s_feed)]:
            step(ctx, name, fn, hard=False)
        deferred_path(root).unlink(missing_ok=True)
    return 0


def fringe_dry_run(cdir, get=None):
    """Sizes of the core fringe from the cache only (no network): what the step would admit, and what it cannot judge yet."""
    from principia import fringe
    try:
        rows, c = fringe.core_fringe(cdir, get or fringe.cached_get(offline=True), fringe.load_terms(), fringe.MAX_DEFAULT,
                                     fringe._known(cdir))
    except (OSError, ValueError) as e:
        return f"cannot measure: {e}"
    return (f"would admit {c['admitted']} of {c['candidates']} candidates (rejected: links {c['links']}, terms {c['terms']}, "
            f"core-filter {c['core_filter']}; no cached metadata {c['no_metadata']}, <= {c['api_calls_max']} API calls to judge them; capped {c['capped']})")


def refresh_main(argv):
    ap = argparse.ArgumentParser(prog="principia corpus refresh")
    ap.add_argument("--light", action="store_true", help="the in-between run: fresh sources, merge, index, prior digest (local only)")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--since", metavar="YYYY-MM-DD")
    ap.add_argument("--sources", metavar="a,b", help="fresh.py sources to poll (default all: arxiv,zenodo,hal,openalex,zbmath,crossref,s2,osf,figshare,hex,rst)")
    ap.add_argument("--keep-stage", action="store_true", help="keep the staging dir (debug)")
    ap.add_argument("--no-hop", action="store_true", help="skip the citation hop (backfilling one source)")
    ap.add_argument("--fringe", action="store_true", help="also run the core-fringe step (#260; off by default)")
    ap.add_argument("--no-index", action="store_true", help="skip the unified index build and the steps that read it (chores)")
    ap.add_argument("--after-index", action="store_true", help="only run the steps a --no-index run left out")
    a = ap.parse_args(argv)
    root = paths.data_root()
    if not (Path(root) / "work" / "corpus" / "snow.json").is_file():
        root = paths.ROOT
    if a.after_index:
        return after_index(Path(root))
    s = refresh(root, since=a.since, dry_run=a.dry_run, keep_stage=a.keep_stage, sources=a.sources, fringe=a.fringe, hop=not a.no_hop,
                light=a.light, no_index=a.no_index)
    return 1 if s.get("refused") or s.get("failed") else 0


def main(argv=None):
    av = list(sys.argv[1:] if argv is None else argv)
    if av and av[0] == "refresh":
        return refresh_main(av[1:])
    if av and av[0] == "triage":
        return triage_main(av[1:])
    if av and av[0] == "history":
        from principia import record_history
        return record_history.main(av[1:])
    if av and av[0] == "seed":
        from principia import corpus_seed
        return corpus_seed.main(av[1:])
    if av and av[0] == "feed":
        from principia import atom_feed
        return atom_feed.main(av[1:])
    if av and av[0] == "judge":
        from principia import feed_judge
        return feed_judge.main(av[1:])
    if av and av[0] == "zenodo-lean":
        from principia import zenodo_lean
        return zenodo_lean.main(av[1:])
    if av and av[0] == "lean-attached":
        from principia import lean_attached
        return lean_attached.main(av[1:])
    if av and av[0] == "ccc-ids":
        from principia import ccc_ids
        return ccc_ids.main(av[1:])
    if av and av[0] == "fringe":
        from principia import fringe
        return fringe.main(av[1:])
    if av and av[0] == "latex":
        from principia import latex_stmts
        return latex_stmts.main(av[1:])
    print(__doc__)
    return 0 if not av or av[0] in ("-h", "--help") else 2

"""Every PRINCIPIA_* environment variable, declared once.

The only module that reads (or sets) a PRINCIPIA_* name; tests/test_flags.py fails on any other file that does. Two kinds:

  config      where things live, who you are, switches for the environment (PRINCIPIA_WORKER, PRINCIPIA_CONFIG, ...).
  experiment  a ranking / indexing variant left from an A/B test. Declared once, here, with: name, default, choices, the
              backlog item that owns it (`item`), a decision (winner | undecided | loser-kept), the evidence (eval numbers and
              where the table is recorded), why a loser is kept, `retire_when` (the condition that deletes it) and a review
              date. Retire one at a time, gated on the eval (`./p flags --stale` lists the candidates); a retired name moves to
              RETIRED below, so setting it prints one stderr line ("retired, ignored") instead of failing.

  flags.get("PRINCIPIA_X")       parsed, validated value (env if set and non-empty, else the default)
  flags.source("PRINCIPIA_X")    "env" or "default"
  flags.override(name, value)    set (or, with None, clear) a flag in this process's environment
  flags.environ({name: value})   a copy of os.environ with those flags set, for subprocesses
  flags.experiments_line()       "experiments active: NAME=value, ..." for experiments set to a non-default value, else ""

Types: str (raw string, an empty value is kept: callers that treat '' as unset use `or`), bool (0/no/false/off, 1/yes/true/on),
int, float, choice (one of `choices`, case-folded when lower=True). Empty values of non-str types mean "unset".
`./p flags` lists them all (--json, --stale).
"""
import os
import sys
from dataclasses import dataclass
from datetime import date

_TRUE = ("1", "true", "yes", "on", "y")
_FALSE = ("0", "false", "no", "off", "n")


@dataclass(frozen=True)
class Flag:
    name: str
    kind: str                 # "config" | "experiment"
    type: type                # bool | int | float | str | "choice" (use choices=)
    default: object
    help: str
    owner_module: str
    choices: tuple = ()
    lower: bool = False       # choice: compare case-folded
    empty: object = None      # numeric: value for a set-but-empty variable (default: the default)
    added: str = "unknown"    # date of the commit that introduced it (git log -S)
    decision: str = ""        # experiments: "winner" | "undecided" | "loser-kept"
    evidence: str = ""        # experiments: the numbers behind the decision, with where they are recorded
    why_kept: str = ""        # experiments: why the losing / non-default side still exists
    review_by: str = None     # experiments: YYYY-MM-DD
    item: str = ""            # experiments: the backlog item that owns it (e.g. "#305")
    retire_when: str = ""     # experiments: the condition under which the flag and its losing branch are deleted


def _c(name, typ, default, help, owner, **kw):
    return Flag(name, "config", typ, default, help, owner, **kw)


def _x(name, typ, default, help, owner, decision, **kw):
    return Flag(name, "experiment", typ, default, help, owner, decision=decision, **kw)


FLAGS = [
    # ------------------------------------------------------------------ configuration
    _c("PRINCIPIA_WORKER", str, None, "your worker name (query log, `cost me`)", "principia/lit.py", added="2026-12-12"),
    _c("PRINCIPIA_DATA_ROOT", str, None, "checkout whose gitignored data (indexes, caches, config, library texts) to read; default: the main checkout in a worktree", "principia/paths.py", added="2026-12-19"),
    _c("PRINCIPIA_CHORES_DIR", str, None, "state + run logs of `./p chores` (default log/chores)", "principia/chores.py", added="2026-12-30"),
    _c("PRINCIPIA_CHORES_STEP", str, None, "set by `./p chores` for a step's commands: they may print one `CHORES-STATUS {json}` line", "principia/chores_status.py", added="2026-12-31"),
    _c("PRINCIPIA_CHORES_NOTIFY", str, None, "command `./p chores` runs on a non-zero exit, with the summary on stdin (nothing is sent anywhere by default)", "principia/chores.py", added="2026-12-31"),
    _c("PRINCIPIA_CONFIG", str, None, "path of the principia.toml to use", "principia/config.py", added="2026-12-10"),
    _c("PRINCIPIA_USER", str, None, "account user, overrides principia.toml", "principia/config.py", added="2026-12-10"),
    _c("PRINCIPIA_PROJECT", str, None, "project id, overrides principia.toml", "principia/config.py", added="2026-12-10"),
    _c("PRINCIPIA_EXPORT_DIR", str, None, "public export checkout for `./p pub` / `pubsync`", "principia/pub.py", added="2026-12-18"),
    _c("PRINCIPIA_PUBLISH_REPO", str, None, "public GitHub repo owner/name for code and snapshot releases (overrides principia.toml [publish] repo)", "principia/publish_config.py", added="2026-12-31"),
    _c("PRINCIPIA_PUBLISH_PAGES_URL", str, None, "GitHub Pages base of the public repo (overrides principia.toml [publish] pages_url)", "principia/publish_config.py", added="2026-12-31"),
    _c("PRINCIPIA_PUBLISH_SITE_URL", str, None, "live Farmhand site URL (overrides principia.toml [publish] site_url)", "principia/publish_config.py", added="2026-12-31"),
    _c("PRINCIPIA_PUBLISH_HF_REPO", str, None, "Hugging Face dataset owner/name (overrides principia.toml [publish] hf_repo)", "principia/publish_config.py", added="2026-12-31"),
    _c("PRINCIPIA_SECRETS_FILE", str, None, "secrets.env used by tools/pubcheck.sh (shell)", "tools/pubcheck.sh", added="2026-12-18"),
    _c("PRINCIPIA_SECRETS_ENV", str, None, "secrets.env read by `lit` (default ~/.config/principia/secrets.env)", "principia/lit.py", added="2026-12-11"),
    _c("PRINCIPIA_NO_SNAPSHOT", bool, False, "never download or import the public index snapshot", "principia/unified_export.py", added="2026-12-17"),
    _c("PRINCIPIA_SNAPSHOT_DIR", str, None, "cache dir of the downloaded index snapshot", "principia/unified_export.py", added="2026-12-17"),
    _c("PRINCIPIA_SNAPSHOT_URL", str, None, "base URL of the index snapshot release", "principia/unified_export.py", added="2026-12-17"),
    _c("PRINCIPIA_SNAPSHOT_FULL", bool, False, "force the full tarball on `lit sync` (no incremental refresh)", "principia/ghsnap.py", added="2026-12-17"),
    _c("PRINCIPIA_CODE_COMMIT", str, "", "HEAD recorded in the snapshot manifest (public repo head, set by tools/publish_index.sh)", "principia/unified_export.py", added="2026-12-17"),
    _c("PRINCIPIA_INDEX_VERSION", str, "", "version string written to the snapshot manifest (default <FORMAT>.<today>; tools/publish_index.sh passes the numbered one)", "principia/index_release.py", added="2026-12-19"),
    _c("PRINCIPIA_INDEX_RELEASE", str, "", "dated release tag recorded in the snapshot manifest (tools/publish_index.sh)", "principia/index_release.py", added="2026-12-19"),
    _c("PRINCIPIA_NO_UPDATE_CHECK", bool, False, "silence the daily 'your checkout is behind' line", "principia/update_check.py", added="2026-12-17"),
    _c("PRINCIPIA_UNIFIED_DB", str, None, "path of unified.sqlite (default: next to the corpus index, main checkout in a worktree)", "principia/unified.py", added="2026-12-17"),
    _c("PRINCIPIA_WEB_INDEX", str, None, "directory of a Farmhand web build (unified_public.sqlite + bootstrap.json) for ./p farmhand search", "principia/webquery.py", added="2026-12-24"),
    _c("PRINCIPIA_UNIFIED_WORK", str, None, "work/ directory the unified index ingests", "principia/unified.py", added="2026-12-17"),
    _c("PRINCIPIA_CORPUS_INDEX", str, None, "corpus INDEX.jsonl to use (tests and custom corpora)", "principia/corpus.py", added="2026-12-14"),
    _c("PRINCIPIA_CORPUS_LIBRARY", str, None, "library dir of the corpus", "principia/corpus.py", added="2026-12-14"),
    _c("PRINCIPIA_CORPUS_FTS", str, None, "path of the corpus body index fts.sqlite", "principia/corpus_fts.py", added="2026-12-14"),
    _c("PRINCIPIA_CORPUS_AUTOBUILD", bool, True, "build the corpus FTS index on first use (0 turns it off)", "principia/corpus.py", added="2026-12-15"),
    _c("PRINCIPIA_LATEX_STATEMENTS", str, None, "latex_statements.jsonl store to overlay on the corpus (default: next to the index; 0 turns it off)", "principia/latex_stmts.py", added="2026-12-19"),
    _c("PRINCIPIA_CORPUS_FRINGE", str, None, "corpus fringe store fringe.jsonl (tests and custom corpora)", "principia/fringe.py", added="2026-12-20"),
    _c("PRINCIPIA_CARDS", str, None, "result cards file", "principia/cards.py", added="2026-12-15"),
    _c("PRINCIPIA_SEEN", str, None, "seen-papers file ('' or '0' turns it off)", "principia/litsrc/seen.py", added="2026-12-17"),
    _c("PRINCIPIA_SWEEP_API", bool, False, "`prior sweep` lists new notes from Principia's API, not the local page cache", "principia/prior_sweep.py", added="2026-12-30"),
    _c("PRINCIPIA_NOTES_CACHE", str, None, "fetched-notes cache dir", "principia/internal_prior.py", added="2026-12-15"),
    _c("PRINCIPIA_INTERNAL_DB", str, None, "internal.sqlite of the old prior engine", "principia/internal_prior.py", added="2026-12-15"),
    _c("PRINCIPIA_EXT_DIR", str, None, "parent dir of local snapshots of external corpora", "principia/lit.py", added="2026-12-11"),
    _c("PRINCIPIA_LIT_CACHE", str, None, "lit fetch cache dir (share across worktrees)", "principia/lit.py", added="2026-12-12"),
    _c("PRINCIPIA_LIT_RECORD", str, None, "append every live source's answer to this JSONL (fixture for `lit_eval.py --all-offline`; local-only)", "principia/litsrc/replay.py", added="2026-12-19"),
    _c("PRINCIPIA_LIT_REPLAY", str, None, "answer live sources from this JSONL, no network (see PRINCIPIA_LIT_RECORD)", "principia/litsrc/replay.py", added="2026-12-19"),
    _c("PRINCIPIA_LIT_LOG", str, None, "query log read by tools/lit_eval2.py", "tools/lit_eval2.py", added="2026-12-17"),
    _c("PRINCIPIA_LIT_SLOW", bool, False, "patient mode: per-host pacing x3, 429/503 retried", "principia/lit.py", added="2026-12-12"),
    _c("PRINCIPIA_SYNC_MARGIN_GB", float, 1.0, "free disk kept beyond a source's peak in `lit sync`", "principia/lit_cover.py", added="2026-12-17"),
    _c("PRINCIPIA_PARTS_STATE", str, None, "partwatch state file (watchd uses its own)", "principia/partwatch.py", added="2026-12-12"),
    _c("PRINCIPIA_PARTS_CHANGES", str, None, "partwatch change log (watchd uses its own)", "principia/partwatch.py", added="2026-12-12"),
    _c("PRINCIPIA_JOB_MEM_MB", str, None, "job wrapper: memory cap in MB (set by `jobs run`)", "principia/jobs.py", added="2026-12-15"),
    _c("PRINCIPIA_JOB_MEM_POLL", str, None, "job wrapper: poll RSS (set by `jobs run`)", "principia/jobs.py", added="2026-12-15"),
    _c("PRINCIPIA_JOB_LOG", str, None, "job wrapper: log file (set by `jobs run`)", "principia/jobs.py", added="2026-12-15"),
    _c("PRINCIPIA_TEST_FREE_GB", str, None, "fake free-disk value (set by tests/conftest.py)", "principia/guard.py", added="2026-12-15"),
    _c("PRINCIPIA_AFFINE_CACHE", str, None, "cache dir of affine forests", "principia/affine/forest.py", added="2026-12-12"),
    _c("PRINCIPIA_TERNARY_ENGINE", "choice", "auto", "ternary core: C or the Python reference (auto: C when a compiler exists)",
       "principia/affine/ternary_gen.py", choices=("auto", "c", "python"), added="2026-12-14"),

    # ------------------------------------------------------------------ experiments
    _x("PRINCIPIA_INDEX", "choice", "", "force the partitioned (v2) or plain (v1) scoring everywhere; unset: automatic routing "
       "(v2 except for `prior` claim searches)", "principia/unified_parts.py", "undecided",
       choices=("", "v2", "2", "parts", "v1", "1", "plain", "off"), lower=True, added="2026-12-17",
       evidence="eval 17 Dec (#297): v2 lifts corpus .85->.90, local .73->.77, drops prior .47->.44 (docs/LIT-SEARCH.md)",
       why_kept="v1 is still the route for `prior` claim searches; the forced values are the A/B switch", review_by="2027-01-15",
       item="#297", retire_when="the partitioned index ships in the public snapshot and `prior` claim searches no longer lose on v2"),
    _x("PRINCIPIA_PARTS_NUMPRIOR", bool, True, "numeric-token channel of `./p prior` (0 turns it off)", "principia/corpus.py",
       "undecided", added="2026-12-17", evidence="eval 19 Dec (#351): on vs off identical on all 190 rows (the eval has no row only the numeric channel answers)", why_kept="no row can decide it either way",
       item="#297", retire_when="the eval gains a `prior` row only the numeric channel can answer, or a row it hurts"),
    _x("PRINCIPIA_UNIFIED_TUNE", str, "", "override ranking constants for tuning runs: 'QW=0.8,BODY_CAP=4'", "principia/unified.py",
       "winner", added="2026-12-17", evidence="no default behaviour of its own: the harness behind the RRF_K / RRF_QW / RRF_REL sweeps of #305 (K 3..60, trust .3..1: no change)", why_kept="tuning harness for tools/lit_eval.py; not for normal use",
       item="#351", retire_when="tools/lit_eval.py takes ranking constants as its own arguments (the harness replaces the env string)"),
    _x("PRINCIPIA_LIT_FUSION", "choice", "rrf", "`lit all` merge order: rrf (rank fusion) or fit (the fitted score)",
       "principia/unified.py", "undecided", choices=("rrf", "fit"), added="2026-12-18",
       evidence="offline `lit all` eval 19 Dec (#378, 50 replayed rows): gated RRF recall@10 .88, hit@1 .44, MRR .605, judged P@10 .531; fit .86, .42, .583, .543. The earlier 28-row lead for fit (#351) did not hold (docs/LIT-SEARCH.md, 'Offline `lit all` eval')",
       why_kept="fit is still slightly ahead on judged P@10 (.543 vs .531, about one query); RRF stays the default (#378)",
       item="#305", retire_when="the gated RRF matches `fit` on judged P@10 in `lit_eval --all-offline` (50 rows) as well, then `fit` and its code go"),
    _x("PRINCIPIA_LIT_ENGINE", "choice", "", "'old' runs the pre-#276 per-source search path (also `--engine old`)",
       "principia/unified.py", "loser-kept", choices=("", "unified", "old"), lower=True, added="2026-12-17",
       evidence="unified index is the default since #276",
       why_kept="the documented fallback when the snapshot download fails (unified.engine() says so on stderr); removal is a cleanup item (work/review/indexing.md #1)",
       review_by="2027-01-15",
       item="#276", retire_when="the snapshot download no longer fails in practice and work/review/indexing.md #1 removes the old path"),
    _x("PRINCIPIA_PRIOR_ROSETTA", "choice", "cards", "`prior` claim expansion from ROSETTA: cards (card-lane synonym groups), jargon (project terms of "
       "docs/ROSETTA.md swapped for outside terms, searched as extra claim sentences), both", "principia/corpus.py", "undecided",
       choices=("off", "cards", "jargon", "both"), lower=True, added="2026-12-19",
       evidence="prior eval 19 Dec (#354): cards lifts the second Steiner wording miss -> rank 1 and drops no row; jargon changes no row of 41 (23 mapped terms); both = cards",
       why_kept="jargon stays off: no measured gain; the switch is how a wider jargon.py map is tested", item="#354",
       retire_when="a wider jargon.py map shows a gain on the prior eval (then jargon on too), or the jargon branch is deleted"),
    _x("PRINCIPIA_PRIOR_ENGINE", "choice", "unified", "`prior`'s notes engine: unified index or old (internal.sqlite)",
       "principia/internal_prior.py", "loser-kept", choices=("unified", "old"), added="2026-12-17",
       evidence="unified is the default (e257e31b); `tools/prior_eval.py` covers the unified path only",
       why_kept="old path still tested and used when no unified index exists (work/review/indexing.md #1)", review_by="2027-01-15",
       item="#276", retire_when="every checkout has a unified index and the old internal.sqlite path is deleted (work/review/indexing.md #1)"),
]

# Retired experiments: name -> one line (what replaced it, where the numbers are). Setting one only prints a stderr line.
RETIRED = {
    "PRINCIPIA_PARTS_BLEND": "now the constant unified_parts.BLEND = 0.7: 0, 0.35 and 1 lose 9, 7 and 12 rows (#351, docs/LIT-SEARCH.md 'Measured')",
    "PRINCIPIA_PARTS_MERGE": "cov is the only merge: raw and norm lost 7 and 10 rows in six groups (#351, docs/LIT-SEARCH.md 'Measured')",
    "PRINCIPIA_PARTS_NOTES": "deleted: chunked note scoring for `prior` lost a row for +.003 note MRR (#351, docs/LIT-SEARCH.md 'Measured')",
    "PRINCIPIA_BM25F": "deleted: no BM25F / BM25+ / BM25L / tf-idf variant beat FTS5's weighted bm25() on the eval (#302, #351, docs/LIT-SEARCH.md)",
    "PRINCIPIA_DF_MAX": "now the constant unified.DF_MAX = 0.30: 1.31 -> 1.09 s per note, every eval row unchanged (#351, docs/PRIOR-SWEEP.md)",
}

_BY_NAME = {f.name: f for f in FLAGS}
NAMES = tuple(_BY_NAME)


def declared(name):
    """The Flag for a name; KeyError naming the flag when it is not declared."""
    try:
        return _BY_NAME[name]
    except KeyError:
        raise KeyError(f"undeclared flag {name!r}: add it to principia/flags.py FLAGS") from None


def _parse(f, raw):
    """Parse the raw string of an env var that is set (not None)."""
    if f.type is str:
        return raw
    s = raw.strip()
    if s == "":
        return f.default if f.empty is None else f.empty
    try:
        if f.type is bool:
            if s.lower() in _TRUE:
                return True
            if s.lower() in _FALSE:
                return False
            raise ValueError
        if f.type is int:
            return int(s)
        if f.type is float:
            return float(s)
        v = s.lower() if f.lower else s
        if f.choices and v not in f.choices:
            raise ValueError
        return v
    except ValueError:
        allowed = ("one of " + ", ".join(repr(c) for c in f.choices)) if f.choices else (
            "0/1/yes/no/true/false/on/off" if f.type is bool else f"a {f.type.__name__}" if f.type in (int, float) else "a string")
        raise ValueError(f"{f.name}={raw!r} is not valid; allowed: {allowed} (default {f.default!r})") from None


def get(name, env=None):
    """Value of a flag: parsed from `env` (default os.environ) when set, else its default. KeyError for an undeclared name,
    ValueError (naming flag, value and what is allowed) for a bad value."""
    f = declared(name)
    raw = (os.environ if env is None else env).get(name)
    return f.default if raw is None else _parse(f, raw)


def is_set(name, env=None):
    declared(name)
    return (os.environ if env is None else env).get(name) is not None


def source(name, env=None):
    """'env' when the variable is set (even empty), else 'default'."""
    return "env" if is_set(name, env) else "default"


def override(name, value):
    """Set a flag in this process's environment (None clears it). The value is validated first."""
    f = declared(name)
    if value is None:
        os.environ.pop(name, None)
        return
    raw = str(value)
    _parse(f, raw)
    os.environ[name] = raw


def environ(overrides, base=None):
    """A copy of os.environ (or `base`) with flags set, for a subprocess. None values clear the flag."""
    env = dict(os.environ if base is None else base)
    for name, value in overrides.items():
        f = declared(name)
        if value is None:
            env.pop(name, None)
        else:
            _parse(f, str(value))
            env[name] = str(value)
    return env


def active_experiments(env=None):
    """{name: value} of experiments whose variable is set to something other than the default."""
    out = {}
    for f in FLAGS:
        if f.kind != "experiment" or not is_set(f.name, env):
            continue
        v = get(f.name, env)
        if v != f.default:
            out[f.name] = v
    return out


def experiments_line(env=None):
    """'experiments active: NAME=value, ...' or '' when every experiment is at its default."""
    act = active_experiments(env)
    if not act:
        return ""
    return "experiments active: " + ", ".join(f"{k}={v}" for k, v in act.items())


def announce(env=None, file=None):
    """Print the experiments line to stderr (once per distinct line per process) and return the dict for --json."""
    for name, why in RETIRED.items():
        if (os.environ if env is None else env).get(name) is not None and _SAID.get(name) is None:
            _SAID[name] = True
            print(f"principia: {name} is retired and ignored ({why})", file=file or sys.stderr)
    act = active_experiments(env)
    line = experiments_line(env)
    if line and _SAID.get(line) is None:
        _SAID[line] = True
        print(line, file=file or sys.stderr)
    return act


_SAID = {}


def rows(env=None):
    """One dict per flag, current value and where it came from."""
    out = []
    for f in FLAGS:
        out.append({"name": f.name, "kind": f.kind, "type": "choice" if f.type == "choice" else f.type.__name__,
                    "default": f.default, "value": get(f.name, env), "source": source(f.name, env),
                    "choices": list(f.choices), "owner": f.owner_module, "added": f.added, "decision": f.decision,
                    "evidence": f.evidence, "why_kept": f.why_kept, "review_by": f.review_by, "item": f.item, "retire_when": f.retire_when, "help": f.help})
    return out


def stale(today=None):
    """Experiments past review_by, or undecided without evidence."""
    t = (today or date.today()).isoformat()
    out = []
    for f in FLAGS:
        if f.kind != "experiment":
            continue
        why = []
        if f.review_by and f.review_by < t:
            why.append(f"past review_by {f.review_by}")
        if f.decision == "undecided" and not f.evidence:
            why.append("undecided, no evidence")
        if not f.item or not f.retire_when:
            why.append("no owner item / retire_when")
        if why:
            out.append((f, "; ".join(why)))
    return out


def main(argv):
    import argparse
    import json
    ap = argparse.ArgumentParser(prog="p flags", description="Every PRINCIPIA_* environment flag: kind, value, decision, evidence.")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--stale", action="store_true", help="experiments past review_by, or undecided with no evidence")
    ap.add_argument("--experiments", action="store_true", help="only experiments")
    ap.add_argument("--set", action="store_true", help="only flags set in the environment")
    a = ap.parse_args(argv)
    if a.stale:
        st = stale()
        if a.json:
            print(json.dumps([{"name": f.name, "decision": f.decision, "why": why, "review_by": f.review_by} for f, why in st], indent=1))
        else:
            for f, why in st:
                print(f"{f.name}  [{f.decision}]  {why}")
            if not st:
                print("no stale experiments")
        return 0
    rs = rows()
    if a.experiments:
        rs = [r for r in rs if r["kind"] == "experiment"]
    if a.set:
        rs = [r for r in rs if r["source"] == "env"]
    if a.json:
        print(json.dumps({"flags": rs, "experiments_active": active_experiments()}, indent=1, default=str))
        return 0
    for r in rs:
        line = f"{r['name']}  {r['kind']}  = {r['value']!r} ({r['source']})"
        if r["kind"] == "experiment":
            line += f"  decision={r['decision']}  item={r['item'] or '-'}  review_by={r['review_by'] or '-'}"
            if r["evidence"]:
                line += f"\n    evidence: {r['evidence']}"
            if r["retire_when"]:
                line += f"\n    retire when: {r['retire_when']}"
        print(line)
    n_x = sum(1 for r in rs if r["kind"] == "experiment")
    print(f"\n{len(rs)} flags ({n_x} experiments, {len(rs) - n_x} config); `./p flags --stale`, `--json`")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

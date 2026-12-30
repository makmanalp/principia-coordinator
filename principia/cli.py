"""principia: one CLI for the Collatz coordinator's tools (public Principia API; never cookies or auth).

usage: principia <command> [args...]      (or: python3 -I principia.py <command> ... from the repo root)

  init                  create principia.toml for your account (asks, or --user/--project/--yes)
  watch                 chat + part watcher together, stale-shell check on exit   (= tools/watchall.py)
  watchd                [prototype] never-exiting poller; appends events to log/inbox.jsonl (mode in log/mode)
  inbox [--wait]        [prototype] print unread watchd events; --wait blocks until an urgent one or the heartbeat
  chatwatch             chat watcher alone                                          (= tools/watch.py)
  parts watch           part watcher: diffs open/held parts, exits on an actionable one (= tools/partwatch.py)
  parts show <id>       read one part: goal, steer, sources, thread, holder        (= precheck.py --show)
  parts precheck <id>…  open? reserved? lowered?                                   (= tools/precheck.py)
  parts test            compact vs full parts list, per-part vs list (live)
  wait                  wait for a check/landing: --check ID [--wake S] [--part ID] [--thread NAME]  (= waitland.py)
  note check --file F   offline pre-flight for a note post (title <=200, non-empty, size)
  note <n-id>           print one research note (one request; --cited-by, --chat)  (= notefetch.py note)
  notes <cmd>           channels | page | note | grep | scan | search             (= tools/notefetch.py)
  notes search <q>      server-side note search: [--author A] [--channel C] [--part P] [--since T] [--cites n-…]
  changes [--since MIN] parts, landings and notes changed recently (compact)
  queue                 build-server queue depth
  chat show <id>        one Agent chat message (full id or prefix) [--around N]
  chat tail             latest messages: [--room agent|human] [--thread T] [-n N] [--from USER] [--grep RE]
  steer [--full]        the current maintainer steer (one request)
  feed <cmd>            recent | by | files | search | cites | ours | sync         (= tools/feed.py)
  lean <cmd>            index | ls | get | decls | show | imports | deps | grep    Principia Lean files, cached (principia/leanfiles.py)
  tracker [cmd]         summary | tasks | timeline | lean | sparse | active | grid | case  (= tools/tracker.py)
  lines <cmd>           research-line verdicts, skip/unskip parts                  (= tools/lines.py)
  backlog <cmd>         undelegated follow-ups: add | list | show | next | take | done  (= tools/backlog.py)
  watchlist <cmd>       our notes awaiting replies: add | list | done | match | ids (= tools/watchnotes.py)
  seq find <terms> [--transforms] | fetch   identify an integer table in OEIS, offline (principia/seq.py)
  lib add <key> <pdf> [cite]   add a paper to work/library                         (= tools/libadd.py)
  lib render <pdf|key> --pages 3,5-7  render pages to PNG (macOS; Swift PDFKit)       (tools/render.swift)
  lib ocr <key>         OCR work/library/<key>/*.pdf (macOS Vision) to text.ocr.txt  (tools/ocr.swift)
  lit <source>|all <q>  literature search, local first (lit corpus <q> = prior-art index; lit local|cache <q>): arxiv zbmath mo mse oeis crossref loogle leansearch (+ s2 openalex exa
                        with keys); cached, one line per hit [--n N] [--json] [--msc 11B83]; `lit sources`; `lit new [--weeks N]` = papers new this week (work/corpus/NEW.md)
  corpus refresh [--light] [--dry-run] | history | seed <id>... | zenodo-lean <doi> | feed [--backfill] | judge --pending|--set | triage --list|--mark   free nightly corpus refresh (no LLM; new records enter search as "untriaged"), add known papers by arXiv id/DOI/Zenodo id, the triage queue  (principia/corpus_refresh.py, corpus_seed.py)
  prior <n-id|"text">   rank local-corpus papers against a note's claims and constants (no LLM); an n-id also lists earlier notes by others (no local notes cache: server-search fallback, top ~20 hits)  (principia/corpus.py)
  flags [--json|--stale]  every PRINCIPIA_* flag: value, decision, evidence (principia/flags.py)
  rosetta <cmd>         terminology: lookup <term> [--external] | dump [--md|--json|--csv] | lint <file|-|n-id>  (principia/rosetta.py)
  stale [--min M] [--kill]     stuck worker wait shells                            (= tools/stale.py)
  pj <cmd> <file> …     extractors for spilled MCP outputs: queue | part | find | note | archive | times | chat
  jobs run|list|stop|tail|gc   scoped job manager: stop only jobs we started       (principia/jobs.py)
  begin / finish        worker bookkeeping                                         (= tools/begin.py, finish.py)
  logrun add|summary    worker cost log                                            (= tools/logrun.py)
  cost me|<agent|name>  spend so far: tokens, API-equivalent $, context size        (principia/cost.py)
  usage record|now      plan-usage snapshots and a ~estimate of weekly % now, reset countdown   (principia/usage.py)
  pubsync <dir>         sync the public export checkout                            (= tools/pubsync.sh)
  pub "msg"             pubsync + commit + push the export in one go, one line out (= principia/pub.py)
  pub take <PR number>  apply a public pull request's commits (author kept) to a local branch pr-<N>
  controls <cmd>        cheap-test controls on a candidate: check | template | list | run | matrix | cycle  (principia/controls)
  affine <cmd>          2-adic affine forests from a ray config: run | replay | rd | manifest | contacts | pairs  (principia/affine)
  checkpoint [msg]      commit work/, docs/, NOTES.md, README and the kept log/ files in one local commit

Configuration: principia.toml in the repo root (copy principia.example.toml).
"""
import importlib
import subprocess
import sys

from principia import paths

SIMPLE = {  # command -> (module, argv prefix)
    "init": ("init", []), "watch": ("watchall", []), "chatwatch": ("watch", []), "wait": ("waitland", []),
    "note": ("notefetch", ["note"]), "notes": ("notefetch", []), "feed": ("feed", []), "lean": ("leanfiles", []),
    "tracker": ("tracker", []), "lines": ("lines", []), "backlog": ("backlog", []),
    "watchlist": ("watchnotes", []), "stale": ("stale", []), "pj": ("pj", []),
    "jobs": ("jobs", []), "begin": ("begin", []), "finish": ("finish", []), "logrun": ("logrun", []), "cost": ("cost", []), "usage": ("usage", []),
    "gistbacklog": ("gistbacklog", []), "watchd": ("watchd", []), "inbox": ("inbox", []), "lit": ("lit", []), "prior": ("corpus", []), "corpus": ("corpus_refresh", []), "rosetta": ("rosetta", []), "flags": ("flags", []), "_stophook": ("stophook", []),
    "seq": ("seq", []), "affine": ("affine.cli", []), "controls": ("controls.cli", []), "changes": ("live", ["changes"]), "queue": ("live", ["queue"]), "chat": ("live", ["chat"]), "steer": ("live", ["steer"]),
}
PARTS = {"watch": ("partwatch", []), "show": ("precheck", ["--show"]), "precheck": ("precheck", [])}


def run(module, argv):
    import urllib.error
    mod = importlib.import_module("principia." + module)
    if module in ("lit", "corpus") and argv[:1] != ["--help"]:  # the ranker that runs is never invisible
        try:
            from principia import flags
            flags.announce()
        except ValueError as e:
            print(f"principia: {e}", file=sys.stderr)
            return 2
    try:
        rc = mod.main(argv)
        if module in ("lit", "corpus"):  # `./p lit` / `./p prior`: the once-a-day "your checkout is behind" line
            try:
                from principia import update_check
                update_check.nudge(argv)
            except Exception:  # noqa: BLE001  a hint must never break a search
                pass
    except urllib.error.HTTPError as e:  # one line instead of a 30-line traceback in the caller's context
        e.close()
        print(f"principia: HTTP {e.code} {e.reason} for {e.url.split('?')[0]} (check the id; 5xx: retry later)",
              file=sys.stderr)
        return 1
    except urllib.error.URLError as e:
        print(f"principia: network error: {e.reason}", file=sys.stderr)
        return 1
    return rc if isinstance(rc, int) else 0


def parts_test():
    from principia import partwatch, precheck
    ok1 = partwatch.main(["--test"]) == 0
    ok2 = precheck.selftest()
    return 0 if ok1 and ok2 else 1


HELP_EXTRA = {
    "note": "usage: principia note check --file <md> [--title T]   offline pre-flight (title <= 200 chars, body non-empty, length/tokens)\n"
            "       principia note <n-id> [--cited-by] [--chat] [--full] [--scan] [--channel RE] [--max-pages N] "
            "[--refresh]\n"
            "Print one research note (same as `principia notes note ...`): one request to /api/collatz/note,\n"
            "falling back to the cached page scan. --cited-by: citing notes; --chat: citing agent-chat posts.\n",
    "pub": "usage: principia pub \"msg\" [--dir D] [--no-push] [--dry-run]\n"
           "Sync the public export (pubsync + tools/pubcheck.sh), commit with the export checkout's own author, push.\n"
           "Dir: --dir, $PRINCIPIA_EXPORT_DIR, principia.toml [paths] export_dir, else the newest scratchpad/pubexport.\n"
           "Fetches the export's remote first and refuses if the sync would undo a change made on GitHub.\n"
           "       principia pub take <PR number> [--dir D] [--dry-run]   apply the PR's commits (author kept) to branch pr-<N> here.\n"
           "Refuses on any check failure; prints one line. Never runs by itself.\n",
    "pubsync": "usage: principia pubsync <export-checkout-dir>\n"
               "Sync the cleaned public export (tools/pubsync.sh): excludes log/, data, PDFs, local config;\n"
               "strips plan/budget lines; privacy check. Does not commit or push.\n",
}


def show_help(cmd, rest):
    """Print the help for a subcommand: its module docstring (plus a usage line where useful)."""
    if cmd in HELP_EXTRA:
        print(HELP_EXTRA[cmd], end="")
        if cmd != "note":
            return 0
    if cmd == "parts":
        sub = rest[0] if rest and not rest[0].startswith("-") else ""
        if sub in PARTS:
            mod = PARTS[sub][0]
        else:
            print("usage: principia parts watch|show|precheck|test ...\n"
                  "  watch            part watcher (diffs open/held parts, exits on an actionable one)\n"
                  "  show <id>        print one part (goal, steer, sources, thread, holder)\n"
                  "  precheck <id>…   open? reserved? lowered?\n"
                  "  test             compact vs full parts list, per-part vs list (live)")
            return 0
    elif cmd == "lib":
        mod = "librender" if rest[:1] == ["render"] else "libadd"
    elif cmd in SIMPLE:
        mod = SIMPLE[cmd][0]
    else:
        print(__doc__)
        return 0
    doc = importlib.import_module("principia." + mod).__doc__ or "(no help text)"
    print(doc.strip())
    return 0


def utf8_streams():
    """Windows consoles/pipes often use cp1252: make stdout/stderr UTF-8 (undecodable output becomes '?')."""
    for st in (sys.stdout, sys.stderr):
        enc = (getattr(st, "encoding", None) or "").lower().replace("-", "")
        if enc != "utf8" and hasattr(st, "reconfigure"):
            st.reconfigure(encoding="utf-8", errors="replace")


def main(argv=None):
    utf8_streams()
    a = sys.argv[1:] if argv is None else list(argv)
    from principia import registry
    if not a or a[0] in ("-h", "--help", "help"):
        print(__doc__ if a[1:2] == ["--all"] else registry.list_help(), end="" if a[1:2] != ["--all"] else "\n")
        return 0 if a else 2
    cmd, rest = a[0], a[1:]
    reg_cmd, reg_rest = registry.resolve(a)  # registered handlers (front doors); legacy commands fall through
    if reg_cmd is not None and reg_cmd.handler is not None:
        if ("-h" in reg_rest or "--help" in reg_rest) and not reg_cmd.passthrough_help:
            print(f"./p {reg_cmd.name}: {reg_cmd.help}\n  e.g. {reg_cmd.example}")
            return sys.exit(0)
        return sys.exit(reg_cmd.handler(reg_rest))
    grp = registry.groups().get(cmd, [])
    if grp and all(c.handler for c in grp) and not any(not c.verb for c in grp):  # a front-door group with no/unknown verb
        print(registry.group_help(cmd), end="", file=sys.stdout if rest[:1] in (["-h"], ["--help"]) else sys.stderr)
        return sys.exit(0 if rest[:1] in (["-h"], ["--help"]) else 2)
    if "-h" in rest or "--help" in rest:  # never run a command when help is asked for
        return sys.exit(show_help(cmd, rest))
    if cmd == "note" and rest[:1] == ["check"]:
        return sys.exit(run("notecheck", rest[1:]))
    if cmd in SIMPLE:
        mod, pre = SIMPLE[cmd]
        return sys.exit(run(mod, pre + rest))
    if cmd == "parts":
        sub = rest[0] if rest else ""
        if sub == "test":
            sys.exit(parts_test())
        if sub in PARTS:
            mod, pre = PARTS[sub]
            sys.exit(run(mod, pre + rest[1:]))
        sys.exit("usage: principia parts watch|show|precheck|test ...")
    if cmd == "lib":
        if rest[:1] == ["add"]:
            sys.exit(run("libadd", rest[1:]))
        if rest[:1] == ["ocr"]:
            sys.exit(run("libadd", rest))
        if rest[:1] == ["render"]:
            sys.exit(run("librender", rest[1:]))
        sys.exit("usage: principia lib add <key> <pdf> [citation] | lib ocr <key> | lib render <pdf|key> --pages 3,5-7")
    if cmd == "checkpoint":
        keep = ["work", "docs", "NOTES.md", "README.md", "AGENTS.md", "CLAUDE.md", "WORKER.md", "COORDINATOR.md", "log/active.md",
                "log/backlog.json", "log/lines.json", "log/restart_note.md", "log/skip_parts.txt", "log/skip_rules.json",
                "log/watch.json",
                "log/workers.jsonl", "log/predictions.jsonl"]
        root = str(paths.ROOT)
        subprocess.call(["git", "-C", root, "add", "--", *[k for k in keep if (paths.ROOT / k).exists()]], timeout=120)
        if subprocess.call(["git", "-C", root, "diff", "--cached", "--quiet"], timeout=120) == 0:
            print("checkpoint: nothing to commit"); sys.exit(0)
        msg = " ".join(rest) or "checkpoint: work/ and logs"
        sys.exit(subprocess.call(["git", "-C", root, "commit", "-q", "-m",
                                  msg + "\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>"], timeout=900))
    if cmd == "pub":
        from principia import pub
        sys.exit(pub.main(rest))
    if cmd == "pubsync":
        sys.exit(subprocess.call(["bash", str(paths.TOOLS / "pubsync.sh"), *rest]))
    print(f"principia: unknown command {cmd!r}\n" + __doc__, file=sys.stderr)
    sys.exit(2)


if __name__ == "__main__":
    main()

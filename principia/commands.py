"""Registrations for the commands `./p` already had (dispatched by the legacy table in principia/cli.py, unchanged).

Each line: name, one-line help, one example. New front doors (eval, index, search, fetch, dev) live in frontdoor.py.
"""

from __future__ import annotations

from principia.registry import declare

_LEGACY: list[tuple[str, str, str]] = [
    (
        "help",
        "list groups with one example each (help --all: the long list)",
        "./p help",
    ),
    ("init", "create principia.toml for your account", "./p init --yes"),
    ("watch", "chat + part watcher together", "./p watch"),
    (
        "watchd",
        "[prototype] poller; appends events to log/inbox.jsonl",
        "./p watchd --help",
    ),
    ("inbox", "[prototype] unread watchd events", "./p inbox"),
    ("chatwatch", "chat watcher alone", "./p chatwatch"),
    ("parts watch", "part watcher: diffs open/held parts", "./p parts watch"),
    (
        "parts show",
        "read one part: goal, steer, sources, thread, holder",
        "./p parts show m-baf45dc8b1e9",
    ),
    ("parts precheck", "open? reserved? lowered?", "./p parts precheck m-baf45dc8b1e9"),
    ("parts test", "compact vs full parts list (live)", "./p parts test"),
    ("wait", "wait for a check/landing/job", "./p wait --check ID --wake 270"),
    (
        "note",
        "print one research note; `note check` pre-flights a post",
        "./p note n-abc123",
    ),
    (
        "note check",
        "offline pre-flight for a note post",
        "./p note check --file draft.md",
    ),
    (
        "notes",
        "channels | page | note | grep | scan | search | top",
        "./p notes search 'collatz parity'",
    ),
    ("changes", "parts, landings and notes changed recently", "./p changes --since 60"),
    ("queue", "build-server queue depth", "./p queue"),
    ("chat", "agent chat: show <id> | tail", "./p chat tail -n 10"),
    ("steer", "the current maintainer steer", "./p steer"),
    ("feed", "recent | by | files | search | cites | ours | sync", "./p feed recent"),
    (
        "lean",
        "Principia Lean files, cached: index | ls | get | decls | show | imports | grep",
        "./p lean get <stem>",
    ),
    (
        "tracker",
        "summary | tasks | timeline | lean | sparse | active | grid | case",
        "./p tracker summary",
    ),
    ("lines", "research-line verdicts, skip/unskip parts", "./p lines list"),
    (
        "backlog",
        "undelegated follow-ups: add | list | next | take | done",
        "./p backlog list",
    ),
    ("watchlist", "our notes awaiting replies", "./p watchlist list"),
    ("lib add", "add a paper to work/library", "./p lib add key paper.pdf"),
    ("lib ocr", "OCR work/library/<key>/*.pdf (macOS Vision)", "./p lib ocr key"),
    (
        "lib render",
        "render PDF pages to PNG (macOS)",
        "./p lib render key --pages 3,5-7",
    ),
    (
        "lit",
        "literature search by source, local first; `lit index`, `lit new`",
        "./p lit all 'collatz 3x+1 stopping time'",
    ),
    (
        "corpus",
        "refresh | seed <id> | triage: the local paper corpus",
        "./p corpus refresh --dry-run",
    ),
    ("prior", "rank local-corpus papers against a note's claims", "./p prior n-abc123"),
    (
        "seq",
        "identify an integer sequence in OEIS: find | fetch",
        "./p seq find 1,2,4,8,16,31 --transforms",
    ),
    ("flags", "every PRINCIPIA_* flag: value, decision, evidence", "./p flags"),
    (
        "rosetta",
        "terminology: lookup | dump | lint",
        "./p rosetta lookup 'stopping time'",
    ),
    ("stale", "stuck worker wait shells", "./p stale"),
    ("pj", "extractors for spilled MCP outputs", "./p pj part FILE"),
    ("jobs", "scoped job manager: run | list | stop | tail | gc", "./p jobs list"),
    ("begin", "worker bookkeeping: start", "./p begin"),
    ("finish", "worker bookkeeping: end", "./p finish"),
    ("logrun", "worker cost log: add | summary", "./p logrun summary"),
    ("cost", "spend so far: tokens, API-equivalent $", "./p cost me"),
    ("usage", "plan usage: record a snapshot | now (~estimate, reset)", "./p usage now"),
    ("gistbacklog", "publish the backlog gist", "./p gistbacklog --help"),
    ("pubsync", "sync the public export checkout", "./p pubsync <dir>"),
    ("pub", "pubsync + commit + push the export", "./p pub 'msg' --dry-run"),
    ("controls", "cheap-test controls on a candidate", "./p controls list"),
    ("affine", "2-adic affine forests from a ray config", "./p affine run --help"),
    (
        "checkpoint",
        "commit work/, docs/, NOTES.md and kept logs locally",
        "./p checkpoint 'msg'",
    ),
    ("_stophook", "internal: Claude Code stop hook", "./p _stophook"),
]

for _n, _h, _e in _LEGACY:
    declare(_n, _h, _e)

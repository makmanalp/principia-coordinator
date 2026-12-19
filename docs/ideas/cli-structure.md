# CLI structure sketch (user idea, 19 Dec)

Goal: one front door, `./p <group> <verb>`, instead of agents calling `python3 -I tools/x.py` or `work/corpus/y.py` directly.
Stdlib only (argparse subparsers). Today 37 scripts sit in tools/ and work/corpus/; the docs call about 30 of them by path
(top: tools/lit_eval.py 11 times, lines.py 10, backlog.py 10, publish_index.sh 8).

## Shape: noun, then verb

```
p search <query>            # same contract as today's p lit all (user 19 Dec); p lit stays as an alias
    --source arxiv,zbmath   # any lit source; default: local index + fast live sources
    --scope local|corpus|all --n 20 --json --expand --brief
p fetch <id|doi|arxiv|url>  # one front door for "get this to disk"
    n-…  -> note text        lean:<stem> -> .lean file      doi:/arxiv: -> library (local only)
    part ids -> part card    rstation:collatz_181 -> library
p prior <note|text|-> [--sweep --since-last] [--internal]

p index build|stats|export|import|publish|db     # unified.py, fts, snapshot export, publish_index.sh, snapshot_to_sqlite
p corpus refresh|digest|triage|seed|ingest       # fresh.py, new_digest.py, ingest.py, corpus_seed
p lib add|show|link|ocr|render|summary           # libadd, library_link.py, ocr.swift, render.swift
p eval lit|prior|check|baseline|judge            # lit_eval.py, lit_eval2.py, prior_eval.py

p notes get|search|scan|top                      # Principia reads (note, notes, notefetch, notetop)
p parts show|list|changes
p chat read|digest
p lean get|index|check
p queue / p inbox / p watch run|status           # watchd, watchnotes, partwatch, watchall, tracker

p jobs run|list|stop|wait                        # wait also takes --check
p work begin|finish|cost|log                     # begin.py, finish.py, logrun.py, cost
p backlog list|show|add|edit|take|done           # tools/backlog.py
p lines …  p controls …  p affine …  p flags  p rosetta …
p pub push|check|sync                            # pub, pubcheck.sh, pubsync.sh
p dev test|lint|hooks                            # pytest gate, ruff/ty, install_hooks
```

## Rules

- Each command declares itself once, next to its code: a small registry (`@command("index build", help=..., example=...)`)
  that the dispatcher reads. No central table to keep in step.
- Every read command takes `--json`; human output is the default. Errors name the bad value and the fix.
- `p help` lists groups with one example each; `p <group> --help` lists verbs.
- Old paths keep working as shims for a while: they run the new command and print one stderr line
  ("use `p eval check`"). Removed once the docs and briefs no longer mention them.
- A contract test runs `--help` for every command, and parses every `./p …` line in AGENTS.md, WORKER.md,
  COORDINATOR.md, docs/ and skills/ so the docs can't drift from the CLI.

## Order

1. Registry + dispatcher, with the existing `./p` commands registered unchanged.
2. Move the most-called scripts first: eval, backlog, index/publish, lines.
3. `p search` and `p fetch` as the two new front doors (aliases of today's lit/note/lean/lib commands).
4. Update docs, skills and briefs; then the contract test; then retire shims.

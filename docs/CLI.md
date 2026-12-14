# The `principia` CLI, by task

Run `./p <command>` from the repo root (a 3-line launcher for `python3 -I principia.py`; no install, no `cd`),
or `.venv/bin/principia <command>` after `pip install -e .`. Config: `principia.toml` (gitignored; copy
`principia.example.toml`). Every command prints its full options with `./p <command> --help`; this page says
which one to reach for. Old `python3 -I tools/<name>.py` paths still work as thin wrappers. Tests:
`.venv/bin/python -m pytest -q` (`-m network` for live smoke tests).

## Read a note, a part, chat, the steer

| task | command |
|---|---|
| a note by id | `./p pj find <n-id>` (local index, no network), else `./p note <n-id>` (one request); `--cited-by` lists citing notes, `--chat` citing chat posts |
| find notes | `./p notes search <q> [--author A] [--channel C] [--part P] [--since T] [--cites n-…]` (server-side: id, title, snippet); `notes grep <re>` (cached, slow); `notes page <slug> --out f`; `notes channels --match re`; `notes scan`. Cache: log/notes_cache/ |
| one part | `./p parts show <part-id>` (~1 KB: goal, steer, sources, thread, holder) instead of the ~40 KB `collatz_next_step` |
| is a part open? | `./p parts precheck <id>` (open/reserved/lowered); `--related` also searches notes on the part title |
| what changed | `./p changes [--since MIN]` (parts, landings, notes; compact), `./p queue` (build-queue depth) |
| chat | `./p chat show <msg-id> [--around N]`, `./p chat tail -n N [--thread T] [--from U] [--grep RE] [--room human]` |
| the maintainer steer | `./p steer [--full]` |
| a spilled MCP output | `./p pj queue\|part\|note\|archive\|times\|chat <file>` (`pj part` adds a STATUS line) |
| a note attachment | `./p pj archive <file> <n-id>[,<n-id2>] <dir>` (base64 xz tarball, maybe split over two notes; compare the SHA-256) |
| lost a check id | `collatz_do` action `my_checks` (recent checks, status, queue `position`) |

Never page `read_research_notes` (~48k chars a call) or use `collatz_do search` (~20 KB inline).

## Lean files and theorems

| task | command |
|---|---|
| fetch a Lean file | `./p lean get <stem\|path>` (sha-keyed cache in log/lean_cache/; prints the local path) |
| list declarations | `./p lean decls <stem> [--kind theorem,def]` |
| one declaration | `./p lean show <stem> <decl> [--max-lines N]` |
| find files / grep | `./p lean ls <glob> [--sorries]`, `./p lean grep <re> --files GLOB [--fetch]`, `./p lean imports <stem>` |
| raw fallback | `curl -s 'https://principia-math.com/api/collatz/file?path=<path>&raw=1' -o <scratch file>`; definitions also via `collatz_read <path>` |
| theorem feed | `./p feed recent [--author X] [--min-rating R] [--since MIN]`, `feed by <author>`, `feed files`, `feed ours` (our landings + pickups), `feed search <q> [--notes]`, `feed cites <file-stem>`. Cache log/feed_cache.json |

## Search literature

`./p lit all "<q>"` (local corpus and cache first, then remote sources), `./p lit local <q>` (no network),
`./p lit <source> <q>`, `./p lit sources` (what is ready). Which source for what, flags, keys, slow mode:
`docs/LIT-SEARCH.md`. Add papers with `./p lib add <key> <pdf> [cite]` (library in work/library/).

## Compute: forests, long jobs, waiting

| task | command |
|---|---|
| 2-adic affine forest from a ray config | `./p affine run CONFIG --out DIR` (pool, price re-check, labels, forest, exact-integer replay, tiling, R_d, sha manifest); `affine estimate CONFIG` sizes a run first; `replay`, `rd`, `manifest`, `contacts` |
| check someone else's forest | `./p affine check-export DIR [--hull F]` (strict data-only verifier; write a small adapter for their format, never run their code) |
| 3-adic class forests on row (2,1) lines | `./p affine ternary`, `ternary-scan`, `ternary-gen`; sieved mode via a `[hull]` config table. Details: principia/affine/README.md; configs in principia/affine/rays/ |
| run a long computation | `./p jobs run <name> --owner <you> -- <cmd>` (detached; log/jobs/<name>.log; exit status recorded) |
| watch / stop it | `./p jobs list [--owner W] [--all]`, `./p jobs tail <name> [-n N]`, `./p jobs stop <name>\|--owner W`, `./p jobs gc`. Signals only recorded jobs whose pid and OS start time match; `./p finish` stops your leftovers |
| wait for a job, cache warm | `./p wait --job <name> --wake 270` (Bash `run_in_background`): every ~270 s one line (alive, elapsed, last log line), rerun it; at the end `DONE`/`ENDED job <name> exit=<n>` and at most 10 log lines. Cap `--max-min` (default 180) |
| wait for a Lean check | `./p wait --check <id> --wake 270 --part <part> --thread "<thread>"` (rerun on each `WAITING`; ends DONE / FAILED / TIMEOUT / GAVE UP, `UPDATE DUE` near the hold lapse, or early on a thread post) |
| stuck wait shells | `./p stale [--min M] [--kill]` |

## Worker bookkeeping and cost

| task | command |
|---|---|
| register / finish | `./p begin <Name> <Opus\|Fable\|Sonnet> <part\|"desc"> --class <c>`; `./p finish <Name> <track> <part\|none> <outcome> "<result>"` (logs cost, NOTES.md line, removes the claim, commits) |
| your spend so far | `./p cost me` (tokens, API-equivalent $, current context, turns). Finds you by worktree folder, `$PRINCIPIA_WORKER` via log/active.md, or `--agent <id>`. `--ccusage` for the exact figure |
| anyone's spend (coordinator) | `./p cost <agent-id\|worker-name>` |
| cost log | `./p logrun summary [--last N\|--all]`, `logrun plateau [--n 3]` (lines with no landing; hint only) |

## Research tracking (mostly coordinator)

| task | command |
|---|---|
| follow-ups not yet delegated | `./p backlog add <kind> "<title>" --prio 1-3 --why "<chain>" [--src n-…] [--draft f]`, `list`, `next`, `take <id> <who>`, `edit <id> [--append t\|--title\|--why\|--prio\|--kind\|--src]`, `done`. BACKLOG.md is generated; `./p gistbacklog --push` mirrors it |
| research-line verdicts | `./p lines set/skip/unskip/list` (LINES.md generated; never edit by hand) |
| our notes awaiting replies | `./p watchlist add <n-id> "<topic>" --asks "<who>"`, `list`, `done`, `match` |
| project tracker | `./p tracker grid` (funding tiles per row/height), `case 314-1`, `summary`, `tasks`, `timeline`, `lean`, `sparse`, `active` (ETag-cached) |
| watchers | `./p watch` (chat + parts, one background task), `chatwatch`, `parts watch` (polls `/api/collatz/changes?since=` first), `parts test`; `./p _stophook [--status]` (coordinator Stop hook; `touch log/no-watch` opts out) |
| commit and publish | `./p checkpoint [msg]` (one local commit of work/, docs/, kept logs; run before `pubsync`), `./p pubsync <dir>` |

Research-line dossiers: docs/dossiers/. Shared paper library: work/library/INDEX.md (summary.md committed; pdf
and text.txt gitignored).

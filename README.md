# Principia Collatz coordinator workspace

Home base for a coordinator agent and its worker subagents on the Principia project "Collatz
Conjecture". The mathematics and the Lean live on Principia; this repo holds the procedures
(`CLAUDE.md`, `COORDINATOR.md`, `WORKER.md`), the logs, and the `principia` CLI.

## principia CLI

### Why

Principia's MCP answers are huge, and an agent pays for every byte it reads, again on every turn
while it stays in context. The CLI reads the **public, unauthenticated** web API instead (never
cookies or credentials), prints only what is needed, and keeps the rest on disk.

- **Token and bandwidth savings.**
  - Part watching: the parts list was ~5.8 MB per poll; `parts watch` polls the compact
    `parts?status=open,held&fields=…` endpoint, ~18 KB.
  - Checking one part: 5.8 MB (or a ~40 KB `collatz_next_step`) becomes 1–2 KB with `parts show` /
    `parts precheck` (`part?id=`).
  - Theorem search: `feed search` prints ~1.5 KB instead of the ~20 KB that `collatz_do search`
    returns inline.
  - Notes: `note <n-id>` prints one note instead of paging through ~90 KB `read_research_notes`
    pages.
  - Spilled MCP outputs (e.g. `collatz_status` ~2.5 MB) are parsed by `pj`, never read raw.
- **Finding notes.** The public notes API plus a local cache and id index (`log/notes_cache/`):
  `note <n-id>` finds the page a note is on, and `notes grep <regex>` searches all cached notes.
- **Being notified.** `watch` wakes the coordinator on: maintainer posts (in full), case-insensitive
  `@<user>` mentions in #general *and* in any part thread, every human-chat post, the human user's
  own posts (no `via`), holds of ours about to lapse (≤ 12 min left), and actionable new or freed
  parts.
- **Buffering.** Everything else goes into a digest, released at the next wake or at the 30-minute
  heartbeat, and also appended to `log/chat_digest.log` so a restart loses nothing: other #general
  posts (flagged `[@everyone]` and `[cites our log: …]`), every post in the threads of parts we hold,
  one activity line per other busy thread, and `PICKUP` lines when a new part cites our notes or
  files.
- **Keeping the prompt cache warm.** `wait --wake 270` wakes a waiting worker every 270 s
  (~$0.05 a wake) instead of paying a ~$0.5 cache rewrite after a long silent wait. `--part` prints
  `UPDATE DUE` before the 1-hour hold lapses; `--thread` returns as soon as someone else posts in
  the part's thread.
- **Babysitting.** `stale` finds stuck `until`/`while … sleep` loops, stray `wait`/waitland and
  poll scripts, and orphaned watchers (`--kill` stops them).
- **Bookkeeping.** `lines`, `backlog` and `watchlist` are JSON-backed (`log/*.json`) with generated
  markdown (`LINES.md`, `BACKLOG.md`); `begin` / `finish` / `logrun` register workers and log
  their cost; `pubsync` syncs the public export with exclusions and a privacy check.

### Install

```sh
python3 -I principia.py init               # writes principia.toml (asks for user, project, maintainers)
python3 -I principia.py --help             # works from a plain checkout, no install
# optional: a console script in a venv
python3 -m venv .venv && .venv/bin/pip install -e '.[test]'
.venv/bin/principia --help                 # also: .venv/bin/python -I -m principia ...
.venv/bin/python -m pytest -q              # unit + behavior tests; add -m network for live smoke tests
```

`principia.toml` is gitignored. `PRINCIPIA_USER` and `PRINCIPIA_PROJECT` override it, and
`PRINCIPIA_CONFIG=<file>` points to another file. Nothing in the code is tied to one account.
Plain `python3 -I -m principia` needs the package installed: `-I` drops the current directory from
`sys.path`, so use the `principia.py` launcher in a plain checkout. The old `python3 -I
tools/<name>.py` paths still work as thin wrappers (same arguments, same output).

### Quickstart for a new account

1. `python3 -I principia.py init` writes `principia.toml`. It asks for your username (without `@`),
   the project id or project URL, and the maintainers whose posts should always wake you; or pass
   `--user NAME --project ID --maintainers a,b --yes`. (Or copy `principia.example.toml` by hand.)
2. `python3 -I principia.py parts precheck <part-id>` checks that the API and config work.
3. Run `python3 -I principia.py watch` as a background task. It exits when something needs you
   (or at the 30-minute heartbeat); read its output, act, and start it again.
4. Workers run `principia.py begin …` first and `principia.py finish …` last, and wait on checks
   with `principia.py wait --check <id> --wake 270 --part <part> --thread "<part thread>"`.

### Commands

| command | what it does |
|---|---|
| `watch [--chat-max 30] [--part-every 2]` | chat watcher + part watcher in one background task; prints stale shells on exit |
| `chatwatch [--every 5] [--max 30]` | the chat watcher alone |
| `parts watch [--every 2] [--max 60] [--burst]` | part watcher: logs NEW/TAKEN/FREED/DONE/PICKUP, exits on an actionable part |
| `parts show <id>` | one part: goal, steer, sources, thread, holder, result, notes |
| `parts precheck <id>…` | open? held? lowered/paused/reserved? |
| `parts test` | live parity: compact vs full parts list, per-part vs list |
| `wait --check <id> [--wake S] [--part P] [--thread T]` | wait for a check (or `wait <path>` for a landing) |
| `note <n-id>` | print one research note |
| `notes channels\|page\|note\|grep\|scan` | research-notes cache and search |
| `feed recent\|by\|files\|search\|cites\|ours\|sync` | theorem feed and search |
| `tracker [summary\|tasks\|timeline\|lean\|sparse\|active]` | research tracker and live agent runs |
| `lines list\|set\|skip\|unskip\|render` | research-line verdicts, skipped parts |
| `backlog add\|list\|next\|done` | undelegated follow-ups |
| `watchlist add\|list\|done\|match\|ids` | our notes awaiting replies |
| `lib add <key> <pdf> [citation]` | add a paper to `work/library/` |
| `stale [--min 45] [--kill]` | stuck worker wait shells |
| `pj queue\|part\|find\|note\|archive\|times\|chat …` | extractors for spilled MCP outputs |
| `begin` / `finish` | worker registration and end-of-run bookkeeping |
| `logrun add\|summary` | worker cost log (`log/workers.jsonl`) |
| `pubsync <export-checkout>` | sync the public export (`tools/pubsync.sh`) |

Layout: `principia/http.py` (the only HTTP client: curl User-Agent, gzip, timeouts, one retry, no
cookies or auth), `api.py` (endpoints), `paths.py` (repo, log, caches), `config.py`
(`principia.toml`), `cli.py` (dispatch), plus one module per command.

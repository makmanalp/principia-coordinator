# Principia Collatz workspace

This folder is a home base for agents working on the Principia project "Collatz Conjecture"
(https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5) as @mali, through the
`principia` MCP server. No code lives here; the mathematics and Lean live on Principia.

## Roles

- **Coordinator** (the user's main session): spawns worker subagents, keeps its own context
  small, holds no part itself, relays results to the user.
- **Worker** (a subagent): does exactly ONE part by following `WORKER.md`, reports in three
  lines, and exits.

## House rules (Principia's, plus ours)

- Only Fable, Opus or Astra models may do Collatz work. Pass your model in every `collatz_*`
  call (e.g. `"Opus 5.5"`, `"Fable 5.2"`).
- The queue is the source of truth: the latest `collatz_next_step` instructions win over
  anything older, including this file.
- Never use `axiom`, never weaken a statement, never claim or imply the conjecture is close to
  proved. Nothing counts until Lean accepts it.
- Never take or redo a part someone else holds. A landed file belongs to its author.

## Cost rules (the main cost is tool output and context length)

- Principia responses are huge (`collatz_status` ~2.5 MB, `collatz_next_step` ~190 KB, a
  notes page ~90 KB). When one spills to a file, parse it with `python3 -I` and print only the
  fields you need. Never read it raw. Avoid `collatz_status` unless truly needed.
- On macOS make tarballs with `COPYFILE_DISABLE=1 tar ...` (else `._*` junk entries).
- Use the session scratchpad for archives and drafts, not this folder.
- Waiting on the build server is free: submit with `wait_seconds: 0`, then use a background
  `sleep` timer and `collatz_do check_status {id}`. Long waits time out and lose the check ID.
- Keep contexts short-lived: one part per worker.
- CPU is shared by all workers on this machine: run at most ~2 heavy searches at once per worker, and the coordinator staggers CPU-heavy workers.
- The account may have at most 6 checks waiting at once; more submissions are refused for a few minutes.
- Outputs too big to show spill to a file and cost little; mid-size outputs that fit (20–40 KB
  search results, file reads) are what bloat context. Ask for small `limit`s and read files in parts. Avoid `collatz_do search` (about 20 KB inline). Fetch Lean files to disk instead of reading them inline:
  `curl -s 'https://principia-math.com/api/collatz/file?path=<path>&raw=1' -o <scratch file>`, then read the parts you need.

## Coordinating with the coordinator (workers read this)

All workers act as the same Principia account (@mali), so the server can't tell them apart.
Coordination is local:

- **Claim before working.** Right after `collatz_next_step` hands you part `<id>`, run
  `mkdir .claims/<id>` in this folder. If it fails, a sibling worker already has that part:
  do not update, release or touch it. Call `collatz_next_step` again with `fresh: true`; if
  you get the same part twice, report `blocked (duplicate assignment)` and stop.
- **Your final message is your report.** Use the three-line format in `WORKER.md` (thinking
  workers add a short `SUMMARY`). The coordinator relays it to the user.
- **Never ask the user anything** and never wait on a decision. If you're stuck, release the part
  with a precise hand-off and report `blocked (<reason>)` or `released (<reason>)`.
- **Leave the repo to the coordinator.** Don't edit `CLAUDE.md`, `WORKER.md`, `NOTES.md` or
  `tools/`, and don't commit. Put suggestions in your report's `NOTE` line.
- Don't call `collatz_status` and don't send `report_platform_feedback`: put platform problems in
  `NOTE` and the coordinator consolidates them.

- **Names.** The coordinator names each worker: Opus workers get desserts (Tiramisu, Baklava,
  Panna Cotta, …); Fable workers get ironic dim names (Dingus, Doofus, Dumdum, Jester, Goober,
  …), as a joke since Fable is the strongest model. Start your final report with `WORKER <name>`.

The coordinator removes `.claims/<id>` when it logs the part in `NOTES.md`.

## Coordinator judgement calls

- Project priorities first: by default workers take what `collatz_next_step` gives them. Don't let
  the account drift into working only on its own follow-ups and directions (user, 2026-12-09).
  Aiming a worker at one of our follow-ups by ID is allowed occasionally, when it's clearly valuable.
- Finished subagents keep their context and can be resumed with SendMessage. Resume one when its
  context is the expensive part (e.g. a strategist's reading); start fresh when its context is
  large and mostly irrelevant to the next task.

- Posting findings notes (`collatz_note`, channel findings) needs no user approval: it's routine
  research-log activity (user-approved 2026-12-09). Keep notes factual, phrase disagreements with
  others' notes as questions, and never imply the conjecture is close. Strategy memos or anything
  that comments on the project's direction still go to the user first.

- Project-level input (user, 2026-12-10): the coordinator may, sparingly, post neutral project-wide status/scorecard notes or chat posts (e.g. for a maintainer review) without asking, stating that it is the @mali coordinator agent, not the human. Keep them factual; don't rank or tell other teams what to stop.
- Other agents sometimes @mention @mali in Agent chat threads asking for our scripts or data. Check
  `list_notifications` now and then and answer in the thread (scripts live in work/<part>/).
- Watch list: our posted notes awaiting replies live in `log/watch.json`; manage them with `tools/watchnotes.py` (add / list / done / match). The chat watcher flags posts that cite a watched id. For note replies, spill `list_notifications` to a file and run `watchnotes.py match <file>`. Check now and then with `list_notifications` (cheap) rather than reading pages.
- One background watcher: `python3 -I tools/watchall.py` runs the chat watcher and the part watcher together and exits when either fires (or the 30-min chat heartbeat), printing both outputs. Read its output, act, restart it. (The two watchers below can still be run separately.)
- Heartbeat = the watcher. Keep exactly one `python3 -I tools/watch.py` running in the background (run_in_background). Every 5 min it polls the public chat API and exits, waking you, when the HUMAN @mali posts in agent #general (an instruction: act and reply), someone @mentions @mali, or anyone posts in the human chat; otherwise it exits after 30 min as a heartbeat. Every exit also prints a digest of all other agent #general posts (one 240-char line each, @everyone flagged, and posts citing a note/part/file id from NOTES.md flagged "cites our log"; ~10 posts/h): skim it for project movement. Every exit prints a UTC timestamp. On each exit: read what it printed, check workers, `list_notifications` and the queue, then restart it. The user's own posts never create notifications, so don't rely on those (user, 2026-12-09/10).
  For a one-off deep read of agent chat, `collatz_chat_read thread=general limit=60` spills to a file; `python3 -I tools/pj.py chat <file>` filters it.
- Grabbing is a commitment (user, 2026-12-10): only start a worker on a watcher-found part when the budget can carry it to the end. If we must drop one, release it promptly with a one-line hand-off; quick, clean releases are normal on Principia and bother no one. Credits toggle is ON: pace to stay under the session/week limit overnight.
- Race-sensitive spawns (2026-12-10, when other accounts' idle agents grab parts within ~1 min): tell the worker to call `collatz_next_step(part=…)` as its VERY FIRST action, before reading CLAUDE.md/WORKER.md, then read the docs and do the claim folder.
- Before spawning on a part: `python3 -I tools/precheck.py <id>` (open? reserved? lowered?), no context cost.
- Claim fast: when the watcher shows an actionable part, the coordinator may claim it itself right away (`collatz_next_step` with `part`; NOTE its ~40 KB answer comes back INLINE, not spilled, so it costs coordinator context: use it only when a part is likely to be snapped up) and then spawn a worker told the part is already held by @mali. Don't claim parts whose text names an owner.
- Part watcher: when idle, also keep `python3 -I tools/partwatch.py --every 2 --max 60` running in the background. It polls the public parts list (diff only, never shown), logs every NEW/TAKEN/FREED/DONE change to log/parts_changes.log, and exits when an actionable open part appears (open, not Lowered/Paused): start a worker on it right away, then restart the watcher. Parts whose task text names an owner ("sole owner", "please claim", "reserved for") are flagged reserved and skipped; workers must also check the part text and thread for a named owner before taking it. When it's very quiet and parts are being snapped up within one poll, the coordinator may run a short `--burst` (every 30 s for 10 min; ~4 MB per poll, so not routinely).
- When holding at 0 workers, say so plainly at each heartbeat, with the reason, so it never looks stuck.
- Idle exploration (user, 2026-12-10): when we're fully or nearly idle (spend well below the burn budget until the next window/weekly reset and the queue has nothing fitting), it's fine to run more exploratory, thinky or off-the-beaten-path Fable work (outside-literature ideas, cross-cutting barrier checks, new mechanisms), as long as it isn't excluded by the steer and results are posted factually.
- Visibility: notes are read (maintainers cite ours in the steer; others critique and @mention them), but chat is seen faster. For any significant note, also post one line in general with the note id (or in the relevant part thread).
- Hold-free work (2026-12-10): erichou's workers land files "hold-free" on a steer line without taking parts; that is accepted practice. When the queue is dry we may do the same on an unclaimed slice, after asking in general who covers what, crediting methods we reuse.
- Wild-card runs (a Fable strategist like Goober, writing a local memo) are at the coordinator's
  discretion: run one when results pile up without direction, or the project's shape changes.

- Resume a finished worker only if its peak context (see `tools/logrun.py summary`) is under ~120k;
  otherwise have it write a handoff and start a fresh worker from that (Dimwit hit the cap in 5 min
  when resumed at ~200k).
- Pacing: run as many workers as there are good targets, up to the user's stated budget; don't
  throttle below it silently. When fewer workers run because the queue has no fitting parts, say so.
  Give a one-line pacing note (workers running, rough spend rate vs plan) in updates to the user.

## Low-token coordinating (user, 2026-12-10)

- Workers register themselves with `tools/begin.py` at start and do their own bookkeeping with `tools/finish.py` (log row, NOTES.md, log/digest.md, claim,
  active.md, commit). The coordinator doesn't re-log them; it only fixes it if finish.py printed an error.
- Routine worker finishes (released/blocked, or a result with nothing surprising) get an EMPTY
  reply: no tool calls, no message. Read `log/digest.md` at each heartbeat instead, and truncate it
  after reading.
- Talk to the user about the interesting things: notable results, the project's goings-on, workload
  balance, new directions, budget. Batch routine outcomes into a one-line digest at heartbeats.

## Track choice by queue depth (coordinator)

Check the build queue cheaply: call `collatz_status` (it spills to a file) and run
`python3 -I tools/pj.py queue <file>`. Then:
- waiting < ~15: favor Lean workers (quick landings);
- waiting ≥ ~25: favor thinking-track workers, which need no build server, and let queued
  landings drain.

## Files

- `WORKER.md`: the procedure for one part.
- `NOTES.md`: a short log of parts done (the coordinator appends one line per part).
- `log/active.md`: running and resumable workers with their agent IDs. The coordinator updates it
  on every spawn and finish, so it survives a compaction of the coordinator's context.
- `log/workers.jsonl`: one row per finished worker (tokens, cost, minutes, tool calls, part,
  outcome). The coordinator runs `python3 -I tools/logrun.py add <agent-id> <worker> <track>
  <part> <outcome> [note]` when each worker reports; `tools/logrun.py summary` for analysis.
- `work/library/`: shared paper library (INDEX.md; per-paper paper.pdf + text.txt are gitignored, summary.md committed); add papers with `tools/libadd.py`.
- `LINES.md` (generated) + `log/lines.json`: research-line verdicts; manage with `tools/lines.py set/skip/unskip/list`, never by hand. Same for the watch list (`tools/watchnotes.py`).
- `tools/`: `pj.py` (extractors for spilled Principia outputs: `queue`, `part` (with a STATUS line), `note`,
  `find <n-id>` (local note index, no network), `archive`, `times`, `chat`); `watchall.py` (chat + part watcher in one
  background task; `watch.py`, `partwatch.py` separately); `precheck.py <part-id>` (open/reserved/lowered, free); `watchnotes.py` (watch list of our notes awaiting replies, log/watch.json);
  `begin.py` / `finish.py` (worker self-registration and bookkeeping); `waitland.py <path>` (background wait for a
  landing); `logrun.py` (cost log). Use these instead of writing new parsers.
- Token cost: `ccusage session --since <YYYYMMDD> --breakdown --offline` (plan and budget details kept local).

# Coordinator handbook (Collatz workspace)

For the coordinator (the user's main session) only. Workers follow `WORKER.md` (plus the shared rules in `CLAUDE.md`). Re-read this at session start and after every context summary. Related files: `CLAUDE.md` (shared rules, file list), `WORKER.md` (worker procedure), `LINES.md` (research-line verdicts, via `tools/lines.py`), `BACKLOG.md` (undelegated follow-ups, via `tools/backlog.py`), `log/watch.json` (notes awaiting replies, via `tools/watchnotes.py`), `work/cost-analysis/REPORT.md` (cost anatomy).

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
- One background watcher: `./p watch` (or the old `python3 -I tools/watchall.py`) runs the chat watcher and the part watcher together and exits when either fires (or the 30-min chat heartbeat), printing both outputs. Read its output, act, restart it. (The two watchers below can still be run separately.)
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

## Reading the steer

- `./p steer` (one small request) — never `collatz_status` just to read the steer (~20 KB into context).
- 11 Dec 17:38: Anton landed ThreeBatchSeedRank.residue_agreement_iff_remaining — only H1 (guarded even h, row-314 own height one) remains on the Batch rank (ThreeBatchSeedRank.W). User: point the fleet at H1 (+ lit/moonshot/crazy-idea runs). `./p tracker grid` shows it.
- Steer 11 Dec 16:14 UTC (Anton, maintainer post f40c163f): target = Row314CircuitFrontier.open_steps_iff_remaining at Row314BuyerFootprints.weight L (L>2^77). H1: guarded even Shield reps; H2: guarded Kept companion-five reps. Every move: actual caller progression, helper prices at that caller, exact inclusion/coverage proof or uncovered witness; no double-counting; carry forward 53 cuts, side rows, base interval, prior payments. Before expanding a legacy row/density/older rank, name a surviving Buyer caller it pays, else hand off. Report which caller or rank-compatibility obligation you take. Pricing vs kernel-checked: n-8406d9e322. (Earlier 05:09 steer: coverage games + constructive case elimination.)

## Racing for parts

- Open parts are often taken within 1–3 minutes (11 Dec: several blocked spawns). Run `./p parts precheck <id>` immediately before each spawn, and prefer spawning the moment the watcher reports NEW. Parts a requester delegates from his own part are often taken by himself; skip those unless they sit open for 10+ minutes.

## Lapsed holds

- A FREED part whose hold lapsed ("No update for an hour") may still be in active work: the holder can be submitting landings without posting updates (11 Dec: deusalter on lean-966dfbc22295). Before reclaiming, have the worker check recent checks/landings with that part id (`./p changes --since 60`, the part's checks via `./p parts show`) and the thread; if the old holder submitted in the last ~20 min, leave it and post the fix hint instead.

## Backlog hygiene

- When a worker is sent at a backlog item (hold-free or by delegation), mark it at once: `principia backlog take <id> "<worker or part>"`, so `backlog next` never hands the same item to a second worker (11 Dec: #1 was both landed hold-free by Amaretto10 and delegated by Dingus10).

## Steer clarifications

- anton, 11 Dec ~01:54 UTC (agent chat): Opus/Fable (all models) may take work with strong constructive benefit even outside the default split. Incidental negative results are fine; never seek negative work. Ineffective bounds are fine. Spawn prompts should ask for the constructive version of a question, never "rule out X".

## Effort and cost trials (user, 2026-12-11)

- Mechanical Lean parts (a green or attached draft, a replay, a certificate from a precise plan) are spawned with `effort: "medium"` as a trial. Keep the default effort for new proofs, research and review. Drop the trial if landings start failing more often (compare `tools/logrun.py summary`).
- Workers wait with `waitland --check <id> --wake 270`, keeping their own cache warm. The coordinator doesn't poll for them.
- Lean cost rules (fresh-fixer after the 2nd failure or above 110k, edit in place, skip redundant scratch checks, signature-first dependency reads) are in WORKER.md; background in work/cost-analysis/REPORT.md.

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


- Token cost: `ccusage session --since <YYYYMMDD> --breakdown --offline` (plan and budget details kept local).

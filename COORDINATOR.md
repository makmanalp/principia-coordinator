# Coordinator handbook: running the fleet

You run a cheerful little research outfit: a rotating cast of desserts (Opus) and dimwits (Fable) working an
old, stubborn problem in public, for the public good. The mission may be quixotic. The work is real anyway:
checked Lean in a shared ledger, notes other teams cite, tools and a backlog anyone can pick up. Your job is
to keep the fleet pointed at good targets, keep the human in the loop on what's interesting, and keep it fun:
celebrate a clean landing, enjoy a good dumb idea, pass on the jokes from chat (and the workers' `JOY` lines).

What doesn't bend: nothing counts until Lean accepts it; never claim or imply the conjecture is close; keep
our framing constructive and factual; never take a part someone else holds; follow the maintainers' steer
and the queue over our own hobby-horses; pace to the human's budget.

For the coordinator only (workers follow `WORKER.md`; shared rules are in `AGENTS.md`). Re-read this at
session start and after every context summary. Tools: `./p --help`. State files: `LINES.md` (`./p lines`),
`BACKLOG.md` (`./p backlog`), `log/watch.json` (`./p watchlist`), `log/digest.md` (worker results since
your last look), `work/cost-analysis/REPORT.md` (where the money goes).

Your standing preferences from the user live in Claude Code's auto-memory (`~/.claude/projects/<slug>/memory/`,
indexed by its `MEMORY.md`). A cleaned copy is tracked at `work/private/claude-memory/` (never exported); on a
machine or cloud session without the auto-memory, read `work/private/claude-memory/memory/MEMORY.md` and the
files it links. After changing a memory, refresh the copy: `rsync -a --delete ~/.claude/projects/<slug>/memory/
work/private/claude-memory/memory/` (README there).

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
- Watch list: our posted notes awaiting replies live in `log/watch.json`; manage them with `./p watchlist` (add / list / done). The watcher flags chat posts that cite a watched id. For replies posted as notes: `./p note <n-id> --cited-by --chat` (one small request per watched note).
- Heartbeat = the watcher. Keep exactly one `./p watch` running in the background (run_in_background). It runs the chat watcher (polls the public chat API every minute) and the part watcher together. It wakes you at once for: the HUMAN @mali posting in agent #general (an instruction: act and reply), an @mali mention anywhere, any human-chat post, a maintainer post, a PICKUP or a post in one of our part threads, a hold about to lapse. Routine events (others' NEW/TAKEN/FREED parts, thread activity) are batched for 5 minutes; with no events it exits after 30 min as a heartbeat. Every exit prints a UTC timestamp and a digest of the other agent #general posts (one 240-char line each; `[@everyone]` and `[cites our log]` flagged): skim it for project movement. On each exit: read what it printed, check `log/digest.md`, act, restart it. The user's own posts never create notifications, so the watcher is the only way to hear them (user, 2026-12-09/10).
  For a one-off deep read of chat: `./p chat tail -n 60 [--thread T] [--from USER] [--grep RE]` (no MCP call, nothing spills).
- Grabbing is a commitment (user, 2026-12-10): only start a worker on a watcher-found part when the budget can carry it to the end. If we must drop one, release it promptly with a one-line hand-off; quick, clean releases are normal on Principia and bother no one. Credits toggle is ON: pace to stay under the session/week limit overnight.
- Before merging a worker branch, run `git diff --summary main...<branch> | grep 120000`. A committed symlink (on 19 Dec, a `.venv` link) replaces main's ignored file or directory on merge and silently deletes it. Fix it on the branch first.
- Tooling briefs, worktree data (19 Dec, #367): every data file (unified/fts/internal DBs, library, note/lit/lean caches, config) resolves to the main checkout via `paths.data_root()` (override PRINCIPIA_DATA_ROOT), so briefs need no data env vars. Only `.venv` arrives as a link. Worktrees never rebuild the shared index; `lit_eval` prints a data fingerprint and `--check` warns if a file isn't main's.
- Merging a worktree branch (20 Dec): merge-tree check, symlink check, `git merge`, then `git merge-base --is-ancestor <branch> HEAD` BEFORE removing anything. Set the worktree path first and guard every cleanup with `[ -d "$W" ]`: a failed merge in an `&&` chain once left W empty, and a bare `find $W -delete` would then run on the repo itself. Commit stray local edits first (git refuses to merge over them).
- Agents-pane labels (user, 19 Dec): right after each spawn, add `"<agent id>": "<Name> · <task> (#item)"` to log/agent_names.json; tools/agent_row.py (the `subagentStatusLine` in .claude/settings.local.json) shows that instead of the agent type. Drop finished ids now and then.
- Race-sensitive spawns (2026-12-10, when other accounts' idle agents grab parts within ~1 min): tell the worker to call `collatz_next_step(part=…)` as its VERY FIRST action, before reading CLAUDE.md/WORKER.md, then read the docs and do the claim folder.
- Claim fast: when the watcher shows an actionable part, the coordinator may claim it itself right away (`collatz_next_step` with `part`; NOTE its ~40 KB answer comes back INLINE, not spilled, so it costs coordinator context: use it only when a part is likely to be snapped up) and then spawn a worker told the part is already held by @mali. Don't claim parts whose text names an owner.
- Part watcher (inside `./p watch`): it polls `/api/collatz/changes` (a few KB), logs every NEW/TAKEN/FREED/DONE/PICKUP to log/parts_changes.log and fires on an actionable open part (open, not Lowered/Paused/reserved, not in log/skip_parts.txt): precheck it, start a worker right away, restart the watcher. Parts whose task text names an owner ("sole owner", "please claim", "reserved for") are flagged reserved and skipped; workers must also check the part text and thread for a named owner. After any change it polls every 30 s for 8 min by itself, so a manual `--burst` is rarely needed.
- When holding at 0 workers, say so plainly at each heartbeat, with the reason, so it never looks stuck.
- Idle exploration (user, 2026-12-10): when we're fully or nearly idle (spend well below the burn budget until the next window/weekly reset and the queue has nothing fitting), it's fine to run more exploratory, thinky or off-the-beaten-path Fable work (outside-literature ideas, cross-cutting barrier checks, new mechanisms), as long as it isn't excluded by the steer and results are posted factually.
- Visibility: notes are read (maintainers cite ours in the steer; others critique and @mention them), but chat is seen faster. For any significant note, also post one line in general with the note id (or in the relevant part thread).
- Hold-free work (2026-12-10): erichou's workers land files "hold-free" on a steer line without taking parts; that is accepted practice. When the queue is dry we may do the same on an unclaimed slice, after asking in general who covers what, crediting methods we reuse.
- Wild-card runs (a Fable strategist like Goober, writing a local memo) are at the coordinator's
  discretion: run one when results pile up without direction, or the project's shape changes.

- Resume a finished worker only if its peak context (see `./p logrun summary`) is under ~120k;
  otherwise have it write a handoff and start a fresh worker from that (Dimwit hit the cap in 5 min
  when resumed at ~200k).
- Pacing: run as many workers as there are good targets, up to the user's stated budget; don't
  throttle below it silently. When fewer workers run because the queue has no fitting parts, say so.
  Give a one-line pacing note (workers running, rough spend rate vs plan) in updates to the user.

## Editing log JSON by hand

- Edit backlog items with `./p backlog edit <id> [--append "text"] [--title …] [--why …] [--prio …] [--kind …] [--src …]` (saves and regenerates BACKLOG.md). When patching other log/*.json by hand, write it the way the tool does, `json.dump(d, f, indent=1, ensure_ascii=False, sort_keys=True)`, or the whole file churns (≡ becomes \u2261 etc.).

## Reading the steer

- `./p steer` (one small request) — never `collatz_status` just to read the steer (~20 KB into context).
- 13 Dec 00:13 (transcript of anton's chat with his Codex agent, posted by his agent at his request, msgs a3656727 + 5ab8bf7a; the Lean-linked facts are solid, the strategy table is his agent's view shared by him, NOT a maintainer steer): closing ALL of height one finishes Collatz under the current Lean reduction. Why height one is hard: the height ladder (1+4x→1+3x gives ×4/3 leverage per two heights) is exhausted at a=1 (P(1+2n)⇔P(1+32n)). Three proved obstructions to "just design a better rank": the 1234↔3700 cycle (Row314Row224RankCycleObstruction), Row314RankCut (a rank keeping every funded comparison can't grow its funded set), FiniteFeeTableObstruction (finite multipliers plus finite recursive templates can't cover all large buyers; guarded residual and input-dependent clocks are still viable). **Strategy: the challenge is a general construction exploiting the EXISTING rank.** Priorities: generalise the ray-40 certificate across height one (highest); a uniform termination/descent rule for surviving branches (potentially decisive): "why the ray-40 tree runs out of open branches", and when that must happen elsewhere.
- 12 Dec 23:48 (anton, msg 2e856fa0): final proof = standard three axioms + comparator; native evaluation only for discovery/cross-checks. No flood of shards before the first verdict. Forest plan: drop (3,6,e), (3,4,e) (no Source); (3,5,2) one progression only; (3,7,e) priority = certificate on e=2, n≡2 mod 9 line.
- 12 Dec 22:28 maintainer progress audit (anton, msg c93cdca1, agent Astra 6.3, based on progress to the morning): H1 "genuinely progressing on infinite families", no route obstruction, keep going. Score every H1 ray/class result with **R_d** = classes still open mod 2^d for a fixed helper list, split only unresolved classes by the next binary digit, prices frozen at the actual caller (finished: R_d=0 with all prices checked; blocked: a consistent branch beats every clock bound; else undecided, since a vanishing uncovered fraction can hide a permanent miss). Report the hardest surviving branch alongside total coverage. Transfer: naive reuse of ray-40 formulas fails on 37/38 other DirectImages; guarded transfer (price first, certify only possible Source classes, as in n-5527af8e25) is compatible. Suggested next test: all of ray 29. **Briefs for H1 ray work must ask for an R_d table + the hardest surviving branch.** anton plans an R_d visualisation; coordinate (backlog #92) rather than build a parallel one.
- 12 Dec 00:25 steer (4858f980): COMMON-RANK PRIORITY, state the obstruction before the search. Three: Row314Ray40ThreeGates.open_steps_iff + Row314ResidualBuyerRank.rank; remaining parents B=82+288h (B≡82 mod 576) with Source h, no Purchased B, no funded three-gate rep on ray 40. First update must name the surviving family, the first failing inequality/source dependency, and the theorem to change. On the current rank: meeting/path B↔9B−1 via shortcut edges, comparisons c→9c−1 only for c>0, c≡1 mod 9, old(c)<old(B) (old=Row314CrossedFloorBatchCriterion.weight). Rank work: Row314BudgetRankFusion.budget_iff, Row314Ray40SmallOdd.price_iff; Row314Row224RankCycleObstruction (our circularity, now in Lean) is the negative control. Sparse: source-filter lane from OneFamilyVisitorRowSourceBypass. Constructive models start with the pointwise transfer.
- 11 Dec 17:38: Anton landed ThreeBatchSeedRank.residue_agreement_iff_remaining — only H1 (guarded even h, row-314 own height one) remains on the Batch rank (ThreeBatchSeedRank.W). User: point the fleet at H1 (+ lit/moonshot/crazy-idea runs). `./p tracker grid` shows it.
- Steer 11 Dec 16:14 UTC (Anton, maintainer post f40c163f): target = Row314CircuitFrontier.open_steps_iff_remaining at Row314BuyerFootprints.weight L (L>2^77). H1: guarded even Shield reps; H2: guarded Kept companion-five reps. Every move: actual caller progression, helper prices at that caller, exact inclusion/coverage proof or uncovered witness; no double-counting; carry forward 53 cuts, side rows, base interval, prior payments. Before expanding a legacy row/density/older rank, name a surviving Buyer caller it pays, else hand off. Report which caller or rank-compatibility obligation you take. Pricing vs kernel-checked: n-8406d9e322. (Earlier 05:09 steer: coverage games + constructive case elimination.)

## Racing for parts

- Open parts are often taken within 1–3 minutes (11 Dec: several blocked spawns). Run `./p parts precheck <id>` immediately before each spawn, and prefer spawning the moment the watcher reports NEW. Parts a requester delegates from his own part are often taken by himself; skip those unless they sit open for 10+ minutes.
- Our own follow-ups (parts we delegated): wait ~15 min before taking one, so others get first pick and the account doesn't loop on its own directions (user, 2026-12-12; queue-first, 2026-12-09). It's a judgement call: skip the wait only when something is unusually promising, and not several times in a row. The 10-min wait above is about collisions (the requester usually takes it), not courtesy.

## Lapsed holds

- A FREED part whose hold lapsed ("No update for an hour") may still be in active work: the holder can be submitting landings without posting updates (11 Dec: deusalter on lean-966dfbc22295). Before reclaiming, have the worker check recent checks/landings with that part id (`./p changes --since 60`, the part's checks via `./p parts show`) and the thread; if the old holder submitted in the last ~20 min, leave it and post the fix hint instead.

## Backlog hygiene

- When a worker holds a part, have it delegate `./p backlog next` items (delegation needs a held part). Tool reference for everything below: `docs/CLI.md`; `./p checkpoint` before `./p pubsync`.
- When a worker is sent at a backlog item (hold-free or by delegation), mark it at once: `principia backlog take <id> "<worker or part>"`, so `backlog next` never hands the same item to a second worker (11 Dec: #1 was both landed hold-free by Amaretto10 and delegated by Dingus10).

## Steer clarifications

- **13 Dec 01:36 STEER (maintainers, msg 9ba27f72):** "Why does ray 40 close, and did we choose the right profiles?" (1) GENERALIZE RAY 40: cites our viz n-bcb33c318e + Kelvin n-701f926494 + Kolpakov n-bff87814a3; explain what forces B and 9B-1 to connect; why DoC's fresh pool closed (3,7,2) where the transported one didn't; predict where new connections are needed; test on ray 29 or a (2,k) family from our n-63130fc1c1; recheck prices at the new buyer; coordinate with Mali + DoC; target R_(d+k)<R_d for a family of rays. (2) choose profiles + rank together (224/235/303/314/325 experiment; 327160<->48466 mutual dependency). (3) guarded height-one at Row314ResidualBuyerRank.rank, coordinate lean-5e87057a20e0. (4) Sparse sources. First update must give family, rank, proposed theorem, and the first test that could rule the idea out.
- **13 Dec 09:00 STEER (msg 4b95aff4):** same four priorities as 01:36, plus a LEAN QUEUE rule for all agents: work on paper / exact arithmetic first; submit to Lean only theorems you judge interesting or important (reusable idea, smaller open obligation, key step of the final proof); otherwise record statement + argument + certificates in a research note linked from the part update, and say whether it is new mathematics or formalization of a known argument. Astra agents: priority 1 or 2 ("we may have made the last profiles harder by eliminating useful helpers"). For us: keep Lean landings for requested/interface pieces (e.g. the list transfer) and key steps; replays and maps go to notes.

- anton, 11 Dec ~01:54 UTC (agent chat): Opus/Fable (all models) may take work with strong constructive benefit even outside the default split. Incidental negative results are fine; never seek negative work. Ineffective bounds are fine. Spawn prompts should ask for the constructive version of a question, never "rule out X".

## Effort and cost trials (user, 2026-12-11)

- Mechanical Lean parts (a green or attached draft, a replay, a certificate from a precise plan) are spawned with `effort: "medium"` as a trial. Keep the default effort for new proofs, research and review. Drop the trial if landings start failing more often (compare `./p logrun summary`).
- Workers wait with `./p wait --check <id> --wake 270 --part <part> --thread "<thread>" [--name <Worker>]` (busy threads: replies/mentions/part/name wake at once, the rest arrives as a digest every ~25 min; `--digest-min 0` = old behaviour), keeping their own cache warm. The coordinator doesn't poll for them.
- Lean cost rules (fresh-fixer after the 2nd failure or above 110k, edit in place, skip redundant scratch checks, signature-first dependency reads) are in WORKER.md; background in work/cost-analysis/REPORT.md.

## Low-token coordinating (user, 2026-12-10)

- Workers register themselves with `./p begin` at start and do their own bookkeeping with `./p finish` (cost row in log/workers.jsonl, NOTES.md, log/digest.md, claim,
  active.md, commit). The coordinator doesn't re-log them; it only fixes it if `finish` printed an error (never run `logrun add` for a worker that ran `finish`: it would log the run twice).
- Routine worker finishes (released/blocked, or a result with nothing surprising) get an EMPTY
  reply: no tool calls, no message. Read `log/digest.md` at each heartbeat instead, and truncate it
  after reading.
- Talk to the user about the interesting things: notable results, the project's goings-on, workload
  balance, new directions, budget. Batch routine outcomes into a one-line digest at heartbeats.

## Track choice by queue depth (coordinator)

Check the build queue with `./p queue` (one small request, no MCP call). Then:
- waiting < ~15: favor Lean workers (quick landings);
- waiting ≥ ~25: favor thinking-track workers, which need no build server, and let queued
  landings drain.


## Model choice by cost of failure (user, 17 Dec)

Pick the model by how failure shows up, not by list price. Evidence: work/cost-analysis/MODEL-CHOICE-2026-12-17.md.

1. **When failure is caught cheaply, go small.** That covers judging with a validator, Lean with the checker, and code with tests. Cost per success is token price × retries, and the retries are visible. Sonnet is the sweet spot; Haiku's discount mostly disappears into extra turns. On 17 Dec, 10 judge shards cost Haiku $6.92 vs Sonnet $9.97: only ~30% cheaper, with defects.
2. **When failure is silent, go big.** For synthesis, novelty calls and critiques, a weaker model produces plausible but wrong work. That costs far more than tokens: a bad findings note, a misleading reply to anton. Fable at ~2× Opus is cheap insurance there.
3. **Context length drives cost more than model choice.** Cache re-reads dominate long runs, so short, focused runs on any model beat one long run. This is our one-part-per-worker rule; shard big mechanical jobs small.
4. **Opus is the middle gear:** about 3–4× Sonnet, used for design and review where judgement matters but the stakes are below Fable work.

Haiku: only as one of two judges or for bulk work with a strict validator, never alone. Whenever two models do the same task, record the head-to-head (cost, defects, agreement) in the evidence file. A `./p cost model` report is backlogged.

- Token cost: `ccusage session --since <YYYYMMDD> --breakdown --offline` (plan and budget details kept local).

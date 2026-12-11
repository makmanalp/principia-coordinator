# Worker-log analysis (Halfwit, 2026-12-09)

Data: 123 subagent transcripts (4,212 tool calls) and 118 rows of `log/workers.jsonl` ($429 total: Fable $280 in 68 runs, Opus $149 in 50). Prices fitted from the log: Fable $40/M output, $10/M cache write, $0.20/M cache read; Opus $20 / $5 / $0.20.

## Findings

**1. Cache expiry while waiting is the largest avoidable cost (about $95, 22% of spend).**
The prompt cache lives 5 minutes. Of 179 requests made after a gap of 300 s or more, 150 re-wrote the whole context at the cache-write price; of 38 requests after 240–299 s, none did. In total 16.2M of 29.7M cache-write tokens were such rewrites (Opus 13.5M ≈ $68, which is 45% of all Opus spend; Fable 2.7M ≈ $27). `WORKER.md` says "a background sleep of about 5 minutes", which is the worst interval: 194 of 473 sleeps were ≥ 300 s. Ricciarelli re-wrote 1.58M tokens (≈ $8 of its $10.95). At 100k context an Opus poll costs about $0.02 warm and $0.50 cold.

**2. Waiting takes 18% of all calls.** 771 sleep / `check_status` / until-loop calls in 62 runs, each re-reading 100k of context on average. Of 273 `check_status` calls, most return about 300 characters ("still waiting"); 21 verdicts exceeded 8 KB inline (largest 34.6 KB).

**3. Start-up costs a median 11 calls (thinking) or 14 (Lean) and +35k tokens before the first `collatz_part_update`.** Context is 28.8k at the first call and a median 63k at the first update. Repeated steps:
- 114 of 123 runs `cat WORKER.md` (5.9 KB) at call 0.
- ToolSearch: 228 calls, about 8.4k tokens per run; 126 were keyword queries that load 10 schemas.
- 72 runs wrote ad-hoc Python against the `next_step` spill (323 calls, median 4 per run) after `pj.py part`. They wanted fields it omits: `same_route` (36 runs), status/holder (29), `earlier_work` (27), `read_first` (29), `instructions` (27), `next_calls` (25).
- 29 of 88 runs called `next_step` 2–6 times (held, lowered or duplicate part, then `fresh`). 28 answers came back inline, up to 48 KB (+20k tokens), mostly when a part id was passed.
- Finding a cited note: 155 `read_research_notes` calls in 51 runs; 13 runs read 4 or more pages (max 15); 16 runs called `list_research_channels` only to learn the newest page number. 33 pages arrived inline (1.02 MB, about 20k tokens each), nearly all the newest `findings` page or `critique`.
- About 30 runs fetched Lean ledger files one at a time (curl, then `sed`/`cat`), 3–8 calls and +15–50k tokens each.

**4. Typed payloads.** `collatz_lean_check` takes the source only as an inline string (the schema has no file option). 85 submissions typed 1.23 MB; typing each file once would be 0.65 MB. Scratch-then-land re-types the file: +25–57k tokens per resend for 34–86 KB files (14 workers). Five workers also `Read` whole generated Lean files first (33–78 KB, +22–51k).
Validation rejections forced full resends: note title over 160 characters (14 of 82 `collatz_note` calls, bodies about 8 KB), delegated task missing a 40-character "why" (13), missing "Connection to Collatz:" paragraph (4), "6 checks waiting" (3, source resent), co-hold lapsed (6).

**5. Outcome against cost.** 38 released or blocked runs cost $142.6 (33%).
- 11 ended in under 2 minutes for $0.16–0.67 each ($3.7 total): part held, not open, reserved, or steered against. All were knowable from the public parts list before spawning.
- 14 blocked Lean runs cost $52.6. Most hit the context cap while a landing was queued (Tiramisu $10.50, Cassata $8.33, Sfinge $8.14, Cannoli $5.92, Profiterole $4.96), so they are cases of findings 1, 2 and 4.
- 16 released thinking runs cost $72.3. Most posted results on shared rows that stayed open, which is a labelling matter. Clear waste: two pairs worked the same part (Dunce/Halfwit on m-b2537d3dcaf6, Knucklehead/Lughead on think-878cd9af1d53, about $8.5 for the second runs), and Lamebrain ($10.35) polled a local job at 116–164k context.

**6. Context cap.** 32 of 118 runs peaked above 150k ($191.7; 19 thinking, 11 Lean). Lean causes: source resends, whole-file Reads, inline verdicts, long poll loops. Thinking causes: 35k of setup, a 20k inline notes page, long heredoc scripts (+20–50k per step), resent 8 KB note bodies.

**Prompts.** The median spawn prompt is 1.8 KB and adequate; the missing facts are operational and belong in `WORKER.md` and tools.

## Fixes, ranked

1. **Waiting rule (`WORKER.md` §4 and Context cap).** Never leave a gap of 300 s or more between turns. Either poll every 240–270 s, or make a single wake-up with a script that blocks until the verdict. Write the `part_done` text before waiting. Expected saving: most of the $95, and most Lean context-cap blocks.
2. **`tools/waitland.py <ledger-path> [--max-min 45]`**, run in the background. It polls the public `api/collatz/file?path=…&raw=1` every 30 s and exits with one line (`LANDED <bytes>` or `TIMEOUT`). One wake-up replaces 5–22 poll cycles. Scratch checks have no public endpoint: use `check_status` at 270 s.
3. **Extend `pj.py part`.** First line: `OPEN | HELD by @x | LOWERED | RESERVED for @x | SHARED (co-holders)`. Then goal, steer, a slim `same_route` (id, title, status, holder), `earlier_work`, `read_first`, cited note ids, and thread. Print `instructions` and `how_to_finish` only when their hash differs from `log/queue_instructions.txt`. Removes about 4 calls and 8–15k tokens in 72 runs. Make bare `pj.py` exit 0.
4. **`pj.py find <n-id>`.** Grep every spilled notes page in `~/.claude/projects/…/tool-results/` (141 exist) and a local `log/notes_index.json` (note id, channel page, time, updated by `pj.py times`). Print the section, or on a miss the estimated page and the newest page number. Saves 6–14 calls in about 20 runs. Rule: read `findings--pN` pages (they spill); do not read the newest `findings` or `critique` page unless the note is under an hour old.
5. **`tools/precheck.py <part-id>…` for the coordinator**, built on the parts fetch in `partwatch.py`: prints open/held/lowered/reserved and holders. Run it before aiming a worker at a part, and check `.claims/` and `NOTES.md` for the same part id. Prevents the 11 instant blocks, the two duplicate pairs and most triple-release runs (about $15–20).
6. **`tools/lean.py get <Name>… [--grep PAT]`.** Curl ledger files to scratch and print only a declaration index (name, line) or matching lines. Add the path of `shortcutStep` and the other core definitions to `WORKER.md`. Saves 3–8 calls and 15–50k tokens in about 30 runs.
7. **Lean submissions.** For generated or mechanical files over 20 KB, land directly without a scratch run, and never `Read` a generated file back (check it with `grep`/`wc`). Split files above about 40 KB. Platform request for the coordinator to send: let `collatz_lean_check` land from a previous check id or an uploaded file.
8. **Add API limits to `WORKER.md`:** note title ≤ 160 characters; each delegated task needs a "why" of ≥ 40 characters naming the open step; "Connection to Collatz:" paragraph in `part_done`; at most 6 checks waiting; shared co-holds lapse at 60 minutes. Prevents about 40 rejected calls with resends.
9. **Spawn-prompt template.** Add one exact line, `ToolSearch select:mcp__principia__collatz_next_step,collatz_part_update,collatz_note,collatz_part_done,collatz_part_release,read_research_notes,collatz_chat_read` (the Lean variant adds `collatz_lean_check,collatz_do`), and "write scripts to files in scratch, never long heredocs twice". Move the coordinator-only sections of `CLAUDE.md` to a separate file (about 2k tokens per worker turn).

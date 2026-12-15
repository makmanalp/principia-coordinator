# Retro: 14–15 Dec 2026 (Pandoro109, review)

Window: runs starting 2026-12-14 00:00 UTC to 2026-12-15 ~14:55 UTC. Sources: `log/workers.jsonl` (deduped by agent id),
coordinator lines in `log/active.md` and its git history (the file rotates; 86 coordinator lines recovered since 13 Dec 19:00),
`log/predictions.jsonl`, `NOTES.md`, `work/cost-review/DATA.md` (baseline to 14 Dec), `work/cli-review/REVIEW.md` (Sorbet79).

## Numbers

| | 12–13 Dec | 14–15 Dec |
|---|---|---|
| runs / spend | 70 / $239 | 122 / $508 (14th: 68 runs $325; 15th to 14:55: 54 runs $182) |
| Fable share of spend | 76% | 78% ($394 over 61 runs) |
| Fable median / p90 per run | $5.29 / $8.38 | **$6.19 / $8.62** |
| Fable median peak context | 171k | **198k** (most Fable runs now end near the context ceiling) |
| Fable runs ≥ $7 / ≥ $9 | 12 / 2 | **22 / 7** |
| Opus median per run | $2.23 | $2.29 (36 runs, $95) |
| Sonnet median per run | $0.40 | $0.66 (26 runs, $18) |
| landings | 9 ($17.5) | 10 ($22.0) |
| blocked + released | n/a | 7 runs, $11.5 (2% of spend; baseline 13%) |

By class (14–15 Dec): review $149 (29 runs; Fable $134 of it), jump $125 (16, all Fable), synthesis $69 (14), grind $53 (25),
audit $46 (11), lit $6.5 (9, all Sonnet), unclassed $59 (18, mostly pages). Usage: weekly 45% / Fable 31% at 14 Dec 20:35 →
weekly 69% / Fable 66% at 15 Dec 14:55. Fable went up 35 points in about 18 hours.

Over budget (from coordinator lines and briefs): Dingus103 $7.95 on a $5 brief, Dingus108 $9.50 over a $9 hard stop, Dingus97
"over budget", Pandoro68 $9.90 on $6 (pages), Dingus58 $14.73 and Dingus52 $14.08 (both in the DATA.md over-budget table).
Ten Fable runs cost more than $8.

`bashEditDiffEnabled=false` (backlog #206, set 15 Dec ~04:55): no measurable change yet. Median $/tool call before → after:
Fable 0.141 → 0.150, Opus 0.050 → 0.048, Sonnet 0.022 → 0.022 (n after = 14 / 7 / 3, and the task mix differs). Re-run on 16 Dec.

## What went well

1. **Peer audits became our main contribution, and the maintainers used them.** The critic turned our audits into parts:
   m-7ba2934b8753 (Link 3 valuation rule, Dingus108), m-00f5894b9736 and m-546728f4e2ec (both cite our notes), lean-04705c61b8fe
   (called "@mali's avenue 1", landed by Pandoro97, check 4ece0e3f). They also created second-reader parts marked not for @mali
   agents (m-38ee788b8c20, m-a32dda94d7c4), which builds in independence.
   - anton's papers: Dingus102 replaced 5/6 by **0.84** by running anton's own certificate (n-01ea858f07). Dingus103 confirmed
     the mixed-pair obstruction at its exact threshold and added a new pair U'_R (n-fc3faebc0f). Dingus104 found the X^0.9 bound
     unconditional, with 4 certificates replaying bit for bit (n-cb7ad38e47). Dingus105 (n-7520177907) and Dingus107
     (n-fd4ebf1199) found no gap. Every run did world controls (CONTROLS rows 27–30).
   - matthewhart: Dingus89 (n-5244f8ebfc) and Dingus91: every step replays. rajagopal: Dingus97 found one false sentence and
     gave a repair (n-7fd4531cf6). Dingus100 found a second progression t≡1260, which rajagopal confirmed and extended
     (n-6d23532bac).
   - Obstructions: fee-tower hypothesis = conclusion (Dingus65, n-165bb9f4c9). The harmonic criterion needs the full
     conjecture (Dingus76, n-a10c11b27c). No bounded-scale table certifies 132 (Dingus84, n-5899ec0961). The world test kills
     residue/window tables (Dingus82, n-4bab03d960).
2. **kolpakov tiles: independent replays he could check against.** B19 shards 136–139: our own Python and C implementations
   matched all four tuples and his combined SHA (Dingus98, $3.42). Also B16 replayed from the Lean text (Dingus80), the B14
   issuer 4244 (Dingus79), the B01 slice with 0 diffs (Dingus93), and 8 of 8 B01 crossings (Pandoro100, $0.77). The row-30
   census (Dingus106) was a precise negative, and kolpakov then closed row 30. The H1 tile board is on the ideas page.
3. **Prior art, cheaply.** The corpus has 1,166 papers and 745 full texts (Sorbet64/68, about $2). Then came the prior sweep
   and the FTS pass, TOP10 (Dingus94, $5.12) and the posted note n-1f469d1c78 (Pandoro102, $1.61). Leen's *Exact rates*
   covers a 9–14 Dec cluster of pair-merger notes, ours (n-bae429472c) among them. anton in human chat: "so much better than
   what claude's built-in lit search would do". All 9 lit runs were Sonnet, $6.49 in total.
4. **Tables and matrix.** #168 matrix: 221 cells, 84 of 97 predictions right (Dingus67/68 with Sonnet runners at $0.87).
   Also #170 periodic tables (8 tables), barriers × approaches v1–v3 (Dingus72/74/78, about $12) and the Rosetta passes
   (Sorbet53/54, $1.66: 21 rows verified, 7 corrected).
5. **The Sonnet Lean trial worked.** Sorbet62 landed 3 Row314Catalogue files with 5 checks for $0.83; the prediction was ≤6
   checks and <$3.
6. **Little waste.** Blocked and released runs cost 2% of spend, against 13% in the baseline. uimspeedrun adopted our
   "use when → Lean name" index format. The Windows CI fixes went green.

## What went wrong

1. **Fable overspend, with one pattern.** Dingus103 and Dingus108 each did a long paper analysis before their first computation,
   and Dingus108 also skipped the novelty and controls checks. The median Fable peak context of 198k shows runs going to the
   ceiling. WORKER.md says "check `./p cost me` at milestones", which is too vague to act on. Twenty critic and review runs on
   Fable cost $134. Several of those audits replay certificates, which Opus did for $0.57–$2.50 (Pandoro77, 80, 100, 101, 106).
2. **Calibration: the coordinator kept predicting a gap in peer papers, and every such guess was wrong.** Misses on the gap
   guess: Dingus54 (Kloosterman), Dingus55 (ray-29, "third time today"), Dingus57, Dingus59 ("4th time today"), Dingus91
   (matthewhart), Dingus104 (5th on anton), Dingus105 (6th); Dingus107 was "half-right". None of these papers had a real gap at
   the place named. The other predictions did well: about 25 clean hits, 8 partial and about 15 misses since 14 Dec. The other
   misses are quantitative shape guesses (Dingus56 decay, Dingus101 "≥80% in S" vs 0 of 1,776, Dingus53). Lesson: put the
   prior for "gap at the named place" at about 0.2. Start a second-reader audit as an Opus replay plus world control, and
   escalate to a Fable line-by-line read only when the replay or the controls find something.
3. **The queue handed out the same parts again.** m-dbcf7430cac6 went to Dingus99 and then to Dingus101 ($12.68 in total).
   About $4 of Dingus101's run went on reading in a **3.2 MB `collatz_next_step`**, the largest on record (the earlier max in
   DATA.md was 2.48 MB). Pandoro105 got lean-ab550e6ba38a three times. Dingus92 was offered think-24c84b457fc6 one minute after
   tcejvan19 took it. The coordinator then held at 0 workers overnight.
4. **Overlap with other teams.** jak was auditing anton's angular inputs line by line (n-17cb58f5af …) while our critic rounds
   ran (Dingus58 + Dingus59, $26). TOP10 shows the project, us included, re-derived Leen's rates under new names. X^0.9 was not
   a first (Mazur 0.901, El Jaouhari). The signed-30 pass went to other teams, so we rightly left it. The fix is TOP10-style
   prior-art checks before research runs, not after.
5. **Incidents.**
   - Disk and memory, 14 Dec 18:00: Sorbet50's `controls run all` reached 2.55 GB RSS and was still growing, next to census2
     jobs. The user asked us to kill it, and that freed about 3.9 GB. Disk was down to about 3 GB again on 15 Dec 07:35.
   - Browser: cold headless Chrome starts hang (#180).
   - Build queue: on 14 Dec 15:30 it had 27–28 waiting, the oldest over 35 min, and showed "offline". anton's runner swap at
     23:13 took it from 37 to 106 checks/h. Even so, on 15 Dec 07:50–10:10 it sat at 23–27 waiting with the oldest about 60 min.
     Pandoro79 took 298 min of wall time for one landing, Pandoro69 99 min.
   - The dry-run false negative (#23) came back on 14 Dec.
   - Server errors: HTTP 503 killed Sorbet70's 12-minute sweep (released). Feed search returned 503, the inbox fetch 500, and
     chat posts and feedback hit D1 overloads twice.
   - kolpakov's private repo returned 404 (Pandoro85 blocked; Dingus80/83 replayed only part).
6. **Pages cost about $44 (9%).** KG, ideas, insights and Rosetta pages took 12 Opus/Fable runs (Pandoro68, 71, 81, 86–92,
   94, Dingus85), each refresh a separate run. These were user-requested, but batching them would halve the cost (Pandoro108's
   rebuild is the right shape).
7. **Things the user had to correct or decide.**
   - Kill the runaway controls job (disk and memory).
   - "Quiet" meant the project, not us (15 Dec 14:45).
   - No roundup of old notes (Rosetta supersedes it).
   - Keep the lit tooling as is (no lib thm).
   - Critiques are findings notes and need no approval (rule set 13 Dec, used through 14–15).
   - The coordinator first credited anton's "affine bidirectionality" remark to us; it caught and corrected this itself at 07:27.
8. **Lean was idle by design, with waste around the edges.** The steer is "Defer Lean". The Lean queue had no grind-sized parts
   on 15 Dec, and Pandoro104/105 spent $1.38 finding that out.
9. **Log hygiene made this retro expensive.**
   - `active.md` rotates, so its history had to be recovered from git.
   - `logrun summary` has no `--since`, and 81 duplicate rows are ignored.
   - `predictions.jsonl` has more than 20 key shapes (expected/prediction, result/outcome,
     prediction_hit/matched_prediction/matched), so the hit rate can't be computed automatically.
   - Four backlog items sit "in-progress" with a resolution already recorded (#161, #163, #179, #182).

## Code improvements or additions (ranked)

`[BL #n]` = already in the backlog, `[CLI #n]` = in Sorbet79's REVIEW.md (not repeated here), `NEW` = proposed here.

| # | Change | Kind | Effort | Status |
|---|---|---|---|---|
| 1 | **Fable brief guard.** Research/critic briefs say: first computation within ~8 tool calls; `./p cost me` at 20 min and at 60% of budget; at the hard stop, post what you have and stop. Put it in `.claude/agents/research.md` + WORKER.md in place of "at milestones". | briefs/docs | S | NEW (coordinator noted it 15 Dec 14:30) |
| 2 | **Audit ladder.** Second-reader/peer-paper audits start as Opus replay + world control (≈$1–3), and go to a Fable read only if the replay or controls find something or the claim would beat a record. Prior for "gap at named place" ≈0.2 in the brief. | briefs | S | NEW |
| 3 | **Repeat-part guard.** `./p begin` (or a `./p seen <part>`) warns when the part has a row in workers.jsonl from the last 48 h, so the worker calls `collatz_next_step` with `fresh: true` without reading in. Also: read `next_step` from its spill file with `./p pj`, printing only the part block. | tooling | S | NEW |
| 4 | **Live budget alarm in the watcher.** watchd runs ccusage on in-flight transcripts every ~5 min and posts an inbox line when a worker passes its stated budget (parse "$N" from the spawn prompt, as DATA.md does). | watcher | M | NEW |
| 5 | **Memory cap for heavy jobs.** `./p jobs run` / `./p controls run` set RLIMIT_AS (default 3 GB) and refuse `controls run all` on big inputs without `--chunk`. | tooling | S–M | NEW (disk guard exists; memory doesn't) |
| 6 | **Predictions schema.** `./p predict add` / `./p predict score` with fixed keys (question, expected, confidence, category: gap / shape / count / verdict) and a per-category hit rate printed at add time. | tooling | S | NEW |
| 7 | **Log hygiene.** `logrun summary --since`; archive `active.md` lines to `log/active-archive/<date>.md` on rotation; `backlog done` prompt when an in-progress item gets a resolution. | tooling | S | NEW |
| 8 | `./p wait --thread general` wakes only on replies, mentions or the part/check id | watcher | S | [BL #198] |
| 9 | Controls world list as a parameter (±1, ±5, ±7, ±11, ±13, 5x+1) | tooling | S | [BL #202] |
| 10 | One HTTP layer with retry/backoff, plus resumable sweeps (would have saved Sorbet70's run) | tooling | M | [CLI #3]; resume part NEW |
| 11 | Per-note "is this known?" watcher over the corpus (the TOP10 lesson) | watcher | M | [BL #192] remaining (b) |
| 12 | One `./p pages rebuild` for KG + ideas + insights + Rosetta in one run | tooling | M | NEW (Pandoro108 doing it now) |
| 13 | Teeth for divergence-side controls (one-point plants T_m) | tooling | S–M | [BL #175] |
| 14 | `./p affine` search toolbox: pair census (pairdfs.c), mitm helper generator, face-price plug-in | tooling | M | [BL #214, #154, #112] merge |
| 15 | Useful-theorem ranking (reverse-dependency counts + KG citations), as anton asked | tooling | M | [BL #211] (user OK before offering) |
| 16 | Per-worker headless Chrome daemon (fold #187 into it) | tooling | M | [BL #180, #187] |
| 17 | Rosetta smoke test, stale parts_state, controls pair semantics | tooling | S | [BL #208] = [CLI #1, #8, #5] |
| 18 | Re-measure #206 (diff off) on 16 Dec with ≥30 post-change runs | review | S | [BL #206] |

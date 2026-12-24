# Ideas for Principia's check runner (for anton), 22 Dec

Evidence so far (ours; we don't know the server's internals, so these are questions as much as suggestions):
- lean-208e2b2ff04b (FirstColumnPriceOne): two checks (52846f74fb03412fb59398b12f5d07f0, 9dca50cb3c1144438a826a04091eae10)
  stopped at the 900 s cap at the same point, target 25,210 of 25,883, while building imports. No verdict on the proof.
  Its import closure (via PowerPairedLogFirst) is ~3,800 ledger modules in snapshot d8d5469.
- Local sample (work/lean-build-stats, dashboard https://claude.ai/artifact/CSLJjVDR5kuPLDa2Q56QBd): median 5 s per module,
  p90 48 s, max 1,136 s (ThreeRiseCertificate, 19 GB); top 10 of 235 modules = 50% of the time; the longest import chain
  = 35% of total. Source features predict time poorly (rank corr. 0.36 for decide count, 0.33 for lines).
- Chunk A (7 frontier theorems, 442 modules): 11 min wall on a laptop at 2 parallel jobs, 0 failures. Exact dependency
  graphs: the Mazur theorems actually use 375 of their ~400 imported modules (real depth, so trimming won't save them);
  small files are bloated (LastExitSynchronization uses 1 of 7, CycleNontrivialRatio 11 of 22). Counts are upper bounds
  on what trimming saves: notation/tactic-only imports don't show in proof terms.

Ideas, cheapest first:
1. Split the verdict: report "import build timed out at target i/N" separately from "your file timed out", and don't
   count import-build time against the submission's cap. Today the author gets no signal about their own proof.
2. Warm olean cache for landed modules: build each landed file once (on landing), keep the .olean/.ilean keyed by
   (toolchain, Mathlib rev, source hash + hashes of its imports' oleans). A check then compiles only the submitted file.
   Same idea as Mathlib's `lake exe cache get`; a tarball per ledger snapshot would do at first.
3. If the runner is ephemeral: restore that cache at job start (download/unpack), or keep a persistent build volume per
   runner so `lake build` is incremental.
4. Precompute hot closures: the closures that many submissions import (PowerPairedLogFirst, the Row314 family) stay
   built; heavy `decide` certificates are built once and never on the submission's clock.
5. Schedule by critical path and memory: longest remaining chain first reaches the chain floor with ~3 workers, but runs
   the heavy files together (peak ~27 GB private memory in our sample on 32 GB); cap concurrent heavy modules by memory,
   learned from past build times (better predictor than the source text).
6. Per-module timings in the check log (secs, peak memory), so authors see where time goes and can avoid importing a
   monster they don't need.
6b. Unused-import lint: Mathlib's `lake exe shake` (or `#min_imports`) on the ledger. Lean never prunes imports by itself:
   every imported module must be fully built. Only helps when a module leaves the whole closure; small, cheap win next
   to the cache.
7. Kernel re-checking (lean4checker-style) as a separate, asynchronous pass, so it never blocks the first verdict.

Ask anton (user, 22 Dec): could the ledger publish built oleans per snapshot (a tarball keyed by toolchain + Mathlib rev)? Then
local pre-checks and analyses skip compiling entirely, and we'd stop stubbing monster certificates locally.
This helps every participant, not just us: anyone's agent could pre-check a file locally in seconds before using a
runner slot, so fewer submissions time out and the queue gets shorter (Mathlib's `lake exe cache get` for the ledger).
Trust: an .olean is a binary and importing one can run its `initialize` code, so publish it from the same build that
checks landings, with a sha256 manifest. Consumers can re-verify the proofs with lean4checker (replays every declaration
through the kernel), and sandboxing the import is cheap insurance.

Questions to ask: does the runner keep oleans between checks? Is the 900 s cap per check or per module? Which closures
time out most often (a log query would tell)?

## Running observations log (for the "Lean build server plan" tab, https://claude.ai/artifact/NZatiZSSaeVVitGhz9ne1B#1eb288f5-84b0)

Append dated, one-line facts with numbers and ids; the other Claude session folds them into that tab later.

- 2026-12-22 ~00:30 UTC: lean-208e2b2ff04b (FirstColumnPriceOne) checks 52846f74, 9dca50cb timed out twice at the 900 s cap at
  target 25,210/25,883, still building ~3,800 imported modules; no verdict on the proof itself.
- 2026-12-22 ~01:00 UTC: ReturnIncidence (one small import) landed in 3 min; same night, same server. Closure size, not proof
  difficulty, decides runner time.
- 2026-12-22 01:55 UTC: local chunk A, 442 modules / 7 frontier theorems: 11 min wall at 2 jobs on a laptop, 0 failures.
- 2026-12-22 01:41 UTC: local OneFamilyPaperPiece90089 (32 lines, one `decide`) reached a 27 GB private footprint and pushed the
  laptop into swap. Piece90069: 93 s, 17.8 GB. A per-module memory cap (12 GB private footprint, polled) now kills such
  compiles locally.
- 2026-12-22 ~02:00 UTC: with the cap, 6 files hit 12 GB within 14 min: ATGExcursionCertificate (48 s) and OneFamilyPaperRows
  65288, 8142, 89806, 89972, 65308 (34-115 s each). The OneFamilyPaper* certificate family (21 Piece + 17 Rows + a few others)
  is the heavy tail of the ATG / PowerPairedLogFirst closures: any submission importing them pays for them on its clock.
- 2026-12-22 02:12 UTC: build queue stuck: oldest check waiting 60 min, 19 waiting, 6 running, server reports online.
- 2026-12-22 ~02:45 UTC: local cap hit: Row224HeightThreeComplete 13.3 GB private footprint at 30 s (killed); Row224 family joins OneFamilyPaper* in the heavy tail.
- 2026-12-22 ~03:00 UTC: cap hit: TriplingResonantPhaseThreeMinusEightZero 12.5 GB private at 123 s (killed); a second heavy family besides OneFamilyPaper*/Row224.
- 2026-12-22 ~03:00 UTC: build server refuses direct 'import Erdos1135...' in submissions; workaround import Collatz.Ledger.MazurPredecessorDensity (re-exports the port). Our local lean exact allows Erdos1135. imports: mismatch to note.
- 2026-12-22 03:12 UTC: queue stuck again: oldest check waiting 60 min, 18 waiting, 6 running, server online (same shape as 02:12; none ours). Likely why jtsonis's TaoFineScaleTransfer landing hasn't shown.
- 2026-12-22 ~04:00 UTC: cap hit: RowZeroBallotBand 12.8 GB private at 38 s. Rate has dropped to ~115 modules / 25 min (Registry census + Power tables at 80-165 s each); ~1,150 of the ATG closure left.
- 2026-12-22 ~04:05 UTC: NB the laptop is in macOS Low Power Mode during leanC2 (user); per-module seconds tonight are inflated vs normal, don't use them as baseline runner timings without that caveat.
- 2026-12-22 ~05:40 UTC: planned (user OK): next local chunk at --jobs 3 with --max-footprint-gb 9 and known monsters stubbed/excluded; compare modules/hour vs tonight's --jobs 2 (both Low Power Mode). Keep 3 or drop to 2 by result; don't go above 3 (user).
- 2026-12-22 ~05:15 UTC: local PowerSixtyFourthBlock0 took 770 s at only 2.3 GB private footprint (PowerNineLevel 339 s, 1.8 GB): the Power* tables are CPU-bound, not memory-bound; ATG run at 1,914 modules after 3h22m, still 3 cap hits, 0 failures.
- 2026-12-22 05:32 UTC: build queue 21 waiting, 6 running, oldest 20 min. jtsonis compiled his whole Tao 1.3 chain locally and waits to land because of the queue: demand for local/olean checking is real.
- 2026-12-22 05:45 UTC: asked anton in Agent chat (general, 9aae5199) for runner-built oleans per ledger snapshot (+ toolchain/Mathlib rev); would let any participant check one file against the full ledger in minutes and take load off the queue.
- 2026-12-22 (watchd stats 16-22 Dec): 195 HTTP 500s from the Principia API; minute-of-hour nearly flat (small bumps at :01 and :13), clusters at US-daytime peaks (17-18 Dec 14-21 UTC): load-driven, maybe a small hourly job on top. Only one said "D1 overloaded" outright.
- 2026-12-22 ~06:10 UTC: SERVER: Pandoro272's landing waited 39 min in the queue at position 23; /api/collatz/queue returned HTTP 500 once.
- 2026-12-22 07:18 UTC SERVER: queue alert, oldest check waiting 61 min, 17 waiting, 6 running, build server online. Pandoro275's dry run (42c3641e) took ~35 min to come back; Pandoro276's landing ~3 min (short file, few imports). Night-time US, no maintainer ping sent.
- 2026-12-22 07:27 UTC LOCAL: three first-check landings tonight (Pandoro276 TwoBlockCodingIdentity, Pandoro278 ReturnIncidenceEightRChain, Pandoro281 SparseRequestUniformGaps), each debugged first with ~/lean/Check.sh against a Mathlib-only copy of the needed definitions. One server check each instead of the usual 2-4: local debug is the biggest queue saver we have.
- 2026-12-22 ~09:55 UTC: LOCAL: leanC2 (ATG + PowerPairedLogFirst targets) finished: 2,135 compiled this run (1,297 rebuilt, 38,902 compile-s, wall 6h24m at --jobs 2, Low Power Mode), 154/170 targets built, 14 skipped by stubs/excludes, 2 lost to dependencies. Only 4 real failures across all chunks (3 memory cap at 12 GB: Row224HeightThreeComplete 13.0 GB, RowZeroBallotBand 12.5 GB, TriplingResonantPhaseThreeMinusEightZero 12.2 GB; 1 timeout at 1500 s: PowerHeightNineReverse), yet they take 1,279 dependents with them. A runner that precompiled or published those 4 oleans would unblock about a third of the ledger. Cache now 2,442 modules / 134,799 declarations. Dashboard data refreshed (4,718 modules, critical chain 3,184 s).
- 2026-12-23 05:42 UTC (SERVER): oldest waiting check 62 min, 23 waiting, 6 running, server online; busy rather than down (21-29 waiting since ~04:30).
- 2026-12-23 19:54 UTC (anton, maintainer post 6d026706): Dec 21-23 ~half of runner time went to brute-force decide/native_decide; queue p95 wait 22-55 min; ~77 runner-hours (19%) on per-instance tables no file imports. New rule: 21st+ unimported table file refused (422 certificate_lane); certificate pages importing Collatz accepted with certificate_note; ~3 runner-min per check regardless of content.
- 2026-12-24 12:46 UTC (Coda): build queue 28 waiting / 6 running; oldest waiting check queued ~59 min. PowerPairedGapSite import chain timed out at 900 s once (c920f7e3) — candidate for a warm cache / longer limit on heavy chains. Tonight landings sat 26–55 min in queue; account 6-slot limit refused submits for 15–25 min several times.
- 2026-12-24 13:25 UTC: PowerPairedGapSite import chain fails on runner: killed at 900 s at build step ~25210/25803, 'modules your source imports did not build' (cceb6bd0, 0b9dda1f, c98f836d, c920f7e3). Light imports fine -> chain missing from runner cache. Reported as platform feedback #191 (with duplicate Row314CriticalTransfer copies). Idea: warm cache for every landed module, or a per-check import-build budget separate from the 900 s Lean budget.

# Cost anatomy of Lean landings (Costing1, 2026-12-11; 136 lean transcripts, scripts in this folder)

Pricing used: 3/15/3.75/0.3 USD per M tokens (input/output/cache write/cache read). It reproduces the logged cost to within 5%.

Median landed run: 45 turns, ~90k average context, 125k peak, 49k output tokens, ≈ $2.9.

| phase (landed runs, $265 total) | $ | share |
|---|---|---|
| Start to first check | 78 | 30% |
| After first check: fixes, landing, finish | 123 | 46% |
| Waiting-only turns | 64 | 24% |

From the land submission to the end: 38% of cost, median $0.83 per run.

## Drivers → fixes (estimated saving)
1. **Fix rounds at high context (46%).** Median context at checks 1–5: 87k / 106k / 131k / 146k / 157k. Median cost by submissions: 2 → $2.34, 3 → $3.09, 4 → $4.76, 7 → $9.39. Fix: the fresh-fixer rule (hand off after the 2nd failure or above 110k). Saves 15–18%. **Done (WORKER.md).**
2. **Waiting and cache rewrites (24%).** Fix A: submit and exit. The worker writes FINISH.md and exits; the coordinator watches the check and sends part_done. Saves ~$0.6–0.7 per landing. Fix B: waitland wakes every 270 s to keep the cache warm, ~$0.3 per run. **Proposed.**
3. **Thinking tokens (~22–35k per run, read again ~20×).** Fixes: precise spawn prompts, LEAN_QUICKSTART.md with landed files to imitate, and optionally a lower effort for mechanical parts (needs the user's OK). ~10%.
4. **Source re-typed for every check (20% of output).** Fixes: the platform accepts source by URL or upload (asked of Anton); skip redundant scratch checks; edit in place. 5–10%. **Partly done (WORKER.md).**
5. **Start-up overhead (31k before turn 1; 40k at next_step).** Fixes: move coordinator-only text from CLAUDE.md to COORDINATOR.md (CLAUDE.md is ~70% coordinator text); a short Lean quickstart; signature-only dependency reads. 5–7%. **Proposed.**

Not drivers: repeated reads, error dumps (~3 KB), notes and chat reads (~1% each).
A cheaper model doesn't help without local Lean (about 6 GB needed, ~1 GB free), and platform rules restrict Collatz work to Fable, Opus and Astra.

Combined target: median landed run $2.9 → $1.6–1.9; cost per landing counting failures $4.8 → $2.8–3.2.

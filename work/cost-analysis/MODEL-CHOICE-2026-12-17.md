# Model choice: evidence (head-to-head trials and the worker log)

Rule of thumb in COORDINATOR.md, "Model choice by cost of failure". Add a section here for every head-to-head trial: same task, two or more models, cost, defects, agreement.

Costs are API-equivalent at list rates (`./p cost <agent-id>`). On the Max plan the real cost is the share of the weekly limit, and Fable has its own meter.

## Trial 1 (17 Dec): eval v2 relevance judging, Haiku vs Sonnet vs Opus

Task: grade search results 0–3 against a written rubric (tests/eval/v2/RUBRIC.md). A validator checks completeness.

**Calibration** (100 pairs over 13 queries, each model judging independently):

| | Haiku | Sonnet | Opus |
|---|---|---|---|
| cost | $0.17 | $0.20 | $0.64 |
| top grades (3) | 3 | 16 | 11 |

Weighted kappa: Haiku–Opus .73, Sonnet–Opus .76, Haiku–Sonnet .66.

On these 13 queries, which of two rankers won flipped with the judge. That's too few queries to compare systems, but enough to show that one cheap judge alone isn't trustworthy.

**Full pass** (6,105 pairs over 299 queries, 10 shards per model):

| | Haiku | Sonnet |
|---|---|---|
| total cost | $6.92 | $9.97 |
| tool calls per shard | ~65–70 | ~40–65 |
| defects | 2 items skipped; snippets read truncated; batches regraded from a partial summary; writes picking up a neighbouring batch's keys | none reported |

Haiku–Sonnet weighted kappa on the full pass: .82 (71% exact).

Opus tie-break: 34 items (32 disputes of 2+ grades, plus the 2 that Haiku skipped).

**Reading:** Haiku was ~30% cheaper, not ~3×. Extra turns re-read a growing context, which ate most of the price gap. Quality was close to Sonnet's, but Haiku made more mistakes. Sonnet as primary judge, or Haiku + Sonnet as two independent judges, works; Haiku alone does not.

## Worker log snapshot (17 Dec, 802 runs in log/workers.jsonl)

| model, track | n | median $ | done or landed |
|---|---|---|---|
| Fable, thinking | 299 | 4.12 | 86% |
| Opus, thinking | 32 | 2.46 | 97% |
| Opus, lean | 253 | 2.06 | 64% |
| Sonnet, lit / review / exploration | ~60 | 0.41–0.66 | 95–100% |

Today's single runs: Sonnet tooling about $2–3.2 (Sorbet148 $3.17, Sorbet149 $2.16), the Opus blind design $3.57, and the Fable Billig round 2 $11.51.

**Caveats:**
- Outcomes are self-reported.
- Harder tasks go to bigger models, so success rates aren't comparable across models.
- On Lean, "released" often means the part was blocked, not that the worker failed.
- Only paired trials like Trial 1 measure capability per dollar.

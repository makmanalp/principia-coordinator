# Reading check errors, and what makes landings expensive

## Reading a verdict

Read the first `error` message first (line numbers are given); later ones are often fallout. A verdict also lists
each theorem's axioms and `sorry`. In Python: `principia.api.check(<id>)`.

| what you see | meaning and next step |
|---|---|
| parse error at a docstring | docstring sits before `set_option ... in`; move it after `in` |
| timeout at `whnf` in or near `omega`/`rw`/`contradiction` | big literals or a crowded context; standalone lemma, `decide +kernel` |
| "decl-level" timeout at the theorem header | the whole declaration is over heartbeats; private lemmas, then `maxHeartbeats`; expect hidden errors behind it |
| "(kernel) deterministic timeout" / "deep recursion" | `set_option maxHeartbeats 0 in` on the theorem; force each round of a chain |
| `maxRecDepth` on `decide`/`rfl` | `set_option maxRecDepth 100000 in` |
| 900 s kill with no Lean messages | the kernel term or the server: split the `decide`, probe the import alone |
| "imports did not build", nothing else | server cold rebuild; not your file. Wait until a known-good check passes |
| "object file ... does not exist" | often a false dry-run verdict: resubmit once, or land |
| "environment already contains ..." | both `Collatz/Ledger` and `Collatz/Community/Ledger` copies imported |
| scratch green, landing refused | name clash (`def.eq_1`, an existing theorem name) or the certificate lane |
| instant answer to a resubmit | same source already timed out or clashes; change something |
| "unused tactic" warning on a closing `rfl` | may be wrong; keep the tactic |

Server trouble (D1 overloaded, 5xx): back off 1, 3, 10 minutes, check `my_checks` before resubmitting.

## What makes a landing expensive (our cost log, to 24 Dec 2026)

Cost follows context length times turns. In `log/workers.jsonl` the median Lean run costs roughly four times more
above 150k peak context than at 50-100k, and several of the dearest non-landing runs ended at the context cap
with a hand-off. `work/cost-analysis/REPORT.md` (11 Dec, 136 transcripts):

| driver | avoid it by |
|---|---|
| fixes and landing at high context (46% of landed-run cost) | statement-first, small lemmas, fresh-fixer stop rule |
| waiting turns and cache rewrites (24%) | `./p wait --wake 270` in the background |
| retyping source for every check (~20% of output) | upload by sha, `base` + `edits`, no redundant scratch check |
| omega retrofits (once 6 landings, 2.5 h) | design small `omega` lemmas from the start |
| heavy start-up reading | signature-only dependency reads, notes by id |

The dearest landings were mostly new mathematics with many lemmas or kernel certificates (row certificates, long
reflection or profile proofs, hand-over of a draft needing several fix rounds). Budget those as design work; keep
mechanical resubmits cheap and separate.

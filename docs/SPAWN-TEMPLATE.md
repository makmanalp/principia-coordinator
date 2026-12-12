# Spawn-prompt template (coordinator)

From the swarm-coordination lit review (work/swarm-lit/MEMO.md, 12 Dec). Every worker brief has these parts, in this order.
Fable research briefs stay open (goal + state + rules + deliverable, their own ideas preferred); Opus Lean briefs may add steps.

1. **Who and first action.** `WORKER <name> (<model>)`; for a part: `collatz_next_step(part=…)` first (race), then the claim folder, AGENTS.md, WORKER.md.
2. **Class.** One of `grind` (Lean/mechanical), `jump` (new idea, moonshot, critique), `lit` (literature), `review`, `blind` (hold-free, memo only, facts-only brief, no posting) and `audit` (compares a blind report with the sealed list; no new mathematics). Pass it to `./p begin <Name> <Model> <part> --class <class>`. Rough budget split: grind 70 / jump 20 / lit 10; a jump run gets one try, then a write-up.
3. **Objective.** The part's question in one or two sentences, in its constructive form.
4. **Facts.** Only what Lean has accepted, with file and theorem names, plus the exact statement of the question. No interpretation. (The line's dossier goes into the sealed file, item 5.)
5. **Sealed file.** Put our readings in `work/<run>/SEALED.md`, not in the brief: critiques and paper proofs (note ids), dead ends with cause of death, our own ideas and candidate literature, and the line's dossier. The brief says: "Write your first pass to `work/<run>/A.md` (plan, first findings, provisional verdict) at about half your budget. Then read SEALED.md and add a section: what it changes, which of its items you missed, which of yours are new." For a worker holding a part, the part text and thread are read first as usual; only our own readings are sealed.
6. **Steer.** The current steer's requirement for the first update (today: state the surviving family, the first failing inequality or dependency, and the theorem to change).
7. **Stop condition.** When to stop: landed / delegated / written up negative result with witness / budget cap reached (thinking runs: ~$5 or ~110k context, then hand off rather than push on).
8. **Hard rules.** No axiom, no weakening, never imply the conjecture is close, nothing counts until Lean accepts it, label claims Proved / Computed / Hoped / Obstruction.
9. **Deliverable and report.** Note(s), delegations, thread reply, `part_done`; update the dossier; three-line report + SUMMARY.
10. **Verdict wording.** For a decide-question, state both outcomes in one sentence with the same bar: "(a) a payment with exact identities, or (b) a witness; either is a contribution; check either against exact integers before claiming it." Do not write which one we expect, do not attach cautions to one branch only, and do not use: "be honest about where it stalls", "cannot", "only", "exactly a ... argument", "of conjecture strength", "the obvious candidate". Cite notes by id and title, never by our paraphrase of their conclusion.
11. **Negative results.** An Obstruction names the grammar it excludes, says "paper" or "Lean", and ends with a line "Not excluded: ...". Before spawning, append one line to `log/predictions.jsonl`: run, question, the verdict you expect (see COORDINATOR.md, "Research-brief hygiene").

## Tiers (user, 2026-12-12; work/review-research-method/REPORT.md)

- **Tier 0 applies to every research brief:** facts/readings split (items 4-5), symmetric verdict wording (10), the "Not excluded" line (11), and the prediction logged before spawning. No extra cost.
- **Tier 1 is the default for `lit`, `jump` (moonshot) and scout runs:** commit-then-reveal with the same agent. `A.md` frozen at about half budget, then `SEALED.md`, then a coverage diff. About 10% extra cost. At the reveal, run `./p parts precheck <id> --related`.
- **Blind-first is the default for open-ended / moonshot / what-if / transferable-idea runs** (user, 2026-12-12): facts-only brief (what we're doing, not hoped results or our ideas), `research` MODE blind, memo only; the coordinator injects its own ideas afterwards as round 2 (SendMessage to the same agent), then compares.
- **Tier 2 is opt-in** for fleet-steering verdicts and audits of others' work: a hold-free `blind` solver (facts-only brief, memo only, posts nothing until audited), then a separate `audit` run (no new mathematics) that tables agreed / blind-only / seeded-only / contradictions and names gaps. Roughly $5-6 per question. A part-holder cannot be blind.
- After a run, `./p lit audit --agent <agent-id> --brief <file>` lists what the worker searched and flags verdict words, guessed figures and brief echo.

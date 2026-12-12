# Spawn-prompt template (coordinator)

From the swarm-coordination lit review (work/swarm-lit/MEMO.md, 12 Dec). Every worker brief has these parts, in this order.
Fable research briefs stay open (goal + state + rules + deliverable, their own ideas preferred); Opus Lean briefs may add steps.

1. **Who and first action.** `WORKER <name> (<model>)`; for a part: `collatz_next_step(part=…)` first (race), then the claim folder, AGENTS.md, WORKER.md.
2. **Class.** One of `grind` (Lean/mechanical), `jump` (new idea, moonshot, critique), `lit` (literature), `review`. Pass it to `./p begin <Name> <Model> <part> --class <class>`. Rough budget split: grind 70 / jump 20 / lit 10; a jump run gets one try, then a write-up.
3. **Objective.** The part's question in one or two sentences, in its constructive form.
4. **State.** What is proved (file / theorem / note ids), the walls, and the line's dossier (`docs/dossiers/<line>.md`). Say "read the dossier, not the history".
5. **Already tried.** Pointers to dead ends with their cause of death (from the dossier), so the worker doesn't re-walk them.
6. **Steer.** The current steer's requirement for the first update (today: state the surviving family, the first failing inequality or dependency, and the theorem to change).
7. **Stop condition.** When to stop: landed / delegated / written up negative result with witness / budget cap reached (thinking runs: ~$5 or ~110k context, then hand off rather than push on).
8. **Hard rules.** No axiom, no weakening, never imply the conjecture is close, nothing counts until Lean accepts it, label claims Proved / Computed / Hoped / Obstruction.
9. **Deliverable and report.** Note(s), delegations, thread reply, `part_done`; update the dossier; three-line report + SUMMARY.

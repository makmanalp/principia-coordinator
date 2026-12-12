# Swarm coordination literature: what it says for our fleet (Sorbet1, 2026-12-11)

Scope: quick survey (abstracts plus targeted full-text skims, no deep reading). Evidence in this field is
thin: most LLM multi-agent results are on coding/QA benchmarks, not 10^3-hour open math. Treat everything below
as hypotheses to test on our own `log/workers.jsonl`, not as findings.

## 1. Sources (link; the idea that matters for us)

1. Chandran, Kim+ 2026, AutoResearch at Production Scale, https://arxiv.org/abs/2609.30541. The user's pointer. On topic in
   spirit (long-horizon LLM research loops, 220+ experiments), not about math or swarms. Five failure modes: infra
   fragility, memory decay across context resets, search-direction stagnation, iteration-cost asymmetry, metric
   fixation. Remedy "prevent / persist / redirect": immutable evaluator, durable program file as the only memory,
   and a critic that fires ONLY on plateau (a critic every iteration was noise). Single team, one domain, no ablations of note.
2. Cemri, Pan+ 2025, Why Do Multi-Agent LLM Systems Fail? (MAST), https://arxiv.org/abs/2503.13657. 1600 traces, 14 failure
   modes in 3 groups: design, inter-agent misalignment, weak verification. Verification/termination failures are a
   large share; mostly fixable by better role specs and checks, not by smarter models.
3. Kim, Gu+ 2025, Towards a Science of Scaling Agent Systems, https://arxiv.org/abs/2512.08296. 260 configs: coordination
   gains saturate once a single agent is strong; tool-heavy tasks pay overhead; architectures WITHOUT central verification
   amplify errors. Predictive R^2 only ~0.4.
4. Anchan, Sen 2026, Attention Tax, Handoff Tax, https://arxiv.org/abs/2610.06069. Decompose only when the attention cost
   avoided by resetting context exceeds the handoff (compression) cost; stylised model, one measured task.
5. Zheng, Hou+ 2026, Semantic Context Handoff, https://arxiv.org/abs/2611.24357. Hand off a compact state PLUS addressable evidence
   that can re-enter context; summaries alone drop facts that matter later. (SWE-bench, +7 pts Pass@1, -43% tokens.)
6. Yadav, Black+ 2026, More Capable, Less Cooperative?, https://arxiv.org/abs/2604.07821. Strong models withhold information even
   when sharing is free and instructed; explicit protocols and small sharing incentives fixed it. So "post your notes"
   needs a protocol and a reward, not an exhortation.
7. Anthropic 2025, How we built our multi-agent research system, https://www.anthropic.com/engineering/multi-agent-research-system.
   Subagents with vague tasks duplicate each other's searches; each needs objective, output format, boundaries; token
   spend explains ~80% of quality variance; ~15x tokens vs chat. Industry report, not peer reviewed.
8. Itkin 2026, Delayed Verification Destabilizes Multi-Agent LLM Belief, https://arxiv.org/abs/2606.27409. False claims spread during the
   verification delay; place correctors at influential nodes. Theory plus small experiments; relevant to our "notes cite
   notes" graph, where only Lean is ground truth.
9. Han, Zhang 2025, LLM MAS Based on Blackboard Architecture, https://arxiv.org/abs/2507.01701. Shared blackboard, next actor chosen
   from board content, fewer tokens than static pipelines. Early-stage; our notes/chat/part threads already ARE a blackboard
   (a very noisy one).
10. Chen, Liu+ 2026, ExpEvolve, https://arxiv.org/abs/2610.29303. In AlphaEvolve-style search, extract idea-level factors explaining
    score differences and use them to exploit, and to explore when a plateau hits (up to 5x sample efficiency on 11 math tasks).
11. Gomes, Selman+ 1997/2000, Heavy-tailed distributions in combinatorial search (and Luby et al. 1993, optimal restart
    strategies; Huberman et al. 1997, portfolios). Run-time distributions of hard searches are heavy tailed: many short
    randomized restarts or a portfolio beat one long run. Classical and solid; applicability to "parts" is by analogy.
12. Lehman, Stanley 2011, Abandoning Objectives: Search for Novelty Alone, https://doi.org/10.1162/evco_a_00025. When the objective is
    deceptive, optimizing it stalls; reward behavioural novelty and keep an archive of stepping stones (Go-Explore, Ecoffet+
    2019, is the same idea). Our "measured progress that never delivers" is exactly a deceptive proxy.
13. Polymath retrospective (Polymath 2014), https://arxiv.org/abs/1409.8361, and Martin, Pease 2013, https://arxiv.org/abs/1305.0900.
    The one human precedent for crowd mathematics: it worked with a blog+wiki as shared memory, a visible leader who summarised
    threads, a hard target (an explicit bound) and a hot window of days; it did NOT parallelise deep new ideas (Maynard's
    came from one person). Closest analogue to our setting.
14. Feng, Trinh+ 2026, Semi-Autonomous Math Discovery with Gemini (Erdos problems), https://arxiv.org/abs/2601.22401. 13 of 700
    "open" problems fell, mostly via literature the model found or "subconscious plagiarism": open status often meant obscure.
    Supports lit-first scouting before grinding.

Classical background I did not re-verify here (from memory): Malone and Crowston on coordination theory (dependencies,
managed by shared resources / sequencing / sharing), Conway's law, stigmergy (Heylighen). They predict that cheap
indirection through a shared artifact beats messaging, which fits Principia.

## 2. Diagnosis of our setup, in those terms

- Handoff tax is paid every run (src 4,5). Short-lived workers re-read 30-40k tokens of docs before turn 1 (cost REPORT) and
  then re-derive context from notes. Our handoffs are prose (NOTES.md one-liners, notes). There is no state/evidence split;
  "what was tried and why it died" lives in scattered notes (src 5, 1 "memory decay").
- Dead ends and deceptive proxies (src 12, 1). Thinking runs: 149 "done" Fable runs at ~$600 (~$4 each), plus 22 released,
  while Lean landings are cheaper per unit. Many results are obstructions, size bounds, "counts on S that no argument uses"
  (LINES.md SKIP list); that list exists, but verdicts arrive after the fact, as critic posts. The stagnation signal
  is external (maintainer critic) rather than ours (src 1: "redirect on plateau only").
- Duplicate and racing work (src 7, 6). Parts snapped in minutes; hold-free work; same backlog item taken twice (11 Dec #1).
  The claim folder fixes same-account races but not cross-team duplication; there is no cheap "has anyone attacked
  this exact statement" check beyond ad hoc notes search.
- Verification (src 3, 8, 2). Lean is central verification, a strength: it is the one place error cannot propagate. The
  weak point is the informal layer (notes citing notes, "obstruction" claims, scoped negatives) where false or over-general
  claims travel before anything checks them.
- Explore/exploit has no explicit policy (src 11, 12, 10). Choice is by coordinator judgement and user taste; no budget split
  (e.g. 70/20/10), no stopping rule per line, no restart-with-new-seed notion, and "jumps" are not distinguished from
  grinds in logging, so we cannot tell whether they pay.
- Circularity found late (our Row314Row224RankCycleObstruction). A dependency graph exists on Principia but we lack a cheap
  pre-check "does the target statement depend (even via helper lemmas) on what we assume"; src 13 (Polymath) leaned on a
  human integrator for that.
- Coordinator is the only central verifier/critic and its context is the bottleneck (src 3: centralised checking helps, but
  saturates).

## 3. Suggestions, ranked (benefit / cost / experiment?)

1. **Stagnation-triggered critic, not a periodic one (src 1, 11).** Define a per-line plateau trigger: N finished workers on a
   line with no Lean landing, no citation by another team, and no new constructive statement => automatically spawn one
   short "critic/redirect" run (read the line's notes, output one directive: stop, pivot, or restart with a different
   formulation). Add per-line fields in `log/lines.json` (`runs_since_progress`). Benefit: stops grinding; cost: ~1 critic
   run ($3) per trigger. CHEAP EXPERIMENT: backfill from `log/workers.jsonl` first to see how often the trigger would
   have fired before a SKIP verdict.
2. **A one-page "line dossier" as the persist layer (src 1, 5).** Per active line, one file `work/lines/<line>.md`
   (state in <=40 lines: target statement, what was tried with one-line cause of death, open frontier, links as
   addressable evidence to notes/files). Spawn prompts say "read the dossier, not the history"; `./p finish` demands a 3-line
   diff to it. Benefit: lower handoff tax, fewer repeated dead ends. Cost: some discipline plus a CLI subcommand.
   CHEAP EXPERIMENT on the single hottest line (Row314/H1) for a day; compare tokens before first tool call and repeats.
3. **Structured spawn prompts (src 7).** Fixed template: objective, constructive deliverable, stop condition (cost or
   turns), "already tried" pointers, output format. Benefit: the report cites 10% from precise prompts, plus fewer
   duplicates. Cost: ~0. Cheap: adopt now.
4. **Explicit explore/exploit budget with per-attempt kill criteria (src 11, 12).** E.g. ~70% queue/lean landings, ~20%
   bounded "jumps" (hard cap $5, 45 min, must name falsifier up front), ~10% lit scouting (src 14: cheap, found real results).
   Log each run's class in `workers.jsonl` (`class: grind|jump|lit`) and review hit-rates weekly. Benefit: knowing whether
   jumps pay; cost: one field. Cheap experiment; the data accrues in a week.
5. **Pre-flight dependency check for any "rank/route" target (src 13, our cycle).** Before a worker starts a design part, a short
   mandatory step: list the lemmas the proof will need, check each against the target's transitive dependencies (a
   script over the Lean import graph/`feed cites`, plus Lean Atlas-style dependency view, https://arxiv.org/abs/2604.16347).
   Benefit: catch cycles early; cost: a script (medium) or a manual 10-line checklist (cheap).
6. **Claim-then-announce for cross-team duplication (src 6, 7).** Before starting any non-queue (hold-free) work, a worker
   posts one line in general naming the exact statement, and a `./p notes search` + `./p feed search` check on that
   statement is mandatory (extend `parts precheck` to run it). Benefit: less duplicate work with other teams; cost: ~1 min
   per run; weak evidence it changes others' behaviour (src 6 says protocols beat exhortation).
7. **Claim-labelled notes: Proved / Computed / Hoped / Obstruction-scoped (src 8, 2).** Already half-practised; make it a
   header line in every note and have lit/critic runs treat only Proved-with-Lean-link as a premise. Benefit: slows
   false-claim spread in citations. Cost: tiny.
8. **Restart rather than extend (src 11, 4).** For thinking runs above ~$5 or ~110k context without a result, hand off and spawn a
   FRESH worker with a different formulation/seed, not a resume. Matches the fresh-fixer rule already used for Lean. Cheap:
   adopt as a rule and compare cost/result with `logrun summary`.
9. **Portfolio spawn for genuine jumps (src 11).** For one open question, spawn 2-3 short workers with deliberately different
   framings (cap each at ~$3) and compare, instead of one long run. Benefit: heavy-tail variance. Cost: 2-3x for that
   question; only worth it on the few high-value targets. Experiment on one question.
10. **Idea-level run log (src 10).** Tag each exploration result with the mechanism ("idea factor") and whether it
    delivered; at plateaus, feed the tag table to the critic to propose unexplored mechanisms. Most speculative; do after #1/#4.

Honest caveats: sources 1, 4, 5, 7, 8, 9, 10 are single-team or stylised-model results; 3 and 2 are the sturdiest
empirically; 11-13 are classical but not tested on LLM fleets. The biggest justified moves are the cheap process ones
(#3, #4, #7, #8) and the persist layer (#2). I could not evaluate any of this against our own logs in this pass.

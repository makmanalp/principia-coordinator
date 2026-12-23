# Paper ideas (running list)

Started 23 Dec 2026 at the user's request: collect clean, well-packaged, helpful paper IDEAS first; drafts come later.
Each entry: one-sentence claim, what it rests on (notes, Lean, data), status, novelty risk, what's missing, venue fit.
Venue notes: work/publishing-bar/NOTE.md (Hexagon first, code DOI on Zenodo; human author with ORCID; AI-use section).
Ranking key: clean (one idea, honest scope) · helpful (others can use it) · ready (how much is already checked).

## Candidates

### 1. Low-complexity parity words are not cycles (cycle complexity)
- Claim: a 3x+1 cycle's parity word has at least min(S, γ(L − log2 m − λ) − 1) distinct factors of each length L, γ = log 3/log(3/2); with Rhin, no cycle has complexity ≤ αL + β < S beyond an O(log K) length. A positive-entropy family provably survives the method (Theorem S), and at slope 1/2 the survivors are matthewhart's 9/8 climb closed into a loop.
- Rests on: n-d0ae4bd635 (+ errata), n-764a718210, n-989279b6f9, n-a7b4441d80, n-0a892ca463; Lean: LocalTwoAdicRepeatBound, CycleLevelSandwich, CycleComplexityRhin, CycleComplexityAllLambda, DelayedJumpNormalForm, DelayedJumpBlocks.
- Status: audited (work/d176-audit/AUDIT.md): unconditional bound Lean-checked as stated; corollary Lean-checked with Rhin as hypothesis; λ gap repaired on paper (Lean in progress, Duet job 6); Theorem S proof needs a full write-up.
- Novelty risk: HIGH until checked. A GitHub repo (samarthpusalkar/collatz-effort, docs 23–24, ~9 Dec) may have Theorem 2 with slope 306/113; Pandoro365 comparing. Dubickas 2009 Thm 5 is the method's credit.
- Missing: the prior-art verdict; Rhin ⇒ RhinTwoLogBound written out; Theorem S full proof; exact source for "small K excluded classically".
- Venue: Hexagon + Lean release. Clean if the novelty survives; otherwise reframe as "Lean formalization + survivor analysis".

### 2. Impostor controls for cycle arguments (methods note)
- Claim: every argument that excludes 3x+1 cycles must fail in the worlds 3x+d (and 3x−1) where cycles exist; a small test suite catches most wrong cycle proofs, with worked examples of where real arguments stop.
- Rests on: docs/CONTROLS.md, the impostor page (artifact MZ9vu5n9FK8hGGzYZmSbaZ), n-96a32bac93, n-b190b21d83, n-e72fb1d37d, n-46a6847814; the audit's 3x+d replays (work/d176-audit/check.py).
- Status: material exists; never written as one piece.
- Novelty risk: LOW as a contribution (methodological; the idea of testing on 3x+d is folklore, cite Lagarias 3x+d papers); value is the packaged, runnable suite.
- Venue: Hexagon short note (5–10 pp) + code DOI.

### 3. Where Collatz routes die: one hard case, three cores (survey)
- Claim: 25 routes (ours and others') end at residuals that collapse into three cores: no positive integer cycle point (Core I), no divergence (Core II), and their conjunction (Core III, via a Lean equivalence); with the known relations between them.
- Rests on: n-5838102e42, work/p297-one-hard-case/CATALOGUE.md, Row314Ray40ThreeGates.open_steps_iff; Dingus177's relations map (running).
- Status: catalogue posted; cross-core relations and literature being mapped now.
- Novelty risk: LOW (survey); credit every route's author.
- Venue: Hexagon survey; pairs naturally with #4.

### 4. A Rosetta stone for machine-era Collatz results (dictionary/survey)
- Claim: ~180 project results matched to their classical names and sources (Same / Special case / Cousin / New?), so readers can tell rediscovery from progress.
- Rests on: docs/ROSETTA.md, the Ideas/Rosetta page (TSDw1x8vcUALkXJAdPdeZr), the prior-art sweeps.
- Status: living table; needs curation and a narrative.
- Novelty risk: LOW (survey), high usefulness; must credit many contributors and get their OK.
- Venue: Hexagon; could merge with #3.

### 5. How an agent fleet worked on Collatz (experience report, not math)
- Claim: costs, what produced outside attention per dollar, model choice by task, failure modes (rediscovery, unchecked claims), and the controls that caught them.
- Rests on: Insights page (5t6L9E9UVQVxoULgSr4MBJ), log/workers.jsonl, work/insights/.
- Status: data exists; page refreshed 23 Dec.
- Novelty risk: low; venue question (cs/AI venue, blog, or Hexagon's AI-provenance section?).

### 6. The Collatz knowledge graph and corpus (data paper)
- Claim: an open dataset of ~3.5k project notes/Lean files/papers with citations and PageRank, nightly on HF (principia-math/collatz-knowledge-graph).
- Status: exists; card/structure changes need the user's OK.
- Venue: data venue or Zenodo dataset record with a short description.

## Parked / not ours
- κ image-count growth (Yates 2026 Thm 1): matthewhart/deusalter's (n-71a7a8fc23); κ itself is classical (Lagarias–Weiss 1992, Rozier 2016).

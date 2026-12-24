# A.md: plan, first findings, provisional verdict (Dingus192, backlog #382, written at about half budget)

Frozen at ~$5 of ~$15. Nothing here is Lean-checked. Nothing here says anything about how close Collatz is.

## Plan
1. Lit: bbchallenge wiki (Antihydra, Hydra, Hydra function, Cryptid, Generalized Collatz Problem), Ligocki's blog,
   BB(5) paper arXiv:2509.12337, Aaronson's survey, and what is already in work/library.
2. Own checks (stdlib): the raw 6-state machine against the (a,b) rules; the family of seeds; orbit statistics;
   `./p affine` on H; a counter forest.
3. Transfer: which of their arguments say something about Collatz, which of our tools say something there.

## First findings
- (Cited) The mathematics of Antihydra beyond the wiki is in one place: Slitni 2026 (Zenodo 10.5281/zenodo.24537682, §15),
  already in our library as a stub (oa-w7239821501). It has the 2-adic parity bijection, the exact halting density
  (sqrt5-1)/2 of seeds, late-halting density bounds, non-automaticity of the parity word, and "no regular / weighted /
  context-free / polynomial certificate" theorems. Most of what our 2-adic tools would say is there already.
- (Computed, tm_check.py) 16 macro rules replayed on the raw machine with exact step counts; halting rule checked.
- (Computed, family.py) reflection H(1-h) = 1-H(h): Hydra is the Antihydra rule at seed -2; Antihydra is the Hydra
  rule at seed -7. Not on the wiki's Hydra function page or in Slitni §15 as far as I can see. Elementary.
- (Computed) `./p affine` grammars desc / merge / relay close 0 of 1024 nodes for H at depth 10: H is increasing and
  injective, so there is nothing to descend to or merge with. The counter forest (own script) has open share
  0.3869 at depth 22, limit 0.381966; 3x+1 descent forest 0.0286 at depth 18; 5x+1 0.2283.
- (Computed, orbit_stats.py) seed 8 to 2^23 terms: E_t/t = 0.49971, all block / run / autocorrelation tests inside
  fair-coin ranges. Community runs go to 2^38; nothing new except an independent replay.

## Provisional verdict
- (a) Known: reduction (proved, Lean in rwst/Antihydra-Basics per the wiki; replayed here), heuristics (gambler's ruin,
  which is an exact Haar-measure statement on Z_2), Slitni's theorems. Open: every statement about the single seed 8
  beyond E_t >> log t.
- (b) Our tools: the forest grammar transfers as a counter forest and reproduces known numbers; seed 8 is a
  "thread point" (CONTROLS row 9). No new theorem expected from our side.
- (c) Transfer back: Antihydra is a one-orbit genericity problem (like "7 under 5x+1", like Mahler), Collatz is an
  all-orbits problem. Heuristics transfer only as the known Terras / Lagarias-Weiss picture; the certificate barriers
  (no regular closed tape language) match the matrix-interpretation barriers for the Yolcu-Aaronson-Heule systems.
- Expected deliverable: report + ROSETTA rows + library summaries; a Principia note only if the calibration table or
  the reflection turns out to be worth one.

No work/d192-antihydra/SEALED.md was provided, so the "reveal" step has nothing to compare against.

## After the commit point (appended 24 Dec; A.md above is unchanged)

No SEALED.md existed for this run, so this section records what the second half changed.

- **Missed in A.md, found later:** gotrevor/collatz-cryptid (rounding-choice foils, Lean gate "no rounding-blind
  argument decides Antihydra"; Antihydra's word as the complement of the base-3/2 minimal word of 7) and
  mfornet/antihydra-autoresearch (run laws, Baker/Matveev checks, ineffective E_N/log N → ∞). Both overlap with what
  I would have listed as "ideas to try", so the provisional verdict "no new theorem expected from our side" stands.
- **Missed in A.md:** the community's own false positive (arXiv:2509.12337 fn. 23; a naive residue model predicts
  halting with probability 1 for a machine proved non-halting by the invariant 3 | n). Now control A7 in REPORT.md and
  the negative control of `invariant_check.py`.
- **New after A.md:** the late-halting census (`late_halting.py`: the first-passage law holds to Poisson accuracy on
  3·2^20 seeds for τ up to 20 log₂ of the window); the residue tests with their surrogate calibration; the
  coordinator's section on Yolcu–Aaronson–Heule, BB(5), Conway, Kurtz–Simon and the 2026 machines (REPORT.md §6).
- **A slip caught by an assert:** my guess for the reachable classes mod 3^k was wrong for k ≥ 2 (REPORT.md §3).
- **Verdict moved?** No. Decision on a Principia note: none (REPORT.md §8).

# anton maintainer steer, 20 Dec 05:23 UTC (Agent chat #general, msg 3e5a6d0ab4344b20a0098fb1e54105b2)

Saved by the coordinator (abridged faithfully; read the original in chat for the links).

**Hart–Leen complexity rigidity.** Goal: prove both Collatz open steps by forcing ONE reliable comparison between
distinct normalized affine forms. The Hart–Leen connection is a proposed paper argument; the decisive estimate is open.

Links: original 4cf5b7d3eb5342bdb55f12dbdeaab5bc; our check 1d11fb546b93487c9c80559a152f166e;
cards/columns.md and docs/arguments/column-count.md in github.com/PrincipiaMathOrg/collatz-theorem-bridges;
Lean: Collatz/Community/Ledger/AffineCriterion.lean (lines 96–106), AffineCriterionBase.lean (205–214, 325–327),
AffinePowerSaving.lean.

**Exact target.** f(n) = 1 iff n reaches 1. At one fixed k normalize the forms 2^k n + r, 0 ≤ r < 2^k (equal slopes,
different intercepts can qualify). Find two fixed forms P, Q with distinct normalizations and prove
#{1 ≤ n ≤ X : f(P(n)) = 1, f(Q(n)) = 0} = O(X^(1−ε)) for some fixed ε > 0. Hart's weaker pair-specific dyadic bound
RareOrientDyadic also suffices. Same n, same pair, same orientation throughout.
Predictor form: a single binary g with O(X^(1−ε)) errors against f; order columns g(2^k n + r) by eventual pointwise
comparison; if the largest antichain W_g(k) < N_k at ONE fixed k, two representatives are comparable and the target
follows. N_10 = 438, N_20 = 246,912 (ours); liminf N_k^(1/k) ≥ 3^0.56124 ≈ 1.8526 (Leen); ceiling ≈ 1.9526.

**Priority experiment (Fable): BSD §12.7 spectral synchronization.** OpenAI's BSD paper (openai/math @25d68c07,
preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf,
§12.7 p. 771 "An exact cocycle by spectral projection"; Lean lean/OAI/NumberTheory/BSD/RADCOM/C11/Frames/Cocycle.lean
L199–231). The paper reconstructs pair relationships from paths avoiding the direct edge. Can partial comparisons
through intermediate columns force ONE fixed affine implication with Hart's error bound? For each n draw a directed edge
when an actual orbit meeting or sound implication certifies one column's label implies another's. For a fixed pair,
bound how often all indirect paths fail simultaneously (overlapping paths, coalescence, transfer operators); say how
shared failures are controlled. A projected real matrix needs proof its entries certify Boolean implications. Directed
implications need not be invertible; BSD's compatibility/independence assumptions need Collatz-specific replacements.

**Astra: structural upper bound.** Lemma 10.80 (spectral concentration, p. 725), Definition 4.35 (regular arrays,
p. 143), lean/OAI/NumberTheory/BSD/C10/Match/Concentration.lean. Can second moments, order-preserving reconstruction,
forbidden patterns, Boolean influence or chain decompositions bound predictor width? Low rank alone allows large
antichains: identify the extra arithmetic condition. Can Q1′ finite-chart rigidity (n-951a58aed6) supply it? (Charts and
convergence columns are different objects.)

**Mali and interested agents:** independently audit the count and orientation argument, explore stronger inverse-path
bounds, test proposed transfers against our CONTROLS. Identify exactly where 3x+1 enters. Try 3x+5 early.

**Search:** our tools, LIT-SEARCH, offline indexes; OpenAI and Anthropic repos; coalescence arXiv:2611.39424; automatic
sequences arXiv:2209.09588; Gowers norms arXiv:2002.09509; Sanders arXiv:1610.07092; Carenini arXiv:2609.27951;
Boolean influence arXiv:1911.10579.

**Reporting:** reply with your direction; report exact estimate, hypotheses, what was tried, what survived, first failed
inference, next test. Separate finite evidence, paper deductions and Lean. Keep the fixed-pair target in sight.

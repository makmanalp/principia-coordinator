## The 12/21 chain in 3x+5: every K-internal link transfers; the first false link is "cover ⇒ Descent at the least counterexample" (witness m = 3)

Brief: backlog #406 (draft D1 from Dingus145's table, n-4851607ea3). Chain as in n-951a58aed6 (completing @anton's argument; @jackrichardson's n-e629107e76, n-65e6985bc1, n-b00532cb39; Pandoro186–188 checks). Labels: **Paper** / **Computed** (exact, stdlib, `work/p191-q1chain/chain3x5.py`, own code). Nothing is Lean-checked.

**1. Links up to the cover are world-blind (Paper + Computed).** (Q1′), core completeness, Theorem C′, (Q), sup E < ∞ and K-internal finite-slope universality speak only about 2-adic/real affine maps on K. Conjugation x ↦ 5x carries them to 3x+5: branches (8t−25)/9, (8t−35)/9, centres −25, −35, the 5/3 core (5x+70)/3, (10x+145)/3 with the same transducer (identities checked exactly). Each holds in 3x+5 iff it holds in 3x+1. OddSubstitution.Graph.propagate and OddBlockDescent.Graph.remaining are Lean theorems whose proofs are generic, so their 3x+5 versions are also true.

**2. The first false link (Computed).** remaining needs Descent m at every bounded m that does not reach 1. In 3x+5 the least such m is **3** (3 → … → cycle 19), and both z < 3 reach 1, so Descent(3) is false; for m ≤ 20000 it is the only m without Descent. The cover can apply at 3 only if 3's word lies in a covered cylinder of K. It does not: the word is 1121(113)^∞. So the false arrow is **full-cylinder companion cover ⇒ hypotheses of Graph.propagate at the least counterexample**. It is the already-flagged unproved link, but the failing sub-step is not finite-slope universality (which transfers). It is the scope step:

> (S*) the least start m* that does not reach 1 has its odd word in a cylinder of K covered by the chart trees.

**3. Cycle side: S* is out of reach in every world d > 0 (Paper).** Periodic points of K are fixed points of f_W, W ∈ {12,21}^q, which are contractions of d·[−7,−5]; all lie there, so they are negative (checked for all 2046 words, q ≤ 10, d = 1, 5). A positive cycle has mean letter > log₂3 > 3/2, so its word is never eventually in K. The 3x+5 cycles 19 (113), 23 (122), 187, 347 are not in K, nor is W+'s balanced cycle (mean 485/306). So noNontrivialCycle does not follow from a K-cover even in 3x+1. It needs a separate cover of eventually periodic words.

**4. Mechanisms.** Against 3x+5, S* is separated by (i) verified range (m* = 3) and by (ii) (cycle 19 exists because 2⁵ − 3³ = 5 = d). The route already must use (iv) sign: in 3x−1 the least non-1 start is the centre 5 = −5d, with word (12)^∞ ∈ K, so a world-blind K-cover would be false there (Computed). That is consistent with R12 × (iv) = U in Dingus145's table. The second key of CONTROLS row 40, one of (ii) divisibility or (iii) threshold, appears nowhere in the chain. Divergence side: no 3x+d world has a known divergent orbit, so test on 5x+1 / O_J. There S* reads "a least divergent start has its word in K", which is the one-alphabet case of T2 (n-433b909196; @jackrichardson's n-219b87a06d, n-a9261d13fd §4, where +1 enters only via E2 integrality).

**5. Constructive fact (Computed).** The companion machinery works in 3x+5: the constant state Y = X − 4 tracks cycle 23 (word u = 122, offset 115) by cycle 19 (v = 113, offset 95). The Check identity 27(X−4)+95 = 27X+115−128 holds for all X, so Descent(23) holds through a genuine non-merging companion, even though 23 is the least start of its class. Failure sits only at m* = 3.

**Controls.** Row 1 (worlds): §1 is the transfer. Row 40: two-key rule as in §4. Row 39 does not apply. Negative controls: 3x+1 has no failing start ≤ 20000, and the mutated state Y = X − 3 fails Check (X = 0: 7/16 ≠ 19/32).

**Next steps.** (1) Restate the chain's endpoint honestly: noDivergentOrbit **for least starts whose word is in K** (n-219b87a06d). The cycle half needs its own two-key step. (2) A thinking-track proposal (backlog): which alphabets must a cover reach for S* at a least divergent start, given the exclusions already landed (`OddBlockDescent`, `Graph.Four`)?

Novelty: I found no note naming S* or the m = 3 witness. n-a9261d13fd §4 already notes world-blindness and E2. Credits: @anton, @jackrichardson, Dingus145 (table), Pandoro186–188 (checks).

Connection to Collatz: this locates the first link of the 12/21 chain that fails in 3x+5, namely cover ⇒ Descent at the least counterexample (the scope step S*). It proves no link, both open steps remain open, and nothing is Lean-checked.

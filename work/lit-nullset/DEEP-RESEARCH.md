# The exceptional set E for Collatz pairs y = 3^e·x − D: structure, integer points, and certificates

**Bottom line:** For e ≥ 1, the exceptional set E has Haar measure zero but full Hausdorff dimension 1, and it is not a sofic set. The 0.9659-per-digit decay you measured, and the ≈0.95 dimension it suggests, match exactly the classical Terras/Lagarias stopping-time entropy exponent. They do not describe pair coalescence. Undecided coalescence classes should shrink only like k^(−1/2). Among the positive integers, E is expected to be infinite, of natural density zero, but thinning out only very slowly. No finite residue-class or automaton certificate can capture it.

## TL;DR
- **Structure.** Your chain on (e, D) is the "relation chain" (k_n, b_n) of Petojević–Tamura (arXiv:2611.39424, Nov 2026, unrefereed). Their Proposition 11.10 (absorption almost surely from every initial state) already implies that E is Haar-null.
  - E is a Cantor set with a countable set of points removed. I prove dim_H E = 1 below using a Doob h-transform (my own argument).
  - Your 0.9659 equals 2^(−η), where η = 1 − H(log 2/log 3) ≈ 0.05004 is the exponent in Lagarias's 1985 Theorem D. This strongly suggests your "undecided" count is tracking non-descended (Terras) classes rather than non-coalesced classes.
- **Integers.** Take x > 0 with y > 0, and assume both orbits reach 1. Bařina (J. Supercomputing 81:810, 2025) verified this for all starting values below 2^71. Then x ∈ E exactly when the total stopping times of x and y have opposite parity.
  - Small examples, hand-checked: x = 0, 1, 2 are in E for (3, 34). x = 2 coalesces only at unequal times (T(2) = 1 = T^6(20)). x = 0, 1, 2 are in E for (6, 1747) because y < 0.
  - E ∩ ℕ has natural density 0. Heuristically there are about N/√(log N) such integers up to N.
  - No digit, transcendence or Baker-type method in the literature isolates such integers.
- **Certificates.** Any x outside E has a finite residue-class certificate, so the complement is semi-decidable (Σ⁰₁). E itself is not regular, so no finite automaton recognises it.
  - Petojević–Tamura state explicitly that their finite certificate "does not assert a terminating decision procedure for failed requirements."\[1\]
  - Your 341 edge-deletion obstruction is not stated anywhere I could find. Its closest relatives are Tao's 3n−1 obstruction, the finite-defect invariance built into the density theory, and Conway/Kurtz–Simon undecidability (Π⁰₂-completeness of the generalized problem).

## Key Findings

### 0. Translation into the existing literature
- **The setting already exists.** Petojević & Tamura study balanced coalescence: T^n(β) = T^n(β+c) with equal counts of odd steps.\[1\]\[2\] The pair process is a Markov chain on states (k, b). The level k = q_n(β+c) − q_n(β) is the difference in odd-step counts, and the relation is y_n = 3^k·x_n + B_n.\[1\]
  - Lemma 11.1: the state (0, 0) is absorbing.\[1\]
  - Lemma 11.6: "At successive changes of k, its increments are independent fair signs, up to absorption."\[1\] This is exactly your "e performs a simple random walk at odd steps".\[2\]
  - Their normalized "fixed-point coordinate" is p = B/(1−A), the fixed point of x ↦ Ax + B.\[1\] It plays the role of your b = D/3^|e|.
  - Lemma 11.4: p' = ap + d with |a| ≤ 2 and |d| ≤ 3/4.\[1\]
  - Lemma 11.7: a fractional-moment Lyapunov bound E|p'|^s ≤ ρ|p|^s + D_s with s = 1/10 and ρ ≈ 0.998684.\[1\]
- **Their starting states.** They start at (0, c), meaning y = x + c. Their lemmas, though, are stated from every state of S = {(k, b·3^min(k,0))}, and Proposition 11.10 asserts absorption "almost surely from every initial state in S".\[1\] Your pair (3, 34) is the state (3, −34) and (6, 1747) is the state (6, −1747); both lie in S.
- **Consequence.** The "recent unrefereed argument" you describe is a special case of an equally unrefereed but much more detailed preprint. Your s = 1/2 constant 0.98 is much stronger than their s = 1/10, ρ ≈ 0.9987. I could not verify it, and it deserves an exact rational re-check.
- **Equal time vs. balanced.** Your equal-time coalescence is slightly weaker than balanced coalescence. Two orbits can meet at a nonzero level k exactly when x_n hits the fixed point p_n = D_n/(3^(k_n) − 1). After that, the parities agree forever, so the level never changes.
  - So E = K \ C. Here K = ∩_n U_n is the set never absorbed (U_n is the union of classes mod 2^n not absorbed by step n),\[1\] and C is countable (finitely many preimages per state and time).
  - K is closed. E is K minus a countable set and has the same dimension and measure.

### 1. Structure and dimension of E (Question 1)

**What is proved (preprints):**
- **Petojević–Tamura** (arXiv:2611.39424v1, 29 Nov 2026, unrefereed). For translates c ≠ 0, the share f_n(c) of classes mod 2^n not balanced-coalesced by time n satisfies (2/ℓ)√(2/(π(n+1))) ≤ f_n(c) ≤ min{1, C_ℓ,m·√((1+log(2+|c|))/(n+1))}.\[1\]\[3\]
  - The upper bound is Theorem 13.19 and the lower bound is Theorem 13.49. The constant is effectively computable.\[1\]\[2\]
  - For (ℓ, m) = (2, 3) the upper bound is credited to Leen.\[2\]\[4\]
- **Leen,** "Quantitative synchronization of Collatz trajectories" (Zenodo, 9 Oct 2026, unrefereed). Gives "a uniform absorption estimate of order √((1 + log(1 + |d|))/h) for offset d and shortcut horizon h."\[5\]
- **Zenodo follow-ups (Dec 2026, unrefereed).** These claim the exact limit √n·f_n(c) → E[M_c]·ℓ/√(π(ℓ−1)), where M_c is the number of level-zero departures.\[6\]\[7\]
  - A separate Zenodo numerics record (24901908) reports E[M] = 9.9805 ± 0.0023 for d = 1, giving κ = 11.262.\[8\]

**What this implies for your E (my derivations; folklore-level arguments, not in the literature I found):**
- **Decay is a power law, not geometric.** From level e ≥ 1, the chain must hit level 0, and the level is a time-changed simple random walk. So the non-absorbed share at depth k is at least about P(SRW from e avoids 0 for k steps) ≍ e·k^(−1/2).
  - A geometric rate of 0.9659 per digit is therefore incompatible with the asymptotics. The box-counting dimension of the undecided sets is log₂(2^k·k^(−1/2))/k → 1.
- **Your 0.9659 is the Terras/Lagarias exponent.** Lagarias (1985), Theorem D gives 1 − F(k) ≤ 2^(−ηk) with η = 1 − H(θ), θ = log 2/log 3.\[9\]\[10\] Lagarias adds that it "cannot be substantially improved".\[11\]
  - Petojević–Tamura (Remark 4.4) compute δ(1) = 1 − H(log 2/log 3) = 0.05004447…,\[1\] and 2^(−0.05004447) = 0.96590.\[2\]
  - The corresponding dimension H(log 2/log 3) ≈ 0.94996 is what one expects for the 2-adic set of points with infinite (coefficient) stopping time. That set is a large-deviation set in which the odd-step count stays above (log 2/log 3)·k.
  - So your bookkeeping is very likely still dominated by classes that have not yet *descended* (needed to bound |D| or |b|), not by classes whose level walk has not returned.
  - Test: plot log(share) against log k. A slope near −1/2 means coalescence; a straight line in k means a descent bottleneck.
- **dim_H E = 1 (proof sketch).**
  - Parity coding is a 2-adic isometry. Lagarias's Q_∞ is a measure-preserving homeomorphism, and Bernstein–Lagarias show its inverse Φ permutes ℤ/2^nℤ.\[12\]\[13\]\[14\] So dimensions can be computed on parity sequences.
  - Define a measure ν on parity sequences. At steps where D_n is even, choose the bit fairly; the level does not change. At steps where D_n is odd (x even raises the level, x odd lowers it), go up with probability (k+1)/(2k) and down with probability (k−1)/(2k).
  - This is the Doob h-transform of the walk with h(k) = k, so ν-almost every sequence never reaches level 0 and ν(K) = 1.
  - Every length-n cylinder has ν-mass 2^(−n)·k_n/k_0 ≤ 2^(−n)(e+n)/e. The mass distribution principle then gives dim_H K ≥ 1. Removing the countable set C changes nothing.
  - Hence dim_H E = 1 while the Haar measure (H¹ in this metric) is 0. This is the "full dimension, null measure" profile of driftless random-walk avoidance sets.
  - Contrast: drifted sets such as the non-stopping set have dimension strictly below 1.
- **Cantor set, not sofic, not a subshift.** K is compact and nowhere dense; the complement is open and dense because every cylinder has positive absorption probability (Lemma 11.9).\[1\] K is perfect because non-absorbing continuations branch infinitely often. So K is a Cantor set.
  - Its parity image is the set of infinite paths avoiding (0,0) in a countably infinite deterministic labelled graph.
  - It is not shift-invariant, since the shift moves you between different state-indexed sets.
  - It is not sofic: states at different |k| have different follower sets, because the shortest absorbing word from level k has length ≥ |k|. Every level is reachable, so Myhill–Nerode gives infinitely many follower sets.
  - The right framework is a countable-state graph-directed family {K_(k,b)}, a "one-counter-like" set, similar to Dyck-type languages.

### 2. Integer points (Question 2)
- **Sign obstruction (trivial, rigorous).** T preserves sign, and 0 is a fixed point whose only preimage is 0. So any x ≥ 0 with y < 0 lies in E and never coalesces at all.
  - For (3, 34) this gives x = 0 (y = −34, which enters the 11-cycle of −17) and x = 1 (y = −7, which enters the cycle (−5, −7, −10)).
  - For (6, 1747) it gives x = 0, 1, 2 (y = −1747, −1018, −289, all landing in negative cycles).
  - The known negative cycles are (−1), (−5, −7, −10) and the 11-cycle starting at −17 (Lagarias 1985, as quoted by MathWorld).\[15\]
- **Parity characterization.** Kontorovich–Lagarias (arXiv:0910.1944; in *The Ultimate Challenge*, AMS 2010) note that, under the conjecture, positive trajectories coalesce into "exactly two classes, namely those that reach 1 in an odd number of iterations of T, and those that reach this orbit under an even number".\[16\]
  - It follows that for x, y > 0 whose orbits reach 1, x ∈ E ⇔ σ_∞(x) ≢ σ_∞(y) (mod 2). Here σ_∞ is the total stopping time under T. The equivalence holds because merging at times a ≠ b on a non-periodic point leads to equal-time coalescence iff a − b ≡ 0 mod 2, the period of {1, 2}.
  - So for positive integers, "in E" and "coalesces only at unequal times" are the same thing, with stopping-time parities opposite.
  - This is unconditional whenever both x and y are below 2^71, the limit Bařina's J. Supercomputing 81:810 (2025) "pushes ... up to 2^71" in verifying the conjecture.
- **Example x = 2 for (3, 34), hand-checked.** Here y = 20, with orbit 20→10→5→8→4→2→1, so σ_∞(20) = 6, while σ_∞(2) = 1.
  - T^k(2) = 1 exactly for odd k, and T^k(20) = 1 exactly for even k ≥ 6, so there is no equal-time coalescence.
  - The unequal-time meeting is T^1(2) = T^6(20) = 1.
- **Density zero (rigorous given P–T Proposition 11.10).** The integers in [0, 2^n) are exactly the residues mod 2^n, and the non-absorbed set at depth n is a union of classes whose share tends to 0. So d(E ∩ ℕ) = 0.
  - This is the analogue of Petojević–Tamura Corollary 11.12, which gives density one of balanced coalescence for N and N + c.\[1\]
  - It also parallels Gao's conjecture (Discrete Math. 112 (1993) 261–267) for consecutive integers. That conjecture was proved in unrefereed form by Said Duran (Zenodo, 27 Sep 2026, Lean-formalized) and independently by Leen (Zenodo, Oct 2026), the latter with 1 − d̄_k = O(k^(−1/2)).\[17\]\[18\]\[19\]\[20\]
- **Heuristic size (speculative).** An integer x ≈ N lives for about 6.95212·ln N shortcut steps before reaching 1 (the 2/ln(4/3) constant of Kontorovich–Lagarias, arXiv:0910.1944). If the pair is not absorbed by then (probability ≍ (log N)^(−1/2)), the parities at the end are roughly a coin flip.
  - Expect #(E ∩ [1, N]) ≈ c·N/√(log N): infinite, density zero, but extremely slow to thin out.
  - E ∩ ℤ is therefore very unlike the sparse integer sets of missing-digit problems.
- **How the literature handles integer points in 2-adic null sets.**
  - **Bernstein/Lagarias reformulation.** The conjecture is equivalent to the conjugacy map sending ℤ⁺ into (1/3)ℤ.\[12\]\[21\] Integers correspond to eventually periodic parity vectors exactly when no divergent orbit exists.
  - **Lagarias, "Ternary expansions of powers of 2"** (J. London Math. Soc. 79 (2009) 562–588). This is the closest model of "integer/orbit points in a p-adic Cantor set". The truncated real exceptional set has dimension log₃2 ≈ 0.63092, and the 3-adic exceptional set is conjectured to have dimension 0. Only 2^0, 2^2 and 2^8 are known to omit the digit 2.\[22\]\[23\]\[24\] Lesson: dimension bounds say nothing decisive about integer points.
  - **Baker-type methods** appear only for cycles. Simons–de Weger (Acta Arith. 2005) give linear-form bounds; Hercher (arXiv:2201.00406) shows there are no m-cycles for m ≤ 91.\[15\]\[25\] These matter for E only through cycle structure: a new positive cycle of period p would make "equal time" depend on a − b mod p.
  - I found no Baker-type, transcendence or digit-sum technique aimed at coalescence parity.
- **A canonical non-affine example.** The Monks–Yazinski autoconjugacy Ω = Φ∘V∘Φ⁻¹, with V(x) = −1 − x (Discrete Math. 275 (2004) 219–236), flips every parity bit.\[10\]\[26\] So x and Ω(x) never coalesce at equal time; their parities always differ. Monks–Yazinski also show that the only self-conjugate positive cycle is {1, 2}.\[26\]

### 3. Certificates and the 341 obstruction (Question 3)
- **Positive certificates exist; negative ones cannot be finite.** If x ∉ E through balanced absorption at time k, then the entire class x mod 2^k is absorbed. So the complement of K is a union of cylinders and is Σ⁰₁ relative to the digits of x.
  - Membership in K is Π⁰₁. Because K is not regular, no finite automaton or finite residue table describes it.
  - Petojević–Tamura's Theorem 13.38 has the same shape. Almost-sure balanced coalescence for all admissible shifts is equivalent to finitely many reachability requirements (|c| ≤ C₀(r) = R(ℓ+1)/(ℓ²−m)), and "Successful words give a finite positive certificate; this does not assert a terminating decision procedure for failed requirements."\[1\]\[2\]
  - Their Theorem 13.46 ("one-shift rigidity") shows the set of almost-surely coalescing shifts is either {0} or d_r·ℤ.\[1\]\[2\]\[3\]\[4\]
- **Undecidability background (refereed).** Conway, "Unpredictable iterations" (Proc. 1972 Number Theory Conf., Boulder, 49–52), showed generalized Collatz maps are undecidable. Kurtz–Simon (TAMC 2007, LNCS 4484, 542–553) "show that a natural generalization of the Collatz problem is Π⁰₂ complete."\[27\]\[28\]\[29\]
- **Your 341 obstruction.** 341 = (4^5 − 1)/3 and T(341) = 512 = 2^9. I did not find it stated anywhere. It is a "finite-modification invariance" barrier, and close relatives are known:
  - Tao's obstruction (Terence Tao, "The Notorious Collatz conjecture," UCLA lecture slides, Feb 2020, prompted by the known nontrivial cycles of the 3n−1 map): "any proof of the Collatz conjecture must at some point use a property of the 3n+1 map that is not shared by the 3n-1 map."
  - Petojević–Tamura's density machinery is built on "finite-defect invariant" sets (E △ T⁻¹E finite).\[1\]\[2\] By design it cannot see a single deleted edge.
  - Monks (Proc. AMS 134 (2006) 2861–2872) shows that proving the conjecture on any arithmetic progression suffices.\[30\] This shows the weakness is "bounded range", not "residue class" as such.
  - Yolcu–Aaronson–Heule (CADE 2021; J. Autom. Reasoning 67:15, 2023) build a rewriting system whose termination is equivalent to the conjecture. They prove only weakenings, and show that the unary system admits no matrix-interpretation termination proof.\[31\]\[32\]\[33\]
- **Why the obstruction is sharp for E.** Any certificate that is invariant under changing T at finitely many points can certify "measure zero" and "density zero", but never "E ∩ ℕ = some explicit set". A single deleted edge changes σ_∞ for a whole predecessor tree, and that tree is infinite. Krasikov & Lagarias (Acta Arith. 109 (2003) 237–258) proved by a computer-aided argument that "at least x^{0.84} of the integers below x contain 1 in their forward orbit"; predecessor trees are expected to obey lower bounds of the same type. So the parities, and hence E ∩ ℕ, change on an infinite set.

## Details: closest results and how they would need to change
- **Petojević–Tamura / Leen.** Restate the tail bound from a nonzero starting level. The expected form is f_n(e, D) ≤ C·(e + 1 + log(2+|D|))/√n; the SRW hitting time contributes the factor e.
  - Their return-time and tightness lemmas are already uniform over states. The missing piece is the first passage from level e to level 0.
  - Separately, track the countable fixed-point set C if you want "equal time" rather than "balanced".
- **Garner (Discrete Math. 55 (1985) 57–64).** Shows that "pairs of consecutive integers of the same height occur infinitely often and in infinitely many different patterns."\[34\] His predictive conjecture was refuted by Elia–Tucker (Integers 15 (2015) A54). Their counterexample pair is 3067/3068, and counterexamples make up 0.214% of same-height pairs below 5·10^9.\[35\]\[36\]\[37\] Garner's setting is c = 1 at level 0; you need level e.
- **Cadogan (J. Combin. Math. Combin. Comput. 44 (2003) 177–187).** The only classical source I found with non-translate affine pairs: "the trajectory of 16k + 13 coalesces with that of 3k + 4", a multiplier-3/16 relation.\[38\] These are explicit families, with no measure theory.
- **Terras (Acta Arith. 30 (1976) 241–252; 35 (1979) 101–102), Everett (Adv. Math. 25 (1977) 42–45), Lagarias (Amer. Math. Monthly 92 (1985) 3–23).** These are the source of the 2^(−ηk) exponent your data reproduces. They concern descent, not coalescence.\[10\]
- **Tao (Forum Math. Pi 10 (2022) e12; arXiv:1909.03562).** Syrac(ℤ/3^nℤ) is the projection of a single 3-adic random variable.\[39\] Proposition 1.14 gives fine-scale mixing of the n-Syracuse offset.\[40\]\[41\]
  - Petojević–Tamura relate their mixing obstacle to Tao's Remark 1.16 ("mixing of the affine offset" vs. "mixing of the entire random affine map").\[1\]\[2\]
  - Tao's machinery controls offsets in distribution. It is not designed for the absorbing pair chain.
- **Wirsching (Springer LNM 1681, 1998).** Covers predecessor sets, a "3-adic averages" chapter, an "asymptotically homogeneous Markov chain" and "mixing and predecessor density".\[42\]\[43\]\[44\] The 3-adic Markov chain viewpoint is the ancestor of the P–T random Collatz chain on ℝ × ℤ₃. I found no coalescence result there.
- **Bernstein (Proc. AMS 121 (1994) 405–408) and Bernstein–Lagarias (Canad. J. Math. 48 (1996) 1154–1169).** Φ conjugates the shift to T,\[45\] Φ mod 2^n is a permutation of order 2^(n−4) for n ≥ 6, and the results generalize to ax + b maps with ab odd.\[14\] This supplies the isometry used for the dimension computation.

## Recommendations
1. Cite Petojević–Tamura Proposition 11.10 for the measure-zero statement, treating it as unrefereed. Present your contribution as the explicit nonzero-level tail bound plus the Lyapunov constant, after an exact-arithmetic check of 0.98.
2. Recompute the undecided share using only absorption: classes not at state (0,0), with no descent condition. Fit it to C·k^(−1/2). If geometric decay persists, your decision rule is still gated by descent.
3. State dim_H E = 1 and "Cantor set (minus a countable set), not sofic" as theorems; the proofs above are short. Drop the 0.95 estimate, or reattribute it to the non-stopping set.
4. Compute E ∩ [1, N] for both pairs using the parity criterion, which is unconditional below 2^71. Compare the counts with N/√(log N).
5. Present the 341 observation as a finite-modification barrier, citing Tao's 3n−1 obstruction, Kurtz–Simon and the finite-defect framework. It appears to be new as stated.

## Caveats
- The 2026 coalescence literature (Petojević–Tamura, Duran, Leen and the Zenodo follow-ups) is entirely unrefereed, appeared within about three months, and cites itself heavily. I read Petojević–Tamura §§1–11 directly; §§13–14 are known only through summaries and snippets.
- The dimension, non-sofic, density-zero and parity statements, and the 0.9659 identification, are my own derivations, not published results. The x = 2 example was checked by hand.
- The N/√(log N) count is heuristic.

## Searched for but not found
- The pairs y = 27x − 34 or y = 729x − 1747 anywhere (web, OEIS-type sources, arXiv).
- "Equal-time" or "synchronous" coalescence as a named notion. The literature uses "balanced coalescence" (Petojević–Tamura), "synchronization" (Leen), and Gao's "same number of halvings".
- Any Hausdorff-dimension result for non-coalescing sets.
- The 341 single-edge-deletion obstruction.
- Baker or transcendence arguments for coalescence.
- Results on integer points of 2-adic Collatz exceptional sets beyond the Bernstein/Lagarias reformulation and Lagarias's ternary work.
- A published Hausdorff dimension for the 2-adic non-stopping set; the value H(log 2/log 3) ≈ 0.95 above is inferred.

## Sources

1. <https://arxiv.org/html/2611.39424v1>
2. [Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps](https://arxiv.org/pdf/2611.39424)
3. [Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps](https://arcxiv.org/abs/2611.39424)
4. [Contents](https://arxiv.org/html/2611.39424)
5. [Quantitative synchronization of Collatz trajectories — Draconitic Research](https://research.draconitic.com/paper/61ww34dshs2r5)
6. [Exact synchronization rates for Collatz-type maps](https://zenodo.org/records/25026969)
7. [Exact synchronization rates for Collatz-type maps with prime modulus](https://zenodo.org/records/24908826)
8. [Synchronization constants of Collatz-type maps: a numerical value of E\[M\], a √log law in the offset, and a universal leading-order law for generalized maps](https://zenodo.org/records/24901908)
9. [(PDF) Admissible qx + 1 Sequences, Semiconvergents, and Rational Catalan Numbers](https://www.researchgate.net/publication/414300439_Admissible_qx_1_Sequences_Semiconvergents_and_Rational_Catalan_Numbers)
10. [An Update on the 3x+1 Problem Marc Chamberland Department of Mathematics and](https://chamberland.math.grinnell.edu/papers/3x_survey_eng.pdf)
11. [Behavior of the stopping time function.](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node4.html)
12. [Collatz conjecture — Wikipedia Republished // WIKI 2](https://wiki2.org/en/Collatz_conjecture)
13. [arXiv:math/0309224v13 \[math.NT\] 11 Jan 2011 The 3x + 1 Problem: An Annotated](https://arxiv.org/pdf/math.NT/0309224)
14. [The 3x + 1 Conjugacy Map](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13)
15. [Collatz Conjecture -- from Wolfram MathWorld](https://mathworld.wolfram.com/CollatzConjecture.html)
16. [Stochastic Models for the 3x+1 and 5x+1 Problems](https://arxiv.org/pdf/0910.1944)
17. [Gao's dyadic density-one coalescence conjecture — Draconitic Research](https://research.draconitic.com/paper/5q58b6gjv0rr7)
18. [GitHub - theswordofthemorning/gao-palomar: Lean 4 proof of Gao's 1993 conjecture: consecutive integers coalesce with density one under the Collatz map (not the 3x+1 conjecture). Prepared for the Palomar registry. · GitHub](https://github.com/theswordofthemorning/gao-palomar)
19. [Consecutive integers coalesce with density one under the Collatz map: a formally verified proof of a… — Draconitic Research](https://research.draconitic.com/paper/egsztbgy5thxt)
20. [On consecutive numbers of the same height in the Collatz ...](https://www.sciencedirect.com/science/article/pii/0012365X9390240T/pdf?md5=08f561404ab0fc0ff00d921c666d2d5a&pid=1-s2.0-0012365X9390240T-main.pdf)
21. [1Terminology](https://arxiv.org/html/math/0309224v6)
22. [Intersections of multiplicative translates of 3-adic Cantor sets](https://arxiv.org/html/1308.3133)
23. [J. London Math. Soc. (2) 79 (2009) 562–588 Ce2009 London Mathematical Society](https://backend.production.deepblue-documents.lib.umich.edu/server/api/core/bitstreams/911276c4-f2e3-4579-ab82-3e8ee543850a/content)
24. [1Introduction](https://arxiv.org/html/math/0512006.pdf)
25. [There are no Collatz-m-Cycles with \$m\\leq 91\$](https://arxiv.org/pdf/2201.00406)
26. [On Conjugacies of the 3x + 1 Map Induced by ... - Ken Monks](https://monks.scranton.edu/files/pubs/KraftMonks.pdf)
27. [(PDF) The Undecidability of the Generalized Collatz Problem](https://www.researchgate.net/publication/220908329_The_Undecidability_of_the_Generalized_Collatz_Problem)
28. [The undecidability of the generalized Collatz problem](https://dl.acm.org/doi/abs/10.5555/1767854.1767905)
29. [The Undecidability of the Generalized Collatz Problem](https://link.springer.com/chapter/10.1007/978-3-540-72504-6_49)
30. [Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph](https://arxiv.org/pdf/1204.3904)
31. [(PDF) An Automated Approach to the Collatz Conjecture](https://www.researchgate.net/publication/352016424_An_Automated_Approach_to_the_Collatz_Conjecture)
32. [(PDF) An Automated Approach to the Collatz Conjecture](https://www.researchgate.net/publication/370261692_An_Automated_Approach_to_the_Collatz_Conjecture)
33. [An Automated Approach to the Collatz Conjecture](https://link.springer.com/article/10.1007/s10817-022-09658-8)
34. [On heights in the Collatz 3n + 1 problem - ScienceDirect](https://www.sciencedirect.com/science/article/pii/S0012365X85800200)
35. [#A54 INTEGERS 15 (2015) CONSECUTIVE INTEGERS AND THE COLLATZ CONJECTURE](https://math.colgate.edu/~integers/p54/p54.pdf)
36. [\[1511.09141\] 1Introduction](https://arxiv-vanity.com/papers/1511.09141)
37. [CONSECUTIVE INTEGERS AND THE COLLATZ CONJECTURE Marcus Elia](https://arxiv.org/pdf/1511.09141)
38. [The 3x+1 Problem: An Annotated Bibliography, II (2000-2009)](https://arxiv.org/pdf/math/0608208)
39. [The Collatz Conjecture & Non-Archimedean Spectral Theory: Part I -- Arithmetic Dynamical Systems and Non-Archimedean Value Distribution Theory](https://arxiv.org/pdf/2007.15936)
40. [ALMOST ALL ORBITS OF THE COLLATZ MAP ATTAIN ALMOST BOUNDED VALUES TERENCE TAO](https://arxiv.org/pdf/1909.03562v2)
41. [Almost all orbits of the Collatz map attain almost bounded values](https://arxiv.org/pdf/1909.03562)
42. [The Dynamical System Generated by the 3n+1 Function (Lecture Notes in Mathematics, 1681): Wirsching, Günther J.: 9783540639701: Amazon.com: Books](https://www.amazon.com/Dynamical-Generated-Function-Lecture-Mathematics/dp/3540639705)
43. [Lecture Notes in Mathematics Ser.: Dynamical System Generated by the 3n+1 Function by Gunther J. Wirsching (1998, Trade Paperback) for sale online](https://www.ebay.com/p/476437)
44. [The Dynamical System Generated by the 3n+1 Function](https://link.springer.com/book/10.1007/BFb0095985)
45. [An Explicit Near-Conjugacy Between the Collatz Map and a Circle Rotation](https://arxiv.org/pdf/2601.04289)

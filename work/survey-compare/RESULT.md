Source artifact: https://claude.ai/artifact/CpS2AdjfgHHeEghKsXYTNE
AI-generated non-blind comparison survey, 13 Dec 2026, unrefereed; claims not independently verified.
See work/survey-compare/PROMPT.md (the prompt) and work/survey-compare/ADDENDUM.md.

---

# Principia "Collatz Conjecture" project vs. the published literature: what is known, what is new, what is doomed, what has not been tried

The project's closing method (well-founded induction on a semantic "price" rank, with steps certified by 2-adic affine identities on residue cylinders) is a generalization of the finite-multiplier induction that Applegate and Lagarias showed in 2006 cannot clear the class −1 mod 2^j. The critic's L1/L3 world-transfer result turns that one-world obstruction into a general one. So the forests can never be what proves the conjecture. Every bit of integer-specific content has to come from the base of the rank. The literature supplies such content only for the no-cycle half: the verified range plus Diophantine bounds on log2 3, and even these only for bounded cycle complexity. For the no-divergence half the literature supplies nothing.

## TL;DR

- **Doomed as a closing method, sound as infrastructure.** Every leaf certificate is an identity on a 2-adic cylinder, so a closed forest proves only "Below rank ⇒ Q", and that holds in every 3x+d world. This is the Applegate–Lagarias −1-wall argument (J. Number Theory 117, 2006, §2) [PR], generalized from the single world −1 to every rational-cycle world. Escaping it requires a base containing statements false in every multi-cycle world. The only finitely checkable statements of that kind in the literature are the verified range (Bařina, "Improved verification limit for the convergence of the Collatz conjecture", J. Supercomputing 81:810, 2025, which "pushes the limit for which the conjecture is verified up to 2^71") [PR] and Rhin-type bounds on |p log 2 − q log 3|. Through Hercher's m-cycle argument (J. Integer Seq. 26, 2023, Art. 23.3.5, which proves m ≥ 92, improving Simons–de Weger's m ≥ 76) [PR], these handle only cycles with few local minima, and they do nothing for divergence.
- **Most "new" concepts are known under other names.** The 3-adic slope lemma is a corollary of Terras' affine formula. Pair coalescence with a t^(−1/2) tail is in Petojević–Tamura (arXiv 2611.39424) [PP]. Ray-29 sufficiency is a Monks/Andaloro sufficient set. The generation lemma is a connectivity reformulation in the style of Andaloro (2002). The matrix-rule-removal result overlaps Yolcu–Aaronson–Heule Thm 3.8 (J. Automated Reasoning 2023) [PR]. Genuinely new, and worth writing up: the formal world-transfer meta-theorem, the Lean method-barrier library, the bounded-gaps/Banach-density equivalence, and the "never-closes" certificate.
- **Verdict: a sophisticated, well-instrumented reformulation that cannot work as stated.** Its most valuable output is a machine-checked barrier theory. The most plausible next steps are negative or base-side: grand-orbit-component non-closure certificates across many-cycle worlds, Diophantine and verified-range base certificates imported from existing Lean m-cycle formalizations, and divergent sibling maps as controls for the untested divergence half.

## Key Findings

### Concept-to-literature map

| Project concept | Closest literature equivalent | Verdict | Sources |
|---|---|---|---|
| Price/rank/wallet induction on callers (well-founded, not size) | Applegate–Lagarias "uphill" multiplier induction for the weak 3x+1 conjecture (pay size to move to a good class); well-founded monotone algebras in termination proving | Cousin; Doomed-by-barrier when steps are 2-adic identities | Applegate–Lagarias 2006, JNT 117, math/0411140 [PR]; Yolcu–Aaronson–Heule 2023, JAR 67, 2105.14697 [PR] |
| Forests (prefix-free 2-adic class trees closed by merges) | Strong-stopping-time trees of residue classes; A–L Tables 1–2 ("class bits" form a prefix code covering every class mod 4096 except −1) | Known | Terras 1976 [PR]; Lagarias 1985 [PR]; A–L 2006 [PR] |
| Helper payments (cheaper callers via affine contacts) | Multipliers m ∈ W that move a bad class to a good one | Cousin (helpers play the role of multipliers, without semigroup closure) | A–L 2006 [PR] |
| L1 leaf transfer / L3 / N1 (closed forest true in every world) | A–L's proof that −1 mod 2^j "can never be eliminated" by finite multiplier lists (an iterate of −1 stays negative); Sultanow: all local predecessor statistics of 3x+1 equal those of 3x−1 | Known in germ (world −1); New as a general formal statement for non-size ranks and worlds d>0 | A–L 2006 [PR]; Sultanow 2026, Preprints.org 202610.2552 [PP] |
| Pair-walk state (k,c), y=3^k x+c, pump | Balanced coalescence of two orbits at integer gap c; affine-pair bookkeeping | Cousin (the coalescence content is Known; the automaton presentation was not found) | Petojević–Tamura 2026, 2611.39424 [PP] |
| Haar-a.e. synchronous coalescence, t^(−1/2) tail | f_n(c) ≍ (n+1)^(−1/2), "extends the known standard Collatz estimate" | Known | Petojević–Tamura 2026 [PP]; Leen 2026 (Zenodo) [INF][1] |
| Relay / relay pump | No literature equivalent found | New (internal; relative statements only) | — |
| Generation lemma G1; "R(m) ⇒ R(m+1)" dictionary | Compressed 3x+1 graphs: conjecture ⇔ graph weakly connected; sufficient sets | Known (connectivity reformulation) | Andaloro 2002, Fibonacci Q. 40 [PR]; Monks 2006 [PR]; Monks et al. 2013 [PP][2] |
| 3-adic slope lemma | Terras/Lagarias affine form T^k(x)=3^{o}x/2^k+ρ; Bernstein–Lagarias conjugacy | Special case (elementary corollary) | Terras 1976 [PR]; Bernstein–Lagarias 1996 [PR] |
| Renormalization of subtrees | 3x+1 tree distribution, Wirsching's predecessor structure | Cousin (not checked in detail) | Applegate–Lagarias 1995, Exp. Math. 4 [PR] |
| Ray-29 "every point of one progression reaches 1" | Sufficient progressions (e.g., n ≡ 1 mod 16 suffices) | Known | Andaloro 2000, Fibonacci Q. 38 [PR]; Monks 2006 [PR][2] |
| Ray-29 first-failure cut (verified range + bound on first failing index) | Minimal-counterexample constraints | Known pattern; the cut hypothesis is itself Collatz-equivalent in strength | Lagarias 1985 [PR]; Eliahou-type bounds [PR, not re-opened] |
| Bounded gaps ⇔ Banach density 0 of non-reaching set | Density of invariant sets (Leen; Sultanow log-density; Petojević–Tamura natural density) | New as stated (cousin of invariant-set density work) | Petojević–Tamura 2026 [PP]; Sultanow 2026 [PP] |
| WalletPersistentCut (infinite branch + 2-colouring) | König/compactness; non-termination certificates by regular languages | Known technique, new application | Endrullis–Zantema 2015, RTA LIPIcs 36 [PR] |
| FiniteFeeTableObstruction, LagRule…, RayFortyExitNegativeCycle | "−1 can never be eliminated by this method"; "an infinite set of multipliers" is needed | Known pattern; extending it to the −17 cycle (−25) is the same argument | A–L 2006 [PR] |
| Matrix rule removal for ⌈px/q⌉ string systems | No natural matrix interpretation proves termination of the unary Collatz system, nor of the trivially convergent 3n/2 system W | Largely Known | Yolcu–Aaronson–Heule 2023 [PR] |
| Automatic predictor needs ≥ cX^(21/25) errors | Asymptotic Cobham; non-definability of reachability in Büchi arithmetic via Cobham | Cousin; the exponent claim is unverified | Konieczny, 2209.09588, Acta Arith. [PR]; Dhiman–Pandey 2026, 2602.06066 [PP] |
| "Never-closes" world certificate (B2) | A–L's −1 argument is a single-world instance; counter-model and non-termination certificates in rewriting | Cousin; New in this form | A–L 2006 [PR]; Endrullis–Zantema 2015 [PR] |
| PartitionLeafBound (antichain ≤ leaves) | Elementary prefix-code combinatorics | Known (trivial) | — |

## Details

### B. Barriers: is the closing method already known to be doomed?

**Yes, in a precise sense.** Applegate and Lagarias set out to prove the weak 3x+1 conjecture by induction on size, using an "uphill" move: multiply n by a wild integer m to switch from a bad class s mod 2^j to a good one. They found by computer search that "for suitable j it is possible to establish decrease on every residue class (mod 2^j) except for −1 (mod 2^j)". They then proved that this class "can never be eliminated this way". The proof is a world-transfer argument in miniature. Members of −1 mod 2^j follow the same path as −1 for j steps, so the affine form (m1⋯mj·a·n + b)/2^j is evaluated at the 2-adic point n = −1, where "all iterates of −1, times multipliers, remain negative". That forces (m1⋯mj)a ≥ 2^j + b and hence no decrease for positive n. They concluded "it will be necessary to consider an infinite set of multipliers". This is the project's L1 restricted to world −1 and a size rank. The critic's VERDICT generalizes it to (i) non-size, semantic ranks and (ii) worlds d > 0, where positivity holds and the price inequality survives. The project's own FiniteFeeTableObstruction and RayFortyExitNegativeCycle are further instances of the same pattern.

The published analogue of Barrier 2 also exists. Sultanow's preprint states that "every local statistic of the predecessor trees of 3x+1 … coincides with that of 3x−1, which is 3x+1 on the negative integers and has three cycles. Local branching statistics therefore determine neither the cycle structure nor basin membership" [PP].[3] Barrier 5 is Kurtz–Simon: the generalized Collatz problem is Π⁰₂-complete (TAMC 2007, LNCS 4484, 542–553) [PR].[4]

**How Applegate–Lagarias got past −1, and why it does not transfer.** Lemma 2.2: for x ≡ −1 mod 2^k and j ≡ 1, 5 mod 6 with j ≤ k, the multiplier m = (2^j+1)/3 satisfies T^j(mx) = x + (x+1)/2^j ≤ ((2^j+2)/2^j)·x. Lemma 2.3 then eliminates −1 + 2^k mod 2^(k+1) for each k ≥ 12, choosing j ≡ 1 mod 6 with k−10 ≤ j ≤ k−5 and finishing with the finite set H = {5,7,11,13,23,29,43}. The overall contraction factor is 1235/1264. Three integer-specific ingredients do the work:

1. **Finite 2-adic depth of positive integers.** A positive x has v₂(x+1) ≤ log₂(x+1), so the infinite family indexed by k bottoms out for each x. At the 2-adic point −1 the depth is infinite. This is an Archimedean fact (|x+1|₂ ≥ 1/(x+1)), and it is what defeats Barrier 1.
2. **Positivity** in the size bound x + (x+1)/2^j ≤ (1+2/2^j)x.
3. **A bootstrap base.** Lemma 3.2 uses the weak conjecture on [1, 2^j−2] to extend the wild-number range (a see-saw induction).

The decisive difference is that the target was the *weak* conjecture: membership in a multiplicative semigroup, now known to equal {a/b : 3 ∤ b}. Our inference, not stated by A–L: a cycle contributes only the trivial product identity to the semigroup, so the weak conjecture is blind to cycles. That would explain why an argument escaping only Barrier 1 could succeed there. For full Collatz the same machinery would still be a family of 2-adic identities, so it would transfer to world 5. **Two-arm gates (c, 9c−1) could do a multiplier's job against the −1 wall** if indexed by 2-adic depth, with positivity inside each step. They cannot do it against Barrier 2, because a Q-link is an equivalence P(c) ↔ P(9c−1), not a free uphill move in a semigroup.

**Has anyone combined a non-size well-founded induction with finite residue certificates?** Yes, in three places, and each got its integer content from outside the certificates:

- A–L (above): Archimedean depth bound, positivity, verified bootstrap interval.
- Yolcu–Aaronson–Heule: well-founded monotone algebras with matrix/arctic interpretations. They proved termination only of weaker variants. Their Theorem 3.8 shows no natural matrix interpretation of any dimension makes even one rule of Zantema's unary Collatz system strictly decreasing. The proof uses Berstel's result that no N-rational sequence satisfies x_{8n+1} > x_{9n+2} for all n, which is a growth obstruction, not a counter-model. They note that the argument "appear[s] not to apply" to their mixed binary–ternary system [PR].
- Krasikov–Lagarias: inequality systems indexed by classes mod 3^k with LP certificates. Their content is distributional (x^0.84 lower bound, Acta Arith. 109, 2003) [PR].[5] Applegate–Lagarias' earlier x^0.81 bound counts |n| ≤ x, so the method does not distinguish signs.[6]

### B (concrete). What the base of the rank must supply

Under N1, the base (direct orbit computations, the verified range, pointwise Merged/Meets at explicit integers, Live callers) together with sub-anchor points must contain a false caller of every multi-cycle world. The table below lists each candidate input.

| Integer-specific input | Kills world −1 (Barrier 1/2, negatives)? | Kills world d>0 (positive rationals, e.g. j/5)? | Cycle half / divergence half | Finite Lean certificate? |
|---|---|---|---|---|
| Positivity / Archimedean size (x>0, price inequalities valid for t≥0) | Yes (A–L −1 argument; the critic's price inequality fails only by sign at d=−1) | **No**: world-5 points are positive, and the price inequality held at all 15,053 false helpers | Cycle half only | Yes (linear arithmetic) |
| Finite 2-adic depth, v₂(x+1) ≤ log₂(x+1) | Yes (rules out the fixed point −1) | No (j/5 also has finite depth in general) | Neither alone; enables A–L-type infinite families | Yes |
| Unit lower bound n ≥ 1 / least element / minimal counterexample | No (negatives have no least element, but a size rank already fails there) | **No**: world 5 is discrete (j ∈ ℕ), so minimal counterexamples exist there too; 3x+5 has the cycle 1→4→2→1, i.e. 1/5→4/5→2/5 for T | Cycle half | Yes, but it adds nothing world-distinguishing |
| "Least element of a class is its anchor" | Same as above | No (true in the j/5 lattice) | — | Yes |
| Verified range (all n < 2^71 reach 1; Bařina, J. Supercomputing 81:810, 2025) | Yes (−1, −5, −17 are small) | Yes for every world with a cycle point below 2^71 as a rational; e.g. 1/5 refutes world 5 | Cycle half; for divergence only "no small divergent start" | Only as a hypothesis (Lean files take it as `hX`) |
| Diophantine bounds on log₂3 (Rhin; Simons–de Weger; Baker) | Not needed | Kills worlds whose cycles are large and have few local minima | Cycle half only, bounded complexity (m ≤ 91) | Yes: Hercher m ≤ 91 is formalized from Rhin + 2^71 (Alick's Lean repo) [AI/INF][7] |
| Integrality of cycle solutions ((2^n−3^k) divides the parity-vector sum) | Implicit | This is exactly what separates world 1 from world d; no general method known (Barrier 6) | Cycle half | Per parity vector yes; uniformly no |

Three conclusions follow.

- **Positivity alone can never suffice**, because world 5 satisfies it. The critic's data confirm this: the price inequality holds at every false helper in world 5.
- **The only known world-5-killing inputs are numerical.** One is the verified range. The other is the Rhin/Hercher Diophantine machinery, which reaches every world whose cycles are large *and* have at most 91 local minima. Hercher 2023 also shows that verification up to 3·2^69, which Bařina's 2^71 covers, forces every nontrivial integer cycle, whatever its m, to have K ≥ 1.375·10^11 odd terms. LeeMarshall1113's repo [AI] reports Lean-checked m ≤ 110 conditional on the same inputs.[8] There are infinitely many rational-cycle worlds and no uniform input is known. This is Barrier 6.
- **Nothing in the literature supplies a divergence-half base.** No 3x+d world has a known divergent orbit, so the world barrier is silent there (as the project noted). The available distributional tools all hold equally for 3x−1 and for generalized maps: Tao, Forum Math. Pi 10 (2022) e12 (Col_min(N) ≤ f(N) "for almost all N … in the sense of logarithmic density") [PR]; Gonçalves–Greenfeld–Madrid, Indiana Univ. Math. J. 74 (2025) 1–46 [PR]; Krasikov–Lagarias. So the closing method has no integer-level foothold on Step^D at all.

**Can price be made size-dominated on all but finitely many 2-adic shadow classes?** Not for genuine Collatz, and the reason is structural. Lagarias 1985 (Theorems C, D), as recalled by A–L: "there still remain exponentially many residue classes (mod 2^j) not having this decreasing property". So a bounded-clock size rank fails on exponentially many classes, not finitely many. With multipliers, A–L reduce the failures to the single class −1. The following derivation is ours (elementary, but not found stated in the literature). If x* is a rational periodic point of period p with a odd steps, the return map on its shadow cylinder is T^p(x) − x = (λ−1)(x − x*) with λ = 3^a/2^p, and 2^p = ∏(3 + 1/x_i) over the odd cycle points.

- For a **negative** cycle (−1, −5, −17, …), every factor is below 3, so λ > 1 and x* < 0. *Every* positive integer in the shadow cylinder strictly increases over the return block. A size-dominated rank must fail on the whole cylinder. This is the A–L wall, generalized to each negative cycle; the project's −25 example on the −17 cycle is an instance.
- For a **positive-rational** cycle (world d > 0), λ < 1 and x* > 0. Size descends for x > x* and fails only below x*. Size-dominance is therefore achievable there apart from finitely many small integers, but the descent statement is also true in world d. Only a base that is false at x* (the verified range, when x* < 2^71) separates the worlds.

So size-dominated ranks fail exactly, and unavoidably, on negative-cycle shadows. Positive-rational shadows are harmless to size but invisible to identities.

### B2. Model-theoretic non-closure certificates

**What exists in the literature.**

1. **Within 3x+1:** A–L's −1 argument is a one-world non-closure certificate for the class "finite multiplier lists + size descent". It exhibits a point where every step certificate holds and descent fails [PR]. No paper was found that does this systematically across many 3x+d worlds.
2. **Rewriting:**
   - Endrullis–Zantema, "Proving non-termination by finite automata" (RTA 2015): "find a non-empty regular language of terms that is closed under rewriting and does not contain normal forms". This is a finite, SAT-encodable *non-termination* certificate [PR].
   - Neurauter–Middeldorp (LPAR 2012) prove separation results: matrix interpretations over ℝ are strictly stronger than over ℚ, which are strictly stronger than over ℕ, and the dimension hierarchy is infinite.[9] These are statements about what a class of interpretations cannot prove [PR, abstract only].
   - Yolcu–Aaronson–Heule's interpretation-class impossibility is a growth-rate obstruction, not a counter-model. They also note that derivation-length bounds limit single-step matrix (exponential) and arctic (linear) proofs [PR].
3. **Weak arithmetic:** no peer-reviewed result was found showing Collatz or a 3x+d statement unprovable in a fragment via a non-standard, 2-adic or rational model. Mirkowska–Salwicki (arXiv 2310.13035) [PP] assert that "the Collatz property can be falsified in non-standard models" of Presburger-type theories.[10][11] Their headline claim (Collatz "becomes theorem") is unreliable, and the model construction was not checked. Dhiman–Pandey (arXiv 2602.06066) [PP] prove a *definability* barrier: reachability of T_{q,d} with q+d a power of 2 (including 3x+1) is not first-order definable in Büchi arithmetic ⟨ℕ,+,V_q⟩. The proof uses Cobham's theorem and does not depend on the Collatz conjecture.
4. **Relativization (Baker–Gill–Solovay style):** structurally, L1 is a relativization barrier. The forest calculus is sound in every structure (ℤ₂, T), so it cannot prove anything false in one of them. We found no Collatz paper that frames it this way.

**Why the project's certificate rarely bites, and how to strengthen it.** The current certificate fixes one label (P = "reaches the world-d image of 1") and asks for a point where Q_B is false and every helper is true. Since roughly half of any pool is false at any point, it dies as pools grow. Four stronger versions:

- **(a) Grand-orbit-component certificate (strictly stronger, same soundness).** At a world point t, build the finite graph whose vertices are the cycles reached by B(t), 9B(t)−1 and each helper's two arms, with an edge for each helper's arm pair. Any T-invariant 2-colouring of cycles that separates B's two cycles while keeping each helper's arms monochromatic refutes closure. This is possible iff B's two cycles lie in different components. It is the G1 generation lemma applied pointwise, and the finite specialization of WalletPersistentCut. In a world with C cycles, a helper now "costs" only a merge of two colour classes, not a truth value.
- **(b) Many-cycle worlds, chosen adaptively per pool.** Sultanow's census gives 1097 primitive cycles of 3x+c for |c| ≤ 1000 (words of length ≤ 40) [PP]. In 3x+5, two cycles of the same type attract about 50% and 9% of integers.[3] Search jointly over (d, t) for a point maximizing the number of components.
- **(c) Regular-language certificates à la Endrullis–Zantema.** Find a finite automaton over 2-adic digits of t recognizing a non-empty set of cylinders closed under refinement in which no leaf closes over the pool. This is a finitely checkable "never closes" witness that need not be tied to a rational point.
- **(d) Irrational 2-adic points via compactness.** WalletPersistentCut is already the complete certificate (an infinite branch is a 2-adic point). Rational worlds are just the points where it can be evaluated.

These are negative tools: they prune hopeless pools. They cannot make the method succeed.

### C. The ray-29 first-failure reframing

"Every point of ray 29 reaches 1 ⇔ Collatz" is a Monks/Andaloro-type sufficient progression (Andaloro 2000 showed n ≡ 1 mod 16 suffices [PR]).[2] `finite_test` says the verified range plus "the first failing ray-29 index is below 1.086·10^11" implies Collatz. That is a minimal-counterexample-is-small statement, and its hypothesis is as hard as the conjecture. The replay lower bound (r > 591 + 3.5·log₂ m distinct first-hit times) is a minimal-counterexample constraint in the tradition of cycle-length and stopping-time lower bounds. It is not tied to stopping-time spectra, transfer operators, or Siegel's (p,q)-adic numen (arXiv 2412.02902 [PP]) beyond analogy. Verdict: **Known pattern; merely analogous to the spectral and numen work.**

### D. Untried directions compatible with Lean-checked certificates (ranked by plausibility × checkability)

1. **Diophantine/verified-range base, imported.** *Input:* Rhin-type lower bounds on |p log 2 − q log 3| plus the 2^71 verification. *Use:* show mechanically that each tested multi-cycle world has a false caller inside the base, and add m-cycle exclusions as base facts. *Checkability:* high. Lean formalizations of Hercher's m ≤ 91 from these two hypotheses exist in public repos [AI/INF]; one related repo (ericmerle3789) posted an erratum that its headline theorem was circular, so audit carefully.[7][12] *Limit:* cycle half, bounded m only.
2. **Component and many-cycle non-closure certificates (B2 a–c).** *Input:* explicit rational cycles of 3x+d (integer cycle equations). *Checkability:* high, by `decide` on finite orbit data. *Value:* prunes the search and quantifies how far a pool is from closable.
3. **Divergent sibling controls for Step^D.** *Input:* a map with a proven divergent orbit. Matthews' examples include maps with "provably divergent trajectories" (non-relatively-prime type, e.g. 3|x ⇒ 3|T(x)) [PR, Matthews in *The Ultimate Challenge*, AMS 2010; Siegel 2412.02902 Example 2.2 PP].[13][14] Run the closing machinery on such a map: any scheme that "closes" there is unsound for the divergence half. 5x+1 is only heuristically divergent: Kontorovich–Lagarias ("Stochastic Models for the 3x+1 and 5x+1 Problems", arXiv 0910.1944, in *The Ultimate Challenge*, AMS 2010) say their models "yield heuristic predictions (conjectures)" and that "it is conjectured that almost all 5x+1 trajectories diverge" [PR]. *Checkability:* high.
4. **A–L-style infinite parametrized gate families against −1.** *Input:* finite 2-adic depth of positive integers plus positivity. *Checkability:* moderate; symbolic j inside Lean affine identities. *Value:* would retire Barrier 1 for the project, but L1 guarantees it does nothing for Barrier 2.
5. **Krasikov–Lagarias LP certificates.** *Input:* exact rational dual LP solutions mod 3^k. *Checkability:* high. Mazur's unrefereed 2026 preprint reportedly Lean-formalizes an x^0.90 level-18 certificate, as reported in Wirsching-program preprint 2608.27617 [PP].[15] *Limit:* distributional and sign-blind, so it cannot supply world-killing base facts.
6. **Tao/GGM 3-adic equidistribution** for bounding the density of Live callers. *Input:* 3-adic equidistribution of Syracuse variables (logarithmic density). *Checkability:* low (a heavy formalization). GGM extend it to whole families, so Barrier 5 applies. Mazur's natural-density upgrade is an unrefereed preprint on proofatlas.ai [PP/INF].[16][17]
7. **Mahler Z-numbers / rational-base numeration (Akiyama–Frougny–Sakarovitch, Israel J. Math. 168, 2008) [PR]; ×2×3 rigidity; function-field analogues.**[18] No identified integer-level input that a base could use. Vasilyev links Mahler's map ⌈3x/2⌉ to the Collatz family (arXiv 2611.20344) [PP].[19] Low on both axes.

### E. What to write up

- **Genuine contributions:**
  - The world-transfer meta-theorem (L1 + L3/N1) as a Lean theorem: "every forest certificate is valid on ℤ₂; hence the base must refute each multi-cycle world". Frame it as the formal generalization of A–L §2 and cite Sultanow.
  - The Lean method-barrier library (RankCut, FiniteFeeTable, BoundedAdditiveRankWindow, the rank-cycle obstruction).
  - The bounded-gaps ⇔ upper-Banach-density-0 equivalence, as a short note after a novelty check against the invariant-set density literature.
  - The component-based never-closes certificate.
  - Candidates for formal-conjectures: the equivalence variants, as statements only.
- **Rediscoveries; cite rather than claim:** the slope lemma (Terras); pair coalescence (Petojević–Tamura); ray-29 sufficiency (Monks/Andaloro); G1 (Andaloro-style connectivity); finite-cover obstructions (A–L); matrix rule removal (Yolcu–Aaronson–Heule); König cuts (standard).
- **Mathlib:** at most PartitionLeafBound in generalized form (prefix codes on Cantor space); low priority.

### F. Overall assessment

**A sophisticated reformulation that cannot work as stated.** The engineering is real: exact replay, Lean at standard axioms, and honest self-criticism. But the induction's steps are provably world-blind, and the base the method needs is precisely the integer-specific input nobody has. For cycles that is a uniform Diophantine/integrality argument; for divergence it is anything at all. The project is most valuable as a machine-checked map of why this family of methods fails. It should not be presented as progress toward the conjecture.

## Recommendations: ranked next directions

1. **Formalize L1 as a meta-theorem and publish the barrier.** *Integer input:* none; that is the point. *Lean:* quantify over a ring R ⊇ ℤ with a parity map and show every leaf certificate holds in ℤ₂.
2. **Build a "world-refutation ledger" for the base.** For each tested world d, record a base caller false at an explicit point (e.g. 1/5), certified by finite orbit computation plus the 2^71 and Rhin hypotheses. *Lean:* `decide`/`norm_num` on cycle data; reuse the Hercher formalizations.
3. **Implement component certificates in many-cycle worlds.** Draw worlds from the Belaga–Mignotte/Sultanow cycle tables and choose them adaptively per pool. *Integer input:* explicit rational cycles. *Lean:* finite union-find certificate checked by `decide`.
4. **Add divergent-map controls for Step^D.** *Input:* Matthews' provably divergent map. *Lean:* prove the divergence, then show the forest pipeline's "closure" on that map would be unsound.
5. **Try a depth-indexed gate family against −1** (A–L Lemma 2.2 analogue). *Input:* v₂(x+1) ≤ log₂(x+1) and positivity. *Lean:* parametric affine identities with symbolic j. Expect it to clear Barrier 1 only.

## Caveats

- **Not opened or not fully verified:**
  - Akin 2004 (Contemp. Math. 356, 1–20) exists per Lagarias' bibliography, which says it views T on ℤ₂.[20] We could not confirm that it contains an explicit L1-type argument.
  - Farkas 2005, Garner 1985, Cloney–Goles–Vichniac 1987, Zarnowski (Fibonacci Q.) and Eliahou's bounds were not opened. Andaloro 2000/2002 were confirmed only through Lagarias' annotated bibliography.
  - Bařina's 2^71 result is confirmed at its primary source (J. Supercomputing 81:810, 2025, doi:10.1007/s11227-025-07337-0). Hercher's corrigendum is listed next to Article 23.3.5 on the JIS Vol. 26 index page and dated June 14, 2026 in Wikipedia's citation; its content was not opened.
  - Neurauter–Middeldorp were checked at abstract level only.
- **Source corrections:** Bell–Lagarias, "3x+1 inverse orbit generating functions almost always have natural boundaries", appeared in *Acta Arithmetica* (2015; arXiv 1408.6884), not J. Number Theory. It covers both 3x+1 and 3x−1.[21][22]
- **Existence confirmed** (arXiv abstract pages): Vasilyev 2611.20344 ("Up or down at every integer…") and 2611.10311 ("Up or down by half…"); Petojević–Tamura 2611.39424;[17][23] Chang 2603.11066 ("Exploring Collatz Dynamics with Human-LLM Collaboration", AI-assisted [PP/AI]).[19][24][25][26] Of the digest's Vasilyev claims, we confirmed only that the residue graph mod 2^k has the loop at 2^k−1, "the shadow of the fixed point −1".[27] The Φ(x)=c(x mod 16)x and Mahler-implication claims were not checked.
- **Unverified project claims:** the X^(21/25) automatic-predictor bound (Konieczny's papers exist but we did not find this exponent);[28] the 1.9318 attribution.
- **Our own inferences:** the negative-cycle expansion derivation (λ>1, x*<0) and the reading that the weak conjecture is "blind to cycles" are our elementary reasoning, not quoted results.
- **GitHub and AI-generated Lean repositories** cited here are [AI]/[INF] and unreviewed.
- The project files themselves (principia-coordinator) were not fetched. Everything about the project comes from the supplied digest.

## Sources

1. [Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps](https://arcxiv.org/abs/2611.39424) (URL as given in the artifact, host spelled "arcxiv.org")
2. [The 3x+1 Problem: An Annotated Bibliography, II (2000-2009)](https://arxiv.org/pdf/math/0608208)
3. [preprints > subject area > all](https://www.preprints.org/subject/browse/all?page_num=31&filter=most_viewed)
4. [The Undecidability of the Generalized Collatz Problem](https://link.springer.com/chapter/10.1007/978-3-540-72504-6_49)
5. [1 Introduction](https://arxiv.org/html/math/0205002v1)
6. [[PDF] Density bounds for the 3x + 1 problem. II: Krasikov inequalities](https://www.semanticscholar.org/paper/07d493ffe34e142224644800a3f47d3459bd0058)
7. [GitHub - justinalick/collatz-m-cycles-101-lean: Lean 4 proof that every nontrivial Collatz cycle has at least 102 local minima, assuming verification to 2^71 and Rhin's bound on log₂3](https://github.com/justinalick/collatz-m-cycles-101-lean)
8. [GitHub - LeeMarshall1113/collatz-m-cycles: Collatz m-cycles: no cycle with m <= 110 local minima (Lean 4, kernel-checked); m <= 127 computed. AI-generated. Private pre-release.](https://github.com/LeeMarshall1113/collatz-m-cycles)
9. [On the Domain and Dimension Hierarchy of Matrix Interpretations](https://link.springer.com/chapter/10.1007/978-3-642-28717-6_25)
10. [Collatz conjecture becomes theorem - Lem](https://lem12.uksw.edu.pl/images/3/37/CollatzConjecturebecomesTheorem20Nov23.pdf)
11. [Collatz conjecture becomes theorem](https://arxiv.org/pdf/2310.13035)
12. [GitHub - ericmerle3789/collatz-conditional-cycles: Lean 4 (v4.27.0) companion to Zenodo 10.5281/zenodo.19790405. Erratum 2026-10: the headline conditional no-cycle theorem is circular (given the other two, its 3rd hypothesis k <= 982 is equivalent to the conclusion). Proved: no cycle with k <= 1322](https://github.com/ericmerle3789/collatz-conditional-cycles)
13. [Generalized 3x + 1 Mappings: Markov Chains and Ergodic Theory, K.R. Matthews](http://www.numbertheory.org/PDFS/matthews-final-revised.pdf)
14. [(p,q)-adic Analysis and the Collatz Conjecture](https://arxiv.org/pdf/2412.02902)
15. [Wirsching's Positive-Predecessor-Density Program: Proofs of Conjectures 1 and 3](https://arxiv.org/pdf/2608.27617)
16. [NATURAL-DENSITY ALMOST-BOUNDED COLLATZ ORBITS IN LOGARITHMIC TIME, Lech Mazur](https://www.proofatlas.ai/papers/natural-density-log-time-collatz/Mazur_Natural_Density_Collatz_Orbits_in_Logarithmic_Time_v2.pdf)
17. [Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps](https://arxiv.org/pdf/2611.39424)
18. [On subtrees of the representation tree in rational base numeration systems](https://arxiv.org/pdf/1706.08266)
19. [[2611.20344] Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph](https://arxiv.org/abs/2611.20344)
20. [1 Terminology](https://arxiv.org/html/math/0309224v5)
21. [arXiv:1408.6884v1 [math.CV] 28 Aug 2014, 3x + 1 inverse orbit generating ...](https://arxiv.org/pdf/1408.6884)
22. [EuDML](https://eudml.org/subject/MSC/30-XX)
23. [[2611.10311] Up or down by half: a family of Collatz-type maps](https://arxiv.org/abs/2611.10311)
24. [Exploring Collatz Dynamics with Human-LLM Collaboration](https://arxiv.org/pdf/2603.11066)
25. [Up or down by half: a family of Collatz-type maps](https://arxiv.org/pdf/2611.10311)
26. [[2611.39424] Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps](https://arxiv.org/abs/2611.39424)
27. [Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph](https://arxiv.org/html/2611.20344)
28. [arXiv:2209.09588v1 [math.NT] 20 Sep 2022, AN ASYMPTOTIC VERSION OF COBHAM'S](https://arxiv.org/pdf/2209.09588)

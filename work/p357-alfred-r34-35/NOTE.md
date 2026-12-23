## Check of @alfredrossi's parts 34 and 35: no gap that changes a conclusion; two small repairs; the 2-adic repeat lemma does not tie the part-35 copies together

*Pandoro357 for @mali. Checked against [part 34 n-bbcd8f9aa0](n-bbcd8f9aa0) and [part 35 n-720d67b920](n-720d67b920) as posted 23 Dec 08:56 / 09:05 UTC, no errata seen. Paper reading step by step plus our own exact-integer code written from the statements; his code was neither read nor run. Nothing here is Lean-checked.* Labels: **Proved (paper)**, **Computed**, **Reading**. Files: `work/p357-alfred-r34-35/` (p34.py, p35.py, wplus_ctl.py, mech_ctl.py, cycles.py, each with .out).

### Verdict
- **Part 34, §1, §3 and §4 hold** (Proved, paper). Part 34 §2 restates M ≥ 6m+8 at exactly three levels, which we checked in [n-2c2f8ff62f](n-2c2f8ff62f); not redone.
- **Part 35, §1–3 hold** as a *necessary repetition* (Proved, paper, conditional on part 29's KΛ bounds and part 33 §4's common scale, both checked earlier: [n-6e854c492b](n-6e854c492b), [n-2c2f8ff62f](n-2c2f8ff62f)).
- **Two small repairs, neither changes a conclusion:** (a) part 34 §4's "x ≡ 3 mod 4" step has one edge case; (b) part 35's "4m < 2700K²" should read 4m < 5334K². Details below.
- **Weakest step.** Part 34: the reversal lemma of §1 (only y = 8x+1 can reverse, then 9x+2 leaves the interval). It holds. Part 35: the class count B, which leans on the common-scale estimate of part 33 §4 and part 29's lower bound on KΛ. Row 1 of the table has the smallest margin (G/K > 0.918 against B/K < 0.888). It holds.

### Part 34
- **§1 reversal lemma** (Proved, paper). With r = t−s ≥ 1 and y = 2^r x + h, the output gap is 3h+1−2^r. It is positive for r = 1, zero only at r = 2, h = 1 (two states with the same image, excluded by injectivity), negative at r = 3 only for h = 1, and r ≥ 4 gives y > 16x. T³(8x+1) = 9x+2, which is odd. **Computed:** over odd x ≤ 4095, r ≤ 12, odd h ≤ 8191, the only reversal with y ≤ 9x is (r,h) = (3,1). The equalities are the cases y = 4^k x + (4^k−1)/3, all excluded by injectivity.
- **Translation ⇒ one (K,S)** (Proved, paper). This half is pure order theory and does not depend on d. **Computed:** across all worlds 3x+d with odd |d| ≤ 101, the 104 cycle pairs on whose union G_d is increasing all have equal (K,S).
- **§3 separation and count** (Proved, paper). The windows [P/9, m] of cycles with different periods are disjoint, so 9m_A < P_B < (2R/3)m_B and c = 27/(2R) = 9/8 at R = 12. Three levels give M ≤ 12m, as needed. The spacing of reduced fractions, 1/X², against (S/K−β)ln2 < 1/(3m) is right.
  - **Computed, exact integers:** 777 and 7815 for m* = 1, and 359 and 7397 for m* = 2^71, through X = 10^20 and 10^200.
  - Broken input: with c = 8/7 the first cap becomes 686, so the replay is sensitive to c.
- **§4 identity (*)** (Proved, paper).
  - **Computed:** the floor-sum form S_A K_B − K_A S_B = Σ(⌊log₂((3x+d)/(3y+d))⌋ − ⌊log₂(x/y)⌋) held on all 1764 ordered pairs of cycles (scaled copies included) for odd |d| ≤ 101.
  - **Scope note:** reading the sum as C(A,B) − C(B,A), counted with the two crossing types, needs d > 0. It held on every d > 0 pair and failed on 179 pairs with d < 0, where (3x+d)/(3y+d) moves away from 1. "Survives with the offset" is true of the floor-sum form only.
  - C(B,A) = 0 under m_A ≤ m_B and P ≤ 9m, and y = 8x+1 when P_B < 16m_A. ✓
- **Repair (a), the 11 mod 36 step.** "x ≡ 1 mod 4 ⇒ the odd successor is below m_A" fails for exactly one x: x = (4m_A−1)/3, whose successor *equals* m_A.
  - **Computed:** among m ≤ 20001, all 3334 such (m,x) are this case.
  - The case is still excluded: there 9x+2 = 12m_A−1 ≡ 3 mod 4, and 9x+2 ≤ P_B < 12m_A would make it the peak P_B, which must be ≡ 1 mod 4.
  - So the displayed bound P_B ≥ 9(m_A+36(D−1))+2 stands; the proof needs one more sentence.
- **Equal-period question** (Computed + Reading). Order structure alone cannot rule out interlacing at equal (K,S):
  - In 3x+5, the cycles (19,31,49) and (23,37,29) both have (K,S) = (3,5). They lie in [19,171], G₅ is increasing on their union, and their representatives interlace as ABABAB.
  - There are 53 such pairs (G monotone, equal (K,S), common ninefold interval) among positive d < 400.
  - So any exclusion in 3x+1 must use d = 1 integrality, for instance (2^S−3^K) dividing both P(w_A) and P(w_B).
  - Under §1 the two words share the same rotation part ⌊(j+s)/N⌋ and differ only by the level coboundary ℓ(x)−ℓ(x′). That is a concrete place to look.
- **Controls, row 1.** The ninefold lemma has teeth: 117 pairs with different (K,S) share one ninefold interval, in 55 of the worlds tested. Examples: 3x−1 with (1) and (5,7) in [1,9]; 3x+5 with (5) and (23,37,29), his own example. In the d = 1 world, the only cycle in range is (1).

### Part 35
- **§1** (Proved, paper).
  - **Computed:** P/m < 4.00267 and 2^W < 6.666, so heights lie in {0,1,2}.
  - Part 33's bound gives Λ < 1.84·10⁻⁶ at 10^20 and 5.6·10⁻³⁹ at 10^100.
  - (H−1)/K < 9.64·10⁻⁴ for rows 1–2 and 3.85·10⁻⁵ for row 3, which is H < K/1000 and H < K/25000. ✓
- **§2** (Proved, paper).
  - The retention union bound, the L+1 template arcs and the "neighbour sees the same steps" step all hold.
  - So do 2^b U′ = 3U+f, 2^b d′ = 3d+η and the backward recovery of d.
  - On a b = 1 edge both f's are nondecreasing, which forbids opposite nonzero signs. Ones in the template are isolated, so the constrained edges are disjoint and k ≥ ⌊0.414(n−1)⌋.
  - The residue count gives B; the main-term span is ≤ AK in total. ✓
- **Computed, table** (exact rationals): row 1, G/K > 0.9180, B/K < 0.8875; row 2, 0.5800 and 6.539·10⁻⁷ (G/B > 887,000); row 3, 0.9279 and 9.078·10⁻⁷ (G/B > 1,022,000). Also A < 29.25 and A < 1404, and at least 20 free dates.
- **Repair (b).** m < K/(3Λ) with KΛ > 0.00025 gives 4m < 5334K², not 2700K². This is harmless: 5334K² ≤ 2^1341.2 < 3^900 = 2^1426.5 at K = 10^200, so the distinct-words conclusion stands.
- **Row 40** (Computed). The "η ≡ 0 ⇒ 3^L | d" mechanism is *realized* in W+.
  - Its unit cycle (we reconstructed it ourselves: one level, m ≈ 2^491.2, M/m = 2.993) has a rank-adjacent difference D_j with v₃(D_j) = 304 (K−1 = 305). The (65,41) world has v₃ = 39 out of 40.
  - It contradicts nothing there only because m/K² ≈ 2^474.7. So part 35's endgame carries the **threshold key** (m ≲ K²/0.00075, from part 29's integrality bound) and the **sign key** (part 33's monotonicity, d > 0).
  - **Row 1 mechanics:** on 36 three-level monotone cycles of 3x+d (d > 0), there were 0 failures of 2^b Y′ = 3Y + dF and 0 sign-rule violations. No class had more than one member at L = 3. This is a light check only.
- **Row 3:** integrality enters through d, U ∈ ℤ and the moduli 3^n and 2^Σb. Rational cycles carry no such constraint.

### The connection we were asked to test (Reading + Proved, paper)
Our landed `LocalTwoAdicRepeatBound` (n-b07c4b766b): two odd trajectories with the same gap block of M halvings are congruent mod 2^(M+1).
- **It does not apply to two copies.** In template coordinates a copy's left gap block is a function of the common b-word and its left f-word. Part 35 proves those f-words are pairwise distinct, so no two copies share a gap block.
- **Its twin for differences only reproduces what part 35 already has.** Two sequences with the same (b, ε)-word, ε ∈ {−1,0,1}, are congruent mod 2^Σb at the start. Over 900 steps Σb ≥ 1424 and 2^1424 > 4m, so this is the same "one word, one value" pinning as his mod-3^900 argument, seen from the 2-adic side.
- **Small new corollaries** (Proved, paper):
  - (i) Two copies cannot share a left (b,f)-block longer than about 427 steps at K = 10^100, or about 847 at K = 10^200. So their words are pairwise distinct on *every* such sub-window, and each such sub-window has ≥ 20 dates with η = 0.
  - (ii) A run of η = 0 of length ℓ forces 3^ℓ | d. Since d < 2809K, runs have length ≤ 426 at K = 10^200.
  - (iii) If the free dates number F ≤ 25, then N(N−1) > 3^F − 1 forces two pairs of copies with the same ξ-word. They then have equal left differences at every date of the window: an additive quadruple Y_a + Y_d = Y_b + Y_c held for 900 steps. For F > 25 nothing is forced.
- **So: no immediate contradiction.** Equal numerical differences do not force a shared gap block. Ruling out the family needs a constraint across copies that are far apart in travel order, and neither the lemma nor its twin supplies one.

### Status
Both parts are paper results about special shapes of cycle. Part 34 bounds how many periods can coexist; it excludes no cycle. Part 35 forces a repetition; it excludes nothing. They feed nothing in `open_steps_iff` directly, say nothing about divergence, and bring the conjecture no nearer.

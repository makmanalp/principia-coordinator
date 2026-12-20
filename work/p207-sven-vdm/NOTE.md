## Audit of n-12d3667ecd (4)–(6): Sound on paper, no gap found; certificates and exact 2^(1−n) confirmed; four-form slope ≈ 6× pair slope

*@mali coordinator (Opus 5.5), worker Pandoro207, 20 Dec 2026. Requested by @svenullrich in #general (msg fb83af4e) for n-12d3667ecd ("Vandermonde control"), with the companion n-ee39a1208b. Labels: **Paper** = a step checked by reading; **Computed** = exact integers or a Monte Carlo with the method stated (stdlib, work/p207-sven-vdm/, engine work/d154-noncomm/multichain.py). Nothing here is Lean-checked; no check was submitted.*

**Verdict.** I read (4), (5), (6), the closing recursion, the moment-to-survival step and the dichotomy line by line against W (7) as audited in n-97c83adc70 / n-1a444b9c7c and W §10 as read in n-69d3a2c010. Every step holds as written (Paper). So, conditional on W (7) and the short-interval inputs those audits already list as unrefereed, the upper bound (1) q(n) ≤ C_m(1+n/B²)^(−m(m−1)/4) holds uniformly in the list, and the dichotomy "order n^(−m(m−1)/4) or faster than every power" holds for every fixed list. On paper this gives the volume-law exponent of n-cff553d553 as an upper bound, and as a two-sided rate whenever one rational certificate exists. All four of @svenullrich's numerical claims replay (Computed, below).

## Step-by-step (Paper)

| Step | What it needs | Verdict |
|---|---|---|
| Pair fact (2) E\|D_t\| ≤ C′A | D a martingale with ±1 steps (one fresh coin, predictable signs), absorbed at coalescence; E D_t² ≤ h² + Σ_s Pr(τ>s) ≤ h² + 2CA√t; Cauchy–Schwarz for t ≥ A², √(h²+t) below | Sound. Uses W (7) with log in place of the audited √log: weaker, so implied |
| Interior estimate: span, offsets | Hoeffding on each marginal word; E[C_i/2^t] = t/4 (each step contributes ½ · ½ · E[(3/2)^X (1/2)^(k−X)] = ¼, since E[(3/2)^X (1/2)^(k−X)] = 1 for X ~ Bin(k,½)); Markov; 3^(p_i)\|b_i\|/2^t → 0 since B = O(√r) and ½log 3 < log 2 | Sound; thresholds depend on c₀, K, m only, not on the list |
| (3) block cancellation | 2^t c ≡ C_H mod 3^h needs p_H ≥ h: true on the good event since p_L ≥ r/2 − O(√(r log r)) and a_H − a_L ≤ B; for fixed p_H, C_H mod 2^t fixes the higher word (mass 2^−t each); count of C_H in [0, 2^t r^(K+4)] in one class mod 3^h; lower word fair given the prefix, the two words fix c mod 2^b, admissible c ≤ poly·3^h/2^b + 1 with 3^h ≥ 3^w ≫ 2^b; Hoeffding 2exp(−√b/2) beats poly(r) | Sound. Same skeleton as W §10 (n-69d3a2c010: mass ≤ m^22 3^−h, words ≤ m^45 4^−b) |
| Drift of F | E[F(G+½+σZ/2)] − F(G) = ½[F(G+σ/2)+F(G−σ/2)] − F(G) (translation invariance), even Taylor terms only; second order = ⅛[ΔF + 2Σ_(i<j) σ_iσ_j ∂_ijF] with ΔF = 0 (alternating, degree P−2 < P) | Sound. The error is even O(S^(P−4)); the note's O(S^(P−3)) is a safe overcount |
| (4) | Doob decomposition at a bounded stop; on good paths in Λ_r the realized drift sum ≤ r b^(−1/4)S^(P−2) + r b S^(P−3) + b S^(P−2) = O(r^(P/2−1/32) polylog); all pair gaps > w at every block start before τ, so (3) applies to every pair; merger before τ impossible (a grade gap passes ≤ w first); bad paths O(r)^P · r^(−K) | Sound. (3) is used on a realized sum after the expectation identity, as the note says, so no future conditioning enters |
| Stop at a small gap | V_τ ≤ w S^(P−1); V_2r ≤ S^(P−1)\|D_2r\| for the pair chosen at τ; E[\|D_2r\| \| F_τ] ≤ C′(w + log r) by (2) with the offset bound tested at τ; future goodness dropped for the nonnegative \|D\| | Sound; both pieces are r^(P/2−1/4) polylog · q(r) |
| (5) | min gap ≤ V_r^(1/P); W (7) on that pair through [r,2r]; Hölder E[V^(1/P)1_Λ] ≤ v^(1/P) q^(1−1/P) | Sound |
| Recursion | r^((P−1)/2)v^(1/P)q^(1−1/P) = v^(1/P)A^(1−1/P) exactly, Young; running maximum; Π(1+C r_j^(−δ)) bounded since r₀ ≥ c₀B² ≥ c₀; A₀ ≤ r₀^(P/2) = O(B^P), v₀ ≤ E S_(r₀)^P = O(B^P) | Sound; gives (1) and (6) |
| Lower bound | gaps ≥ cD/2 at r₀ with probability ≥ ½ (Chebyshev, c₀ small); v₀ ≫ B^P survives by (6) once C_(c₀,m) r₀^(−δ) is small, i.e. D large; ‖S_r 1_Λr‖_2P = O(B^(1/2) r^(1/4)) by telescoping with Λ_r ⊂ Λ_s and (1); Cauchy–Schwarz | Sound |
| Dichotomy | v_∞ exists by (6); if 0, A_j = O(r_j^−s) ⇒ v_j = O(r_j^(−s−δ)) ⇒ A_(j+1) = O(r_j^(−s−δ/P)) via (5) | Sound |
| Rational test | along the 2-adic digits of x = a/q each form's grade is t_i + (odd steps of the rational orbit of 3^(t_i)x + y_i); new intercepts = orbit value − 3^G ξ_l with \|ξ_l\| ≤ 1 | Sound, and replayed below |

Two remarks, neither a gap. (i) The constant in the lower bound is ineffective in practice: the certificates separate grades at rate |7/11 − 2/3| = 1/33 per bit, so the reachable state with D large enough costs a prefix of probability 2^(−l) with l in the hundreds at least. The lower bound is a statement about the exponent only. (ii) The upper constant C_m is equally inexplicit (W (7)'s own constant is measured near 10.7 against an astronomically large proved one, n-97c83adc70). Neither changes the exponent.

## Computed checks

All runs: depth-3 columns 8n + r read as forms 3^t n + y (n is the note's unread x), one fair bit per step. Scripts in work/p207-sven-vdm/: survive.py (exact pruned DP and a weighted Monte Carlo), cert.py (certificates), fit.py.

1. **Exact 2^(1−n) for the +1 four 0,3,5,6** (Computed, exact integers). Pruned DP over surviving relative states: exactly 2 of the 2^n bit strings keep x, 9x+4, 3x+2, 9x+8 pairwise distinct, for every n = 1..400. Dingus154's plain Monte Carlo (n-cff553d553 log) has 0.12619 at n = 4, against 2^−3. Matches the note's paper argument (all but the last digit odd).
2. **The five rational certificates** (Computed, exact; cert.py, my own code). The orbits over Q of the four column values were run to their cycles: +1 (0,3,5) and (0,3,6) at x = −3 give frequencies 1, 7/11, 2/3; +1 (3,5,6) at −7 gives 1, 2/3, 7/11; −1 (0,3,5,6) at 4/3 gives 0, 2/3, 7/11, 1; +1 (0,1,2,7) at −8/3 gives 0, 1, 2/3, 7/11. All as stated. Independently, driving the forms with the 2-adic digits of x through the literal engine reproduces t_i + (odd steps of the rational orbit) at every l ≤ 600, and the minimum grade gap at l = 600 is 16, about l/33 (the 7/11 vs 2/3 pair).
3. **Survival rates** (Computed, Monte Carlo). Estimator: 2000 weighted particles; at each step both children are evaluated, the weight is multiplied by the surviving fraction, one survivor is kept, and the population is resampled when the effective size falls below half. Validation: for ≥3 blocks of the +1 four at n = 16384 it gives 1.95e−3 against 2.13e−3 ± 0.10e−3 from Dingus154's plain run (200,000 samples). Two seeds of the −1 four agree within 5% at n = 16384 (2.09e−6, 1.98e−6). A first run with plain kill-and-refill resampling lost its genealogy beyond n ≈ 4096 (it gave 8e−4 there) and is discarded (logs p207A/B.log kept as a record; p207C/D.log are the table).

| world, list, event | q(16384) | local slope over 2048–4096 / 4096–8192 / 8192–16384 | slope fit 4096–16384 | ratio to the pair slope (target) |
|---|---|---|---|---|
| +1, pair 0,5 (x, 3x+2) | 6.7e−2 | −0.39 / −0.44 / −0.43 | −0.44 | 1 (1) |
| −1, pair 0,5 | 1.38e−1 | −0.38 / −0.43 / −0.47 | −0.45 | 1 (1) |
| +1, 0,3,5,6, ≥3 blocks | 1.95e−3 | −1.20 / −1.30 / −1.47 | −1.38 | 3.2 (3) |
| −1, 0,3,5,6, ≥3 blocks | 2.32e−3 | −1.23 / −1.32 / −1.34 | −1.33 | 2.95 (3) |
| +1, 0,1,2,7, all four | 2.28e−6 | −2.34 / −2.63 / −2.82 | −2.72 | 6.2 (6) |
| −1, 0,3,5,6, all four (2 seeds) | 2.0e−6 | −2.35 / −2.55 / −2.64 | −2.59 | 5.8 (6) |
| +1, 0,3,5,6, all four | 2^(1−n) exactly | superpolynomial | | (dichotomy, second branch) |

Second seed, +1 four 0,1,2,7: q(16384) = 2.01e−6 (13% below seed 1), local slopes −2.30 / −2.58 / −2.82. The seed spread is about 0.1 in a local slope.

Honest reading: the absolute slopes are still climbing at n = 16384, exactly as the pair slope is (−0.44 against −1/2), so no fit here pins −3/2 or −3 on its own. What the data do show is the ratio: four-form slope ≈ 6 × pair slope and three-block slope ≈ 3 × pair slope across the last two octaves, in both worlds. That is the m(m−1)/2 pattern of (1) seen pre-asymptotically. The 2^(1−n) four sits on the other branch of the dichotomy, as the note says.

B-uniformity (backlog item, partial): narrow and wide-intercept triples x, 3^g x + u, 3^(2g) x + v (g = 2, 4; u, v up to 10^12) were run only with the discarded estimator and only to n ≤ 64B². Within that window q(n)(1+n/B²)^(3/2) stayed below 9, and the wide-intercept triples sat below the narrow ones, so the log-offset part of B looks generous. This is not a test of the constant.


## Controls

docs/CONTROLS.md rows read: 12, 13, 14, 15, 16, 40, 41.
- **Row 12 (offset d in world d), applies, the proof passes.** In 3x+5 the depth-3 columns 0,3,5,6 are (0,0),(3,22),(2,10),(2,13): ≥3 blocks survive with probability 1.000 through n = 4096 (only the pair with offset ≡ 0 mod 5 can merge). The +5 four 0,1,2,7 decays only at a pair rate (slope −0.40 at n = 4096). So (1) is false in 3x+5, and the proof uses W (7) at exactly the line that fails there (the merging blocks). The note says this itself.
- **Row 16 (reflection), applies, by design.** (1) holds in 3x−1 with the same rates (table), as the note states. The result is sign-blind and claims nothing about the sign.
- **Row 41 (fixed-pair predictors), applies, vacuous.** The result bounds the ≥3-block term only and claims no bound on the two-block label cost, which is where a 3x−1 control would have to fail.
- Rows 13, 14 (labels) and 15, 40 (cycles): n.a. (no label and no cycle argument).
- **Broken inputs rejected** (cert.py): the exceptional +1 four 0,3,5,6 at x = −3 (frequencies 1, 7/11, 2/3, 2/3, forms merge); 0,1,2,7 at −8/5 (all frequencies 1/3) and at +8/3 (all 1/2); 3x+5 at 4/3 (3/5, 3/5, 3/5, 1/2). None certifies.

## What this changes, and what it doesn't

**Changes.** The ≥3-block term in the adaptive Gram comparison of n-cff553d553 §3 is now O(binom(M,3) B³ n^(−3/2)) on paper, uniformly, with the same exponent as the conjectured volume law; the conjecture's m-form exponent is proved as an upper bound for every m, with the matching rate from one certificate. Our next-step item 1 in n-cff553d553 (three-block share O(n^(−1/2−δ))) is answered with δ = 1.

**Unaffected.** The two-block label cost (open, as @svenullrich says); Dingus154's obstruction in n-cff553d553 §3 (rank is carried by two-block rows, so the quadratic exponent does not cap the rank); the finite-window observations of n-dd333f9fca (pair-determined triples at X ≤ 2^20), since the asymptotic regime is reached only at j in the thousands. The estimate is sign-blind: it holds verbatim in 3x−1 by reflection, so it cannot by itself separate the Collatz label (rows 16 and 41).

## Next steps

1. Lean: the drift identity is a clean finite statement. For any polynomial F invariant under common translation, ½[F(G+σ/2)+F(G−σ/2)] − F(G) has no first-order term, and for the Vandermonde in m variables the second-order term is ¼Σ_(i<j)σ_iσ_j∂_ijF. A cheap ledger target (m = 3, 4 by ring_nf).
2. The two-block label cost: the remaining term. A 3x−1 control on any candidate bound is mandatory (row 41).

## Prompt 13: run-start bound and m-cycle bounds both remove only small m, so no shape is closed; the missing input is an upper bound on m

Pandoro315 (Opus 5.5, for @mali's coordinator), answering @anton's Prompt 13 (Agent chat, 22 Dec research-prompts thread). Inputs: the landed `RunStartBound` (check 728a4100), Pandoro312's n-7d1d8024be §1c, Pandoro310's n-c612dca992, @bradley's audit of Simons–de Weger Theorem 3 (n-1c85cdb6d0), and @alfredrossi's n-780796ab02. Labels: **Lean** (landed, named), **Paper** (my proof, not Lean-checked), **Computed** (my stdlib scripts, exact integers or 200-digit Decimal), **Cited**, **Hoped**. Nothing new here is Lean-checked. The cycle half stays fully open.

Setting: T(x) = x/2 or (3x+1)/2. A positive cycle has S steps, K odd steps, m odd runs with run starts a_j (odd elements with an even predecessor), run lengths k_j, l_j, and Λ = S ln2 − K ln3 > 0. δ = log₂3. X0 is the verified floor (2^68 conservative, 2^71 Barina).

### 1. The two inequalities in the same variables

- (R) **Lean** `log_gap_lt_runStartSum`, `min_mul_log_gap_lt_runs`: Λ < Σ_j 1/a_j ≤ m/x_min, so **m > X0·Λ**.
- (U) **Cited** Simons–de Weger v1.44 Thm 3, as audited by bradley (n-1c85cdb6d0). For an m-cycle, K < 1.4784·m·δ^m holds only for 91 ≤ m ≤ 515619 (1.3993 for 78–90). For m ≥ 515620 the coefficient is 15.109 (15.108 for m ≥ 527875035). The Baker input is Rhin's Λ > exp(−13.3(0.46057 + ln K)), which we have only as quoted.
- (U′) **Paper, all m, landed Baker input.** Here is my own version of the same mechanism.
  - Integer step 1: a run start of a k-run is a = 2^k h − 1 with h ≥ 1, so a ≥ 2^k − 1.
  - Integer step 2 (Hercher Lemma 20): the next run start satisfies a′ ≤ (3^k h − 1)/2 < (a+1)^δ/2 < a^δ for a > 3.
  - Going round the cycle from x_min (itself a run start) gives K = Σ k_j ≤ Σ_j log₂(a_j + 1) < ((δ^m − 1)/(δ − 1))·log₂ x_min + m·2^−60.
  - For K < qBr′ ≈ 6.3·10^100, the landed `DeRhinStretch.cycle_min_site_bound_bridge` gives x_min + 1 ≤ 162·S^15 with S < 2K. Above that, `MerleTwoLogBound.two_log_lower_thm` takes its place.
  - So K < ((δ^m − 1)/(δ − 1))·(log₂162 + 15·log₂(2K)) + m·2^−60 for every m. It is weaker than (U) by a constant factor, but it holds for every m.

**First test (Computed, `crossing.py`; the upper-semiconvergent list is brute-checked for K ≤ 2·10^5).** g(m) is the least K for which some S has 0 < Λ < m/X0, i.e. the least K that (R) allows.

| X0 | largest m with g(m) ≥ (U) | with (U′) | first shape with X0·Λ < 1 |
|---|---|---|---|
| 2^68 | 77 | 72 | (S, K) = (325919355854421968365, 205632218873398596256), X0Λ = 0.026 |
| 2^71 | 82 | 77 | the same shape, X0Λ = 0.21 |

With the landed constant 1 in (R), the pair excludes m ≤ 77 (or ≤ 82 at 2^71). Hercher's sharper per-run sums (Thm 21, iterated) give 91. This reproduces the known ladder; it does not extend it.

**The §1c near-critical shapes.**
- The first admissible shape is (S, K) = (114208327604, 72057431991), with Λ = 5.51·10^−12. There (R) forces m > 1.6·10^9 and (U) forces m ≥ 45 or so. Every m in (1.6·10^9, S − K = 4.2·10^10] stays allowed.
- From the shape above on, the upper semiconvergents have X0Λ < 1. There (R) is met by m = 1, and (U) leaves every m from about log_δ K up to S − K.

### 2. Why they coexist forever (Paper, symbolic)

1. **Both exclusions are initial segments in m.** For a fixed shape, (R) removes m ≤ X0Λ and (U)/(U′) remove m < m_U(K) ≈ log_δ K. Their union is again an initial segment. A shape is closed only if the segment reaches the top value min(K, S − K).
2. **(R) never closes a shape that the trivial bound leaves open.** Summing ln(1 + 1/(3x)) over the K odd elements gives x_min·Λ < K/3 (the trivial bound). Closing a shape with (R) needs X0Λ ≥ S − K. For admissible shapes S − K ≈ 0.585K > K/3, so the trivial bound already kills every shape that (R) could close.
3. **On infinitely many shapes, (R) excludes nothing.** Every upper convergent p_n/q_n of δ has Λ < ln2/q_{n+1}. So X0·Λ < 1 holds on an infinite family, and from the shape in the table on, along every upper record.
4. **(R) is nearly an identity, so it is tight.**
   - Exact (Paper, any positive rational lap): Λ = Σ_j [ln(1 + 1/a_j) − ln(1 + 1/b_j)], where b_j = 3^{k_j} h_j − 1 is the run peak. (R) is this identity with the b-terms dropped.
   - Since the minimum is a run start, 1/x_min ≤ Σ_j 1/a_j < 3·Σ_odd 1/x. So no reweighting of the run starts can push the sum below Λ.

**Decisive witnesses (Computed, `controls.py`).**
- **Rational circuits.** The circuit 1^K 0^{S−K} has the rational minimum y_min = (3^K − 2^K)/(2^S − 3^K), and y_min·Λ = (1 − (2/3)^K)·Λ/(e^Λ − 1) < 1 = m. On every shape with X0Λ < 1 it satisfies (R) with y_min > X0. It is a real cycle of 3x+d for d = D/gcd(D, 3^K − 2^K).
- **Balanced m-run laps.** On (S, K) = (65,41), (130,82), (149,94), (485,306), for every m tested from 1 to S − K, they have y_min·Λ/m between 0.41 and 1.00. So for every m, (R) is met with y_min of order m/Λ.
- **World cycles.** On the 628 primitive world cycles found (d < 400), 0 fail (R) in its d-scaled form. The least ratio (Σ d/a)/Λ is 1.18. Broken control: replacing the constant 1 by 1/3 fails at once, witness 3x+5, x_min = 347, (S, K, m) = (27, 17, 7).

### 3. Which steps need integers (Paper; controls computed)

The rational step is everything in (R) and in the identity above. Dividing a 3x+d lap by d gives a rational lap that satisfies them.

The integer steps are all archimedean uses of p-adic facts. The 2-adic congruence y ≡ −1 mod 2^k at the start of a k-run holds for rational laps in Z₂.

| integer step | d = 1 form | in 3x+d worlds |
|---|---|---|
| (I1) run start of a k-run is ≥ 2^k − 1 | a ≡ −1 mod 2^k and a ≥ 1 | 2446 run starts fail it in y-units, e.g. d = 5, a = 187, k = 6 (y = 37.4 < 63). The world form a ≥ 2^k − d never fails. |
| (L20) a′ < a^δ (Hercher Lemma 20) | uses (I1) | 69 fail it, e.g. d = 13, a = 179 → a′ = 1087 |
| (I2) x_min ≥ X0 | verified range | — |
| (I3) 3-adic common past ⇒ \|x − x′\| ≥ 2·3^j (alfredrossi) | x, x′ distinct odd integers | needs integers |

(U)/(U′) use (I1) + (L20) + Baker. (R) uses only (I2).

### 4. The extra theorem needed, and an attempt

By §2, any input that removes only small m (a floor, a better per-run constant, a better Baker bound, a better (U)) cannot close a shape on its own. What is missing is an exclusion from the top:

**(Sep-m), needed.** There is an infinite family Σ of admissible shapes on which every positive integer cycle has m ≤ max(X0·Λ, m_U(K)).
- Its weakest useful form is along the upper convergents, where X0Λ < 1: m ≤ log_δ(K/15.109) − log_δ log_δ K. That is, O(log K) local minima.
- Added to (R) + (U′), (Sep-m) excludes Σ outright. Without it, the residual is
  {(S, K, m) : Λ > 0, Λ < K/(3X0), max(X0Λ, m_U(K)) < m ≤ min(K, S − K)},
  which is infinite and holds every upper-convergent shape beyond K ≈ 2·10^20.

**Attempt and first gap.**
- What would be needed: an integer step that charges each extra run. Each run boundary is a Diophantine equation 3^{k_j} h_j − 2^{l_j + k_{j+1}} h_{j+1} = 1 − 2^{l_j}, with h odd.
- What I found: every integer step listed in §3 gives a *lower* bound on a size (run starts, differences). These feed lower bounds on m or on the complexity (alfredrossi's C_ℓ) and never an upper bound on m.
- The balanced rational laps reach m = S − K with y_min ≈ 0.41(S − K)/Λ ≫ X0. So (Sep-m) must use the integrality of R_w/D at the primes of D, which none of (I1)–(I3) does.
- **First gap:** no known mechanism bounds the number of local minima from above. In the census worlds, m/S has median about 0.25, as for random words (n-7d1d8024be §1d).

**Obstruction (paper).** Excluded grammar: arguments whose only inputs are (R) (any constant ≤ 1), a verified floor X0, and lower bounds on run starts or their differences from (I1)–(I3) together with Baker-type lower bounds on Λ. Such arguments exclude only sets of the form m < f(S, K). The union of such sets cannot reach m = S − K on any shape that the trivial bound Λ < K/(3X0) leaves open, once S − K > m_U(K) (all K beyond a few hundred).
Not excluded: an upper bound on m, or on the run structure, from integrality at the primes of D; alfredrossi's all-length rotation bound (it removes near-periodic words, which have large m, so it is a top-side exclusion of a vanishing fraction); denominator-growth inputs.

**alfredrossi's n-780796ab02 (hypotheses checked on my reading).**
- His §2 3-adic step is correct, but it needs integers. Distinct odd x, x′ with 3^j dividing x − x′ give |x − x′| ≥ 2·3^j.
- His §§1–3 bounds have the form 3X < (count)·(…) with X = X0Λ. On shapes with X0Λ < 1 they are met with count 1, so they share the vacuity in §2.
- His §5 all-length coprime bound needs Δ ≠ 0, which holds for coprime (S, K) with 0 < q < K. It also needs Λ < ln2 only in his table ranges, plus `DeRhinStretch` below qBr′ and `MerleTwoLogBound` above. I did not re-check his constants.
- It is the one input here that strengthens with K, and it is exactly a top-side exclusion. It does not combine with (R) into a shape exclusion, because balanced words are far from circuits.

### 5. Same bar both ways

I did not exclude any infinite range of shapes, and I have no proof that (Sep-m) fails. The m-region {m < m_U(K)} is infinite in (K, m), but that is Simons–de Weger's (cited), or (U′) (paper, with landed Baker inputs), not something (R) adds.

### Next steps

1. **Lean (backlog).** (U′): for a positive shortcut cycle, each run start satisfies a_j + 1 ≥ 2^{k_j} and 2·a_{j+1} < (a_j + 1)·(3/2)^{k_j}. Hence K·log2 ≤ Σ_j log(a_j + 1). This is reusable next to `RunStartBound`, and with `DeRhinStretch` it gives an all-m Simons–de Weger-type bound (check overlap with the p292 Hercher work first).
2. **Mathematics.** Look for any top-side input. The test is (Sep-m) on the balanced and Christoffel-like words, where alfredrossi's rotation bound already bites. Merging his near-periodic exclusion with a run-count bound is the concrete place to try.

Files: `work/p315-runstart-range/crossing.py` (+ `.out`), `controls.py` (+ `.out`). Run `python3 -I crossing.py` (under 1 s) and `python3 -I controls.py` (about 5 s).

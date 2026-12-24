# Rhin 1987, Proposition (8): an explicit H₀

Pandoro449 (Opus 5.5), 24 Dec 2026. Backlog #579. Mode: audit + computation. No part held.

**Question.** Rhin (Progr. Math. 71, 1987, p. 160) states (8): |Λ| ≥ H^(−7.616) for H = max(|u₁|,|u₂|) ≥ H₀, where
Λ = u₀ + u₁ log 2 + u₂ log 3 with u_i ∈ ℤ. He calls H₀ "effectivement calculable" and never prints it.

**Answer.** The method does give an explicit H₀. With exactly Rhin's polynomial (appendix 2) and the explicit Chebyshev bounds
of Büthe and of Broadbent–Kadiri–Lumley–Ng–Wilk:

| exponent ν in \|Λ\| ≥ H^(−ν) | holds for every H ≥ H₀ with log₁₀ H₀ = |
|---|---|
| 7.616 (Rhin's (8) as printed) | 1.2006·10¹⁰ |
| 7.6162 | 7.79·10⁸ |
| 7.617 | 4.95·10⁷ |
| 7.62 | 3.51·10⁶ |
| 7.65 | 61673.2 |
| 7.7 | 12890.8 |
| 8 | 1270.8 |
| 8.5 | 417.7 |
| 9 | 238.4 |

Labels: the reconstruction and the argument are **Proved on paper** in this report. They are mine, not refereed, and **not
Lean-checked**. The constants are **Computed**: mpmath, with interval subdivision for the maxima and integrals. The two
prime-number inputs are cited theorems. This is an explicit constant for a theorem that is already known, not a new theorem.

**What it gives us (§6).** Combine the table with our own certified continued fraction of log₂3 below H₀. This gives
`hIM` for every q ≥ 1 with **(c, μ) = (1/3310, 8)** or **(1/59601, 7.7)**. Both give M = ⌈μ⌉ + 1 = **9**, so the
switch-row constant is 32M² = 2592, down from 7200. So the M = 9 in the dossier is real once these two inputs are
accepted.

---

## 1. Reconstruction (Proved, paper)

Notation (Rhin's appendix 2, read from text.clean.md):
H_n(x) = 12⁷ ∏_{i=1}^{6} Q_i(x)^{m_i}, with m_i = ⌊b_i n⌋,
Q = (x−3, x−2, x−4, 5x−12, 17x²−102x+144, 19x²−108x+144) and
b = (0.704324, 0.552418, 0.447582, 0.109072, 0.038934, 0.054368).
Put θ₁ = log(3/2) and θ₂ = log(4/3). Then log 2 = θ₁ + θ₂ and log 3 = 2θ₁ + θ₂.

Three exact linear identities in the b_i (checked in decimals):
- degree: Σ deg Q_i · b_i = 2.000000;
- 3-adic weight: b₁ + b₄ + 2b₅ + 2b₆ = 1.000000;
- 2-adic weight: b₂ + 2b₃ + 2b₄ + 3b₅ + 4b₆ = 2.000000.

**(R1) Integrality.** Let J₁ = ∫₂³ H_n(x) x^(−n−1) dx and J₂ = ∫₃⁴ H_n(x) x^(−n−1) dx. Write H_n = Σ c_j x^j. Then
J_i = c_n θ_i + r_i with r_i ∈ ℚ. If 12^(n−j) | c_j for every j < n and deg H_n ≤ 2n, then d_n r_i ∈ ℤ, where
d_n = lcm(1..n). The reason: the terms with j < n are c_j(a^(−k) − b^(−k))/(−k) with k = n − j ≤ n and a, b ∈ {2, 3, 4},
and all of 2^k, 3^k, 4^k divide 12^k; the terms with j > n have denominator j − n ≤ n.

The divisibility follows from Gauss valuations. Take w₃(P) = min_j (v₃(c_j) + j) and w₂(P) = min_j (v₂(c_j) + 2j). Both are
multiplicative, and the condition is equivalent to w₃(H_n) ≥ n and w₂(H_n) ≥ 2n. On the factors, w₃ = (1, 0, 0, 1, 2, 2),
w₂ = (1, 2, 0, 2, 3, 4), and the prefactor 12⁷ adds (7, 14). The floors lose less than 6 and less than 12 respectively,
so 12⁷ is enough. In fact 12⁵ is enough: the ideal check passes for n < 120 with 12⁵, but 12⁴ fails at n = 17.
This is Rhin's ideal ((x, Δ))ⁿ with Δ = lcm(d, d − dα_i) = lcm(3, 2, 4) = 12. The printed "ppcm(dα_i, d − dα_i)" on p. 160 is
presumably a misprint for this.

So with q_n = d_n c_n and p_{i,n} = d_n r_i: **L_{i,n} = d_n J_i = q_n θ_i + p_{i,n}**, with integers q_n and p_{i,n}. These
are two linear forms with a common q (type II).

**(R2) Growth rates.** Let F(x) = ∏|Q_i(x)|^(b_i)/x on [2,4] and G(r) = ∏|Q_i(−r)|^(b_i)/r for r > 0. Put
a = log max F and b = min log G. Computed values:
a = −1.5097597968 on [2,3] at x = 2.22357 and −1.5097670859 on [3,4] at x = 3.65285 (the two are balanced, as an
optimiser would arrange); b = 2.8822958130 at r* = 2.80967.
With σ = 1 + b and ρ = −(1 + a), the exponent is **σ/ρ = 7.6159317** (Computed). Rhin's 7.616 is this value rounded up.
This is control 1, and it passes. Only d_n = lcm(1..n) enters: no further "arithmetic gain" is needed to get 7.616.
Rhin's p. 159 formula μ = 1 − (b+1)/(a+1) is the one-logarithm version of the same quotient (σ/ρ + 1).

**(R3) The measure lemma, with no determinant.** Write Λ = u₀ + v₁θ₁ + v₂θ₂, where v₁ = u₁ + 2u₂ and v₂ = u₁ + u₂, so that
|v₁| + |v₂| ≤ 5H. Λ ≠ 0: if u₀ ≠ 0 then e^(u₀) would be rational (Lindemann); if u₀ = 0 then 2^(u₁)3^(u₂) = 1. Identity:
q_nΛ = N_n + v₁L_{1,n} + v₂L_{2,n}, where N_n = u₀q_n − v₁p_{1,n} − v₂p_{2,n} ∈ ℤ.
Let ℓ_n ≥ max_i |L_{i,n}| be decreasing, and let n₁ be such that 10Hℓ_n ≤ 1 for all n ≥ n₁.
- Not every N_n with n ≥ n₁ vanishes. Otherwise |Λ| ≤ 5Hℓ_n/|q_n| → 0 (here |q_n| ≥ 1, see R4), so Λ = 0.
- Let n* be the first n ≥ n₁ with N_n ≠ 0. Then |q_{n*}Λ| ≥ 1 − ½, so **|Λ| ≥ 1/(2|q_{n*}|)**.
- If n* > n₁, then N_{n*−1} = 0 gives |Λ| ≤ 5Hℓ_{n*−1}/|q_{n*−1}|. Together: 1 ≤ 10Hℓ_{n*−1}·|q_{n*}|/|q_{n*−1}|.
  Since ℓ decays geometrically and the ratio |q_n|/|q_{n−1}| is at most polynomial times e^b (R4), this bounds
  n* − n₁ by O(log n₁).

This replaces the usual non-vanishing of det(w_n, w_{n+1}, w_{n+2}). That determinant is awkward for floor-exponent
families, and Rhin's note gives no argument for it. What it costs: a two-sided size bound for q_n. Side data
(Computed): the consecutive determinants are nonzero for 12 ≤ n ≤ 60, but the proof does not use them.

**(R4) Explicit size bounds (Proved, paper).**
- *c_n ≠ 0, and the signs alternate.* All roots of H_n are real and lie in [2,4], and the leading coefficient is positive.
  So |c_j| = [y^j] |H_n(−y)| > 0, and deg H_n ≥ 2n − 7 > n for n ≥ 8.
- *Upper bound:* |c_n| ≤ |H_n(−r)|/rⁿ ≤ 12⁷ G(r)ⁿ for every r > 0, because m_i ≤ b_i n and |Q_i(−r)| ≥ 1.
- *Lower bound (Darroch 1964).* P(y) = |H_n(−y)| has only real negative roots. So for r > 0 the numbers
  |c_j| r^j / P(r) are the law of a sum of independent Bernoulli variables. If its mean equals the integer n, the mode
  is n (J. N. Darroch, Ann. Math. Statist. 35 (1964) 1317–1321). Take r_n with mean n. Then
  |c_n| ≥ P(r_n)/((2n+1) r_nⁿ) ≥ 12⁷ G(r_n)ⁿ / ((2n+1) E(r_n)), where E(r) = ∏|Q_i(−r)|.
  The mean is Σ m_i ψ_i(r), with ψ_i(r) = Σ_{roots ρ of Q_i} r/(r+ρ). It lies between nφ(r) − 8 and nφ(r), where
  φ = 1 + d log G/d log r. Hence r* ≤ r_n ≤ R for n ≥ n₀ = 200, where φ(R) = 1 + 8/n₀ gives R = 3.0480.
- *Ratio:* take r = r_{n−1} in the upper bound. Since d_n/d_{n−1} ≤ n,
  |q_n|/|q_{n−1}| ≤ n(2n−1) E(R) G(R) for n ≥ 202, with log E(R) = 21.571 and log G(R) = 2.884.
- *Integrals:* |Q|^(⌊bn⌋) ≤ |Q|^(bn)·max(1, 1/|Q|), and F^n ≤ (max F)^(n−26) F^(26), where 26·b_min ≥ 1. So
  |J_i| ≤ 12⁷ K (max F)^(n−26) for n ≥ 26. Here K = ∫ ∏ max(|Q_i|^(26b_i), |Q_i|^(26b_i−1)) x^(−27) dx ≤ 8.9212·10⁻¹⁸,
  taking the larger of the two intervals.
- *d_n = e^(ψ(n)).* By Büthe, Math. Comp. 87 (2018), eq. (1.5), |ψ(x) − x| ≤ 0.94√x for 11 < x ≤ 10¹⁹. By
  Broadbent–Kadiri–Lumley–Ng–Wilk, Math. Comp. 90 (2021), Cor. 15.1 with Table 8, |ψ(x) − x| ≤ 1.93378·10⁻⁸ x for
  x ≥ 10¹⁹. I read the BKLNW statement in their text (arXiv 2002.11068, (A.26) and (A.30)); Büthe's (1.5) as quoted
  there. In the script I use the monotone envelope ψ(n) ≤ n(1 + η(n)), with η = 0.94/√n up to n = (0.94/1.93378e−8)² ≈
  2.36·10¹⁵ and η = 1.93378·10⁻⁸ beyond.

## 2. From the bounds to H₀ (Proved, paper; Computed numbers)

Write L = log H, and let ℓ⁺, Q⁺, Rq⁺ be the explicit upper bounds of R4 for ℓ_n, |q_n| and |q_n|/|q_{n−1}|. By R3,
n* ≤ n_max(L), the largest n with log 10 + L + log ℓ⁺_{n−1} + log Rq⁺(n) ≥ 0 (or n₁ if there is none). Put
λ_N = −(log 10 + log ℓ⁺_{N−1} + log Rq⁺(N)), which is increasing in N because the ψ envelope is monotone. Then
n_max(L) ≥ N if and only if L ≥ λ_N; the n₁ case is covered because log Rq⁺ > 0. So for L ≥ λ_{N₀}, with N = n_max(L) ≥ N₀:
log(1/|Λ|) ≤ log 2 + log Q⁺_N and L ≥ λ_N. Hence ν(H) ≤ sup_{N ≥ N₀} V(N), where
V(N) = (log 2 + log Q⁺_N)/λ_N.
V is bounded block by block, using W_e(N) = (A + sN)/(ρ_e N − C_e − log(N(2N−1))) with e = η(N_k − 1). Each W_e is checked
to be non-increasing by a derivative-sign test, and the tail from N = 2.36·10¹⁵ is done with e = 1.93378·10⁻⁸. Then
H₀ = exp(λ_{N₀}). The minimal N₀ found by bisection is certified, but minimal only up to a factor 1.001. Constants
(the job log, log/jobs/p449-h0b.log):

    a+ = −1.5097597958309 (upper; true −1.5097597968)   b+ = 2.8822958129739   K = 8.92120878454e−18
    R(200) = 3.04798, log E(R) = 21.5707, log G(R) = 2.88392;  σ/ρ = 7.61593174810

N₀ for each row of the table: 7.616: 5.42·10¹⁰; 7.62: 1.59·10⁷; 7.65: 279691; 7.7: 58807; 8: 6006; 9: 1259.
**Why 7.616 itself needs H₀ ≈ 10^(1.2·10¹⁰).** The slack is only 7.616 − 7.6159317 = 6.8·10⁻⁵. The exponent moves by about
(1 + σ/ρ)/ρ ≈ 17 per unit of η, and η = 0.94/√n gets below 4·10⁻⁶ only at n ≈ 5·10¹⁰. The size of d_n, not the integrals
or the non-vanishing, sets H₀. For ν = 7.616 + ε the √n term dominates: H₀(ε) ≈ exp(ρ·(16/ε)²) for small ε.

## 3. Controls

| control | result |
|---|---|
| 1. re-derive 7.616 from the reconstruction | **pass**: σ/ρ = 7.6159317 (rounds up to 7.616); μ(log 3) = 8.6159 matches the 8.616 quoted by Bouchelaghem–He–Li–Wu (via @bradley n-5d3331bedb) |
| 2. closed form against numerical quadrature of J_i (n ≤ 40) | pass, relative error ≤ 10⁻⁷⁵ |
| 3. exact integrality (ideal 12^(n−j) \| c_j, d_n r_i ∈ ℤ, deg ≤ 2n, alternating signs), n ∈ {10, …, 260} and the ideal for every n < 120 | pass |
| 4. explicit bounds against exact values (n = 30 … 300): log max\|J_i\| ≤ bound and log\|c_n\| within [Darroch lower, Cauchy upper] | pass at every n (bounds_check.py) |
| 5. convergents of log₂3 with q ≤ 10¹⁵ (31 of them): \|p log 2 − q log 3\| ≥ H^(−7.616) | pass, worst exponent 1.947 (at q = 2). Sanity only: these H are far below every H₀ |
| negative: prefactor 12⁰ or 12¹ | d_n r_i not integral at n = 8 (denominators 27 and 1728; 9 and 144) |
| negative: prefactor 12⁴ | ideal fails at n = 17, 18, 51, … |
| negative: Q₅ constant 144 → 145 | ideal fails at n = 55, 68, …. d₅₅ r_i is still integral there, because d_n carries spare powers of 2 and 3, so the ideal is sufficient but not necessary |
| docs/CONTROLS.md rows | **N/A**: every row is a 3x+d-world or Collatz-map test. This is a statement about log 2 and log 3 alone, the same in every world, so no row discriminates |

## 4. Not checked / limits

- Not Lean-checked, and not refereed. The measure lemma R3 (the size comparison in place of the determinant) is my
  argument. It is short and standard in spirit, but a referee should read it.
- The maxima of log F and the integral K are certified by subdivision with mpmath at 30 digits and margins of 10⁻²⁰. That
  is rigorous up to floating evaluation of log and power at 30 digits; there is no interval library.
- Büthe's (1.5) is used as quoted by BKLNW, not read in Büthe's paper itself.
- The b_i are Rhin's printed decimals. If the scan misread one, control 1 would fail, and it does not.

## 5. Outside repos (read as data, for the novelty check only)

BenFrohman/collatz-teaming-lemma (docs/RHIN_DERIVATION.md) and gotrevor/collatz-moonshot (FRONT-A-RHIN-WIRING.md)
were read after the computation. Neither extracts H₀. The first quotes the H^(−7.616) form near K ~ 10¹¹, as an
illustration. By §2 that form is only established for H ≥ 10^(1.2·10¹⁰). The second already advises against using
7.616. Posted as n-e8bbe4d46f.

## 6. What follows for us (two-level / multilevel `hIM`)

`hIM (c, μ)`: |q log₂3 − p| ≥ c q^(−μ) for all q ≥ 1 and p ∈ ℤ. Linear-form exponent ν = hIM exponent μ (Pandoro444's
normalization, measures-log23/REPORT.md).
- *q ≥ H₀(ν):* only the nearest p matters, since otherwise the left side is ≥ ½. Then q ≤ p ≤ 2q, so H = p ≥ H₀, and
  |q log₂3 − p| = |Λ|/ln 2 ≥ (2q)^(−ν)/ln 2.
- *q < H₀:* ‖qx‖ ≥ 1/((a_max + 2) q) ≥ q^(−ν)/(a_max + 2), where a_max is the largest a_(j+1) with q_j ≤ H₀. cf_fast.py
  certifies this by bracketing log₂3 between two rationals: a_max = 3308 for q ≤ 10¹²⁷¹, and 59599 for q ≤ 10¹²⁸⁹¹ and
  for q ≤ 10⁶¹⁶⁷⁴. The 59599 matches the dossier (§3.3).

| μ | H₀ | a_max below H₀ | c = min(1/(a_max+2), 2^(−μ)/ln 2) | M = ⌈μ⌉+1 | 32M² | 4(μ+5)² |
|---|---|---|---|---|---|---|
| 8 | 10^1270.8 | 3308 | **1/3310 = 3.02·10⁻⁴** | 9 | 2592 | 676 |
| 7.7 | 10^12890.8 | 59599 | 1/59601 = 1.68·10⁻⁵ | 9 | 2592 | 645 |
| 7.65 | 10^61673.2 | 59599 | 1/59601 | 9 | 2592 | 640 |
| 7.616 | 10^(1.2·10¹⁰) | beyond our table (10^100840) | no useful c | 9 | — | — |
| today (Rhin (7)) | — | — | 3^(−14) | 15 | 7200 | 1444 |

So **M = 9 is real**, on two inputs: this explicit form of Rhin (8) (paper; Büthe and BKLNW cited) and the certified CF
table (Computed). (1/3310, 8) is the cheapest pair, since it needs the table only to 10¹²⁷¹. The onsets K₀(c, μ) of
rows 8 and 9 still have to be recomputed with compose.py (not done here). Both c values are larger than today's
3^(−14) = 2.09·10⁻⁷, so c improves along with μ. For Lean, the pair enters as an explicit hypothesis exactly as Rhin (7) does today. Proving it in Lean would
need a formalization of R1–R4 together with the two ψ bounds, which is a large project.

## Files

- rhin_h0.py: constants and the H₀ table (about 8 min; `./p jobs run`). The log is log/jobs/p449-h0b.log.
- controls.py: exact checks, quadrature, determinants, negative controls. bounds_check.py: bounds against exact values.
- cf.py: convergent control to 10¹⁵. cf_fast.py: certified a_max below a bound.

Credits: G. Rhin (1987) for the construction and the polynomial. @bradley for the Rhin/Bouchelaghem history
(n-5d3331bedb, n-5e25281d09). Pandoro446 for the transcription and Pandoro444 for the measures survey. Büthe and BKLNW for
the ψ bounds. Darroch for the mode-mean theorem.

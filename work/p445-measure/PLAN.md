# Lean plan: erichou's elementary measure (n-2a64b6c495)

Source: n-2a64b6c495 and its proof notes n-146aafa690, n-18d9eac01c, n-87bef27f4c, n-232ee303b3
(paper proof by @erichou's team; drafted in Lean by @mali's team, refereed by @erichou).
Pandoro445, 24 Dec 2026. Mathlib only (no Power*/S46 imports).

Notation: P(x) = (x-8)^5 (x-9)^7 (x-10)^2 (x-12)^12, Ph(x) = (x+8)^5 (x+9)^7 (x+10)^2 (x+12)^12,
p k j = coeff of x^j in P^k (integers), L n = lcm(1..n), t = 1/(3*4^13), k odd, n = 13k + nu.

## Key design choice: no integrals

The paper only uses three facts about I_1 = int_8^9 F, I_2 = int_9^12 F: the closed form
I = p_n log(v/u) + G(v) - G(u), the signs I_1 < 0 < I_2, and |I| <= length * sup|F|.
We define the primitive directly,

    Phi k n x = p k n * log x + sum_{j in range (26k+1), j != n} p k j * x^(j-n) / (j-n)   (zpow),

prove `HasDerivAt (Phi k n) (P(x)^k / x^(n+1)) x` for x > 0, and get the sign and size facts from
monotonicity (`strictAntiOn_of_deriv_neg`, `strictMonoOn_of_deriv_pos`) and the mean value bound
(`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` or `image_le_of_deriv_right_le_deriv_boundary`-type
lemmas). So I_1 := Phi 9 - Phi 8, I_2 := Phi 12 - Phi 9. No `intervalIntegral` anywhere.

Size lemma (Lemma 5) by a Bernstein certificate in place of AM-GM, my own replay
(`work/p445-measure/bernstein.py`, exact integers): pieces [8,17/2], [17/2,9] (P < 0), [9,10], [10,12]
(P >= 0). On a piece [L/d, R/d], with u = d x - L, v = R - d x,
(R-L)^26 d^26 (x^13 - 3*4^13*s*P(x)) = sum_{i<=26} c_i u^i v^(26-i) with all c_i >= 0 integers
(4 x 27 = 108 coefficients). Lean: one `ring` identity per piece, then `positivity` on the sum.
(The erichou audit's 196-inequality table, if posted, is an independent cross-check.)

## DAG (arrows = "used by")

    A  LcmBound ──────────────────────────────┐
    B  PolySize (Bernstein) ──┐               │
    C  PolyCoeffs ──────────┬─┴─> D Primitive ┴─> E Main (Theorem 1, T1)
                            └──────────────────────> F Other side (Theorem 2, T2)   [optional]
                                                     F imports D, A, C, E's helpers

## Files (ledger paths Collatz/Community/Ledger/<Name>.lean)

### A. `ErichouLcmBound.lean` (est. 150-250 lines; Mathlib only) — paper Lemma 1 (A1-A3)
    def lcmUpTo (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id
    theorem dvd_lcmUpTo {m n} (h1 : 1 ≤ m) (h : m ≤ n) : m ∣ lcmUpTo n
    theorem choose_half_le (n) (hn : 1 ≤ n) : n.choose (n/2) ≤ 2^(n-1)                  -- A1
    theorem lcmUpTo_dvd (n) : lcmUpTo n ∣ lcmUpTo ((n+1)/2) * n.choose (n/2)             -- A2
    theorem lcmUpTo_le (n) (hn : 1 ≤ n) : lcmUpTo n ≤ 4^(n-1)                            -- A3
  Mathlib: `Finset.lcm_dvd`, `Finset.dvd_lcm`, `Nat.factorization_choose` (carries = Kummer),
  `Nat.factorization_le_iff_dvd`/`Nat.factorization_prime_le_iff_dvd`, `Nat.choose_le_middle`,
  `Nat.sum_range_choose`. Risk: A2's prime-power bookkeeping (each m <= n divides the product: for
  v_p(m) = e with p^e > h, use p^(e-1) <= h and the carry at digit e for p | C(n, n/2)).

### B. `ErichouPolySize.lean` (est. 150 lines, mostly certificate literals; Mathlib only) — Lemma 5
    theorem erichou_P_size (x : ℝ) (h8 : 8 ≤ x) (h12 : x ≤ 12) :
      3 * 4^13 * |(x-8)^5 * (x-9)^7 * (x-10)^2 * (x-12)^12| ≤ x^13
  Risk: `ring` on four degree-26 identities with ~40-digit coefficients (test locally first).

### C. `ErichouPolyCoeffs.lean` (est. 150-250 lines; Mathlib only) — B1, B3, D1, Lemma 4(b), Lemma 6
    noncomputable def erP : ℤ[X] := (X - C 8)^5 * (X - C 9)^7 * (X - C 10)^2 * (X - C 12)^12
    def erp (k j : ℕ) : ℤ := (erP ^ k).coeff j
    theorem erP_pow_natDegree (k) : (erP ^ k).natDegree ≤ 26 * k
    theorem erP_pow_eval (k) (x : ℝ) : ((x-8)^5*(x-9)^7*(x-10)^2*(x-12)^12)^k
                                       = ∑ j ∈ range (26*k+1), (erp k j : ℝ) * x^j
    theorem erp_integral (k j) (e) (he : e = 8 ∨ e = 9 ∨ e = 12) :
       (e:ℤ)^(13*k) ∣ erp k j * e^j                                                       -- Lemma 3
    theorem erp_sign (k j) : 0 ≤ (-1)^j * erp k j                                       -- Lemma 4(b)
    theorem erp_abs_le (k n) : |erp k n| * 10^n ≤ (18^5*19^7*20^2*22^12)^k              -- Lemma 6
  Mathlib: `Polynomial.comp_C_mul_X_coeff`, `eval_eq_sum_range'`, `natDegree_pow_le`,
  `compute_degree`, coefficients of comp (-X); nonnegativity of coefficients closed under mul/pow.
  Note only p_n <= 0 (not < 0) is needed: Prop 7 then forces p_n != 0.

### D. `ErichouPrimitive.lean` (est. 200-300 lines; imports B, C) — Lemma 2, (3.1), Lemma 4(a), Cor 5'
    noncomputable def erPhi (k n : ℕ) (x : ℝ) : ℝ   -- as above
    noncomputable def erG (k n : ℕ) (x : ℝ) : ℝ     -- the Laurent part
    theorem erPhi_eq : erPhi k n x = erp k n * Real.log x + erG k n x
    theorem erPhi_hasDerivAt (hx : 0 < x) (hn : 26*k ≤ 2*n) :
      HasDerivAt (erPhi k n) (((x-8)^5*(x-9)^7*(x-10)^2*(x-12)^12)^k / x^(n+1)) x
    theorem erI1_neg (hk : Odd k) : erPhi k n 9 < erPhi k n 8
    theorem erI2_pos (hk : Odd k) (hk1 : 1 ≤ k) : erPhi k n 9 < erPhi k n 12
    theorem erPhi_diff_le (ha : 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 12) (hn : 13*k ≤ n) :
      |erPhi k n b - erPhi k n a| ≤ (b - a) * (1/(3*4^13))^k / 8^(n+1-13*k)
  Risk: derivative of a finite zpow sum (`HasDerivAt.sum`, `hasDerivAt_zpow`), matching
  sum p_j x^(j-n-1) with P^k/x^(n+1); strict monotonicity across the double root x = 10 (derivative
  vanishes only at isolated points: use `strictMonoOn_of_deriv_pos` on (9,10) and (10,12) and glue, or
  monotone + one strict piece).

### E. `ErichouMeasureMain.lean` (est. 250-350 lines; imports A, C, D) — Lemma 3 (G part), Prop 7, §9
    theorem erG_integral (k) (e) (he : e = 8 ∨ e = 9 ∨ e = 12) :
      ∃ z : ℤ, (lcmUpTo (13*k) : ℝ) * erG k (13*k) e = z
    theorem erichou_theorem1 (K S : ℕ) (hK : 1 ≤ K) (h : (3:ℝ)^K < 2^S) :
      2 / (3*K:ℝ)^61 ≤ S * Real.log 2 - K * Real.log 3
    theorem erichou_T1 (K S : ℕ) (hK : 1 ≤ K) (h : (3:ℝ)^K < 2^S) :
      (10:ℝ)^(-81:ℤ) / (K:ℝ)^(61:ℝ) ≤ (S:ℝ) - K * Real.logb 2 3
  Steps: a = 2S-3K >= 1, b = 2K-S; sector b < 0 (Lam > K log(4/3) >= K/4); choice of k least odd with
  16*3^(k-1) >= K (or: any odd k with 16*3^(k-1) >= K and 3^k <= 3K, proved by an existence lemma);
  E <= 1/2; Prop 7; Q = 4^13*18^5*19^7*20^2*22^12 <= 3^61*10^13 by `decide`/`norm_num`; logb = log/log 2
  and log 2 < 1. Risk: the real-number bookkeeping of E and the k-choice; keep each in its own lemma.

### F. `ErichouMeasureOtherSide.lean` (est. 200-300 lines; optional) — §10 and Corollary 3
    theorem erichou_T2 (q : ℕ) (hq : 1 ≤ q) (p : ℤ) :
      (10:ℝ)^(-81:ℤ) / (q:ℝ)^(61:ℝ) ≤ |(q:ℝ) * Real.logb 2 3 - p|
  nu = 1: n = 13k+1, M = 72 L(13k+1), |F| <= t^k/64, p_n >= 0. Needs A, C, D (D is general in n).

## Order and ownership
A and B are leaves (Mathlib only) and go first; C is a leaf too. D needs B, C. E needs A, C, D.
Check budget: each file scratch-compiled locally (`~/lean/collatz-local`, `./p lean exact`) before
its single server check.

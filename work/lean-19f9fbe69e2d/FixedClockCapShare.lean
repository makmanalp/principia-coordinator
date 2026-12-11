import Collatz.Community.Ledger.AffinePhysicalShare

/-! # A positive surviving share of `S` for every fixed direct clock cap

Formalization of Principia note n-2adefa4036 (@kelvinleung), part lean-19f9fbe69e2d.

Write `T = shortcutStep`, `K = 196609` and `S = TriplingMersenneSupport.S` (the original paper
binary-horizon survivor set).  For a cap `H`, `capSurvivors H X` is the set of `B ∈ [1, X] ∩ S`
such that

1. `B < K * T^[i] B` and `B < K * T^[i] (9 * B - 1)` for every `i ≤ H`, and
2. `T^[i] B ≠ T^[j] (9 * B - 1)` for all `i, j ≤ H`.

`fixed_cap_share`: for `X ≥ 2 ^ (H + 70)`,
`#{c ≤ X : S c} ≤ 18822 * 24 * 2 ^ (H + 75) * #capSurvivors H X`.

Proof.  `v = 3 ^ 11 = 177147`; choose `α ∈ [1024, 1024 + v)` with `2 ^ H * α ≡ 112019 mod v`
(`fc_alpha_exists`).  The cylinder of sources `n = 2 ^ (H + 8) * α - 1 + 2 ^ (H + 8) * v * s`
is `n = 256 t - 1` with `t = 2 ^ H * (α + v s) = 112019 + 177147 j`; it lies on the literal
Mersenne request `⟨12799, 6912, 136522, 73728⟩` at parameter `4147 + 6561 j`, with parent
`B`, `3 B + 34 = 8192 t`.  The lower arm reaches `n` in five steps and then runs `H + 8` odd
steps; the upper arm reaches `243 t - 1` in thirteen steps and then runs `H` odd steps
(`fc_lower_iter`, `fc_upper_iter`, `fc_lower_tail`, `fc_upper_tail`).  Every value stays `≥ 243 t - 1`,
which pays condition 1.  Writing each value `x` as `3 x + c = A u` with `c ≤ 516 < 1024 ≤ u`,
different offsets `c` separate the values (`fc_ne_of_offsets`); the two odd tails have equal
offsets and are separated by the 2- and 3-adic valuations of their slopes (`fc_pow_two_three`);
the explicit heads are compared directly.  The count is `AffinePhysicalShare.sparse_share`
(`FullHorizonShare.class_window_lower` with `C = 20`, `r = 39`, then
`SymmetricShare.sparse_le_tot` and `tot_add_le`), with parent shift `H + 70`.

No small-cofactor or Residual4 hypothesis is used.  This is a lower bound on a share; it proves
no comparison. -/

namespace CollatzConjecture.FixedClockCapShare

open Finset Function FullHorizonOccupancy FullHorizonShare AffinePhysicalShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport

set_option maxHeartbeats 2000000

/-- Original sparse parents `B ≤ X` whose two arms `B`, `9 B - 1` both stay above `B / K`
and stay disjoint through clock `H`. -/
noncomputable def capSurvivors (H X : ℕ) : Finset ℕ :=
  upTo (fun B => S B ∧
    (∀ i, i ≤ H → B < 196609 * shortcutStep^[i] B ∧ B < 196609 * shortcutStep^[i] (9 * B - 1)) ∧
    (∀ i, i ≤ H → ∀ j, j ≤ H → shortcutStep^[i] B ≠ shortcutStep^[j] (9 * B - 1))) X

/-! ## Single steps and odd runs -/

theorem fc_step_even {x y : ℕ} (h : x = 2 * y) : shortcutStep x = y := by
  show (if Even x then x / 2 else (3 * x + 1) / 2) = y
  rw [if_pos (show Even x from ⟨y, by omega⟩)]
  omega

theorem fc_step_odd {x y : ℕ} (h : 3 * x + 1 = 2 * y) : shortcutStep x = y := by
  show (if Even x then x / 2 else (3 * x + 1) / 2) = y
  rw [if_neg (show ¬ Even x by rintro ⟨r, hr⟩; omega)]
  omega

theorem fc_double_odd {Q : ℕ} (hQ : 0 < Q) : ¬ Even (2 * Q - 1) := by
  rintro ⟨r, hr⟩
  omega

theorem fc_step_double {Q : ℕ} (hQ : 0 < Q) : shortcutStep (2 * Q - 1) = 3 * Q - 1 :=
  fc_step_odd (by omega)

theorem fc_pow_succ_split (k M : ℕ) : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by
  rw [pow_succ]; ring

/-- `k` odd steps from `2 ^ k M - 1`. -/
theorem fc_odd_run (k : ℕ) : ∀ M, 0 < M → shortcutStep^[k] (2 ^ k * M - 1) = 3 ^ k * M - 1 := by
  induction k with
  | zero => intro M _; simp
  | succ k ih =>
    intro M hM
    have hQ : 0 < 2 ^ k * M := by positivity
    have e : shortcutStep (2 ^ (k + 1) * M - 1) = 2 ^ k * (3 * M) - 1 := by
      rw [fc_pow_succ_split, fc_step_double hQ]
      congr 1
      ring
    rw [iterate_succ_apply, e, ih (3 * M) (by omega), pow_succ, mul_assoc]

/-- The slope of the same run. -/
theorem fc_slope_run (k : ℕ) : ∀ M, 0 < M → shortcutSlope k (2 ^ k * M - 1) = 3 ^ k := by
  induction k with
  | zero => intro M _; rfl
  | succ k ih =>
    intro M hM
    have hQ : 0 < 2 ^ k * M := by positivity
    have e : shortcutStep (2 ^ (k + 1) * M - 1) = 2 ^ k * (3 * M) - 1 := by
      rw [fc_pow_succ_split, fc_step_double hQ]
      congr 1
      ring
    show (if Even (2 ^ (k + 1) * M - 1) then 1 else 3) *
      shortcutSlope k (shortcutStep (2 ^ (k + 1) * M - 1)) = 3 ^ (k + 1)
    rw [if_neg (show ¬ Even (2 ^ (k + 1) * M - 1) by rw [fc_pow_succ_split]; exact fc_double_odd hQ),
      e, ih (3 * M) (by omega)]
    ring

/-! ## The two heads -/

theorem fc_lower_iter {B t : ℕ} (hB : 3 * B + 34 = 8192 * t) (ht : 1 ≤ t) :
    shortcutStep^[1] B = B / 2 ∧ shortcutStep^[2] B = 2048 * t - 8 ∧
    shortcutStep^[3] B = 1024 * t - 4 ∧ shortcutStep^[4] B = 512 * t - 2 ∧
    shortcutStep^[5] B = 256 * t - 1 := by
  have h1 : shortcutStep^[1] B = B / 2 := by
    rw [iterate_one]; exact fc_step_even (by clear * - hB ht; omega)
  have h2 : shortcutStep^[2] B = 2048 * t - 8 := by
    rw [iterate_succ_apply', h1]; exact fc_step_odd (by clear * - hB ht; omega)
  have h3 : shortcutStep^[3] B = 1024 * t - 4 := by
    rw [iterate_succ_apply', h2]; exact fc_step_even (by clear * - hB ht; omega)
  have h4 : shortcutStep^[4] B = 512 * t - 2 := by
    rw [iterate_succ_apply', h3]; exact fc_step_even (by clear * - hB ht; omega)
  have h5 : shortcutStep^[5] B = 256 * t - 1 := by
    rw [iterate_succ_apply', h4]; exact fc_step_even (by clear * - hB ht; omega)
  exact ⟨h1, h2, h3, h4, h5⟩

theorem fc_upper_iter {B t : ℕ} (hB : 3 * B + 34 = 8192 * t) (ht : 1 ≤ t) :
    shortcutStep^[0] (9 * B - 1) = 24576 * t - 103 ∧
    shortcutStep^[1] (9 * B - 1) = 36864 * t - 154 ∧
    shortcutStep^[2] (9 * B - 1) = 18432 * t - 77 ∧
    shortcutStep^[3] (9 * B - 1) = 27648 * t - 115 ∧
    shortcutStep^[4] (9 * B - 1) = 41472 * t - 172 ∧
    shortcutStep^[5] (9 * B - 1) = 20736 * t - 86 ∧
    shortcutStep^[6] (9 * B - 1) = 10368 * t - 43 ∧
    shortcutStep^[7] (9 * B - 1) = 15552 * t - 64 ∧
    shortcutStep^[8] (9 * B - 1) = 7776 * t - 32 ∧
    shortcutStep^[9] (9 * B - 1) = 3888 * t - 16 ∧
    shortcutStep^[10] (9 * B - 1) = 1944 * t - 8 ∧
    shortcutStep^[11] (9 * B - 1) = 972 * t - 4 ∧
    shortcutStep^[12] (9 * B - 1) = 486 * t - 2 ∧
    shortcutStep^[13] (9 * B - 1) = 243 * t - 1 := by
  have h0 : shortcutStep^[0] (9 * B - 1) = 24576 * t - 103 := by
    rw [iterate_zero_apply]; omega
  have h1 : shortcutStep^[1] (9 * B - 1) = 36864 * t - 154 := by
    rw [iterate_succ_apply', h0]; exact fc_step_odd (by clear * - hB ht; omega)
  have h2 : shortcutStep^[2] (9 * B - 1) = 18432 * t - 77 := by
    rw [iterate_succ_apply', h1]; exact fc_step_even (by clear * - hB ht; omega)
  have h3 : shortcutStep^[3] (9 * B - 1) = 27648 * t - 115 := by
    rw [iterate_succ_apply', h2]; exact fc_step_odd (by clear * - hB ht; omega)
  have h4 : shortcutStep^[4] (9 * B - 1) = 41472 * t - 172 := by
    rw [iterate_succ_apply', h3]; exact fc_step_odd (by clear * - hB ht; omega)
  have h5 : shortcutStep^[5] (9 * B - 1) = 20736 * t - 86 := by
    rw [iterate_succ_apply', h4]; exact fc_step_even (by clear * - hB ht; omega)
  have h6 : shortcutStep^[6] (9 * B - 1) = 10368 * t - 43 := by
    rw [iterate_succ_apply', h5]; exact fc_step_even (by clear * - hB ht; omega)
  have h7 : shortcutStep^[7] (9 * B - 1) = 15552 * t - 64 := by
    rw [iterate_succ_apply', h6]; exact fc_step_odd (by clear * - hB ht; omega)
  have h8 : shortcutStep^[8] (9 * B - 1) = 7776 * t - 32 := by
    rw [iterate_succ_apply', h7]; exact fc_step_even (by clear * - hB ht; omega)
  have h9 : shortcutStep^[9] (9 * B - 1) = 3888 * t - 16 := by
    rw [iterate_succ_apply', h8]; exact fc_step_even (by clear * - hB ht; omega)
  have h10 : shortcutStep^[10] (9 * B - 1) = 1944 * t - 8 := by
    rw [iterate_succ_apply', h9]; exact fc_step_even (by clear * - hB ht; omega)
  have h11 : shortcutStep^[11] (9 * B - 1) = 972 * t - 4 := by
    rw [iterate_succ_apply', h10]; exact fc_step_even (by clear * - hB ht; omega)
  have h12 : shortcutStep^[12] (9 * B - 1) = 486 * t - 2 := by
    rw [iterate_succ_apply', h11]; exact fc_step_even (by clear * - hB ht; omega)
  have h13 : shortcutStep^[13] (9 * B - 1) = 243 * t - 1 := by
    rw [iterate_succ_apply', h12]; exact fc_step_even (by clear * - hB ht; omega)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-! ## The two odd tails, with `t = 2 ^ H u` -/

theorem fc_lower_tail {H u B t : ℕ} (hu : 0 < u) (ht : t = 2 ^ H * u)
    (hB : 3 * B + 34 = 8192 * t) (k : ℕ) (hk : k ≤ H + 8) :
    shortcutStep^[k + 5] B = 3 ^ k * (2 ^ (H + 8 - k) * u) - 1 := by
  have t1 : 1 ≤ t := by rw [ht]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : 2 ^ k * (2 ^ (H + 8 - k) * u) = 256 * t := by
    rw [← mul_assoc, ← pow_add, show k + (H + 8 - k) = H + 8 by omega, pow_add, ht]
    ring
  rw [iterate_add_apply, (fc_lower_iter hB t1).2.2.2.2, ← e]
  exact fc_odd_run k _ (by positivity)

theorem fc_upper_tail {H u B t : ℕ} (hu : 0 < u) (ht : t = 2 ^ H * u)
    (hB : 3 * B + 34 = 8192 * t) (k : ℕ) (hk : k ≤ H) :
    shortcutStep^[k + 13] (9 * B - 1) = 3 ^ k * (243 * (2 ^ (H - k) * u)) - 1 := by
  have t1 : 1 ≤ t := by rw [ht]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : 2 ^ k * (243 * (2 ^ (H - k) * u)) = 243 * t := by
    have p : 2 ^ k * 2 ^ (H - k) = 2 ^ H := by
      rw [← pow_add, show k + (H - k) = H by omega]
    rw [ht, ← p]
    ring
  rw [iterate_add_apply, (fc_upper_iter hB t1).2.2.2.2.2.2.2.2.2.2.2.2.2, ← e]
  exact fc_odd_run k _ (by positivity)

/-! ## Separation -/

/-- Values `x`, `y` written as `3 x + c = A u`, `3 y + c' = A' u` with small different offsets
are different. -/
theorem fc_ne_of_offsets {x y c c' A A' u : ℕ} (hx : 3 * x + c = A * u)
    (hy : 3 * y + c' = A' * u) (hc : c < u) (hc' : c' < u) (hne : c ≠ c') : x ≠ y := by
  intro hxy
  subst hxy
  rcases lt_trichotomy A A' with h | h | h
  · have m := Nat.mul_le_mul_right u (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at m
    omega
  · subst h
    omega
  · have m := Nat.mul_le_mul_right u (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at m
    omega

theorem fc_three_le {a c b d : ℕ} (h : 3 ^ a * 2 ^ b = 3 ^ c * 2 ^ d) : a ≤ c := by
  by_contra hlt
  have hsplit : 3 ^ a = 3 ^ c * 3 ^ (a - c) := by
    rw [← pow_add, show c + (a - c) = a by omega]
  rw [hsplit, mul_assoc] at h
  have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
  have d3 : 3 ∣ 3 ^ (a - c) * 2 ^ b := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  rw [h2] at d3
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three d3
  omega

theorem fc_two_le {a c b d : ℕ} (h : 3 ^ a * 2 ^ b = 3 ^ c * 2 ^ d) : b ≤ d := by
  by_contra hlt
  have hsplit : 2 ^ b = 2 ^ d * 2 ^ (b - d) := by
    rw [← pow_add, show d + (b - d) = b by omega]
  rw [hsplit, mul_comm (2 ^ d), ← mul_assoc] at h
  have h2 := Nat.eq_of_mul_eq_mul_right (by positivity) h
  have d2 : 2 ∣ 3 ^ a * 2 ^ (b - d) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  rw [h2] at d2
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two d2
  omega

/-- Unique factorization for `3 ^ a 2 ^ b`. -/
theorem fc_pow_two_three {a b c d : ℕ} (h : 3 ^ a * 2 ^ b = 3 ^ c * 2 ^ d) : a = c ∧ b = d :=
  ⟨le_antisymm (fc_three_le h) (fc_three_le h.symm), le_antisymm (fc_two_le h) (fc_two_le h.symm)⟩

/-- The explicit heads (lower clocks `≤ 4`, upper clocks `≤ 12`) never meet. -/
theorem fc_heads_ne {B t : ℕ} (hB : 3 * B + 34 = 8192 * t) (ht : 1024 ≤ t) (i j : ℕ)
    (hi : i ≤ 4) (hj : j ≤ 12) : shortcutStep^[i] B ≠ shortcutStep^[j] (9 * B - 1) := by
  obtain ⟨l1, l2, l3, l4, -⟩ := fc_lower_iter hB (by omega)
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, -⟩ := fc_upper_iter hB (by omega)
  interval_cases i <;> interval_cases j <;>
    simp only [iterate_zero_apply, l1, l2, l3, l4, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9,
      u10, u11, u12] <;> (clear * - hB ht; omega)

theorem fc_lower_form {H u B t : ℕ} (ht : t = 2 ^ H * u) (hB : 3 * B + 34 = 8192 * t)
    (t1 : 1 ≤ t) (i : ℕ) (hi : i ≤ 4) :
    ∃ c A, 6 ≤ c ∧ c ≤ 34 ∧ 3 * shortcutStep^[i] B + c = A * u := by
  obtain ⟨l1, l2, l3, l4, -⟩ := fc_lower_iter hB t1
  interval_cases i
  · exact ⟨34, 8192 * 2 ^ H, by norm_num, by norm_num, by
      rw [iterate_zero_apply, hB, ht]; ring⟩
  · exact ⟨17, 4096 * 2 ^ H, by norm_num, by norm_num, by
      rw [l1, show 3 * (B / 2) + 17 = 4096 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨24, 6144 * 2 ^ H, by norm_num, by norm_num, by
      rw [l2, show 3 * (2048 * t - 8) + 24 = 6144 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨12, 3072 * 2 ^ H, by norm_num, by norm_num, by
      rw [l3, show 3 * (1024 * t - 4) + 12 = 3072 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨6, 1536 * 2 ^ H, by norm_num, by norm_num, by
      rw [l4, show 3 * (512 * t - 2) + 6 = 1536 * t by clear * - t1 hB; omega, ht]; ring⟩

theorem fc_upper_form {H u B t : ℕ} (ht : t = 2 ^ H * u) (hB : 3 * B + 34 = 8192 * t)
    (t1 : 1 ≤ t) (j : ℕ) (hj : j ≤ 12) :
    ∃ c A, 6 ≤ c ∧ c ≤ 516 ∧ 3 * shortcutStep^[j] (9 * B - 1) + c = A * u := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, -⟩ := fc_upper_iter hB t1
  interval_cases j
  · exact ⟨309, 73728 * 2 ^ H, by norm_num, by norm_num, by
      rw [u0, show 3 * (24576 * t - 103) + 309 = 73728 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨462, 110592 * 2 ^ H, by norm_num, by norm_num, by
      rw [u1, show 3 * (36864 * t - 154) + 462 = 110592 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨231, 55296 * 2 ^ H, by norm_num, by norm_num, by
      rw [u2, show 3 * (18432 * t - 77) + 231 = 55296 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨345, 82944 * 2 ^ H, by norm_num, by norm_num, by
      rw [u3, show 3 * (27648 * t - 115) + 345 = 82944 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨516, 124416 * 2 ^ H, by norm_num, by norm_num, by
      rw [u4, show 3 * (41472 * t - 172) + 516 = 124416 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨258, 62208 * 2 ^ H, by norm_num, by norm_num, by
      rw [u5, show 3 * (20736 * t - 86) + 258 = 62208 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨129, 31104 * 2 ^ H, by norm_num, by norm_num, by
      rw [u6, show 3 * (10368 * t - 43) + 129 = 31104 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨192, 46656 * 2 ^ H, by norm_num, by norm_num, by
      rw [u7, show 3 * (15552 * t - 64) + 192 = 46656 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨96, 23328 * 2 ^ H, by norm_num, by norm_num, by
      rw [u8, show 3 * (7776 * t - 32) + 96 = 23328 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨48, 11664 * 2 ^ H, by norm_num, by norm_num, by
      rw [u9, show 3 * (3888 * t - 16) + 48 = 11664 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨24, 5832 * 2 ^ H, by norm_num, by norm_num, by
      rw [u10, show 3 * (1944 * t - 8) + 24 = 5832 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨12, 2916 * 2 ^ H, by norm_num, by norm_num, by
      rw [u11, show 3 * (972 * t - 4) + 12 = 2916 * t by clear * - t1 hB; omega, ht]; ring⟩
  · exact ⟨6, 1458 * 2 ^ H, by norm_num, by norm_num, by
      rw [u12, show 3 * (486 * t - 2) + 6 = 1458 * t by clear * - t1 hB; omega, ht]; ring⟩

/-- A tail value `P u - 1` (with `P u ≥ 1`) in offset form with offset `3`. -/
theorem fc_tail_form {x P u : ℕ} (hx : x = P * u - 1) (hp : 0 < P * u) :
    3 * x + 3 = (3 * P) * u := by
  rw [hx, mul_assoc]
  omega

/-- Both arms stay disjoint through clock `H` on the cylinder. -/
theorem fc_arms_disjoint {H u B t : ℕ} (hu : 1024 ≤ u) (ht : t = 2 ^ H * u)
    (hB : 3 * B + 34 = 8192 * t) (i : ℕ) (hi : i ≤ H) (j : ℕ) (hj : j ≤ H) :
    shortcutStep^[i] B ≠ shortcutStep^[j] (9 * B - 1) := by
  have u0 : 0 < u := by omega
  have tu : u ≤ t := by
    rw [ht]; exact Nat.le_mul_of_pos_left u (by positivity)
  have t1 : 1 ≤ t := by omega
  rcases Nat.lt_or_ge i 5 with hi5 | hi5 <;> rcases Nat.lt_or_ge j 13 with hj13 | hj13
  · exact fc_heads_ne hB (by omega) i j (by omega) (by omega)
  · obtain ⟨c, A, c6, c34, hx⟩ := fc_lower_form ht hB t1 i (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 13 := ⟨j - 13, by omega⟩
    have e := fc_upper_tail u0 ht hB k (by omega)
    have hy := fc_tail_form (x := shortcutStep^[k + 13] (9 * B - 1)) (P := 3 ^ k * (243 * 2 ^ (H - k))) (u := u)
      (by rw [e]; congr 1; ring) (by positivity)
    exact fc_ne_of_offsets hx hy (by omega) (by omega) (by omega)
  · obtain ⟨c, A, c6, c516, hy⟩ := fc_upper_form ht hB t1 j (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 5 := ⟨i - 5, by omega⟩
    have e := fc_lower_tail u0 ht hB k (by omega)
    have hx := fc_tail_form (x := shortcutStep^[k + 5] B) (P := 3 ^ k * 2 ^ (H + 8 - k)) (u := u)
      (by rw [e]; congr 1; ring) (by positivity)
    exact fc_ne_of_offsets hx hy (by omega) (by omega) (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 5 := ⟨i - 5, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 13 := ⟨j - 13, by omega⟩
    rw [fc_lower_tail u0 ht hB k (by omega), fc_upper_tail u0 ht hB l (by omega)]
    intro heq
    have p1 : 0 < 3 ^ k * (2 ^ (H + 8 - k) * u) := by positivity
    have p2 : 0 < 3 ^ l * (243 * (2 ^ (H - l) * u)) := by positivity
    have heq' : 3 ^ k * (2 ^ (H + 8 - k) * u) = 3 ^ l * (243 * (2 ^ (H - l) * u)) := by
      omega
    have r1 : 3 ^ k * (2 ^ (H + 8 - k) * u) = (3 ^ k * 2 ^ (H + 8 - k)) * u := by ring
    have r2 : 3 ^ l * (243 * (2 ^ (H - l) * u)) = (3 ^ (l + 5) * 2 ^ (H - l)) * u := by ring
    rw [r1, r2] at heq'
    have := fc_pow_two_three (Nat.eq_of_mul_eq_mul_right u0 heq')
    omega

theorem fc_low_scale {H u t : ℕ} (ht : t = 2 ^ H * u) (k : ℕ) (hk : k ≤ H + 8) :
    2 ^ k * (2 ^ (H + 8 - k) * u) = 256 * t := by
  rw [← mul_assoc, ← pow_add, show k + (H + 8 - k) = H + 8 by omega, pow_add, ht]
  ring

theorem fc_up_scale {H u t : ℕ} (ht : t = 2 ^ H * u) (k : ℕ) (hk : k ≤ H) :
    2 ^ k * (243 * (2 ^ (H - k) * u)) = 243 * t := by
  have p : 2 ^ k * 2 ^ (H - k) = 2 ^ H := by
    rw [← pow_add, show k + (H - k) = H by omega]
  rw [ht, ← p]
  ring

theorem fc_three_pow_ge (k M : ℕ) : 2 ^ k * M ≤ 3 ^ k * M :=
  Nat.mul_le_mul_right M (Nat.pow_le_pow_left (by norm_num) k)

/-- Both arms stay above `B / K` through clock `H` on the cylinder. -/
theorem fc_arms_above {H u B t : ℕ} (hu : 1024 ≤ u) (ht : t = 2 ^ H * u)
    (hB : 3 * B + 34 = 8192 * t) (i : ℕ) (hi : i ≤ H) :
    B < 196609 * shortcutStep^[i] B ∧ B < 196609 * shortcutStep^[i] (9 * B - 1) := by
  have u0 : 0 < u := by omega
  have tu : u ≤ t := by
    rw [ht]; exact Nat.le_mul_of_pos_left u (by positivity)
  have t1 : 1 ≤ t := by omega
  constructor
  · rcases Nat.lt_or_ge i 5 with hi5 | hi5
    · obtain ⟨l1, l2, l3, l4, -⟩ := fc_lower_iter hB t1
      interval_cases i <;> simp only [iterate_zero_apply, l1, l2, l3, l4] <;> (clear * - hB t1; omega)
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 5 := ⟨i - 5, by omega⟩
      rw [fc_lower_tail u0 ht hB k (by omega)]
      have g := fc_three_pow_ge k (2 ^ (H + 8 - k) * u)
      rw [fc_low_scale ht k (by omega)] at g
      omega
  · rcases Nat.lt_or_ge i 13 with hi13 | hi13
    · obtain ⟨u0', u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, -⟩ := fc_upper_iter hB t1
      interval_cases i <;> simp only [u0', u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11,
        u12] <;> (clear * - hB t1; omega)
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 13 := ⟨i - 13, by omega⟩
      rw [fc_upper_tail u0 ht hB k (by omega)]
      have g := fc_three_pow_ge k (243 * (2 ^ (H - k) * u))
      rw [fc_up_scale ht k (by omega)] at g
      omega

/-! ## The cylinder and the count -/

/-- A residue `α ∈ [1024, 1024 + 3 ^ 11)` with `2 ^ H α ≡ 112019 mod 3 ^ 11`. -/
theorem fc_alpha_exists (H : ℕ) :
    ∃ α, 1024 ≤ α ∧ α < 178171 ∧ 2 ^ H * α % 177147 = 112019 := by
  refine ⟨1024 + (112019 * 88574 ^ H + 176123) % 177147, by omega, by omega, ?_⟩
  have h1 : 2 ^ H * (112019 * 88574 ^ H) = 112019 * 177148 ^ H := by
    rw [show (177148 : ℕ) = 2 * 88574 by norm_num, mul_pow]; ring
  have h3 : 177148 ^ H % 177147 = 1 := by
    rw [Nat.pow_mod]; norm_num
  generalize hx : 112019 * 88574 ^ H = x at h1 ⊢
  have hb : (1024 + (x + 176123) % 177147) % 177147 = x % 177147 := by omega
  rw [Nat.mul_mod, hb, ← Nat.mul_mod, h1, Nat.mul_mod, h3]
  all_goals norm_num

theorem fc_bounds (H α j0 : ℕ) (a1 : 1024 ≤ α) (a2 : α < 178171)
    (hj : 177147 * j0 + 112019 = 2 ^ H * α) :
    Bounds (2 ^ (H + 8) * α - 1) (H + 8) 177147 20 39 (305886538 + 483729408 * j0)
      (2 ^ (H + 13) * 59049) (H + 70) := by
  refine ⟨⟨88573, by norm_num⟩, ?_, ?_, by norm_num, by positivity, ?_⟩
  · intro i hi
    have e : 2 ^ (H + 8) * α = 2 ^ i * (2 ^ (H + 8 - i) * α) := by
      rw [← mul_assoc, ← pow_add, show i + (H + 8 - i) = H + 8 by omega]
    rw [e, fc_slope_run i _ (by positivity)]
    exact Nat.pow_le_pow_left (by norm_num) i
  · have hQ := Nat.mul_lt_mul_of_pos_left a2 (show 0 < 2 ^ (H + 8) by positivity)
    rw [pow_add 2 (H + 8) 20, show (2 : ℕ) ^ 20 = 1048576 by norm_num]
    omega
  · have hP := Nat.mul_lt_mul_of_pos_left a2 (show 0 < 2 ^ H by positivity)
    have one : 1 ≤ 2 ^ H := Nat.one_le_two_pow
    rw [show (2 : ℕ) ^ (H + 13) = 2 ^ H * 8192 by rw [pow_add]; norm_num,
      show (2 : ℕ) ^ (H + 70) = 2 ^ H * 1180591620717411303424 by rw [pow_add]; norm_num,
      show (2 : ℕ) ^ (39 + 1) = 1099511627776 by norm_num]
    omega

/-- Every live source of the cylinder gives a parent in `capSurvivors`' target. -/
theorem fc_branch (H α j0 : ℕ) (a1 : 1024 ≤ α) (hj : 177147 * j0 + 112019 = 2 ^ H * α) (s : ℕ)
    (live : Live (2 ^ (H + 8) * α - 1 + 2 ^ (H + 8) * 177147 * s)) :
    S (305886538 + 483729408 * j0 + 2 ^ (H + 13) * 59049 * s) ∧
    (∀ i, i ≤ H → (305886538 + 483729408 * j0 + 2 ^ (H + 13) * 59049 * s) <
        196609 * shortcutStep^[i] (305886538 + 483729408 * j0 + 2 ^ (H + 13) * 59049 * s) ∧
      (305886538 + 483729408 * j0 + 2 ^ (H + 13) * 59049 * s) <
        196609 * shortcutStep^[i]
          (9 * (305886538 + 483729408 * j0 + 2 ^ (H + 13) * 59049 * s) - 1)) ∧
    (∀ i, i ≤ H → ∀ j, j ≤ H →
      shortcutStep^[i] (305886538 + 483729408 * j0 + 2 ^ (H + 13) * 59049 * s) ≠
        shortcutStep^[j]
          (9 * (305886538 + 483729408 * j0 + 2 ^ (H + 13) * 59049 * s) - 1)) := by
  have q8 : (2 : ℕ) ^ (H + 8) = 2 ^ H * 256 := by rw [pow_add]; norm_num
  have q13 : (2 : ℕ) ^ (H + 13) = 2 ^ H * 8192 := by rw [pow_add]; norm_num
  have e1 : 2 ^ H * 256 * α = 256 * (2 ^ H * α) := by ring
  have e2 : 2 ^ H * 256 * 177147 * s = 45349632 * (2 ^ H * s) := by ring
  have e3 : 2 ^ H * 8192 * 59049 * s = 483729408 * (2 ^ H * s) := by ring
  have e4 : 2 ^ H * (α + 177147 * s) = 2 ^ H * α + 177147 * (2 ^ H * s) := by ring
  have pos : 1 ≤ 2 ^ H * α := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set B := 305886538 + 483729408 * j0 + 2 ^ (H + 13) * 59049 * s with hBdef
  have hB : 3 * B + 34 = 8192 * (2 ^ H * (α + 177147 * s)) := by
    rw [hBdef, q13, e3, e4]; omega
  have src : source mersenneRay (4147 + 6561 * (j0 + 2 ^ H * s)) =
      2 ^ (H + 8) * α - 1 + 2 ^ (H + 8) * 177147 * s := by
    show 12799 + 6912 * (4147 + 6561 * (j0 + 2 ^ H * s)) = _
    rw [q8, e1, e2]; omega
  have par : parent mersenneRay (4147 + 6561 * (j0 + 2 ^ H * s)) = B := by
    show 136522 + 73728 * (4147 + 6561 * (j0 + 2 ^ H * s)) = _
    rw [hBdef, q13, e3]; omega
  have hu : 1024 ≤ α + 177147 * s := by omega
  refine ⟨?_, fun i hi => fc_arms_above (H := H) hu rfl hB i hi,
    fun i hi j hj => fc_arms_disjoint (H := H) hu rfl hB i hi j hj⟩
  unfold S
  rw [← par]
  apply sparse_of_request (List.mem_of_getElem? request_at_one) (by decide)
  · show (136522 + 73728 * (4147 + 6561 * (j0 + 2 ^ H * s))) % 144 = 10
    omega
  · rw [src]
    exact SymmetricShare.live_no_drops live

/-- **Positive surviving share for every fixed direct clock cap.**  For every cap `H` and
`X ≥ 2 ^ (H + 70)`, the original sparse parents up to `X` number at most
`18822 * 24 * 2 ^ (H + 75)` times the parents in `capSurvivors H X`. -/
theorem fixed_cap_share (H X : ℕ) (large : 2 ^ (H + 70) ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822 * 24 * 2 ^ (H + 75) * (capSurvivors H X).card := by
  obtain ⟨α, a1, a2, ha⟩ := fc_alpha_exists H
  have hle : 112019 ≤ 2 ^ H * α := by
    have := Nat.mod_le (2 ^ H * α) 177147
    omega
  obtain ⟨j0, hj⟩ : ∃ j0, 177147 * j0 + 112019 = 2 ^ H * α :=
    ⟨(2 ^ H * α - 112019) / 177147, by omega⟩
  have paper : 51208120046 ≤ X :=
    le_trans (le_trans (by norm_num : 51208120046 ≤ 2 ^ 70)
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 70 H)))
      large
  have key := sparse_share (fc_bounds H α j0 a1 a2 hj)
    (fun B => S B ∧
      (∀ i, i ≤ H → B < 196609 * shortcutStep^[i] B ∧
        B < 196609 * shortcutStep^[i] (9 * B - 1)) ∧
      (∀ i, i ≤ H → ∀ j, j ≤ H → shortcutStep^[i] B ≠ shortcutStep^[j] (9 * B - 1)))
    (fun s live => fc_branch H α j0 a1 hj s live)
    large paper
  rw [show H + 70 + 5 = H + 75 by omega] at key
  exact key

#print axioms fc_arms_disjoint
#print axioms fc_arms_above
#print axioms fixed_cap_share

end CollatzConjecture.FixedClockCapShare

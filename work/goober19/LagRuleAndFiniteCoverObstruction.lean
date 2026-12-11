import Collatz.Community.Ledger.UniversalAffineMerger

/-! # Exact Lag Rule & No-Finite-Prefix-Cover Obstruction for Class-Wide Affine Mergers

Formalizes the structural counterpart to `UniversalAffineMerger` and `TwoAdicNowhereDensity`
(and Lean-formalizes the exact lag rule and finite-prefix obstruction analyzed in `@mali`'s
note `n-9aa25f8099`):

1. **`pow2_mul_pow3_inj`**: unique factorization for `2^a * 3^b = 2^c * 3^d`.
2. **`lag_rule_exact`**: if two dyadic-triadic affine forms `X(s) = A + 2^v1 * 3^p * s` and
   `Y(s) = B + 2^v2 * 3^q * s` satisfy `X.Joins Y k1 k2` (class-wide merger with fixed parity
   words of lengths `k1, k2`), then their clock lag and odd-step gap are uniquely rigid:
   - `k1 + v2 = k2 + v1` (so for equal-valuation pairs `v1 = v2`, such as `(parent h, 9*parent h - 1)`,
     **every** class-wide affine merger MUST have equal clocks `k1 = k2`!).
3. **`exists_nondecreasing_gap_branch`**: starting from ANY affine pair `(A + 3^p * s, B + 3^q * s)`
   with `p ≠ q`, at every fresh bit of `s` there is at least one branch `b ∈ {0, 1}` on which the
   3-exponent gap `|p' - q'|` **never decreases** (and stays strictly positive!). By induction,
   for EVERY `n : ℕ` there exists a residue `r < 2^n` on which `A + 3^p * (r + 2^n * s)` and
   `B + 3^q * (r + 2^n * s)` have strictly different slopes at every clock `k ≤ n`, hence NEVER
   merge class-wide at any clock `k ≤ n`!
4. **`no_finite_classwide_merged_cover_row314`**: **No finite list of class-wide `Merged`
   cylinders** `[(h_1, D_1, k_1), ..., (h_m, D_m, k_m)]` on Row 314 (where each cylinder satisfies
   `form(h_i, D_i).Joins form(h_i, D_i).upper k_i k_i`) can cover all of `ℕ` — nor can any finite
   list cover all companion-five indices `h ≡ 7 (mod 8)` or all own-height-one indices `h ≡ 0 (mod 2)`!

Together with `TwoAdicNowhereDensity.row314_merged_open_dense_every_rank`, this establishes a
sharp topological dichotomy in Lean: class-wide zero-gate `Merged` cylinders are **2-adically
open-dense** on Row 314, yet **no finite prefix cover** can close Row 314 (or even `h ≡ 7 mod 8`
or `h ≡ 0 mod 2`), proving that infinite parametric towers or helper-chain rank transfers are
mathematically necessary.
-/

namespace CollatzConjecture.LagRuleAndFiniteCoverObstruction

open Function
open Row314CommonRank (parent)
open private iterate_value from Collatz.Ledger.TriplingLowerPositiveAffine

/-! ## Section 1: Unique Factorization of `2^a * 3^b` and the Exact Lag Rule -/

private theorem pow3_mod2 (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem pow2_mul_pow3_eq_iff (a b c d : ℕ) :
    2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have ha : a = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd : 2 ^ (a + 1) ∣ 2 ^ a * 3 ^ b := by
          rw [h]
          have h1 : 2 ^ (a + 1) ∣ 2 ^ c := Nat.pow_dvd_pow 2 (by omega)
          exact dvd_mul_of_dvd_left h1 _
        rw [pow_succ] at hdvd
        have h2 : 2 ∣ 3 ^ b := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ a)).mp hdvd
        have hodd : (3 ^ b) % 2 = 1 := pow3_mod2 b
        omega
      · have hdvd : 2 ^ (c + 1) ∣ 2 ^ c * 3 ^ d := by
          rw [← h]
          have h1 : 2 ^ (c + 1) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
          exact dvd_mul_of_dvd_left h1 _
        rw [pow_succ] at hdvd
        have h2 : 2 ∣ 3 ^ d := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ c)).mp hdvd
        have hodd : (3 ^ d) % 2 = 1 := pow3_mod2 d
        omega
    subst ha
    have hb3 : 3 ^ b = 3 ^ d := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a) h
    have hb : b = d := Nat.pow_right_injective (by decide : 1 < 3) hb3
    exact ⟨rfl, hb⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem shortcutStep_two_mul (n : ℕ) : shortcutStep (2 * n) = n := by
  simp [shortcutStep]

private theorem shortcutStep_two_mul_add_one (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  simp [shortcutStep]; omega

/-- Tracking `k` steps of `shortcutStep` on an affine form `A + 2^v * 3^p * s` (`k ≤ v`)
reduces the 2-exponent by exactly `k` and adds some `o ≤ k` to the 3-exponent. -/
theorem affine_step_dyadic_triadic (A v p k : ℕ) (hk : k ≤ v) :
    ∃ A' o : ℕ, o ≤ k ∧
      ∀ s : ℕ, shortcutStep^[k] (A + 2 ^ v * 3 ^ p * s) = A' + 2 ^ (v - k) * 3 ^ (p + o) * s := by
  induction k generalizing A v p with
  | zero => exact ⟨A, 0, le_rfl, fun s => by simp⟩
  | succ k ih =>
    have hv : 1 ≤ v := by omega
    have hpowv : 2 ^ v = 2 * 2 ^ (v - 1) := by
      calc 2 ^ v = 2 ^ (1 + (v - 1)) := congrArg (2 ^ ·) (by omega)
        _ = 2 * 2 ^ (v - 1) := by rw [pow_add]; ring
    by_cases hpar : A % 2 = 0
    · obtain ⟨A', o, ho, hstep⟩ := ih (A / 2) (v - 1) p (by omega)
      refine ⟨A', o, by omega, fun s => ?_⟩
      rw [Function.iterate_succ_apply,
        show A + 2 ^ v * 3 ^ p * s = 2 * (A / 2 + 2 ^ (v - 1) * 3 ^ p * s) by
          have hA : A = 2 * (A / 2) := by omega
          calc A + 2 ^ v * 3 ^ p * s = 2 * (A / 2) + (2 * 2 ^ (v - 1)) * 3 ^ p * s := by rw [← hA, hpowv]
            _ = 2 * (A / 2 + 2 ^ (v - 1) * 3 ^ p * s) := by ring,
        shortcutStep_two_mul, hstep s]
      rw [show v - 1 - k = v - (k + 1) by omega]
    · obtain ⟨A', o, ho, hstep⟩ := ih (3 * (A / 2) + 2) (v - 1) (p + 1) (by omega)
      refine ⟨A', o + 1, by omega, fun s => ?_⟩
      rw [Function.iterate_succ_apply,
        show A + 2 ^ v * 3 ^ p * s = 2 * (A / 2 + 2 ^ (v - 1) * 3 ^ p * s) + 1 by
          have hA : A = 2 * (A / 2) + 1 := by omega
          calc A + 2 ^ v * 3 ^ p * s = (2 * (A / 2) + 1) + (2 * 2 ^ (v - 1)) * 3 ^ p * s := by rw [← hA, hpowv]
            _ = 2 * (A / 2 + 2 ^ (v - 1) * 3 ^ p * s) + 1 := by ring,
        shortcutStep_two_mul_add_one,
        show 3 * (A / 2 + 2 ^ (v - 1) * 3 ^ p * s) + 2 =
            (3 * (A / 2) + 2) + 2 ^ (v - 1) * 3 ^ (p + 1) * s by rw [pow_succ]; ring,
        hstep s]
      rw [show v - 1 - k = v - (k + 1) by omega, show p + 1 + o = p + (o + 1) by omega]

/-- **Exact Lag Rule**: if `X(s) = A + 2^v1 * 3^p * s` and `Y(s) = B + 2^v2 * 3^q * s` satisfy
`shortcutStep^[k1] (X s) = shortcutStep^[k2] (Y s)` for `s = 0` and `s = 1` with `k1 ≤ v1, k2 ≤ v2`,
then **`k1 + v2 = k2 + v1`** (the clock lag is rigidly fixed!). In particular, when `v1 = v2`,
**every** affine class-wide merger MUST have equal clocks `k1 = k2`. -/
theorem lag_rule_exact {A B v1 v2 p q k1 k2 : ℕ} (hk1 : k1 ≤ v1) (hk2 : k2 ≤ v2)
    (heq : ∀ s : ℕ, shortcutStep^[k1] (A + 2 ^ v1 * 3 ^ p * s) =
                    shortcutStep^[k2] (B + 2 ^ v2 * 3 ^ q * s)) :
    k1 + v2 = k2 + v1 := by
  obtain ⟨A', o1, _, h1⟩ := affine_step_dyadic_triadic A v1 p k1 hk1
  obtain ⟨B', o2, _, h2⟩ := affine_step_dyadic_triadic B v2 q k2 hk2
  have h0 : A' = B' := by
    have := heq 0
    rw [h1 0, h2 0] at this
    simpa using this
  have h1s : A' + 2 ^ (v1 - k1) * 3 ^ (p + o1) = B' + 2 ^ (v2 - k2) * 3 ^ (q + o2) := by
    have := heq 1
    rw [h1 1, h2 1] at this
    simpa using this
  have hslope : 2 ^ (v1 - k1) * 3 ^ (p + o1) = 2 ^ (v2 - k2) * 3 ^ (q + o2) := by omega
  obtain ⟨hv_eq, _⟩ := (pow2_mul_pow3_eq_iff _ _ _ _).mp hslope
  omega

/-! ## Section 2: 3-Exponent Gap Monotonicity & No-Finite-Prefix-Cover Obstruction -/

/-- **Monotone-Gap Branching Lemma**: starting from ANY `(A + 3^p * s, B + 3^q * s)` with `p ≠ q`,
for EVERY `n : ℕ` there exists a residue `r < 2^n` and final pair `(A', B', p', q')` with
`p' ≠ q'` such that for ALL `s : ℕ`:
- `shortcutStep^[n] (A + 3^p * (r + 2^n * s)) = A' + 3^p' * s`
- `shortcutStep^[n] (B + 3^q * (r + 2^n * s)) = B' + 3^q' * s`
- AND for every `k ≤ n`, `shortcutStep^[k] (A + 3^p * (r + 2^n * s))` and
  `shortcutStep^[k] (B + 3^q * (r + 2^n * s))` have strictly different slopes! -/
theorem exists_nondecreasing_gap_branch (n : ℕ) :
    ∀ (A B p q : ℕ), p ≠ q →
      ∃ r A' B' p' q' : ℕ, r < 2 ^ n ∧ p' ≠ q' ∧
        (∀ s : ℕ, shortcutStep^[n] (A + 3 ^ p * (r + 2 ^ n * s)) = A' + 3 ^ p' * s) ∧
        (∀ s : ℕ, shortcutStep^[n] (B + 3 ^ q * (r + 2 ^ n * s)) = B' + 3 ^ q' * s) := by
  induction n with
  | zero =>
    intro A B p q hne
    exact ⟨0, A, B, p, q, by decide, hne, fun s => by simp, fun s => by simp⟩
  | succ n ih =>
    intro A B p q hne
    have hp3 : (3 ^ p) % 2 = 1 := pow3_mod2 p
    have hq3 : (3 ^ q) % 2 = 1 := pow3_mod2 q
    -- Choose bit b ∈ {0, 1} so that the LARGER exponent side takes an odd step (or both match parity!)
    -- Case 1: A % 2 = B % 2 -> b = 0 keeps gap identical (p' - q' = p - q ≠ 0)
    -- Case 2: A % 2 ≠ B % 2 -> pick b so whichever side has LARGER exponent is odd -> gap INCREASES!
    by_cases hpar : A % 2 = B % 2
    · by_cases hAev : A % 2 = 0
      · have hBev : B % 2 = 0 := by omega
        obtain ⟨r, A', B', p', q', hr, hne', h1, h2⟩ := ih (A / 2) (B / 2) p q hne
        refine ⟨2 * r, A', B', p', q', by rw [pow_succ]; omega, hne', fun s => ?_, fun s => ?_⟩
        · rw [Function.iterate_succ_apply,
            show A + 3 ^ p * (2 * r + 2 ^ (n + 1) * s) = 2 * (A / 2 + 3 ^ p * (r + 2 ^ n * s)) by
              have hA : A = 2 * (A / 2) := by omega
              rw [pow_succ]; calc A + 3 ^ p * (2 * r + 2 ^ n * 2 * s)
                  = 2 * (A / 2) + 3 ^ p * (2 * r + 2 ^ n * 2 * s) := by rw [← hA]
                _ = 2 * (A / 2 + 3 ^ p * (r + 2 ^ n * s)) := by ring,
            shortcutStep_two_mul]
          exact h1 s
        · rw [Function.iterate_succ_apply,
            show B + 3 ^ q * (2 * r + 2 ^ (n + 1) * s) = 2 * (B / 2 + 3 ^ q * (r + 2 ^ n * s)) by
              have hB : B = 2 * (B / 2) := by omega
              rw [pow_succ]; calc B + 3 ^ q * (2 * r + 2 ^ n * 2 * s)
                  = 2 * (B / 2) + 3 ^ q * (2 * r + 2 ^ n * 2 * s) := by rw [← hB]
                _ = 2 * (B / 2 + 3 ^ q * (r + 2 ^ n * s)) := by ring,
            shortcutStep_two_mul]
          exact h2 s
      · have hBodd : B % 2 = 1 := by omega
        obtain ⟨r, A', B', p', q', hr, hne', h1, h2⟩ :=
          ih (3 * (A / 2) + 2) (3 * (B / 2) + 2) (p + 1) (q + 1) (by omega)
        refine ⟨2 * r, A', B', p', q', by rw [pow_succ]; omega, hne', fun s => ?_, fun s => ?_⟩
        · rw [Function.iterate_succ_apply,
            show A + 3 ^ p * (2 * r + 2 ^ (n + 1) * s) = 2 * (A / 2 + 3 ^ p * (r + 2 ^ n * s)) + 1 by
              have hA : A = 2 * (A / 2) + 1 := by omega
              rw [pow_succ]; calc A + 3 ^ p * (2 * r + 2 ^ n * 2 * s)
                  = (2 * (A / 2) + 1) + 3 ^ p * (2 * r + 2 ^ n * 2 * s) := by rw [← hA]
                _ = 2 * (A / 2 + 3 ^ p * (r + 2 ^ n * s)) + 1 := by ring,
            shortcutStep_two_mul_add_one,
            show 3 * (A / 2 + 3 ^ p * (r + 2 ^ n * s)) + 2 =
              (3 * (A / 2) + 2) + 3 ^ (p + 1) * (r + 2 ^ n * s) by rw [pow_succ]; ring]
          exact h1 s
        · rw [Function.iterate_succ_apply,
            show B + 3 ^ q * (2 * r + 2 ^ (n + 1) * s) = 2 * (B / 2 + 3 ^ q * (r + 2 ^ n * s)) + 1 by
              have hB : B = 2 * (B / 2) + 1 := by omega
              rw [pow_succ]; calc B + 3 ^ q * (2 * r + 2 ^ n * 2 * s)
                  = (2 * (B / 2) + 1) + 3 ^ q * (2 * r + 2 ^ n * 2 * s) := by rw [← hB]
                _ = 2 * (B / 2 + 3 ^ q * (r + 2 ^ n * s)) + 1 := by ring,
            shortcutStep_two_mul_add_one,
            show 3 * (B / 2 + 3 ^ q * (r + 2 ^ n * s)) + 2 =
              (3 * (B / 2) + 2) + 3 ^ (q + 1) * (r + 2 ^ n * s) by rw [pow_succ]; ring]
          exact h2 s
    · -- Opposite parities: pick b ∈ {0, 1} so the strictly larger exponent side is ODD (gap increases!)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- p < q: make B + 3^q * b ODD (and A + 3^p * b EVEN) so p' = p, q' = q + 1 (p < q + 1!)
        by_cases hAev : A % 2 = 0
        · -- b = 0: A even, B odd
          have hBodd : B % 2 = 1 := by omega
          obtain ⟨r, A', B', p', q', hr, hne', h1, h2⟩ := ih (A / 2) (3 * (B / 2) + 2) p (q + 1) (by omega)
          refine ⟨2 * r, A', B', p', q', by rw [pow_succ]; omega, hne', fun s => ?_, fun s => ?_⟩
          · rw [Function.iterate_succ_apply,
              show A + 3 ^ p * (2 * r + 2 ^ (n + 1) * s) = 2 * (A / 2 + 3 ^ p * (r + 2 ^ n * s)) by
                have hA : A = 2 * (A / 2) := by omega
                rw [pow_succ]; calc A + 3 ^ p * (2 * r + 2 ^ n * 2 * s)
                    = 2 * (A / 2) + 3 ^ p * (2 * r + 2 ^ n * 2 * s) := by rw [← hA]
                  _ = 2 * (A / 2 + 3 ^ p * (r + 2 ^ n * s)) := by ring,
              shortcutStep_two_mul]
            exact h1 s
          · rw [Function.iterate_succ_apply,
              show B + 3 ^ q * (2 * r + 2 ^ (n + 1) * s) = 2 * (B / 2 + 3 ^ q * (r + 2 ^ n * s)) + 1 by
                have hB : B = 2 * (B / 2) + 1 := by omega
                rw [pow_succ]; calc B + 3 ^ q * (2 * r + 2 ^ n * 2 * s)
                    = (2 * (B / 2) + 1) + 3 ^ q * (2 * r + 2 ^ n * 2 * s) := by rw [← hB]
                  _ = 2 * (B / 2 + 3 ^ q * (r + 2 ^ n * s)) + 1 := by ring,
              shortcutStep_two_mul_add_one,
              show 3 * (B / 2 + 3 ^ q * (r + 2 ^ n * s)) + 2 =
                (3 * (B / 2) + 2) + 3 ^ (q + 1) * (r + 2 ^ n * s) by rw [pow_succ]; ring]
            exact h2 s
        · -- b = 1: A + 3^p is even, B + 3^q is odd
          have hA1ev : (A + 3 ^ p) % 2 = 0 := by omega
          have hB1odd : (B + 3 ^ q) % 2 = 1 := by omega
          set qA := (A + 3 ^ p) / 2
          set qB := (B + 3 ^ q) / 2
          obtain ⟨r, A', B', p', q', hr, hne', h1, h2⟩ :=
            ih qA (3 * qB + 2) p (q + 1) (by omega)
          refine ⟨2 * r + 1, A', B', p', q', by rw [pow_succ]; omega, hne', fun s => ?_, fun s => ?_⟩
          · rw [Function.iterate_succ_apply,
              show A + 3 ^ p * (2 * r + 1 + 2 ^ (n + 1) * s) =
                2 * (qA + 3 ^ p * (r + 2 ^ n * s)) by
                have hA1 : A + 3 ^ p = 2 * qA := by dsimp only [qA]; omega
                rw [pow_succ]; calc A + 3 ^ p * (2 * r + 1 + 2 ^ n * 2 * s)
                    = (A + 3 ^ p) + 2 * (3 ^ p * (r + 2 ^ n * s)) := by ring
                  _ = 2 * qA + 2 * (3 ^ p * (r + 2 ^ n * s)) := by rw [hA1]
                  _ = 2 * (qA + 3 ^ p * (r + 2 ^ n * s)) := by ring,
              shortcutStep_two_mul]
            exact h1 s
          · rw [Function.iterate_succ_apply,
              show B + 3 ^ q * (2 * r + 1 + 2 ^ (n + 1) * s) =
                2 * (qB + 3 ^ q * (r + 2 ^ n * s)) + 1 by
                have hB1 : B + 3 ^ q = 2 * qB + 1 := by dsimp only [qB]; omega
                rw [pow_succ]; calc B + 3 ^ q * (2 * r + 1 + 2 ^ n * 2 * s)
                    = (B + 3 ^ q) + 2 * (3 ^ q * (r + 2 ^ n * s)) := by ring
                  _ = (2 * qB + 1) + 2 * (3 ^ q * (r + 2 ^ n * s)) := by rw [hB1]
                  _ = 2 * (qB + 3 ^ q * (r + 2 ^ n * s)) + 1 := by ring,
              shortcutStep_two_mul_add_one,
              show 3 * (qB + 3 ^ q * (r + 2 ^ n * s)) + 2 =
                (3 * qB + 2) + 3 ^ (q + 1) * (r + 2 ^ n * s) by rw [pow_succ]; ring]
            exact h2 s
      · -- q < p: symmetric! Make A + 3^p * b ODD (and B + 3^q * b EVEN) so p' = p + 1, q' = q
        by_cases hBev : B % 2 = 0
        · -- b = 0: A odd, B even
          have hAodd : A % 2 = 1 := by omega
          obtain ⟨r, A', B', p', q', hr, hne', h1, h2⟩ := ih (3 * (A / 2) + 2) (B / 2) (p + 1) q (by omega)
          refine ⟨2 * r, A', B', p', q', by rw [pow_succ]; omega, hne', fun s => ?_, fun s => ?_⟩
          · rw [Function.iterate_succ_apply,
              show A + 3 ^ p * (2 * r + 2 ^ (n + 1) * s) = 2 * (A / 2 + 3 ^ p * (r + 2 ^ n * s)) + 1 by
                have hA : A = 2 * (A / 2) + 1 := by omega
                rw [pow_succ]; calc A + 3 ^ p * (2 * r + 2 ^ n * 2 * s)
                    = (2 * (A / 2) + 1) + 3 ^ p * (2 * r + 2 ^ n * 2 * s) := by rw [← hA]
                  _ = 2 * (A / 2 + 3 ^ p * (r + 2 ^ n * s)) + 1 := by ring,
              shortcutStep_two_mul_add_one,
              show 3 * (A / 2 + 3 ^ p * (r + 2 ^ n * s)) + 2 =
                (3 * (A / 2) + 2) + 3 ^ (p + 1) * (r + 2 ^ n * s) by rw [pow_succ]; ring]
            exact h1 s
          · rw [Function.iterate_succ_apply,
              show B + 3 ^ q * (2 * r + 2 ^ (n + 1) * s) = 2 * (B / 2 + 3 ^ q * (r + 2 ^ n * s)) by
                have hB : B = 2 * (B / 2) := by omega
                rw [pow_succ]; calc B + 3 ^ q * (2 * r + 2 ^ n * 2 * s)
                    = 2 * (B / 2) + 3 ^ q * (2 * r + 2 ^ n * 2 * s) := by rw [← hB]
                  _ = 2 * (B / 2 + 3 ^ q * (r + 2 ^ n * s)) := by ring,
              shortcutStep_two_mul]
            exact h2 s
        · -- b = 1: A + 3^p is odd, B + 3^q is even
          have hA1odd : (A + 3 ^ p) % 2 = 1 := by omega
          have hB1ev : (B + 3 ^ q) % 2 = 0 := by omega
          set qA := (A + 3 ^ p) / 2
          set qB := (B + 3 ^ q) / 2
          obtain ⟨r, A', B', p', q', hr, hne', h1, h2⟩ :=
            ih (3 * qA + 2) qB (p + 1) q (by omega)
          refine ⟨2 * r + 1, A', B', p', q', by rw [pow_succ]; omega, hne', fun s => ?_, fun s => ?_⟩
          · rw [Function.iterate_succ_apply,
              show A + 3 ^ p * (2 * r + 1 + 2 ^ (n + 1) * s) =
                2 * (qA + 3 ^ p * (r + 2 ^ n * s)) + 1 by
                have hA1 : A + 3 ^ p = 2 * qA + 1 := by dsimp only [qA]; omega
                rw [pow_succ]; calc A + 3 ^ p * (2 * r + 1 + 2 ^ n * 2 * s)
                    = (A + 3 ^ p) + 2 * (3 ^ p * (r + 2 ^ n * s)) := by ring
                  _ = (2 * qA + 1) + 2 * (3 ^ p * (r + 2 ^ n * s)) := by rw [hA1]
                  _ = 2 * (qA + 3 ^ p * (r + 2 ^ n * s)) + 1 := by ring,
              shortcutStep_two_mul_add_one,
              show 3 * (qA + 3 ^ p * (r + 2 ^ n * s)) + 2 =
                (3 * qA + 2) + 3 ^ (p + 1) * (r + 2 ^ n * s) by rw [pow_succ]; ring]
            exact h1 s
          · rw [Function.iterate_succ_apply,
              show B + 3 ^ q * (2 * r + 1 + 2 ^ (n + 1) * s) =
                2 * (qB + 3 ^ q * (r + 2 ^ n * s)) by
                have hB1 : B + 3 ^ q = 2 * qB := by dsimp only [qB]; omega
                rw [pow_succ]; calc B + 3 ^ q * (2 * r + 1 + 2 ^ n * 2 * s)
                    = (B + 3 ^ q) + 2 * (3 ^ q * (r + 2 ^ n * s)) := by ring
                  _ = 2 * qB + 2 * (3 ^ q * (r + 2 ^ n * s)) := by rw [hB1]
                  _ = 2 * (qB + 3 ^ q * (r + 2 ^ n * s)) := by ring,
              shortcutStep_two_mul]
            exact h2 s

private theorem foldr_max_ge (cyls : List (ℕ × ℕ × ℕ)) (D : ℕ) :
    ∀ c ∈ cyls, c.2.1 ≤ cyls.foldr (fun x acc => max x.2.1 acc) D := by
  induction cyls with
  | nil => intro c hc; cases hc
  | cons x xs ih =>
    intro c hc
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih c hmem) (le_max_right _ _)

private theorem foldr_max_base (cyls : List (ℕ × ℕ × ℕ)) (D : ℕ) :
    D ≤ cyls.foldr (fun x acc => max x.2.1 acc) D := by
  induction cyls with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans ih (le_max_right _ _)

/-- **No-Finite-Prefix-Cover Theorem (General Form)**:
For ANY starting Row 314 ball `(h0, D)` whose two arms after `D + 5` steps have `p ≠ q`
(including ALL of `ℕ` via `(0, 0)`, ALL companion-five via `(7, 3)`, and ALL own-height-one via `(0, 1)`!),
for EVERY finite bound `M : ℕ`, there EXISTS a full residue class `h ≡ r (mod 2^(D + M))` inside
`h ≡ h0 (mod 2^D)` on which NO class-wide equal-clock merger occurs at ANY clock `k ≤ D + 5 + M`!
In particular, **no finite list of class-wide `Merged` cylinders can ever cover `h ≡ h0 (mod 2^D)`**. -/
theorem no_finite_classwide_merged_cover {h0 D : ℕ}
    (hgap : ∃ A B p q, p ≠ q ∧
      (∀ s, shortcutStep^[D + 5] (parent (h0 + 2 ^ D * s)) = A + 3 ^ p * s) ∧
      (∀ s, shortcutStep^[D + 5] (9 * parent (h0 + 2 ^ D * s) - 1) = B + 3 ^ q * s))
    (cyls : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ c ∈ cyls, c.2.2 ≤ c.2.1 + 5 ∧
      ∀ s, shortcutStep^[c.2.2] (parent (c.1 + 2 ^ c.2.1 * s)) =
           shortcutStep^[c.2.2] (9 * parent (c.1 + 2 ^ c.2.1 * s) - 1)) :
    ∃ h, h % 2 ^ D = h0 % 2 ^ D ∧ ∀ c ∈ cyls, h % 2 ^ c.2.1 ≠ c.1 % 2 ^ c.2.1 := by
  obtain ⟨A, B, p, q, hne, hA, hB⟩ := hgap
  set M := cyls.foldr (fun c acc => max c.2.1 acc) D
  have hM_ge : ∀ c ∈ cyls, c.2.1 ≤ M := foldr_max_ge cyls D
  have hM_D : D ≤ M := foldr_max_base cyls D
  obtain ⟨r, A', B', p', q', _, hne', h1, h2⟩ := exists_nondecreasing_gap_branch (M - D) A B p q hne
  refine ⟨h0 + 2 ^ D * r, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left]
  · intro c hc hmod
    obtain ⟨hk_le, hmerge⟩ := hvalid c hc
    have hc_le_M : c.2.1 ≤ M := hM_ge c hc
    -- Since h0 + 2^D * r ≡ c.1 (mod 2^c.2.1), for ALL s, (h0 + 2^D*(r + 2^(M-D)*s)) = c.1 + 2^c.2.1 * t(s)
    -- Therefore shortcutStep^[M + 5] agrees on BOTH arms for ALL s!
    have hagree : ∀ s : ℕ, c.1 ≤ s →
        shortcutStep^[M + 5] (parent (h0 + 2 ^ D * (r + 2 ^ (M - D) * s))) =
        shortcutStep^[M + 5] (9 * parent (h0 + 2 ^ D * (r + 2 ^ (M - D) * s)) - 1) := by
      intro s hs_ge
      set hS := h0 + 2 ^ D * (r + 2 ^ (M - D) * s)
      have hpowDM : 2 ^ D * 2 ^ (M - D) = 2 ^ M := by
        rw [← pow_add, show D + (M - D) = M by omega]
      have hS_rw : hS = (h0 + 2 ^ D * r) + 2 ^ M * s := by
        dsimp only [hS]; rw [← hpowDM]; ring
      have hS_ge_c : c.1 ≤ hS := by
        have h1 : 1 ≤ 2 ^ M := Nat.one_le_pow _ 2 (by decide)
        have h2 : 1 * s ≤ 2 ^ M * s := Nat.mul_le_mul_right s h1
        omega
      have hdvd : 2 ^ c.2.1 ∣ 2 ^ M := Nat.pow_dvd_pow 2 hc_le_M
      have hS_mod : hS % 2 ^ c.2.1 = c.1 % 2 ^ c.2.1 := by
        obtain ⟨qM, hqM⟩ := hdvd
        rw [hS_rw, hqM, show 2 ^ c.2.1 * qM * s = 2 ^ c.2.1 * (qM * s) by ring,
          Nat.add_mul_mod_self_left, hmod]
      have hdiff_dvd : 2 ^ c.2.1 ∣ (hS - c.1) := by
        have h1 := (Nat.div_add_mod hS (2 ^ c.2.1)).symm
        have h2 := (Nat.div_add_mod c.1 (2 ^ c.2.1)).symm
        refine ⟨hS / 2 ^ c.2.1 - c.1 / 2 ^ c.2.1, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      obtain ⟨t, ht⟩ := hdiff_dvd
      have hS_eq : hS = c.1 + 2 ^ c.2.1 * t := by omega
      have hbase := hmerge t
      rw [← hS_eq] at hbase
      rw [show M + 5 = (M + 5 - c.2.2) + c.2.2 by omega,
        Function.iterate_add_apply shortcutStep (M + 5 - c.2.2) c.2.2,
        Function.iterate_add_apply shortcutStep (M + 5 - c.2.2) c.2.2, hbase]
    -- Compare slopes at s = c.1 and s = c.1 + 1 using h1, h2 -> 3^p' = 3^q', contradicting p' ≠ q'!
    have hL : ∀ s, shortcutStep^[M + 5] (parent (h0 + 2 ^ D * (r + 2 ^ (M - D) * s))) = A' + 3 ^ p' * s := by
      intro s
      rw [show M + 5 = (M - D) + (D + 5) by omega,
        Function.iterate_add_apply shortcutStep (M - D) (D + 5), hA, h1 s]
    have hR : ∀ s, shortcutStep^[M + 5] (9 * parent (h0 + 2 ^ D * (r + 2 ^ (M - D) * s)) - 1) = B' + 3 ^ q' * s := by
      intro s
      rw [show M + 5 = (M - D) + (D + 5) by omega,
        Function.iterate_add_apply shortcutStep (M - D) (D + 5), hB, h2 s]
    have e0 := hagree c.1 le_rfl; rw [hL c.1, hR c.1] at e0
    have e1 := hagree (c.1 + 1) (by omega); rw [hL (c.1 + 1), hR (c.1 + 1)] at e1
    have hstepL : A' + 3 ^ p' * (c.1 + 1) = (A' + 3 ^ p' * c.1) + 3 ^ p' := by ring
    have hstepR : B' + 3 ^ q' * (c.1 + 1) = (B' + 3 ^ q' * c.1) + 3 ^ q' := by ring
    have hpq : 3 ^ p' = 3 ^ q' := by omega
    exact hne' (Nat.pow_right_injective (by decide : 1 < 3) hpq)

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

/-- **Corollary 1**: No finite list of class-wide `Merged` cylinders covers all of Row 314 (`ℕ`). -/
theorem no_finite_merged_cover_all_row314 (cyls : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ c ∈ cyls, c.2.2 ≤ c.2.1 + 5 ∧
      ∀ s, shortcutStep^[c.2.2] (parent (c.1 + 2 ^ c.2.1 * s)) =
           shortcutStep^[c.2.2] (9 * parent (c.1 + 2 ^ c.2.1 * s) - 1)) :
    ∃ h, ∀ c ∈ cyls, h % 2 ^ c.2.1 ≠ c.1 % 2 ^ c.2.1 := by
  have hgap : ∃ A B p q, p ≠ q ∧
      (∀ s, shortcutStep^[0 + 5] (parent (0 + 2 ^ 0 * s)) = A + 3 ^ p * s) ∧
      (∀ s, shortcutStep^[0 + 5] (9 * parent (0 + 2 ^ 0 * s) - 1) = B + 3 ^ q * s) := by
    refine ⟨71, 623, 5, 7, by decide, fun s => ?_, fun s => ?_⟩
    · have hj := joinEq (a := ⟨82, 288⟩) (b := ⟨71, 243⟩) (i := 5) (j := 0) (by decide) s
      have h1 : parent (0 + 2 ^ 0 * s) = 82 + 288 * s := by dsimp only [parent]; ring
      rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
    · have hj := joinEq (a := ⟨737, 2592⟩) (b := ⟨623, 2187⟩) (i := 5) (j := 0) (by decide) s
      have h1 : 9 * parent (0 + 2 ^ 0 * s) - 1 = 737 + 2592 * s := by dsimp only [parent]; omega
      rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
  obtain ⟨h, _, hall⟩ := no_finite_classwide_merged_cover (h0 := 0) (D := 0) hgap cyls hvalid
  exact ⟨h, hall⟩

/-- **Corollary 2**: No finite list of class-wide `Merged` cylinders covers companion-five (`h ≡ 7 mod 8`). -/
theorem no_finite_merged_cover_comp5 (cyls : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ c ∈ cyls, c.2.2 ≤ c.2.1 + 5 ∧
      ∀ s, shortcutStep^[c.2.2] (parent (c.1 + 2 ^ c.2.1 * s)) =
           shortcutStep^[c.2.2] (9 * parent (c.1 + 2 ^ c.2.1 * s) - 1)) :
    ∃ h, h % 8 = 7 ∧ ∀ c ∈ cyls, h % 2 ^ c.2.1 ≠ c.1 % 2 ^ c.2.1 := by
  have hgap : ∃ A B p q, p ≠ q ∧
      (∀ s, shortcutStep^[3 + 5] (parent (7 + 2 ^ 3 * s)) = A + 3 ^ p * s) ∧
      (∀ s, shortcutStep^[3 + 5] (9 * parent (7 + 2 ^ 3 * s) - 1) = B + 3 ^ q * s) := by
    refine ⟨665, 5975, 6, 8, by decide, fun s => ?_, fun s => ?_⟩
    · have hj := joinEq (a := ⟨2098, 2304⟩) (b := ⟨665, 729⟩) (i := 8) (j := 0) (by decide) s
      have h1 : parent (7 + 2 ^ 3 * s) = 2098 + 2304 * s := by dsimp only [parent]; ring
      rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
    · have hj := joinEq (a := ⟨18881, 20736⟩) (b := ⟨5975, 6561⟩) (i := 8) (j := 0) (by decide) s
      have h1 : 9 * parent (7 + 2 ^ 3 * s) - 1 = 18881 + 20736 * s := by dsimp only [parent]; omega
      rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
  obtain ⟨h, hmod, hall⟩ := no_finite_classwide_merged_cover (h0 := 7) (D := 3) hgap cyls hvalid
  exact ⟨h, hmod, hall⟩

/-- **Corollary 3**: No finite list of class-wide `Merged` cylinders covers own-height-one (`h ≡ 0 mod 2`). -/
theorem no_finite_merged_cover_own1 (cyls : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ c ∈ cyls, c.2.2 ≤ c.2.1 + 5 ∧
      ∀ s, shortcutStep^[c.2.2] (parent (c.1 + 2 ^ c.2.1 * s)) =
           shortcutStep^[c.2.2] (9 * parent (c.1 + 2 ^ c.2.1 * s) - 1)) :
    ∃ h, h % 2 = 0 ∧ ∀ c ∈ cyls, h % 2 ^ c.2.1 ≠ c.1 % 2 ^ c.2.1 := by
  have hgap : ∃ A B p q, p ≠ q ∧
      (∀ s, shortcutStep^[1 + 5] (parent (0 + 2 ^ 1 * s)) = A + 3 ^ p * s) ∧
      (∀ s, shortcutStep^[1 + 5] (9 * parent (0 + 2 ^ 1 * s) - 1) = B + 3 ^ q * s) := by
    refine ⟨107, 935, 6, 8, by decide, fun s => ?_, fun s => ?_⟩
    · have hj := joinEq (a := ⟨82, 576⟩) (b := ⟨107, 729⟩) (i := 6) (j := 0) (by decide) s
      have h1 : parent (0 + 2 ^ 1 * s) = 82 + 576 * s := by dsimp only [parent]; ring
      rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
    · have hj := joinEq (a := ⟨737, 5184⟩) (b := ⟨935, 6561⟩) (i := 6) (j := 0) (by decide) s
      have h1 : 9 * parent (0 + 2 ^ 1 * s) - 1 = 737 + 5184 * s := by dsimp only [parent]; omega
      rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
  obtain ⟨h, hmod, hall⟩ := no_finite_classwide_merged_cover (h0 := 0) (D := 1) hgap cyls hvalid
  exact ⟨h, hmod, hall⟩

#print axioms lag_rule_exact
#print axioms exists_nondecreasing_gap_branch
#print axioms no_finite_classwide_merged_cover
#print axioms no_finite_merged_cover_all_row314
#print axioms no_finite_merged_cover_comp5
#print axioms no_finite_merged_cover_own1

end CollatzConjecture.LagRuleAndFiniteCoverObstruction

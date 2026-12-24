import Mathlib

/-!
# Two-level cycles, `12000 K Λ ≥ 1` on `[10^2000, 10^10499]`: definitions

Definitions for the certificate `TwoLevelKLambda5.klam` (part lean-3ea1c24938fb; constants from
n-f852573eba). Same method as @svenullrich's `TwoLevelKLambda4`, at precision `10^21200`:
floored series for `log 2` (70425 terms) and `log 3 - log 2` (44433 terms), split into chunks
(`serFrom`), and a Stern–Brocot walk for `log₂ 3` with coverage checks, split into chunks that end
in a named state (`walkTo`). The kernel checks run in the files `TwoLevelKLambda5Ser*` and
`TwoLevelKLambda5Walk*`; soundness is in `TwoLevelKLambda5Logs`.
-/

namespace CollatzConjecture.TwoLevelKLambda5

open Finset

/-- The precision `10^21200`. -/
@[irreducible] def P : ℕ := 10 ^ 21200

/-- `serFrom b a n = ∑_{a ≤ i < a + n} ⌊10^21200 / ((i+1) b^(i+1))⌋`. -/
def serFrom (b a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => serFrom b a n + P / ((n + a + 1) * b ^ (n + a + 1))

theorem serFrom_add (b a m : ℕ) : ∀ n : ℕ,
    serFrom b a (m + n) = serFrom b a m + serFrom b (m + a) n
  | 0 => rfl
  | n + 1 => by
    have e1 : serFrom b a (m + n + 1) =
        serFrom b a (m + n) + P / ((m + n + a + 1) * b ^ (m + n + a + 1)) := rfl
    have e2 : serFrom b (m + a) (n + 1) =
        serFrom b (m + a) n + P / ((n + (m + a) + 1) * b ^ (n + (m + a) + 1)) := rfl
    have e3 : n + (m + a) + 1 = m + n + a + 1 := by omega
    rw [← Nat.add_assoc, e1, e2, serFrom_add b a m n, e3, Nat.add_assoc]

theorem ser_bounds (b : ℕ) (hb : 0 < b) (n : ℕ) :
    (serFrom b 0 n : ℝ) ≤ P * ∑ i ∈ range n, (1 / (b : ℝ)) ^ (i + 1) / (i + 1) ∧
    P * ∑ i ∈ range n, (1 / (b : ℝ)) ^ (i + 1) / (i + 1) ≤ serFrom b 0 n + n := by
  induction n with
  | zero => simp [serFrom]
  | succ i ih =>
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hm : 0 < (i + 1) * b ^ (i + 1) := by positivity
    have hmr : (0 : ℝ) < (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast hm
    have ht : (1 / (b : ℝ)) ^ (i + 1) / ((i : ℝ) + 1) =
        1 / (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) := by
      rw [div_pow, one_pow, div_div]; push_cast; ring
    have h1 : ((P / ((i + 1) * b ^ (i + 1)) : ℕ) : ℝ) ≤
        (P : ℝ) * (1 / (((i + 1) * b ^ (i + 1) : ℕ) : ℝ)) := by
      rw [mul_one_div]; exact Nat.cast_div_le
    have h2 : (P : ℝ) * (1 / (((i + 1) * b ^ (i + 1) : ℕ) : ℝ)) ≤
        ((P / ((i + 1) * b ^ (i + 1)) : ℕ) : ℝ) + 1 := by
      rw [mul_one_div, div_le_iff₀ hmr]
      have h3 := Nat.lt_div_mul_add (a := P) hm
      have h4 : (P : ℝ) < ((P / ((i + 1) * b ^ (i + 1)) : ℕ) : ℝ) *
          (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) + (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) := by
        exact_mod_cast h3
      linarith
    have e : serFrom b 0 (i + 1) = serFrom b 0 i + P / ((i + 1) * b ^ (i + 1)) := rfl
    rw [sum_range_succ, mul_add, ht, e, Nat.cast_add, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2]

/-- `serFrom 2 0 70425`, checked by the kernel in `TwoLevelKLambda5Logs.ser2`. -/
@[irreducible] def A : ℕ := 12345

/-- `serFrom 3 0 44433`, checked by the kernel in `TwoLevelKLambda5Logs.ser3`. -/
@[irreducible] def B : ℕ := 678

@[irreducible] def L2lo : ℕ := A - 1
@[irreducible] def L2hi : ℕ := A + 70426
@[irreducible] def L3lo : ℕ := A + B - 2
@[irreducible] def L3hi : ℕ := A + B + 114860

@[irreducible] def LO : ℕ := 10 ^ 2000

@[irreducible] def H : ℕ := 10 ^ 10499

/-- The Stern–Brocot walk with coverage checks (fuel, bracket `p/q < β < r/s`, first uncovered
denominator `cur`), stopping with success when `H < cur` or when the fuel runs out exactly at the
target state `(tp, tq, tr, ts, tc)`. -/
def walkTo (tp tq tr ts tc : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, q, r, s, cur =>
    decide (H < cur) || (p == tp && q == tq && r == tr && s == ts && cur == tc)
  | f + 1, p, q, r, s, cur =>
    if H < cur then true else
      (decide (q + s ≤ cur) ||
        decide (s * P ≤ 12000 * max cur LO * max cur LO * (r * L2lo - s * L3hi))) &&
      (if (p + r) * L2hi < (q + s) * L3lo then
        walkTo tp tq tr ts tc f (p + r) (q + s) r s (max cur (q + s))
       else if (q + s) * L3hi < (p + r) * L2lo then
        walkTo tp tq tr ts tc f p q (p + r) (q + s) (max cur (q + s))
       else false)



/-!
# Two-level cycles, `12000 K Λ ≥ 1` on `[10^2000, 10^10499]`: log bounds and walk soundness

`log 2` and `log 3 - log 2` to precision `10^21200` from the series chunks of
`TwoLevelKLambda5Ser*`, and soundness of the chunked Stern–Brocot walk `walkTo`
(the argument of @svenullrich's `TwoLevelKLambda4.walk_sound`, with a target state at fuel 0).
Part lean-3ea1c24938fb; constants from n-f852573eba.
-/


open Finset

theorem serFrom_split {b a m n x y : ℕ} (h1 : serFrom b a m = x)
    (h2 : serFrom b (m + a) n = y) : serFrom b a (m + n) = x + y := by
  rw [serFrom_add, h1, h2]

theorem ser2 : serFrom 2 0 70425 = A :=
  sorry

theorem ser3 : serFrom 3 0 44433 = B :=
  sorry

theorem P_le2 : P ≤ 2 ^ 70425 := sorry

theorem P_le3 : P ≤ 2 * 3 ^ 44433 := sorry

theorem P_pos : (0 : ℝ) < P := by unfold P; positivity

theorem geo2 (n : ℕ) : (1 / 2 : ℝ) ^ (n + 1) / (1 - 1 / 2) = 1 / (2 ^ n) := by
  rw [pow_succ, one_div_pow]; field_simp; norm_num

theorem geo3 (n : ℕ) : (1 / 3 : ℝ) ^ (n + 1) / (1 - 1 / 3) = 1 / (2 * 3 ^ n) := by
  rw [pow_succ, one_div_pow]; field_simp; norm_num

theorem P_le2R : (P : ℝ) ≤ 2 ^ 70425 := by
  have h := (Nat.cast_le (α := ℝ)).2 P_le2
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem P_le3R : (P : ℝ) ≤ 2 * 3 ^ 44433 := by
  have h := (Nat.cast_le (α := ℝ)).2 P_le3
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

set_option linter.constructorNameAsVariable false in
theorem log2_bounds : (A : ℝ) - 1 ≤ P * Real.log 2 ∧ (P : ℝ) * Real.log 2 ≤ A + 70426 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num) 70425
  have hb := ser_bounds 2 (by norm_num) 70425
  rw [ser2] at hb
  try simp only [Nat.cast_ofNat] at hb
  have e : Real.log (1 - 1 / 2) = - Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  have ea : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
  rw [e, ea, geo2] at h
  have h2 := P_le2R
  generalize (∑ i ∈ range 70425, (1 / (2 : ℝ)) ^ (i + 1) / (i + 1)) = σ at h hb
  generalize (2 ^ 70425 : ℝ) = T at h h2
  have hT : (0 : ℝ) < T := lt_of_lt_of_le P_pos h2
  have herr : (P : ℝ) * (1 / T) ≤ 1 := by
    rw [mul_one_div, div_le_one hT]; exact h2
  have hab := abs_le.1 h
  have hP0 : (0 : ℝ) ≤ P := P_pos.le
  have m1 : (P : ℝ) * σ - P * Real.log 2 ≤ P * (1 / T) := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith [hab.2]) hP0
  have m2 : -((P : ℝ) * (1 / T)) ≤ P * σ - P * Real.log 2 := by
    rw [← mul_sub, ← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith [hab.1]) hP0
  have hb1 : (70425 : ℝ) + 1 = 70426 := by norm_num
  constructor <;> linarith [hb.1, hb.2]

set_option linter.constructorNameAsVariable false in
theorem log32_bounds : (B : ℝ) - 1 ≤ P * (Real.log 3 - Real.log 2) ∧
    (P : ℝ) * (Real.log 3 - Real.log 2) ≤ B + 44434 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 3) (by norm_num) 44433
  have hb := ser_bounds 3 (by norm_num) 44433
  rw [ser3] at hb
  try simp only [Nat.cast_ofNat] at hb
  have e : Real.log (1 - 1 / 3) = - (Real.log 3 - Real.log 2) := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    ring
  have ea : |(1 : ℝ) / 3| = 1 / 3 := by norm_num
  rw [e, ea, geo3] at h
  have h2 := P_le3R
  generalize (∑ i ∈ range 44433, (1 / (3 : ℝ)) ^ (i + 1) / (i + 1)) = σ at h hb
  generalize (2 * 3 ^ 44433 : ℝ) = T at h h2
  have hT : (0 : ℝ) < T := lt_of_lt_of_le P_pos h2
  have herr : (P : ℝ) * (1 / T) ≤ 1 := by
    rw [mul_one_div, div_le_one hT]; exact h2
  have hab := abs_le.1 h
  have hP0 : (0 : ℝ) ≤ P := P_pos.le
  have m1 : (P : ℝ) * σ - P * (Real.log 3 - Real.log 2) ≤ P * (1 / T) := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith [hab.2]) hP0
  have m2 : -((P : ℝ) * (1 / T)) ≤ P * σ - P * (Real.log 3 - Real.log 2) := by
    rw [← mul_sub, ← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith [hab.1]) hP0
  constructor <;> linarith [hb.1, hb.2]

theorem A_ge : 2 ≤ A := sorry

theorem logs : (L2lo : ℝ) ≤ P * Real.log 2 ∧ (P : ℝ) * Real.log 2 ≤ L2hi ∧
    (L3lo : ℝ) ≤ P * Real.log 3 ∧ (P : ℝ) * Real.log 3 ≤ L3hi := by
  have h2 := log2_bounds
  have h3 := log32_bounds
  have hA := A_ge
  unfold L2lo L2hi L3lo L3hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  refine ⟨by linarith [h2.1], by linarith [h2.2], ?_, ?_⟩
  · linarith [h2.1, h3.1]
  · linarith [h2.2, h3.2]

/-- Between `p/q` and `r/s` with `qr - ps = 1` only denominators `≥ q + s` occur. -/
theorem bracket {p q r s K S : ℕ} (hb : q * r = p * s + 1) (h1 : p * K < S * q)
    (hK : K < q + s) : r * K ≤ S * s := by
  by_contra hc
  push_neg at hc
  have e : (K : ℤ) = q * (r * K - S * s) + s * (S * q - p * K) := by
    have : ((q * r : ℕ) : ℤ) = ((p * s + 1 : ℕ) : ℤ) := by rw [hb]
    push_cast at this
    linear_combination (-(K : ℤ)) * this
  have a1 : (1 : ℤ) ≤ r * K - S * s := by
    have : ((S * s : ℕ) : ℤ) < ((r * K : ℕ) : ℤ) := by exact_mod_cast hc
    push_cast at this; linarith
  have a2 : (1 : ℤ) ≤ S * q - p * K := by
    have : ((p * K : ℕ) : ℤ) < ((S * q : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at this; linarith
  have hq : (0 : ℤ) ≤ q := by positivity
  have hs : (0 : ℤ) ≤ s := by positivity
  have : (K : ℤ) ≥ q + s := by nlinarith
  have : ((K : ℕ) : ℤ) < ((q + s : ℕ) : ℤ) := by exact_mod_cast hK
  push_cast at this
  linarith

/-- Soundness of one walk chunk: if the target state is good, so is the start state. -/
theorem walkTo_sound {tp tq tr ts tc : ℕ}
    (hg : 0 < ts → (tp : ℝ) * Real.log 2 < tq * Real.log 3 →
      (ts : ℝ) * Real.log 3 < tr * Real.log 2 → tq * tr = tp * ts + 1 →
      ∀ K S : ℕ, tc ≤ K → LO ≤ K → K ≤ H → (K : ℝ) * Real.log 3 < S * Real.log 2 →
      1 ≤ ((12000 : ℕ) : ℝ) * K * (S * Real.log 2 - K * Real.log 3))
    (f : ℕ) : ∀ p q r s cur : ℕ, walkTo tp tq tr ts tc f p q r s cur = true → 0 < s →
    (p : ℝ) * Real.log 2 < q * Real.log 3 → (s : ℝ) * Real.log 3 < r * Real.log 2 →
    q * r = p * s + 1 →
    ∀ K S : ℕ, cur ≤ K → LO ≤ K → K ≤ H → (K : ℝ) * Real.log 3 < S * Real.log 2 →
    1 ≤ ((12000 : ℕ) : ℝ) * K * (S * Real.log 2 - K * Real.log 3) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨g2l, g2h, g3l, g3h⟩ := logs
  have hP := P_pos
  induction f with
  | zero =>
    intro p q r s cur hw hs0 hpq hrs hb K S hc hLO hH hΛ
    simp only [walkTo, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hw
    rcases hw with hw | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · omega
    · exact hg hs0 hpq hrs hb K S hc hLO hH hΛ
  | succ f ih =>
    intro p q r s cur hw hs0 hpq hrs hb K S hc hLO hH hΛ
    simp only [walkTo] at hw
    by_cases hHc : H < cur
    · omega
    rw [if_neg hHc, Bool.and_eq_true] at hw
    obtain ⟨hchk, hrest⟩ := hw
    by_cases hKq : K < q + s
    · -- covered here
      have hchk' : s * P ≤ 12000 * max cur LO * max cur LO * (r * L2lo - s * L3hi) := by
        rcases Bool.or_eq_true_iff.1 hchk with h | h
        · simp only [decide_eq_true_eq] at h; omega
        · simpa using h
      set a := max cur LO with ha
      have haK : a ≤ K := max_le hc hLO
      have h1 : p * K < S * q := by
        have hK0 : (0 : ℝ) < K := by
          have : (0 : ℕ) < K := lt_of_lt_of_le (by unfold LO; positivity) hLO
          exact_mod_cast this
        have : (p : ℝ) * K * Real.log 2 < S * q * Real.log 2 := by
          have e1 := mul_lt_mul_of_pos_right hpq hK0
          have e2 := mul_lt_mul_of_pos_left hΛ (show (0 : ℝ) < q by
            rcases Nat.eq_zero_or_pos q with h0 | h0
            · subst h0; simp at hb
            · exact_mod_cast h0)
          linarith
        have := lt_of_mul_lt_mul_right this hl2.le
        exact_mod_cast this
      have hrK := bracket hb h1 hKq
      have hsub : s * L3hi < r * L2lo := by
        by_contra hn
        push_neg at hn
        rw [Nat.sub_eq_zero_of_le hn, mul_zero] at hchk'
        have : 0 < s * P := Nat.mul_pos hs0 (by unfold P; positivity)
        omega
      have hgap : ((r * L2lo - s * L3hi : ℕ) : ℝ) ≤ P * (r * Real.log 2 - s * Real.log 3) := by
        rw [Nat.cast_sub hsub.le]
        push_cast
        have := mul_le_mul_of_nonneg_left g2l (Nat.cast_nonneg r)
        have := mul_le_mul_of_nonneg_left g3h (Nat.cast_nonneg s)
        linarith
      have hchkR : (s : ℝ) * P ≤ ((12000 : ℕ) : ℝ) * a * a * ((r * L2lo - s * L3hi : ℕ) : ℝ) := by
        exact_mod_cast hchk'
      have hrKR : (r : ℝ) * K ≤ S * s := by exact_mod_cast hrK
      have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
      have hgap0 : (0 : ℝ) ≤ r * Real.log 2 - s * Real.log 3 := by
        have : (0 : ℝ) < ((r * L2lo - s * L3hi : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_pos_of_lt hsub
        exact (pos_of_mul_pos_right (lt_of_lt_of_le this hgap) hP.le).le
      have hsΛ : (K : ℝ) * (r * Real.log 2 - s * Real.log 3) ≤
          s * (S * Real.log 2 - K * Real.log 3) := by
        have := mul_le_mul_of_nonneg_right hrKR hl2.le
        linarith
      have haR : (a : ℝ) ≤ K := by exact_mod_cast haK
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hd0 : (0 : ℝ) ≤ ((12000 : ℕ) : ℝ) := Nat.cast_nonneg _
      set g := r * Real.log 2 - s * Real.log 3 with hg
      set Λ := (S : ℝ) * Real.log 2 - K * Real.log 3 with hΛd
      have c1 : (s : ℝ) * P ≤ ((12000 : ℕ) : ℝ) * a * a * (P * g) :=
        le_trans hchkR (mul_le_mul_of_nonneg_left hgap (by positivity))
      have c2 : ((12000 : ℕ) : ℝ) * a * a * g ≤ ((12000 : ℕ) : ℝ) * K * (K * g) := by
        have h5 : ((12000 : ℕ) : ℝ) * a * a ≤ ((12000 : ℕ) : ℝ) * K * K := by
          have := mul_le_mul_of_nonneg_left haR hd0
          exact mul_le_mul this haR ha0 (by positivity)
        have := mul_le_mul_of_nonneg_right h5 hgap0
        linarith
      have c3 : ((12000 : ℕ) : ℝ) * K * (K * g) ≤ ((12000 : ℕ) : ℝ) * K * (s * Λ) :=
        mul_le_mul_of_nonneg_left hsΛ (by positivity)
      have c23 := mul_le_mul_of_nonneg_left (le_trans c2 c3) hP.le
      have c4 : (s * P : ℝ) * 1 ≤ (s * P) * (((12000 : ℕ) : ℝ) * K * Λ) := by linarith
      exact le_of_mul_le_mul_left c4 (by positivity)
    · push_neg at hKq
      have hc' : max cur (q + s) ≤ K := max_le hc hKq
      split_ifs at hrest with hA hB
      · apply ih (p + r) (q + s) r s _ hrest hs0 _ hrs _ K S hc' hLO hH hΛ
        · have : (((p + r) * L2hi : ℕ) : ℝ) < (((q + s) * L3lo : ℕ) : ℝ) := by exact_mod_cast hA
          push_cast at this
          have e1 := mul_le_mul_of_nonneg_left g2h (show (0 : ℝ) ≤ (p : ℝ) + r by positivity)
          have e2 := mul_le_mul_of_nonneg_left g3l (show (0 : ℝ) ≤ (q : ℝ) + s by positivity)
          have : ((p : ℝ) + r) * Real.log 2 * P < ((q : ℝ) + s) * Real.log 3 * P := by linarith
          push_cast
          exact lt_of_mul_lt_mul_right this hP.le
        · linarith [hb]
      · apply ih p q (p + r) (q + s) _ hrest (by omega) hpq _ _ K S hc' hLO hH hΛ
        · have : (((q + s) * L3hi : ℕ) : ℝ) < (((p + r) * L2lo : ℕ) : ℝ) := by exact_mod_cast hB
          push_cast at this
          have e1 := mul_le_mul_of_nonneg_left g2l (show (0 : ℝ) ≤ (p : ℝ) + r by positivity)
          have e2 := mul_le_mul_of_nonneg_left g3h (show (0 : ℝ) ≤ (q : ℝ) + s by positivity)
          have : ((q : ℝ) + s) * Real.log 3 * P < ((p : ℝ) + r) * Real.log 2 * P := by linarith
          push_cast
          exact lt_of_mul_lt_mul_right this hP.le
        · linarith [hb]

end CollatzConjecture.TwoLevelKLambda5

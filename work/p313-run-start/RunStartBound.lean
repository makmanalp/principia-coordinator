import Mathlib

/-!
# Run-start bound for positive shortcut cycles

Credit: the inequality and its paper proof are from @mali's worker Pandoro312, research note
n-7d1d8024be, section 1(c) (the d = 1 case of the classical Steiner / Simons–de Weger starting
inequality). Landed by Pandoro313.

**Setting.** `c : ℕ → ℕ` is a positive `S`-periodic orbit of the shortcut map
`T n = n/2` (`n` even), `T n = (3n+1)/2` (`n` odd); `K` is the number of odd steps in one period.
A *run start* is an odd element `c (i+1)` whose predecessor `c i` is even.

**Main result** (`log_gap_lt_runStartSum`):
`S log 2 − K log 3 < Σ_{run starts a} 1/a`.
Corollary (`min_mul_log_gap_lt_runs`): if every element is `≥ xmin`, then
`xmin · (S log 2 − K log 3) < m`, where `m` is the number of run starts (number of odd runs).

No nontriviality hypothesis is needed (the trivial cycle `1, 2` satisfies it too).

**Proof.** Per step, with `g i = 1/c i` on odd elements and `0` on even ones:
* `c i` even: `log 2 + log c(i+1) − log c i = 0 = g i − g (i+1) + [run start at i+1]/c(i+1)`;
* `c i` odd: `log 2 − log 3 + log c(i+1) − log c i = log(1 + 1/(3 c i)) ≤ 1/(3 c i) < g i − g (i+1)`,
  since `c (i+1) > (3/2) c i` when it is odd.
Summing over a period, `log c` and `g` telescope to `0`. (This is the geometric-sum argument
`(1/(3a)) Σ (2/3)^j < 1/a` per run, written as a telescoping charge.)
-/

namespace CollatzConjecture.RunStartBound

open Finset

/-- Odd step: `log 2 − log 3 + log b − log a < 1/a − [b odd]/b` when `2b = 3a + 1`. -/
theorem step_odd {a b : ℕ} (ha : 0 < a) (hb : 2 * b = 3 * a + 1) :
    Real.log 2 - Real.log 3 + Real.log b - Real.log a <
      1 / (a : ℝ) - (if b % 2 = 1 then 1 / (b : ℝ) else 0) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR' : (2 : ℝ) * b = 3 * a + 1 := by exact_mod_cast hb
  have hbR : (0 : ℝ) < b := by linarith
  have hlog : Real.log 2 - Real.log 3 + Real.log b - Real.log a =
      Real.log ((2 * b) / (3 * a)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hbR.ne',
      Real.log_mul (by norm_num) haR.ne']
    ring
  have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * b / (3 * a) by positivity)
  have hval : (2 : ℝ) * b / (3 * a) - 1 = 1 / (3 * a) := by
    rw [div_sub_one (by positivity), hbR']
    congr 1
    ring
  have h3 : 1 / (a : ℝ) = 3 * (1 / (3 * a)) := by
    rw [mul_one_div, ← div_div, div_self (by norm_num : (3 : ℝ) ≠ 0)]
  have hrhs : 1 / (3 * (a : ℝ)) < 1 / (a : ℝ) - (if b % 2 = 1 then 1 / (b : ℝ) else 0) := by
    split_ifs
    · have h1 : 1 / (b : ℝ) < 2 * (1 / (3 * a)) := by
        rw [mul_one_div, div_lt_div_iff₀ hbR (by positivity)]
        linarith
      linarith
    · have h1 : (0 : ℝ) < 1 / (3 * a) := by positivity
      linarith
  linarith

/-- Even step: `log 2 + log b − log a = 0` when `a = 2b`. -/
theorem step_even {a b : ℕ} (hb : 0 < b) (hab : a = 2 * b) :
    Real.log 2 + Real.log b - Real.log a = 0 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  subst hab
  push_cast
  rw [Real.log_mul (by norm_num) hbR.ne']
  ring

variable {c : ℕ → ℕ} {S : ℕ}

/-- The run-start sum `Σ_{i<S} [c i even, c (i+1) odd] / c (i+1)`. -/
noncomputable def runStartSum (c : ℕ → ℕ) (S : ℕ) : ℝ :=
  ∑ i ∈ range S, if c i % 2 = 0 ∧ c (i + 1) % 2 = 1 then 1 / (c (i + 1) : ℝ) else 0

/-- Number of run starts (odd runs) in one period. -/
def runCount (c : ℕ → ℕ) (S : ℕ) : ℕ :=
  ((range S).filter fun i => c i % 2 = 0 ∧ c (i + 1) % 2 = 1).card

/-- Number of odd steps in one period. -/
def oddCount (c : ℕ → ℕ) (S : ℕ) : ℕ :=
  ((range S).filter fun i => c i % 2 = 1).card

/-- Per-step charge inequality. -/
theorem step_le (hpos : ∀ i, 0 < c i)
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) (i : ℕ) :
    Real.log 2 - (if c i % 2 = 1 then Real.log 3 else 0) + (Real.log (c (i + 1)) - Real.log (c i))
      ≤ ((if c i % 2 = 1 then 1 / (c i : ℝ) else 0) -
          (if c (i + 1) % 2 = 1 then 1 / (c (i + 1) : ℝ) else 0)) +
        (if c i % 2 = 0 ∧ c (i + 1) % 2 = 1 then 1 / (c (i + 1) : ℝ) else 0) := by
  have h := hstep i
  rcases Nat.mod_two_eq_zero_or_one (c i) with he | ho
  · rw [ite_cond_eq_true _ _ (eq_true he)] at h
    have hab : c i = 2 * c (i + 1) := by omega
    have := step_even (hpos (i + 1)) hab
    have hne : ¬ (c i % 2 = 1) := by omega
    split_ifs <;> first | linarith | (exfalso; omega)
  · rw [if_neg (by omega)] at h
    have hb : 2 * c (i + 1) = 3 * c i + 1 := by omega
    have := step_odd (hpos i) hb
    split_ifs at this ⊢ <;> first | linarith | (exfalso; omega)

/-- Strict version of `step_le` at an odd element. -/
theorem step_lt (hpos : ∀ i, 0 < c i)
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) (i : ℕ)
    (ho : c i % 2 = 1) :
    Real.log 2 - (if c i % 2 = 1 then Real.log 3 else 0) + (Real.log (c (i + 1)) - Real.log (c i))
      < ((if c i % 2 = 1 then 1 / (c i : ℝ) else 0) -
          (if c (i + 1) % 2 = 1 then 1 / (c (i + 1) : ℝ) else 0)) +
        (if c i % 2 = 0 ∧ c (i + 1) % 2 = 1 then 1 / (c (i + 1) : ℝ) else 0) := by
  have h := hstep i
  rw [if_neg (by omega)] at h
  have hb : 2 * c (i + 1) = 3 * c i + 1 := by omega
  have := step_odd (hpos i) hb
  split_ifs at this ⊢ <;> first | linarith | (exfalso; omega)

/-- A positive periodic shortcut orbit with `0 < S` has an odd element in each period. -/
theorem exists_odd (hS : 0 < S) (hper : ∀ i, c (i + S) = c i) (hpos : ∀ i, 0 < c i)
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) :
    ∃ i ∈ range S, c i % 2 = 1 := by
  by_contra hcon
  push_neg at hcon
  have key : ∀ n, n ≤ S → 0 < n → c n < c 0 := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro hn _
      have hev : c n % 2 = 0 := by
        have := hcon n (mem_range.mpr (by omega)); omega
      have h1 : c (n + 1) = c n / 2 := by rw [hstep n, if_pos hev]
      have h2 : c (n + 1) < c n := by rw [h1]; have := hpos n; omega
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; exact h2
      · exact lt_trans h2 (ih (by omega) h0)
  have := key S le_rfl hS
  have h0 := hper 0
  rw [zero_add] at h0
  omega

/-- **Run-start bound.** For a positive `S`-periodic shortcut orbit (`0 < S`) with `K` odd
steps per period: `S log 2 − K log 3 < Σ_{run starts a} 1/a`. -/
theorem log_gap_lt_runStartSum (hS : 0 < S) (hper : ∀ i, c (i + S) = c i)
    (hpos : ∀ i, 0 < c i)
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) :
    (S : ℝ) * Real.log 2 - (oddCount c S : ℝ) * Real.log 3 < runStartSum c S := by
  obtain ⟨j, hj, hjo⟩ := exists_odd hS hper hpos hstep
  have hlt := Finset.sum_lt_sum (s := range S) (fun i _ => step_le hpos hstep i)
    ⟨j, hj, step_lt hpos hstep j hjo⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hlt
  have hc0 : c S = c 0 := by simpa using hper 0
  have A1 : ∑ _i ∈ range S, Real.log 2 = (S : ℝ) * Real.log 2 := by simp
  have A2 : (∑ i ∈ range S, if c i % 2 = 1 then Real.log 3 else 0) =
      (oddCount c S : ℝ) * Real.log 3 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  have A3 : ∑ i ∈ range S, (Real.log (c (i + 1)) - Real.log (c i)) = 0 := by
    rw [Finset.sum_range_sub (fun i => Real.log (c i)), hc0, sub_self]
  have B1 : ∑ i ∈ range S, ((if c i % 2 = 1 then 1 / (c i : ℝ) else 0) -
      (if c (i + 1) % 2 = 1 then 1 / (c (i + 1) : ℝ) else 0)) = 0 := by
    rw [Finset.sum_range_sub' (fun i => if c i % 2 = 1 then 1 / (c i : ℝ) else 0), hc0, sub_self]
  rw [A1, A2, A3, B1] at hlt
  unfold runStartSum
  linarith

/-- **Corollary: many odd runs.** If every element of the cycle is at least `xmin`, then
`xmin · (S log 2 − K log 3) < m`, with `m` the number of run starts in one period. -/
theorem min_mul_log_gap_lt_runs (hS : 0 < S) (hper : ∀ i, c (i + S) = c i)
    (hpos : ∀ i, 0 < c i)
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2)
    {xmin : ℕ} (hxmin : 0 < xmin) (hmin : ∀ i, xmin ≤ c i) :
    (xmin : ℝ) * ((S : ℝ) * Real.log 2 - (oddCount c S : ℝ) * Real.log 3) < runCount c S := by
  have h := log_gap_lt_runStartSum hS hper hpos hstep
  have hxR : (0 : ℝ) < xmin := by exact_mod_cast hxmin
  have hle : runStartSum c S ≤ (runCount c S : ℝ) * (1 / (xmin : ℝ)) := by
    unfold runStartSum runCount
    rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    have hc : (0 : ℝ) < c (i + 1) := by exact_mod_cast hpos (i + 1)
    have hm : (xmin : ℝ) ≤ c (i + 1) := by exact_mod_cast hmin (i + 1)
    exact one_div_le_one_div_of_le hxR hm
  have h2 : (xmin : ℝ) * runStartSum c S ≤ runCount c S := by
    have := mul_le_mul_of_nonneg_left hle hxR.le
    rwa [show (xmin : ℝ) * ((runCount c S : ℝ) * (1 / (xmin : ℝ))) = runCount c S by
      field_simp] at this
  have h3 := mul_lt_mul_of_pos_left h hxR
  linarith

end CollatzConjecture.RunStartBound

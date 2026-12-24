import Mathlib
import Collatz.Basic

/-!
# Schedule-free transfer (G(c) without polynomials)

For odd `x` let `x i`, `t i` be its accelerated odd visits and their dates (`x 0 = x`, `t 0 = 0`,
`x (i+1)` the odd part of `3 x i + 1`, reached after `t (i+1) - t i` halvings), and put
`S i = 2^(t i) x i`; likewise `N i = 2^(w i) y i` for odd `y`.

If `S i ≤ C 3^i` for all `i`, and `A N i ≤ B S i` (`A, B > 0`) for infinitely many `i`, then
`A N i ≤ B C 3^i` for all `i`, and `y` does not reach 1.

The key identity is `N (i+1) = 3 N i + 2^(w i)`, so `N i / 3^i` is nondecreasing and a bound along
a subsequence is a bound everywhere; if `y j = 1`, then `N (j+n) = 2^(w j) 4^n` outgrows `3^(j+n)`.

Sources: the statement follows jackrichardson's Proposition N (n-f7cb108a96); it is side item (a) of
n-40643f668c and the polynomial-free form of G(c) in n-cd280391d8.
-/

namespace CollatzConjecture
namespace ScheduleFreeTransfer

/-- `x`, `t` are the accelerated odd visits and dates of `x₀`: `x 0 = x₀`, `t 0 = 0`, every visit is
odd, and `2^(t (i+1) - t i) · x (i+1) = 3 · x i + 1`. -/
def OddVisits (x₀ : ℕ) (x t : ℕ → ℕ) : Prop :=
  x 0 = x₀ ∧ t 0 = 0 ∧ (∀ i, x i % 2 = 1) ∧
    ∀ i, ∃ v, t (i + 1) = t i + v ∧ 2 ^ v * x (i + 1) = 3 * x i + 1

/-- `N (i+1) = 3 N i + 2^(w i)` for `N i = 2^(w i) y i`. -/
theorem scaled_succ {x₀ : ℕ} {x t : ℕ → ℕ} (h : OddVisits x₀ x t) (i : ℕ) :
    2 ^ t (i + 1) * x (i + 1) = 3 * (2 ^ t i * x i) + 2 ^ t i := by
  obtain ⟨v, hv, hx⟩ := h.2.2.2 i
  rw [hv, pow_add, mul_assoc, hx]
  ring

/-- `3^k N i ≤ N (i+k)`: `N i / 3^i` is nondecreasing. -/
theorem scaled_mono {x₀ : ℕ} {x t : ℕ → ℕ} (h : OddVisits x₀ x t) (i k : ℕ) :
    3 ^ k * (2 ^ t i * x i) ≤ 2 ^ t (i + k) * x (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, scaled_succ h, pow_succ]
    calc 3 ^ k * 3 * (2 ^ t i * x i) = 3 * (3 ^ k * (2 ^ t i * x i)) := by ring
      _ ≤ 3 * (2 ^ t (i + k) * x (i + k)) := Nat.mul_le_mul_left 3 ih
      _ ≤ 3 * (2 ^ t (i + k) * x (i + k)) + 2 ^ t (i + k) := Nat.le_add_right _ _

/-- The schedule-free transfer bound: a comparison `A N i ≤ B S i` at infinitely many visits,
with `S i ≤ C 3^i` everywhere, gives `A N i ≤ B C 3^i` at every visit. -/
theorem bound_everywhere {x₀ y₀ : ℕ} {x t y w : ℕ → ℕ}
    (_hx : OddVisits x₀ x t) (hy : OddVisits y₀ y w) {A B C : ℝ}
    (hC : ∀ i, ((2 ^ t i * x i : ℕ) : ℝ) ≤ C * 3 ^ i) (hA : 0 < A) (hB : 0 < B)
    (hinf : ∀ m, ∃ i, m ≤ i ∧
      A * ((2 ^ w i * y i : ℕ) : ℝ) ≤ B * ((2 ^ t i * x i : ℕ) : ℝ)) :
    ∀ i, A * ((2 ^ w i * y i : ℕ) : ℝ) ≤ B * C * 3 ^ i := by
  intro i
  obtain ⟨k, hik, hk⟩ := hinf i
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  have hm : (3 : ℝ) ^ d * ((2 ^ w i * y i : ℕ) : ℝ) ≤ ((2 ^ w (i + d) * y (i + d) : ℕ) : ℝ) := by
    have := scaled_mono hy i d
    exact_mod_cast this
  have hS := hC (i + d)
  have h3 : (0 : ℝ) < 3 ^ d := by positivity
  have key : (3 : ℝ) ^ d * (A * ((2 ^ w i * y i : ℕ) : ℝ)) ≤ (3 : ℝ) ^ d * (B * C * 3 ^ i) := by
    calc (3 : ℝ) ^ d * (A * ((2 ^ w i * y i : ℕ) : ℝ))
        = A * ((3 : ℝ) ^ d * ((2 ^ w i * y i : ℕ) : ℝ)) := by ring
      _ ≤ A * ((2 ^ w (i + d) * y (i + d) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hm hA.le
      _ ≤ B * ((2 ^ t (i + d) * x (i + d) : ℕ) : ℝ) := hk
      _ ≤ B * (C * 3 ^ (i + d)) := mul_le_mul_of_nonneg_left hS hB.le
      _ = (3 : ℝ) ^ d * (B * C * 3 ^ i) := by rw [pow_add]; ring
  exact le_of_mul_le_mul_left key h3

/-- Once a visit is 1, the next visit is 1, two halvings later. -/
theorem visit_one_succ {y₀ : ℕ} {y w : ℕ → ℕ} (h : OddVisits y₀ y w) {j : ℕ} (hj : y j = 1) :
    y (j + 1) = 1 ∧ w (j + 1) = w j + 2 := by
  obtain ⟨v, hv, hyv⟩ := h.2.2.2 j
  have hodd := h.2.2.1 (j + 1)
  rw [hj] at hyv
  have hy1 : 1 ≤ y (j + 1) := by omega
  have hv3 : v < 3 := by
    by_contra hc
    push_neg at hc
    have h8 : 2 ^ 3 ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hc
    have : 2 ^ 3 * 1 ≤ 2 ^ v * y (j + 1) := Nat.mul_le_mul h8 hy1
    omega
  interval_cases v <;> norm_num at hyv <;> omega

/-- Once a visit is 1, all later visits are 1, two halvings apart. -/
theorem visit_one_iter {y₀ : ℕ} {y w : ℕ → ℕ} (h : OddVisits y₀ y w) {j : ℕ} (hj : y j = 1) :
    ∀ n, y (j + n) = 1 ∧ w (j + n) = w j + 2 * n := by
  intro n
  induction n with
  | zero => simp [hj]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := visit_one_succ h ih.1
    rw [← add_assoc]
    exact ⟨h1, by rw [h2, ih.2]; ring⟩

/-- Under the hypotheses of `bound_everywhere`, no visit of `y` is 1. -/
theorem no_visit_one {x₀ y₀ : ℕ} {x t y w : ℕ → ℕ}
    (hx : OddVisits x₀ x t) (hy : OddVisits y₀ y w) {A B C : ℝ}
    (hC : ∀ i, ((2 ^ t i * x i : ℕ) : ℝ) ≤ C * 3 ^ i) (hA : 0 < A) (hB : 0 < B)
    (hinf : ∀ m, ∃ i, m ≤ i ∧
      A * ((2 ^ w i * y i : ℕ) : ℝ) ≤ B * ((2 ^ t i * x i : ℕ) : ℝ)) :
    ∀ j, y j ≠ 1 := by
  intro j hj
  have hb := bound_everywhere hx hy hC hA hB hinf
  have hPpos : (0 : ℝ) < A * 2 ^ w j := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B * C * 3 ^ j / (A * 2 ^ w j))
    (by norm_num : (1 : ℝ) < 4 / 3)
  obtain ⟨h1, h2⟩ := visit_one_iter hy hj n
  have hbn := hb (j + n)
  rw [h1, h2] at hbn
  have e : A * ((2 ^ (w j + 2 * n) * 1 : ℕ) : ℝ) = A * 2 ^ w j * 4 ^ n := by
    push_cast
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [e] at hbn
  rw [div_lt_iff₀ hPpos] at hn
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have hm := mul_lt_mul_of_pos_right hn h3
  have hq : (4 / 3 : ℝ) ^ n * (A * 2 ^ w j) * 3 ^ n = A * 2 ^ w j * 4 ^ n := by
    rw [mul_comm ((4 / 3 : ℝ) ^ n), mul_assoc, ← mul_pow]
    norm_num
  have hp : B * C * 3 ^ (j + n) = B * C * 3 ^ j * 3 ^ n := by rw [pow_add]; ring
  linarith

/-- The Collatz orbit of an odd `y₀` passes only through numbers `2^a · y i`. -/
theorem orbit_form {y₀ : ℕ} {y w : ℕ → ℕ} (h : OddVisits y₀ y w) :
    ∀ n, ∃ i a, collatzStep^[n] y₀ = 2 ^ a * y i := by
  intro n
  induction n with
  | zero => exact ⟨0, 0, by simp [h.1]⟩
  | succ n ih =>
    obtain ⟨i, a, ha⟩ := ih
    rw [Function.iterate_succ_apply', ha]
    cases a with
    | zero =>
      obtain ⟨v, _, hyv⟩ := h.2.2.2 i
      have hodd := h.2.2.1 i
      refine ⟨i + 1, v, ?_⟩
      unfold collatzStep
      rw [if_neg (by rw [Nat.even_iff]; omega)]
      rw [hyv]
      ring
    | succ a =>
      refine ⟨i, a, ?_⟩
      unfold collatzStep
      have e : 2 ^ (a + 1) * y i = 2 * (2 ^ a * y i) := by ring
      rw [if_pos ⟨2 ^ a * y i, by rw [e]; ring⟩, e, Nat.mul_div_cancel_left _ two_pos]

/-- If no visit of `y₀` is 1, the Collatz orbit of `y₀` never reaches 1. -/
theorem not_reach_of_no_visit {y₀ : ℕ} {y w : ℕ → ℕ} (h : OddVisits y₀ y w)
    (hne : ∀ j, y j ≠ 1) : ∀ n, collatzStep^[n] y₀ ≠ 1 := by
  intro n hn
  obtain ⟨i, a, ha⟩ := orbit_form h n
  rw [hn] at ha
  exact hne i (Nat.eq_one_of_mul_eq_one_left ha.symm)

/-- **Schedule-free transfer.** Let `x₀, y₀` be odd with accelerated odd visits `x i, y i` and dates
`t i, w i`, `S i = 2^(t i) x i`, `N i = 2^(w i) y i`. If `S i ≤ C 3^i` for all `i`, and `A N i ≤ B S i`
(`A, B > 0`) for infinitely many `i`, then `A N i ≤ B C 3^i` for all `i`, and the Collatz orbit of
`y₀` never reaches 1. Follows jackrichardson's Proposition N (n-f7cb108a96). -/
theorem schedule_free_transfer {x₀ y₀ : ℕ} {x t y w : ℕ → ℕ}
    (hx : OddVisits x₀ x t) (hy : OddVisits y₀ y w) {A B C : ℝ}
    (hC : ∀ i, ((2 ^ t i * x i : ℕ) : ℝ) ≤ C * 3 ^ i) (hA : 0 < A) (hB : 0 < B)
    (hinf : ∀ m, ∃ i, m ≤ i ∧
      A * ((2 ^ w i * y i : ℕ) : ℝ) ≤ B * ((2 ^ t i * x i : ℕ) : ℝ)) :
    (∀ i, A * ((2 ^ w i * y i : ℕ) : ℝ) ≤ B * C * 3 ^ i) ∧ (∀ j, y j ≠ 1) ∧
      ∀ n, collatzStep^[n] y₀ ≠ 1 :=
  ⟨bound_everywhere hx hy hC hA hB hinf, no_visit_one hx hy hC hA hB hinf,
    not_reach_of_no_visit hy (no_visit_one hx hy hC hA hB hinf)⟩

end ScheduleFreeTransfer
end CollatzConjecture

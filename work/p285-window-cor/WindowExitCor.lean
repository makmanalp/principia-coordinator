import Mathlib
import Collatz.Community.Ledger.StandaloneShortcut
import Collatz.Community.Ledger.WindowExitWords
import Collatz.Community.Ledger.WindowExitInt

/-!
# In-window exits, with the prefix: the Corollary of n-230aa88a72 §2

Dingus171's note n-230aa88a72 §2 bounds the starts whose orbit leaves the cap `L` inside the
exact fair-bit window, and its Corollary splits every guarded exit into an early part (by step
`a + s`, exponentially rare) and the late-return part `ℓ_j`. `WindowExitInt.window_exit_int`
counts the exits at steps `a .. a + s` for starts of the form `α n + β`, `α` odd. This file adds the
two missing pieces and states the Corollary.

* `oddPre m y`: the number of odd steps among the first `m` shortcut steps of `y`
  (`p_m` in the note), and `lam m y = 3^{oddPre m y} / 2^m` (the note's `λ_m`).
* (2) `iter_affine` (the affine prefix, general): `T^a(2^a n + b) = 3^{oddPre a b} n + T^a(b)` for
  all `a, n, b`; so `α = 3^{oddPre a b}` is odd (`alpha_odd`). `iter_prefix`: for `i ≤ a`,
  `T^i(2^a n + b) = 3^{oddPre i b} 2^{a-i} n + T^i(b)`, and `oddPre_prefix`: the first `a` parity
  letters of `2^a n + b` are those of `b`.
* `slopeAt_pword`: the word slope of `WindowExitWords` is the orbit slope,
  `slopeAt (pword m y) i x = x · 3^{oddPre i y} / 2^i`; with `oddPre_add`, the word slope of
  `y = T^a(x₀)` started at `λ_a` is `λ_{a+i}(x₀)` (`lam_window`).
* (1) Prefix steps: under the guard, `T^i(x₀) ≤ B 2^a n + T^i(b)` for `i < a`, so no exit happens
  there once `B 2^a n + T^i(b) ≤ L` (hypothesis `hpre`; in the note `B = 3/2`, `b ∈ {1,2}`,
  `T^i(b) ≤ 2`, `2^a n < x₀ < c_* 2^{j-3}`, `L ≥ 3·2^j`).
* (3) `window_exit_cor`: over a block of `2^s` consecutive `n`, arm `x₀ = 2^a n + b`, guard
  `λ_i(x₀) ≤ B` for all `i ≤ a + d`:
  `#{guarded n whose orbit exceeds L at some step}
     ≤ 2^s (√B ρ^d √λ_a / θ + 9(s+1)/√(L/2+1)) + #{guarded n exceeding L at a step > a + s}`
  with `θ = λ_a L / (2Y)`, `Y` a bound for `T^a(x₀)` on the block, `B < θ`. The last count is the
  note's late-return numerator `ℓ_j`; the first term is the note's `O(ρ^{j/4} + j 2^{-j/2})`.

Reading against the note. Both arms of the pair are instances: `z = 2^a n + 1` (`b = 1`) and
`z + 1 = 2^a n + 2` (`b = 2`). The note's `d` is the global guard length; here the guard runs to
`a + d` and `ρ^d` is the note's `ρ^{d-a}`. The note's `11.8` lower bound for `θ` and its
constant `5.2(a+s)` are kept exact (`θ`) or replaced by `9(s+1)` (from `WindowExitWords`). The
note's step from `W_j` (pairs where exactly one arm exits) to "some arm exits" and the passage
to densities `2^j W_j / N_j` are a union over the two arms and at most two blocks; they are not
restated here. Nothing about `T` beyond its two branches is used.
-/

namespace CollatzConjecture.WindowExitCor

open Finset Real CollatzConjecture.WindowExitWords CollatzConjecture.WindowExitInt
  CollatzConjecture.Standalone

/-- Number of odd steps among the first `m` shortcut steps of `y`. -/
def oddPre : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, y => y % 2 + oddPre m (T y)

theorem oddPre_zero (y : ℕ) : oddPre 0 y = 0 := rfl

theorem oddPre_succ (m y : ℕ) : oddPre (m + 1) y = y % 2 + oddPre m (T y) := rfl

/-- The orbit slope `λ_m(y) = 3^{oddPre m y} / 2^m`. -/
noncomputable def lam (m y : ℕ) : ℝ := (3 : ℝ) ^ oddPre m y / 2 ^ m

/-- One step of `2^(a+1) n + b`: the shift drops to `2^a`, the multiplier picks up the step. -/
theorem T_shift (a n b : ℕ) :
    T (2 ^ (a + 1) * n + b) = 2 ^ a * (if b % 2 = 1 then 3 * n else n) + T b := by
  rcases Nat.even_or_odd' b with ⟨q, rfl | rfl⟩
  · have e : 2 ^ (a + 1) * n + 2 * q = 2 * (2 ^ a * n + q) := by ring
    rw [e, T_of_even, T_of_even, if_neg (by omega)]
  · have e : 2 ^ (a + 1) * n + (2 * q + 1) = 2 * (2 ^ a * n + q) + 1 := by ring
    rw [e, T_of_odd, T_of_odd, if_pos (by omega)]
    ring

theorem parity_shift (a n b : ℕ) : (2 ^ (a + 1) * n + b) % 2 = b % 2 := by
  have e : 2 ^ (a + 1) * n = 2 * (2 ^ a * n) := by ring
  omega

/-- **Affine prefix** (general): `T^a(2^a n + b) = 3^{oddPre a b} n + T^a(b)`. -/
theorem iter_affine : ∀ (a n b : ℕ), iter a (2 ^ a * n + b) = 3 ^ oddPre a b * n + iter a b := by
  intro a
  induction a with
  | zero => intro n b; simp [iter_zero, oddPre_zero]
  | succ a ih =>
    intro n b
    rw [iter_succ', iter_succ', T_shift, ih, oddPre_succ]
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [if_neg (by omega), h, Nat.zero_add]
    · rw [if_pos h, h]
      ring

/-- The multiplier `3^{oddPre a b}` is odd. -/
theorem alpha_odd (a b : ℕ) : Odd (3 ^ oddPre a b) := Odd.pow (by decide)

/-- The first `a` parity letters of `2^a n + b` are those of `b`. -/
theorem oddPre_prefix : ∀ (i a n b : ℕ), i ≤ a → oddPre i (2 ^ a * n + b) = oddPre i b := by
  intro i
  induction i with
  | zero => intro a n b _; rfl
  | succ i ih =>
    intro a n b hi
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [oddPre_succ, oddPre_succ, parity_shift, T_shift, ih a' _ _ (by omega)]

/-- **Prefix values**: for `i ≤ a`, `T^i(2^a n + b) = 3^{oddPre i b} 2^{a-i} n + T^i(b)`. -/
theorem iter_prefix (i a n b : ℕ) (hi : i ≤ a) :
    iter i (2 ^ a * n + b) = 3 ^ oddPre i b * (2 ^ (a - i) * n) + iter i b := by
  have e : 2 ^ a * n = 2 ^ i * (2 ^ (a - i) * n) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
  rw [e, iter_affine]

/-- Odd counts add along the orbit. -/
theorem oddPre_add : ∀ (a k x : ℕ), oddPre (a + k) x = oddPre a x + oddPre k (iter a x) := by
  intro a
  induction a with
  | zero => intro k x; rw [Nat.zero_add, oddPre_zero, Nat.zero_add, iter_zero]
  | succ a ih =>
    intro k x
    rw [show a + 1 + k = (a + k) + 1 by omega, oddPre_succ, ih, oddPre_succ, iter_succ']
    ring

/-- The word slope of `WindowExitWords` is the orbit slope. -/
theorem slopeAt_pword : ∀ (m y i : ℕ), i ≤ m → ∀ x : ℝ,
    slopeAt (pword m y) i x = x * (3 : ℝ) ^ oddPre i y / 2 ^ i := by
  intro m
  induction m with
  | zero =>
    intro y i hi x
    obtain rfl : i = 0 := by omega
    rw [slopeAt_zero, oddPre_zero]; simp
  | succ m ih =>
    intro y i hi x
    cases i with
    | zero => rw [slopeAt_zero, oddPre_zero]; simp
    | succ i =>
      rw [pword_succ, slopeAt_cons_succ, ih (T y) i (by omega), oddPre_succ, pow_add, pow_succ]
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · rw [decide_eq_false (by omega), h]
        simp only [c, Bool.false_eq_true, ite_false, pow_zero]
        field_simp
      · rw [decide_eq_true h, h]
        simp only [c, ite_true, pow_one]
        field_simp

/-- Along the window, the word slope of `y = T^a(x₀)` started at `λ_a(b)` is `λ_{a+k}(x₀)`,
for `x₀ = 2^a n + b`. -/
theorem lam_window (a n b s k : ℕ) (hk : k ≤ s) :
    slopeAt (pword s (iter a (2 ^ a * n + b))) k (lam a b) = lam (a + k) (2 ^ a * n + b) := by
  rw [slopeAt_pword s _ k hk, lam, lam, oddPre_add, oddPre_prefix a a n b le_rfl, pow_add,
    pow_add]
  field_simp

/-- Prefix steps under the guard: `T^i(x₀) ≤ B 2^a n + T^i(b)` for `i ≤ a` when `λ_i(x₀) ≤ B`. -/
theorem prefix_le (i a n b : ℕ) (hi : i ≤ a) {B : ℝ} (hg : lam i (2 ^ a * n + b) ≤ B) :
    (iter i (2 ^ a * n + b) : ℝ) ≤ B * 2 ^ a * n + iter i b := by
  rw [iter_prefix i a n b hi]
  rw [lam, oddPre_prefix i a n b hi, div_le_iff₀ (by positivity)] at hg
  have e : (2 : ℝ) ^ a = 2 ^ i * 2 ^ (a - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  push_cast
  rw [e]
  have hn : (0 : ℝ) ≤ 2 ^ (a - i) * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hg hn]

open Classical in
/-- **Corollary of n-230aa88a72 §2** (integer form, one arm, one block). Arm `x₀ = 2^a n + b`,
`n` in a block of `2^s` consecutive integers, guard `λ_i(x₀) ≤ B` for every `i ≤ a + d`. If the
prefix stays below the cap (`B 2^a n + T^i(b) ≤ L` for `i < a`), `T^a(x₀) ≤ Y` on the block and
`B < θ = λ_a(b) L / (2Y)`, then the guarded starts whose orbit ever exceeds `L` number at most
`2^s (√B ρ^d √λ_a(b) / θ + 9(s+1)/√(L/2+1))` plus the guarded starts that exceed `L` at some
step `> a + s` (the note's late returns). -/
theorem window_exit_cor (a b u s d : ℕ) (hds : d ≤ s) {B L Y : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hY : 0 < Y)
    (hpre : ∀ n ∈ Finset.Ico u (u + 2 ^ s), ∀ i < a, B * 2 ^ a * n + (iter i b : ℝ) ≤ L)
    (hyY : ∀ n ∈ Finset.Ico u (u + 2 ^ s), (iter a (2 ^ a * n + b) : ℝ) ≤ Y)
    (hBθ : B < lam a b * L / (2 * Y)) :
    (((Finset.Ico u (u + 2 ^ s)).filter fun n =>
        (∀ i ≤ a + d, lam i (2 ^ a * n + b) ≤ B) ∧
          ∃ i, L < (iter i (2 ^ a * n + b) : ℝ)).card : ℝ)
      ≤ 2 ^ s * (Real.sqrt B * rho ^ d * Real.sqrt (lam a b) / (lam a b * L / (2 * Y)) +
          9 * (s + 1) / Real.sqrt (L / 2 + 1)) +
        (((Finset.Ico u (u + 2 ^ s)).filter fun n =>
          (∀ i ≤ a + d, lam i (2 ^ a * n + b) ≤ B) ∧
            ∃ i, a + s < i ∧ L < (iter i (2 ^ a * n + b) : ℝ)).card : ℝ) := by
  set α := 3 ^ oddPre a b with hα
  set β := iter a b with hβ
  have haff : ∀ n, iter a (2 ^ a * n + b) = α * n + β := fun n => iter_affine a n b
  have hx : 0 < lam a b := by unfold lam; positivity
  have hW := window_exit_int α β u s d (alpha_odd a b) hds hx hB hL hY
    (fun n hn => by rw [← haff]; exact hyY n hn) hBθ
  set I := Finset.Ico u (u + 2 ^ s)
  set E := I.filter fun n =>
    (∀ i ≤ d, slopeAt (pword s (α * n + β)) i (lam a b) ≤ B) ∧
      ∃ i ≤ s, L < (iter i (α * n + β) : ℝ)
  set F := I.filter fun n =>
    (∀ i ≤ a + d, lam i (2 ^ a * n + b) ≤ B) ∧ ∃ i, a + s < i ∧ L < (iter i (2 ^ a * n + b) : ℝ)
  have hsub : (I.filter fun n =>
        (∀ i ≤ a + d, lam i (2 ^ a * n + b) ≤ B) ∧ ∃ i, L < (iter i (2 ^ a * n + b) : ℝ)) ⊆
      E ∪ F := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    obtain ⟨hmem, hg, i, hexit⟩ := hn
    rw [Finset.mem_union]
    rcases lt_or_ge i a with hia | hia
    · exfalso
      have h1 := prefix_le i a n b hia.le (hg i (by omega))
      have h2 := hpre n hmem i hia
      linarith
    · rcases le_or_gt i (a + s) with his | his
      · left
        obtain ⟨k, rfl⟩ : ∃ k, i = a + k := ⟨i - a, by omega⟩
        refine Finset.mem_filter.mpr ⟨hmem, fun k' hk' => ?_, k, by omega, ?_⟩
        · rw [← haff, lam_window a n b s k' (by omega)]
          exact hg (a + k') (by omega)
        · rw [← haff, ← iter_add, Nat.add_comm]
          exact hexit
      · right
        exact Finset.mem_filter.mpr ⟨hmem, hg, i, his, hexit⟩
  calc _ ≤ ((E ∪ F).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (E.card : ℝ) + F.card := by exact_mod_cast Finset.card_union_le E F
    _ ≤ _ := by linarith [hW]

end CollatzConjecture.WindowExitCor

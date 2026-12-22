import Mathlib
import Collatz.Community.Ledger.StandaloneShortcut
import Collatz.Community.Ledger.WindowExitWords

/-!
# In-window exits are exponentially rare: the integer form (n-230aa88a72, §2)

Dingus171's note n-230aa88a72 §2 bounds, over a block of `2^s` consecutive starts, how many
orbits leave the cap `L` inside the exact fair-bit window. The word-space core is
`WindowExitWords.window_exit_count`. This file supplies the two missing pieces and combines them.

Setting. `T` is the shortcut step and `iter` its iterate (`Standalone.T`, `Standalone.iter`).
`pword m y : Fin m → Bool` is the parity word of the first `m` steps of `y`
(letter `k` is `true` iff `iter k y` is odd). Starts are `y = α n + β` with `α` odd and `n` in a
block `[u, u + 2^s)`; in the note `y = T^a(x₀)` is the arm after its prefix, `α = 3^{p_a}`.

* (b) `iter_eq_affine` (the deterministic split, exact): for `i ≤ m`,
  `iter i y = slopeAt (pword m y) i y + offsetAt (pword m y) i 0` over `ℝ`, i.e. `T^i(y) = μᵢ y + rᵢ`
  with the slope and offset of `WindowExitWords`. Hence `exit_split`: `L < T^i(y)` forces
  `L/2 < rᵢ` or `L/2 < y μᵢ`.
* (a) `pword_eq_dvd` (Terras): equal parity words of length `m` force `y ≡ y' (mod 2^m)`;
  `block_injOn`: so `n ↦ pword s (α n + β)` is injective on a block of `2^s` consecutive `n`
  (`α` odd); `block_count_le`: any word property holds for at most as many `n` in the block as
  there are words with it. `window_exit_count_int` is `window_exit_count` over the block.
* `window_exit_int` (the note's displayed bound, integer form): if every `y = α n + β` in the block is
  at most `Y`, `x > 0` and `B < θ := x L / (2Y)`, then
  `#{n : slope_i ≤ B for i ≤ d, and L < T^i(y) for some i ≤ s} ≤ 2^s (√B ρ^d √x / θ + 9(s+1)/√(L/2+1))`.

Reading against the note. Take `x = λ_a` (the arm's slope after its `a` prefix steps), so the
slope along the word is `λ_{a+i}` and the guard is the note's guard on steps `a..a+d`; the exit
step `i ≤ s` is the note's step `a + i ≤ a + s`. The note's `11.8` is its numerical lower bound for
`θ = λ_a L / (2Y) ≈ L/(2x₀)·(1 − o(1))` under its parameters (`L ≥ 3·2^j`); here `θ` is kept exact.
Constants: `9` in place of `5.2` and `s + 1` in place of `a + s` (from `WindowExitWords`).

Not covered: exits at the `a` prefix steps before the word starts (the note's steps `i < a`), and
the fact that `T^a(x₀)` has the form `α n + β` with `α` odd (for `x₀ = 2^a n + 1` this is the
standard affine prefix, e.g. `B17FreeBit.affine_free` for one family).
-/

namespace CollatzConjecture.WindowExitInt

open Finset Real CollatzConjecture.WindowExitWords CollatzConjecture.Standalone

/-- Parity word of the first `m` shortcut steps of `y`: letter `k` is `true` iff `iter k y` is odd. -/
def pword (m y : ℕ) : Fin m → Bool := fun k => decide (iter k.val y % 2 = 1)

theorem pword_succ (m y : ℕ) :
    pword (m + 1) y = (Fin.cons (decide (y % 2 = 1)) (pword m (T y)) : Fin (m + 1) → Bool) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [Fin.cons_zero]; rfl
  · rw [Fin.cons_succ]
    show decide (iter (j.val + 1) y % 2 = 1) = decide (iter j.val (T y) % 2 = 1)
    rw [iter_succ']

/-- **Deterministic split, exact form**: along its own parity word, `T^i(y) = μᵢ X + rᵢ` whenever
`y = X + r` (slope started at `X`, offset at `r`). -/
theorem iter_eq_affine_gen : ∀ (m y i : ℕ), i ≤ m → ∀ (X r : ℝ), (y : ℝ) = X + r →
    (iter i y : ℝ) = slopeAt (pword m y) i X + offsetAt (pword m y) i r := by
  intro m
  induction m with
  | zero =>
    intro y i hi X r h
    obtain rfl : i = 0 := by omega
    rw [slopeAt_zero, offsetAt_zero, iter_zero]; exact h
  | succ m ih =>
    intro y i hi X r h
    cases i with
    | zero => rw [slopeAt_zero, offsetAt_zero, iter_zero]; exact h
    | succ i =>
      rw [pword_succ, slopeAt_cons_succ, offsetAt_cons_succ, iter_succ']
      apply ih (T y) i (by omega)
      rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
      · have hb : decide (2 * q % 2 = 1) = false := decide_eq_false (by omega)
        rw [hb, T_of_even]
        simp only [c, offStep, Bool.false_eq_true, if_false]
        push_cast at h ⊢
        linarith
      · have hb : decide ((2 * q + 1) % 2 = 1) = true := decide_eq_true (by omega)
        rw [hb, T_of_odd]
        simp only [c, offStep, if_true]
        push_cast at h ⊢
        linarith

/-- `T^i(y) = μᵢ y + rᵢ` with offset started at `0`. -/
theorem iter_eq_affine (m y i : ℕ) (hi : i ≤ m) :
    (iter i y : ℝ) = slopeAt (pword m y) i y + offsetAt (pword m y) i 0 :=
  iter_eq_affine_gen m y i hi y 0 (by ring)

/-- The slope is linear in its start. -/
theorem slopeAt_mul {m : ℕ} (w : Fin m → Bool) (i : ℕ) (a x : ℝ) :
    slopeAt w i (a * x) = a * slopeAt w i x := by
  induction m generalizing i x with
  | zero => rfl
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      show slopeAt (Fin.tail w) i (a * x * c (w 0)) = a * slopeAt (Fin.tail w) i (x * c (w 0))
      rw [mul_assoc, ih]

/-- **Exit split**: an exit above `L` at step `i ≤ m` forces `rᵢ > L/2` or `y μᵢ > L/2`, where
`μᵢ = slopeAt (pword m y) i 1`. -/
theorem exit_split {m y i : ℕ} (hi : i ≤ m) {L : ℝ} (h : L < iter i y) :
    L / 2 < offsetAt (pword m y) i 0 ∨ L / 2 < (y : ℝ) * slopeAt (pword m y) i 1 := by
  rw [iter_eq_affine m y i hi] at h
  have e : slopeAt (pword m y) i (y : ℝ) = (y : ℝ) * slopeAt (pword m y) i 1 := by
    rw [← slopeAt_mul, mul_one]
  rw [e] at h
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  linarith [hc.1, hc.2]

/-- **Terras**: equal parity words of length `m` force `y ≡ y' (mod 2^m)`. -/
theorem pword_eq_dvd : ∀ (m y y' : ℕ), pword m y = pword m y' → (2 : ℤ) ^ m ∣ (y : ℤ) - y' := by
  intro m
  induction m with
  | zero => intro y y' _; simp
  | succ m ih =>
    intro y y' h
    rw [pword_succ, pword_succ] at h
    have h0 : decide (y % 2 = 1) = decide (y' % 2 = 1) := by
      have := congrFun h 0
      simpa only [Fin.cons_zero] using this
    have h1 : pword m (T y) = pword m (T y') := by
      funext j
      have := congrFun h j.succ
      simpa only [Fin.cons_succ] using this
    have hd := ih _ _ h1
    rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' y' with ⟨q', rfl | rfl⟩
    · rw [T_of_even, T_of_even] at hd
      obtain ⟨k, hk⟩ := hd
      exact ⟨k, by push_cast; rw [pow_succ]; linear_combination 2 * hk⟩
    · rw [decide_eq_false (by omega : ¬ (2 * q % 2 = 1)),
        decide_eq_true (by omega : (2 * q' + 1) % 2 = 1)] at h0
      exact absurd h0 (by decide)
    · rw [decide_eq_true (by omega : (2 * q + 1) % 2 = 1),
        decide_eq_false (by omega : ¬ (2 * q' % 2 = 1))] at h0
      exact absurd h0 (by decide)
    · rw [T_of_odd, T_of_odd] at hd
      have h3 : (2 : ℤ) ^ m ∣ ((q : ℤ) - q') * 3 := by
        have e : ((3 * q + 2 : ℕ) : ℤ) - ((3 * q' + 2 : ℕ) : ℤ) = ((q : ℤ) - q') * 3 := by
          push_cast; ring
        rwa [e] at hd
      have hcop : IsCoprime ((2 : ℤ) ^ m) 3 := by
        apply IsCoprime.pow_left
        exact ⟨-1, 1, by norm_num⟩
      obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_right h3
      exact ⟨k, by push_cast; rw [pow_succ]; linear_combination 2 * hk⟩

/-- On a block of `2^s` consecutive `n`, `n ↦ pword s (α n + β)` is injective (`α` odd). -/
theorem block_injOn (α β u s : ℕ) (hα : Odd α) :
    Set.InjOn (fun n => pword s (α * n + β)) (Finset.Ico u (u + 2 ^ s) : Set ℕ) := by
  intro n hn n' hn' h
  simp only [Finset.coe_Ico, Set.mem_Ico] at hn hn'
  have hd := pword_eq_dvd s _ _ h
  have h2 : (2 : ℤ) ^ s ∣ ((n : ℤ) - n') * α := by
    have e : ((α * n + β : ℕ) : ℤ) - ((α * n' + β : ℕ) : ℤ) = ((n : ℤ) - n') * α := by
      push_cast; ring
    rwa [e] at hd
  have hcop : IsCoprime ((2 : ℤ) ^ s) (α : ℤ) := by
    apply IsCoprime.pow_left
    obtain ⟨k, rfl⟩ := hα
    exact ⟨-k, 1, by push_cast; ring⟩
  have h3 := hcop.dvd_of_dvd_mul_right h2
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ s := ⟨_, rfl⟩
  rw [← hN] at hn hn'
  have hcast : (2 : ℤ) ^ s = (N : ℤ) := by rw [hN]; push_cast; rfl
  rw [hcast] at h3
  have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; constructor <;> omega)
  omega

/-- **Word counts bound integer counts**: a property of the parity word of `α n + β` holds for at
most as many `n` in a block of `2^s` consecutive integers as there are words with it. -/
theorem block_count_le (α β u s : ℕ) (hα : Odd α) (P : (Fin s → Bool) → Prop) [DecidablePred P] :
    ((Finset.Ico u (u + 2 ^ s)).filter (fun n => P (pword s (α * n + β)))).card
      ≤ (Finset.univ.filter P).card := by
  apply Finset.card_le_card_of_injOn (fun n => pword s (α * n + β))
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hn ⊢
    exact hn.2
  · refine (block_injOn α β u s hα).mono ?_
    intro n hn
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq,
      Finset.coe_Ico, Set.mem_Ico] at hn ⊢
    exact Finset.mem_Ico.mp hn.1

open Classical in
/-- `window_exit_count` over a block of `2^s` consecutive integers `n`, words of `α n + β`. -/
theorem window_exit_count_int (α β u s d : ℕ) (hα : Odd α) (hds : d ≤ s) {x θ B R : ℝ}
    (hx : 0 ≤ x) (hB : 0 ≤ B) (hBθ : B < θ) (hR : 0 ≤ R) :
    (((Finset.Ico u (u + 2 ^ s)).filter fun n =>
        (∀ i ≤ d, slopeAt (pword s (α * n + β)) i x ≤ B) ∧
          ∃ i ≤ s, θ ≤ slopeAt (pword s (α * n + β)) i x ∨
            R < offsetAt (pword s (α * n + β)) i 0).card : ℝ)
      ≤ 2 ^ s * (Real.sqrt B * rho ^ d * Real.sqrt x / θ + 9 * (s + 1) / Real.sqrt (R + 1)) := by
  refine le_trans ?_ (window_exit_count d s hds hx hB hBθ hR)
  exact_mod_cast block_count_le α β u s hα
    (fun w => (∀ i ≤ d, slopeAt w i x ≤ B) ∧ ∃ i ≤ s, θ ≤ slopeAt w i x ∨ R < offsetAt w i 0)

open Classical in
/-- **In-window exits, integer form** (n-230aa88a72 §2). Starts `y = α n + β`, `α` odd, `n` in a
block of `2^s` consecutive integers, every `y ≤ Y`. With slope start `x > 0`, guard `B` and
`θ = x L / (2Y) > B`: the starts whose slope stays `≤ B` through step `d` and whose orbit exceeds
`L` at some step `i ≤ s` number at most `2^s (√B ρ^d √x / θ + 9(s+1)/√(L/2+1))`. -/
theorem window_exit_int (α β u s d : ℕ) (hα : Odd α) (hds : d ≤ s) {x B L Y : ℝ} (hx : 0 < x)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hY : 0 < Y)
    (hyY : ∀ n ∈ Finset.Ico u (u + 2 ^ s), ((α * n + β : ℕ) : ℝ) ≤ Y)
    (hBθ : B < x * L / (2 * Y)) :
    (((Finset.Ico u (u + 2 ^ s)).filter fun n =>
        (∀ i ≤ d, slopeAt (pword s (α * n + β)) i x ≤ B) ∧
          ∃ i ≤ s, L < (iter i (α * n + β) : ℝ)).card : ℝ)
      ≤ 2 ^ s * (Real.sqrt B * rho ^ d * Real.sqrt x / (x * L / (2 * Y)) +
          9 * (s + 1) / Real.sqrt (L / 2 + 1)) := by
  refine le_trans ?_ (window_exit_count_int α β u s d hα hds hx.le hB hBθ (by linarith))
  have hsub : ((Finset.Ico u (u + 2 ^ s)).filter fun n =>
        (∀ i ≤ d, slopeAt (pword s (α * n + β)) i x ≤ B) ∧
          ∃ i ≤ s, L < (iter i (α * n + β) : ℝ)) ⊆
      ((Finset.Ico u (u + 2 ^ s)).filter fun n =>
        (∀ i ≤ d, slopeAt (pword s (α * n + β)) i x ≤ B) ∧
          ∃ i ≤ s, x * L / (2 * Y) ≤ slopeAt (pword s (α * n + β)) i x ∨
            L / 2 < offsetAt (pword s (α * n + β)) i 0) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    obtain ⟨hmem, hg, i, hi, hexit⟩ := hn
    refine ⟨hmem, hg, i, hi, ?_⟩
    rcases exit_split hi hexit with h | h
    · exact Or.inr h
    · left
      have hy := hyY n hmem
      have hS : 0 ≤ slopeAt (pword s (α * n + β)) i 1 := slopeAt_nonneg _ _ (by norm_num)
      have ex : slopeAt (pword s (α * n + β)) i x = x * slopeAt (pword s (α * n + β)) i 1 := by
        rw [← slopeAt_mul, mul_one]
      rw [ex, div_le_iff₀ (by positivity)]
      have h1 : L ≤ 2 * Y * slopeAt (pword s (α * n + β)) i 1 := by
        nlinarith [mul_le_mul_of_nonneg_right hy hS]
      nlinarith [mul_le_mul_of_nonneg_left h1 hx.le]
  exact_mod_cast Finset.card_le_card hsub

end CollatzConjecture.WindowExitInt

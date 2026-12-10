import Collatz.Ledger.BasinDensityBridge

/-! # Ternary scaling at odd 3-units implies every n reaches 1

If `ReachesOne (3 * w) ↔ ReachesOne w` for every odd `w` coprime to 3, then every positive `n`
reaches 1. Strong induction: each `n > 1` has a positive `m < n` with `P n ↔ P m`, by the first
applicable of nine rules (even → n/2; n ≡ 1 (4) → (3n+1)/4; odd n ≡ 2 (3) → (2n-1)/3;
n ≡ 7 (8), 3 ∤ n → (3n-1)/4; odd, v₃(n) = 1 → n/3; n ≡ 3 (4), 9 ∣ n → (n+1)/2;
n ≡ 3 (16) → (9n+5)/16; n ≡ 11 (16), n ≡ 4 (9) → (8n-5)/9; n ≡ 11 (16), n ≡ 1, 7 (9) → (2n+1)/3).
Each rule is a chain of Collatz steps (forward or backward) and scalings at odd 3-units only.
The rules and hand proof are from note n-2b6e939c28 (@mali, Fable worker). No scaling is proved here:
the hypothesis is unproved, and this lemma only shows it is as strong as the whole conjecture. -/

namespace CollatzConjecture.TernaryScaling

section Rules

variable {P : ℕ → Prop}
  (hE : ∀ x y : ℕ, x = 2 * y → (P x ↔ P y))
  (hO : ∀ x y : ℕ, x % 2 = 1 → y = 3 * x + 1 → (P x ↔ P y))
  (hT : ∀ x y : ℕ, x = 3 * y → y % 2 = 1 → y % 3 ≠ 0 → (P x ↔ P y))
include hE hO hT

theorem rule_even (n : ℕ) (h0 : n % 2 = 0) :
    P n ↔ P ((n) / 2) := by
  calc P n
      _ ↔ P ((n) / 2) := hE _ _ (by omega)

theorem rule_a (n : ℕ) (h0 : n % 4 = 1) :
    P n ↔ P ((3 * n + 1) / 4) := by
  calc P n
      _ ↔ P ((3 * n + 1)) := hO _ _ (by omega) (by omega)
      _ ↔ P ((3 * n + 1) / 2) := hE _ _ (by omega)
      _ ↔ P ((3 * n + 1) / 4) := hE _ _ (by omega)

theorem rule_b (n : ℕ) (h0 : n % 2 = 1) (h1 : n % 3 = 2) :
    P n ↔ P ((2 * n - 1) / 3) := by
  calc P n
      _ ↔ P ((2 * n)) := (hE _ _ (by omega)).symm
      _ ↔ P ((2 * n - 1) / 3) := (hO _ _ (by omega) (by omega)).symm

theorem rule_c (n : ℕ) (h0 : n % 8 = 7) (h1 : n % 3 ≠ 0) :
    P n ↔ P ((3 * n - 1) / 4) := by
  calc P n
      _ ↔ P ((3 * n)) := (hT _ _ (by omega) (by omega) (by omega)).symm
      _ ↔ P ((9 * n + 1)) := hO _ _ (by omega) (by omega)
      _ ↔ P ((9 * n + 1) / 2) := hE _ _ (by omega)
      _ ↔ P ((9 * n + 1) / 4) := hE _ _ (by omega)
      _ ↔ P ((3 * n - 1) / 4) := (hO _ _ (by omega) (by omega)).symm

theorem rule_d (n : ℕ) (h0 : n % 2 = 1) (h1 : n % 3 = 0) (h2 : n % 9 ≠ 0) :
    P n ↔ P ((n) / 3) := by
  calc P n
      _ ↔ P ((n) / 3) := hT _ _ (by omega) (by omega) (by omega)

theorem rule_e (n : ℕ) (h0 : n % 4 = 3) (h1 : n % 9 = 0) :
    P n ↔ P ((n + 1) / 2) := by
  calc P n
      _ ↔ P ((3 * n + 1)) := hO _ _ (by omega) (by omega)
      _ ↔ P ((3 * n + 1) / 2) := hE _ _ (by omega)
      _ ↔ P ((9 * n + 5) / 2) := hO _ _ (by omega) (by omega)
      _ ↔ P ((9 * n + 5)) := (hE _ _ (by omega)).symm
      _ ↔ P ((18 * n + 10)) := (hE _ _ (by omega)).symm
      _ ↔ P ((6 * n + 3)) := (hO _ _ (by omega) (by omega)).symm
      _ ↔ P ((2 * n + 1)) := hT _ _ (by omega) (by omega) (by omega)
      _ ↔ P ((6 * n + 4)) := hO _ _ (by omega) (by omega)
      _ ↔ P ((3 * n + 2)) := hE _ _ (by omega)
      _ ↔ P ((9 * n + 7)) := hO _ _ (by omega) (by omega)
      _ ↔ P ((9 * n + 7) / 2) := hE _ _ (by omega)
      _ ↔ P ((27 * n + 23) / 2) := hO _ _ (by omega) (by omega)
      _ ↔ P ((27 * n + 23)) := (hE _ _ (by omega)).symm
      _ ↔ P ((54 * n + 46)) := (hE _ _ (by omega)).symm
      _ ↔ P ((18 * n + 15)) := (hO _ _ (by omega) (by omega)).symm
      _ ↔ P ((6 * n + 5)) := hT _ _ (by omega) (by omega) (by omega)
      _ ↔ P ((12 * n + 10)) := (hE _ _ (by omega)).symm
      _ ↔ P ((4 * n + 3)) := (hO _ _ (by omega) (by omega)).symm
      _ ↔ P ((4 * n + 3) / 3) := hT _ _ (by omega) (by omega) (by omega)
      _ ↔ P ((4 * n + 4)) := hO _ _ (by omega) (by omega)
      _ ↔ P ((2 * n + 2)) := hE _ _ (by omega)
      _ ↔ P ((n + 1)) := hE _ _ (by omega)
      _ ↔ P ((n + 1) / 2) := hE _ _ (by omega)

theorem rule_f (n : ℕ) (h0 : n % 16 = 3) :
    P n ↔ P ((9 * n + 5) / 16) := by
  calc P n
      _ ↔ P ((3 * n + 1)) := hO _ _ (by omega) (by omega)
      _ ↔ P ((3 * n + 1) / 2) := hE _ _ (by omega)
      _ ↔ P ((9 * n + 5) / 2) := hO _ _ (by omega) (by omega)
      _ ↔ P ((9 * n + 5) / 4) := hE _ _ (by omega)
      _ ↔ P ((9 * n + 5) / 8) := hE _ _ (by omega)
      _ ↔ P ((9 * n + 5) / 16) := hE _ _ (by omega)

theorem rule_g1 (n : ℕ) (h0 : n % 16 = 11) (h1 : n % 9 = 4) :
    P n ↔ P ((8 * n - 5) / 9) := by
  calc P n
      _ ↔ P ((2 * n)) := (hE _ _ (by omega)).symm
      _ ↔ P ((4 * n)) := (hE _ _ (by omega)).symm
      _ ↔ P ((4 * n - 1) / 3) := (hO _ _ (by omega) (by omega)).symm
      _ ↔ P ((8 * n - 2) / 3) := (hE _ _ (by omega)).symm
      _ ↔ P ((8 * n - 5) / 9) := (hO _ _ (by omega) (by omega)).symm

theorem rule_g2 (n : ℕ) (h0 : n % 16 = 11) (h1 : n % 9 = 1 ∨ n % 9 = 7) :
    P n ↔ P ((2 * n + 1) / 3) := by
  calc P n
      _ ↔ P ((3 * n + 1)) := hO _ _ (by omega) (by omega)
      _ ↔ P ((3 * n + 1) / 2) := hE _ _ (by omega)
      _ ↔ P ((9 * n + 5) / 2) := hO _ _ (by omega) (by omega)
      _ ↔ P ((9 * n + 5) / 4) := hE _ _ (by omega)
      _ ↔ P ((9 * n + 5) / 8) := hE _ _ (by omega)
      _ ↔ P ((27 * n + 23) / 8) := hO _ _ (by omega) (by omega)
      _ ↔ P ((27 * n + 23) / 4) := (hE _ _ (by omega)).symm
      _ ↔ P ((27 * n + 23) / 2) := (hE _ _ (by omega)).symm
      _ ↔ P ((9 * n + 7) / 2) := (hO _ _ (by omega) (by omega)).symm
      _ ↔ P ((9 * n + 7)) := (hE _ _ (by omega)).symm
      _ ↔ P ((3 * n + 2)) := (hO _ _ (by omega) (by omega)).symm
      _ ↔ P ((6 * n + 4)) := (hE _ _ (by omega)).symm
      _ ↔ P ((2 * n + 1)) := (hO _ _ (by omega) (by omega)).symm
      _ ↔ P ((2 * n + 1) / 3) := hT _ _ (by omega) (by omega) (by omega)

/-- Every `n > 1` has a positive `m < n` with `P n ↔ P m`. -/
theorem exists_smaller (n : ℕ) (hn : 1 < n) : ∃ m, 0 < m ∧ m < n ∧ (P n ↔ P m) := by
  by_cases e : n % 2 = 0
  · exact ⟨_, by omega, by omega, rule_even hE hO hT n e⟩
  by_cases a : n % 4 = 1
  · exact ⟨_, by omega, by omega, rule_a hE hO hT n a⟩
  by_cases b : n % 3 = 2
  · exact ⟨_, by omega, by omega, rule_b hE hO hT n (by omega) b⟩
  by_cases c : n % 8 = 7 ∧ n % 3 ≠ 0
  · exact ⟨_, by omega, by omega, rule_c hE hO hT n c.1 c.2⟩
  by_cases d : n % 3 = 0 ∧ n % 9 ≠ 0
  · exact ⟨_, by omega, by omega, rule_d hE hO hT n (by omega) d.1 d.2⟩
  by_cases e9 : n % 9 = 0
  · exact ⟨_, by omega, by omega, rule_e hE hO hT n (by omega) e9⟩
  by_cases f : n % 16 = 3
  · exact ⟨_, by omega, by omega, rule_f hE hO hT n f⟩
  by_cases g : n % 9 = 4
  · exact ⟨_, by omega, by omega, rule_g1 hE hO hT n (by omega) g⟩
  · exact ⟨_, by omega, by omega, rule_g2 hE hO hT n (by omega) (by omega)⟩

/-- `P n ↔ P 1` for every positive `n`. -/
theorem iff_one (n : ℕ) (hn : 0 < n) : P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge 1 n with h | h
    · obtain ⟨m, hm0, hmn, hm⟩ := exists_smaller hE hO hT n h
      exact hm.trans (ih m hmn hm0)
    · obtain rfl : n = 1 := by omega
      exact Iff.rfl

end Rules

theorem reachesOne_step_iff (n : ℕ) : ReachesOne (collatzStep n) ↔ ReachesOne n := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi⟩
  · rintro ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hi
      subst hi
      exact ⟨2, by decide⟩
    | succ j =>
      exact ⟨j, by rw [Function.iterate_succ_apply] at hi; exact hi⟩

/-- Ternary scaling `P (3 w) ↔ P w` at every odd `w` coprime to 3 implies that every positive
`n` reaches 1 (with `P = ReachesOne`). -/
theorem reachesOne_of_ternary_scaling
    (h : ∀ w : ℕ, w % 2 = 1 → w % 3 ≠ 0 → (ReachesOne (3 * w) ↔ ReachesOne w))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hE : ∀ x y : ℕ, x = 2 * y → (ReachesOne x ↔ ReachesOne y) := by
    intro x y hxy
    subst hxy
    have hs : collatzStep (2 * y) = y := by
      unfold collatzStep
      rw [if_pos (even_two_mul y)]
      omega
    rw [← reachesOne_step_iff (2 * y), hs]
  have hO : ∀ x y : ℕ, x % 2 = 1 → y = 3 * x + 1 → (ReachesOne x ↔ ReachesOne y) := by
    intro x y hx hxy
    subst hxy
    have hs : collatzStep x = 3 * x + 1 := by
      unfold collatzStep
      rw [if_neg (by rw [Nat.not_even_iff_odd]; exact Nat.odd_iff.mpr hx)]
    rw [← reachesOne_step_iff x, hs]
  have hT : ∀ x y : ℕ, x = 3 * y → y % 2 = 1 → y % 3 ≠ 0 → (ReachesOne x ↔ ReachesOne y) := by
    intro x y hxy h2 h3
    subst hxy
    exact h y h2 h3
  exact (iff_one hE hO hT n hn).mpr ⟨0, rfl⟩

#print axioms reachesOne_of_ternary_scaling

end CollatzConjecture.TernaryScaling

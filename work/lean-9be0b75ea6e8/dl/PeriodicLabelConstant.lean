import Collatz.Community.Ledger.TowerJumpIsCollatz

/-!
# A periodic shortcut-invariant label is constant

If a label `P` is invariant under the shortcut map and periodic with some period `M > 0`, then
`P n ↔ P 1` for every `n` (including `n = 0`). So no congruence-defined label, i.e. no union of
residue classes modulo any `M`, can separate two Collatz components: a separating invariant must
use information that is not periodic (size, the binary tail, the base point 1).

This is the `d = 1` case of the hand lemma in findings n-8ded40b073 (a periodic `T_d`-invariant
function depends only on the `⟨2,3⟩`-orbit of `n mod d`).

Proof, by strong induction on the period:
* `half`: invariance gives `P (2 n) ↔ P n`, so a period `2 m` can be replaced by `m`;
* `three_x`: with an odd period, `P x ↔ P (3 x + 1)` for every `x` (shift an even `x` by the
  period first), so a period `3 m` can be replaced by `m` (`third`);
* `succ_iff`: with a period prime to 6, `P (6 x + 1) ↔ P x ↔ P (6 x + 2)`, and every `y` is
  `6 x + 1` up to a multiple of the period, so `P (y + 1) ↔ P y`.
-/

namespace CollatzConjecture.PeriodicLabelConstant
open TowerJumpIsCollatz

variable {P : ℕ → Prop}

theorem dbl (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) : P (2 * n) ↔ P n := by
  have h := hp (2 * n)
  rw [ss_even (2 * n) (by omega)] at h
  rwa [show 2 * n / 2 = n by omega] at h

theorem odd3 (hp : ∀ n, P n ↔ P (shortcutStep n)) (x : ℕ) (hx : x % 2 = 1) :
    P x ↔ P (3 * x + 1) := by
  have h1 := hp x
  rw [ss_odd x hx] at h1
  have e : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
  calc P x ↔ P ((3 * x + 1) / 2) := h1
    _ ↔ P (2 * ((3 * x + 1) / 2)) := (dbl hp _).symm
    _ ↔ P (3 * x + 1) := by rw [← e]

theorem per_mul {M : ℕ} (per : ∀ n, P (n + M) ↔ P n) : ∀ j n, P (n + j * M) ↔ P n := by
  intro j
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    rw [show n + (j + 1) * M = (n + j * M) + M by ring]
    exact (per _).trans (ih n)

theorem half (hp : ∀ n, P n ↔ P (shortcutStep n)) {m : ℕ}
    (per : ∀ n, P (n + 2 * m) ↔ P n) : ∀ n, P (n + m) ↔ P n := by
  intro n
  calc P (n + m) ↔ P (2 * (n + m)) := (dbl hp _).symm
    _ ↔ P (2 * n + 2 * m) := by rw [show 2 * (n + m) = 2 * n + 2 * m by ring]
    _ ↔ P (2 * n) := per _
    _ ↔ P n := dbl hp _

theorem three_x (hp : ∀ n, P n ↔ P (shortcutStep n)) {M : ℕ} (hodd : M % 2 = 1)
    (per : ∀ n, P (n + M) ↔ P n) : ∀ x, P x ↔ P (3 * x + 1) := by
  intro x
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have hx : (x + M) % 2 = 1 := by omega
    calc P x ↔ P (x + M) := (per x).symm
      _ ↔ P (3 * (x + M) + 1) := odd3 hp _ hx
      _ ↔ P ((3 * x + 1) + 3 * M) := by rw [show 3 * (x + M) + 1 = (3 * x + 1) + 3 * M by ring]
      _ ↔ P (3 * x + 1) := per_mul per 3 _
  · exact odd3 hp x h

theorem third (hp : ∀ n, P n ↔ P (shortcutStep n)) {m : ℕ} (hodd : (3 * m) % 2 = 1)
    (per : ∀ n, P (n + 3 * m) ↔ P n) : ∀ n, P (n + m) ↔ P n := by
  have t := three_x hp hodd per
  intro n
  calc P (n + m) ↔ P (3 * (n + m) + 1) := t _
    _ ↔ P ((3 * n + 1) + 3 * m) := by rw [show 3 * (n + m) + 1 = (3 * n + 1) + 3 * m by ring]
    _ ↔ P (3 * n + 1) := per _
    _ ↔ P n := (t n).symm

theorem exists_shift (y : ℕ) {M : ℕ} (h2 : M % 2 = 1) (h3 : M % 3 ≠ 0) :
    ∃ j, (y + j * M) % 6 = 1 := by
  have hs : M % 6 = 1 ∨ M % 6 = 5 := by omega
  have hr : y % 6 = 0 ∨ y % 6 = 1 ∨ y % 6 = 2 ∨ y % 6 = 3 ∨ y % 6 = 4 ∨ y % 6 = 5 := by omega
  rcases hs with hs | hs <;> rcases hr with hr | hr | hr | hr | hr | hr <;>
    first
    | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩
    | exact ⟨3, by omega⟩ | exact ⟨4, by omega⟩ | exact ⟨5, by omega⟩

theorem succ_iff (hp : ∀ n, P n ↔ P (shortcutStep n)) {M : ℕ} (h2 : M % 2 = 1)
    (h3 : M % 3 ≠ 0) (per : ∀ n, P (n + M) ↔ P n) : ∀ y, P (y + 1) ↔ P y := by
  have t := three_x hp h2 per
  have key : ∀ x, P (6 * x + 1) ↔ P (6 * x + 2) := by
    intro x
    calc P (6 * x + 1) ↔ P (3 * (2 * x) + 1) := by rw [show 6 * x + 1 = 3 * (2 * x) + 1 by ring]
      _ ↔ P (2 * x) := (t _).symm
      _ ↔ P x := dbl hp x
      _ ↔ P (3 * x + 1) := t x
      _ ↔ P (2 * (3 * x + 1)) := (dbl hp _).symm
      _ ↔ P (6 * x + 2) := by rw [show 2 * (3 * x + 1) = 6 * x + 2 by ring]
  have aux : ∀ z, z % 6 = 1 → (P (z + 1) ↔ P z) := by
    intro z hz
    have e1 : z = 6 * (z / 6) + 1 := by omega
    have e2 : z + 1 = 6 * (z / 6) + 2 := by omega
    rw [e2]
    conv_rhs => rw [e1]
    exact (key _).symm
  intro y
  have shift : ∀ j, (y + j * M) % 6 = 1 → (P (y + 1) ↔ P y) := by
    intro j hj
    calc P (y + 1) ↔ P ((y + 1) + j * M) := (per_mul per j _).symm
      _ ↔ P ((y + j * M) + 1) := by rw [show (y + 1) + j * M = (y + j * M) + 1 by ring]
      _ ↔ P (y + j * M) := aux _ hj
      _ ↔ P y := per_mul per j _
  obtain ⟨j, hj⟩ := exists_shift y h2 h3
  exact shift j hj

/-- **A periodic shortcut-invariant label is constant.** -/
theorem const_of_periodic (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ M, 0 < M → (∀ n, P (n + M) ↔ P n) → ∀ n, P n ↔ P 1 := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM per
    rcases Nat.mod_two_eq_zero_or_one M with h2 | h2
    · obtain ⟨m, rfl⟩ : ∃ m, M = 2 * m := ⟨M / 2, by omega⟩
      exact ih m (by omega) (by omega) (half hp per)
    · by_cases h3 : M % 3 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, M = 3 * m := ⟨M / 3, by omega⟩
        exact ih m (by omega) (by omega) (third hp h2 per)
      · have step := succ_iff hp h2 h3 per
        intro n
        induction n with
        | zero => exact (step 0).symm
        | succ n ihn => exact (step n).trans ihn

/-- Consequently a union of residue classes modulo `M > 0` that is closed under the shortcut map
in both directions is empty or everything: the label `n % M ∈ R` is periodic. -/
theorem residue_label_const (hp : ∀ n, P n ↔ P (shortcutStep n)) {M : ℕ} (hM : 0 < M)
    (hres : ∀ n, P n ↔ P (n % M)) : ∀ n, P n ↔ P 1 := by
  refine const_of_periodic hp M hM ?_
  intro n
  rw [hres (n + M), hres n, Nat.add_mod_right]

#print axioms const_of_periodic
#print axioms residue_label_const

end CollatzConjecture.PeriodicLabelConstant

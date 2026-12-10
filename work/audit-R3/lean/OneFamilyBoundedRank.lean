import Mathlib
import Collatz.Community.Ledger.TriplingProfile214Core

/-! # The one-family reduction at its rank: the bounded form of Theorem 1

`F = {10 + 144 k}` is the (2;1,4) parent class, and `Q P c` is `P c ↔ P (9 c - 1)`.

The one-family certificate ('Collatz reduces to one profile') proves more than `FamilyCover`. Every gate
it uses from a source `n` has parent `c < 196609 * n`; the exact supremum of `c / n` is
`22412235390346 / 113994523 = 196608.0019…` (findings n-d30c08b5e3). `BoundedFamilyCover` states that
row-local fact for an arbitrary shortcut-invariant `P`. This file proves, with no certificate data:

* `label_of_bounded_family`: Q on the parents of `F` below `196609 N` gives `P n ↔ P 1` for `0 < n ≤ N`.
* `family_of_step`: the induction on `F` at the identity rank. If every `Q P B` with `B ∈ F` follows from
  `Q P` at the smaller parents of `F` together with the labels of the `x` with `196609 x ≤ B`, then `Q P`
  holds on all of `F`.
* `label_of_step`: then `P n ↔ P 1` for every `n > 0`.

So once the certificate proves `BoundedFamilyCover`, the whole remaining problem is the induction step
`Step` (part m-f3191c395625), at one well-founded rank, the identity on `F`, with no interval or other row. -/

namespace CollatzConjecture.OneFamilyBoundedRank

open TriplingProfile214 (Q stepN stepN_eq)

/-- The certificate's row-local content: every `n ≡ 3 (mod 4)` is joined to a smaller positive value
using comparisons only at parents of `F` below `196609 * n`. -/
def BoundedFamilyCover : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ n, n % 4 = 3 →
      (∀ k, 10 + 144 * k < 196609 * n → Q P (10 + 144 * k)) →
      ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y)

private theorem step_even {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    P (2 * m) ↔ P m := by
  have h : shortcutStep (2 * m) = m := by
    rw [← stepN_eq]; unfold stepN; rw [if_pos (by omega)]; omega
  have e := hp (2 * m)
  rwa [h] at e

private theorem step_odd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    P (2 * m + 1) ↔ P (3 * m + 2) := by
  have h : shortcutStep (2 * m + 1) = 3 * m + 2 := by
    rw [← stepN_eq]; unfold stepN; rw [if_neg (by omega)]; omega
  have e := hp (2 * m + 1)
  rwa [h] at e

/-- **Bounded Theorem 1.** Comparisons on `F` below `196609 N` label every `0 < n ≤ N`. -/
theorem label_of_bounded_family (hc : BoundedFamilyCover) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (N : ℕ)
    (hq : ∀ k, 10 + 144 * k < 196609 * N → Q P (10 + 144 * k)) :
    ∀ n, 0 < n → n ≤ N → (P n ↔ P 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos hle
    by_cases one : n = 1
    · subst one; exact Iff.rfl
    have small : ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y) := by
      rcases (show n % 2 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3 by omega) with he | h1 | h3
      · refine ⟨n / 2, by omega, by omega, ?_⟩
        have e : n = 2 * (n / 2) := by omega
        calc P n ↔ P (2 * (n / 2)) := by rw [← e]
          _ ↔ P (n / 2) := step_even hp _
      · refine ⟨3 * (n / 4) + 1, by omega, by omega, ?_⟩
        have e1 : n = 2 * (2 * (n / 4)) + 1 := by omega
        have e2 : 3 * (2 * (n / 4)) + 2 = 2 * (3 * (n / 4) + 1) := by omega
        calc P n ↔ P (2 * (2 * (n / 4)) + 1) := by rw [← e1]
          _ ↔ P (3 * (2 * (n / 4)) + 2) := step_odd hp _
          _ ↔ P (2 * (3 * (n / 4) + 1)) := by rw [e2]
          _ ↔ P (3 * (n / 4) + 1) := step_even hp _
      · refine hc P hp n h3 (fun k hk => hq k ?_)
        have : 196609 * n ≤ 196609 * N := Nat.mul_le_mul_left _ hle
        omega
    obtain ⟨y, hy, hyn, heq⟩ := small
    exact heq.trans (ih y hyn hy (by omega))

/-- The unbounded form (`FamilyCover`) is the special case of all of `F`. -/
theorem label_of_family (hc : BoundedFamilyCover) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hq : ∀ k, Q P (10 + 144 * k)) :
    ∀ n, 0 < n → (P n ↔ P 1) :=
  fun n pos => label_of_bounded_family hc hp n (fun k _ => hq k) n pos le_rfl

/-- The induction step at the identity rank on `F`: the open link (part m-f3191c395625). -/
def Step (P : ℕ → Prop) (k : ℕ) : Prop :=
  (∀ j, j < k → Q P (10 + 144 * j)) →
    (∀ x, 0 < x → 196609 * x ≤ 10 + 144 * k → (P x ↔ P 1)) →
    Q P (10 + 144 * k)

/-- **The rank argument.** `Step` at every parent of `F` gives `Q P` on all of `F`. This is
well-founded induction on the parent itself; no other row and no interval enters. -/
theorem family_of_step (hc : BoundedFamilyCover) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : ∀ k, Step P k) :
    ∀ k, Q P (10 + 144 * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine step k ih ?_
    intro x pos hx
    refine label_of_bounded_family hc hp x (fun j hj => ih j ?_) x pos le_rfl
    omega

/-- Hence every positive integer carries the label of `1`. -/
theorem label_of_step (hc : BoundedFamilyCover) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : ∀ k, Step P k) :
    ∀ n, 0 < n → (P n ↔ P 1) :=
  label_of_family hc hp (family_of_step hc hp step)

/-- A non-family admitted parent `c` costs comparisons on `F` below `196609 (9 c - 1) < 9 K c`:
this is the rank `V(c) = 9 K c` of the paper, derived rather than assumed. -/
theorem q_of_bounded (hc : BoundedFamilyCover) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ} (pos : 0 < c)
    (hq : ∀ k, 10 + 144 * k < 196609 * (9 * c - 1) → Q P (10 + 144 * k)) : Q P c := by
  have h1 := label_of_bounded_family hc hp (9 * c - 1) hq c pos (by omega)
  have h2 := label_of_bounded_family hc hp (9 * c - 1) hq (9 * c - 1) (by omega) le_rfl
  exact h1.trans h2.symm

end CollatzConjecture.OneFamilyBoundedRank

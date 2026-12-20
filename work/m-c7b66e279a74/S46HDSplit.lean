import Collatz.Community.Ledger.PairedOrbitCover

/-!
# S46 splits into two complementary halves: an equivalence (n-ac4534c879, Theorem 1, Corollary 1)

This file records an EQUIVALENCE. With

* `H := ∀ n > 0, Hit n (n / 2^40 + 1)` (the first half of `Covers`), and
* `D := ∀ p > 0, ∃ n, 0 < n ∧ n < 2^40 * p ∧ Same (B p) n` ("class descent at `B`"),

we prove `(H ∧ D) ↔ ∀ n > 0, Same n 1` (`hd_iff_all_same_one`), and the per-class dichotomy:
for a class not containing `1` with least positive member `M`, `H` holds on the class iff some
`p > 0` has `B p` in the class with `2^40 * p ≤ M`, iff `D` fails at some `p` with `B p` in the class.
So every hypothetical extra class violates exactly one of `H` and `D`.

It is a certificate that S46 splits the conjecture into two complementary halves. It proves
NEITHER half, and no link of the chain. The core argument is map-generic: it holds for any step map
`f`, any `B`, and any threshold `κ` with `0 < B p` and `1 < κ p` for `p > 0`
(`FSame`, `gen_hd_iff`); the Collatz form is the instance `f = shortcutStep`, `κ p = 2^40 * p`.
Paper proof and exact-integer checks: @mali's n-ac4534c879. Builds on the landed
`PairedOrbitCover` (`Same`, `Hit`, `B`).
-/

namespace CollatzConjecture.S46HDSplit

open CollatzConjecture.PairedOrbitCover

/-- Orbit-joining for an arbitrary map `f`; `FSame shortcutStep` is `Same` by definition. -/
def FSame (f : ℕ → ℕ) (x y : ℕ) : Prop := ∃ i j : ℕ, f^[i] x = f^[j] y

section Generic

variable {f : ℕ → ℕ}

theorem fsame_refl (x : ℕ) : FSame f x x := ⟨0, 0, rfl⟩

theorem fsame_symm {x y : ℕ} (h : FSame f x y) : FSame f y x := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨j, i, h.symm⟩

theorem fsame_trans {x y z : ℕ} (h₁ : FSame f x y) (h₂ : FSame f y z) : FSame f x z := by
  obtain ⟨i, j, h₁⟩ := h₁
  obtain ⟨k, l, h₂⟩ := h₂
  refine ⟨i + k, j + l, ?_⟩
  calc f^[i + k] x = f^[k] (f^[i] x) := by rw [Nat.add_comm, Function.iterate_add_apply]
    _ = f^[k] (f^[j] y) := by rw [h₁]
    _ = f^[j] (f^[k] y) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
    _ = f^[j] (f^[l] z) := by rw [h₂]
    _ = f^[j + l] z := by rw [Function.iterate_add_apply]

/-- Generic Theorem 1, Corollary 1: `H ∧ D ↔ every positive number joins 1`, for any map. -/
theorem gen_hd_iff (B κ : ℕ → ℕ) (hB : ∀ p, 0 < p → 0 < B p) (hκ : ∀ p, 0 < p → 1 < κ p) :
    ((∀ n, 0 < n → FSame f n 1 ∨ ∃ p, 0 < p ∧ κ p ≤ n ∧ FSame f n (B p)) ∧
      (∀ p, 0 < p → ∃ n, 0 < n ∧ n < κ p ∧ FSame f (B p) n)) ↔
      ∀ n, 0 < n → FSame f n 1 := by
  constructor
  · rintro ⟨hH, hD⟩ n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases hH n hn with h | ⟨p, hp, hle, hs⟩
      · exact h
      · obtain ⟨m, hm, hlt, hs'⟩ := hD p hp
        exact fsame_trans (fsame_trans hs hs') (ih m (by omega) hm)
  · intro hall
    refine ⟨fun n hn => Or.inl (hall n hn), fun p hp => ⟨1, Nat.one_pos, hκ p hp, ?_⟩⟩
    exact fsame_trans (hall (B p) (hB p hp)) (fsame_refl 1)

/-- Generic per-class dichotomy: if `M` is least in its class and `B p` lies in that class,
then `κ p ≤ M` iff `D` fails at `p`. -/
theorem gen_le_iff_D_fails (B κ : ℕ → ℕ) {M p : ℕ} (hM : 0 < M)
    (hleast : ∀ m, 0 < m → m < M → ¬ FSame f m M) (hs : FSame f (B p) M) :
    κ p ≤ M ↔ ∀ n, 0 < n → n < κ p → ¬ FSame f (B p) n := by
  constructor
  · intro hle n hn hlt hn'
    exact hleast n hn (by omega) (fsame_trans (fsame_symm hn') hs)
  · intro hno
    by_contra hgt
    exact hno M hM (by omega) hs

end Generic

/-- `Same` is `FSame shortcutStep`. -/
theorem same_iff_fsame (x y : ℕ) : Same x y ↔ FSame shortcutStep x y := Iff.rfl

/-- `Hit n (n / 2^40 + 1)` unfolded to the threshold form `2^40 * p ≤ n`. -/
theorem hit_iff_threshold (n : ℕ) :
    Hit n (n / 2 ^ 40 + 1) ↔ Same n 1 ∨ ∃ p, 0 < p ∧ 2 ^ 40 * p ≤ n ∧ Same n (B p) := by
  have key : ∀ p, p < n / 2 ^ 40 + 1 ↔ 2 ^ 40 * p ≤ n := by
    intro p
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]
  constructor
  · intro h
    rcases h with h | ⟨p, hp, hlt, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, (key p).mp hlt, hs⟩
  · rintro (h | ⟨p, hp, hle, hs⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, (key p).mpr hle, hs⟩

/-- **Theorem 1, Corollary 1 (n-ac4534c879).** `H ∧ D` is equivalent to every positive number
joining `1`. An equivalence only: it proves neither `H` nor `D`. -/
theorem hd_iff_all_same_one :
    ((∀ n, 0 < n → Hit n (n / 2 ^ 40 + 1)) ∧
      (∀ p, 0 < p → ∃ n, 0 < n ∧ n < 2 ^ 40 * p ∧ Same (B p) n)) ↔
      ∀ n, 0 < n → Same n 1 := by
  have hB : ∀ p, 0 < p → 0 < B p := by
    intro p hp
    have : 2 ^ 63 ≤ 2 ^ 63 * p := Nat.le_mul_of_pos_right _ hp
    show 0 < 2 ^ 63 * p - 5
    omega
  have hκ : ∀ p, 0 < p → 1 < 2 ^ 40 * p := by
    intro p hp
    have : 2 ^ 40 ≤ 2 ^ 40 * p := Nat.le_mul_of_pos_right _ hp
    omega
  have g := gen_hd_iff (f := shortcutStep) B (fun p => 2 ^ 40 * p) hB hκ
  constructor
  · rintro ⟨hH, hD⟩
    exact g.mp ⟨fun n hn => (hit_iff_threshold n).mp (hH n hn), hD⟩
  · intro hall
    obtain ⟨hH, hD⟩ := g.mpr hall
    exact ⟨fun n hn => (hit_iff_threshold n).mpr (hH n hn), hD⟩

/-- **Per-class dichotomy (n-ac4534c879, Theorem 1).** For a class not containing `1` with least
positive member `M`: `H` holds on the whole class iff some `p > 0` has `B p` in the class and
`2^40 * p ≤ M`. -/
theorem class_H_iff {M : ℕ} (hM : 0 < M) (hnot : ¬ Same M 1)
    (hleast : ∀ m, 0 < m → m < M → ¬ Same m M) :
    (∀ n, 0 < n → Same n M → Hit n (n / 2 ^ 40 + 1)) ↔
      ∃ p, 0 < p ∧ Same (B p) M ∧ 2 ^ 40 * p ≤ M := by
  constructor
  · intro hH
    rcases (hit_iff_threshold M).mp (hH M hM (fsame_refl (f := shortcutStep) M)) with h | ⟨p, hp, hle, hs⟩
    · exact absurd h hnot
    · exact ⟨p, hp, fsame_symm (f := shortcutStep) hs, hle⟩
  · rintro ⟨p, hp, hs, hle⟩ n hn hnM
    have hMn : M ≤ n := by
      by_contra hlt
      exact hleast n hn (by omega) hnM
    exact (hit_iff_threshold n).mpr
      (Or.inr ⟨p, hp, by omega, fsame_trans (f := shortcutStep) hnM (fsame_symm (f := shortcutStep) hs)⟩)

/-- **Per-class dichotomy, D side.** Same hypotheses: `H` holds on the class iff `D` fails at some
`p > 0` with `B p` in the class. So each extra class breaks exactly one of `H` and `D`. -/
theorem class_H_iff_D_fails {M : ℕ} (hM : 0 < M) (hnot : ¬ Same M 1)
    (hleast : ∀ m, 0 < m → m < M → ¬ Same m M) :
    (∀ n, 0 < n → Same n M → Hit n (n / 2 ^ 40 + 1)) ↔
      ∃ p, 0 < p ∧ Same (B p) M ∧ ∀ n, 0 < n → n < 2 ^ 40 * p → ¬ Same (B p) n := by
  rw [class_H_iff hM hnot hleast]
  constructor
  · rintro ⟨p, hp, hs, hle⟩
    exact ⟨p, hp, hs,
      (gen_le_iff_D_fails (f := shortcutStep) B (fun p => 2 ^ 40 * p) hM hleast hs).mp hle⟩
  · rintro ⟨p, hp, hs, hno⟩
    exact ⟨p, hp, hs,
      (gen_le_iff_D_fails (f := shortcutStep) B (fun p => 2 ^ 40 * p) hM hleast hs).mpr hno⟩

end CollatzConjecture.S46HDSplit

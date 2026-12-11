import Collatz.Community.Ledger.ForwardOnE

/-!
# `Forward` only on `E` minus the free-crest family `FreeHalf`

Part lean-183ed1ab05cd (asked for by @DreamingOfClouds; source note n-dd92c92317).
`T = shortcutStep`, `Forward P` is `∀ u > 0, P (4u-1) → P (64u-1)`.

`FreeHalf u` says `u = 2v` with `v = 2^a m`, `m` odd and `3^a m ≡ 3 (mod 4)`.

* `iterate_pow_two`: `T^k (2^k z - 1) = 3^k z - 1` for `z ≥ 1`.
* `lower_meet`, `upper_meet`: the lower (upper) arms at `u = 2v` and at `v` meet:
  `T^(a+5) (8v-1) = T^(a+4) (4v-1)` and `T^(a+9) (128v-1) = T^(a+8) (64v-1)`.
* `rule_iff_half`: so for shortcut-invariant `P` the rule at `2v` is the rule at `v`.
* `forward_iff_on_E2`: by strong induction (with `ForwardThreeTransfer.three_iff`,
  `ForwardOnE.merge_iff`, `rule_iff_half`), `Forward P` iff the rule holds on
  `E2 = E \ FreeHalf`.
* `collatz_iff_forward_on_E2`: Collatz is equivalent to the rule for `ReachesOne` on `E2`.

The rule on `E2` stays open.
-/

namespace CollatzConjecture.ForwardFreeHalving

open DirectedFourTowerGap (Forward)

/-- The free-crest family: `u = 2 (2^a m)` with `m` odd and `3^a m ≡ 3 (mod 4)`. -/
def FreeHalf (u : ℕ) : Prop := ∃ a m : ℕ, m % 2 = 1 ∧ (3 ^ a * m) % 4 = 3 ∧ u = 2 * (2 ^ a * m)

private theorem odd_step' (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]
  omega

private theorem even_step' (n : ℕ) : shortcutStep (2 * n) = n := by
  unfold shortcutStep
  rw [if_pos (by rw [Nat.even_iff]; omega)]
  omega

private theorem step_two_sub_one (y : ℕ) (hy : 0 < y) : shortcutStep (2 * y - 1) = 3 * y - 1 := by
  rw [show 2 * y - 1 = 2 * (y - 1) + 1 by omega, odd_step']
  omega

/-- `T^k (2^k z - 1) = 3^k z - 1` for `z ≥ 1`. -/
theorem iterate_pow_two (k : ℕ) : ∀ z : ℕ, 0 < z →
    shortcutStep^[k] (2 ^ k * z - 1) = 3 ^ k * z - 1 := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply]
    have hpos : 0 < 2 ^ k * z := Nat.mul_pos (pow_pos (by norm_num) k) hz
    rw [show 2 ^ (k + 1) * z = 2 * (2 ^ k * z) by ring, step_two_sub_one _ hpos,
      show 3 * (2 ^ k * z) = 2 ^ k * (3 * z) by ring, ih (3 * z) (by omega),
      show 3 ^ k * (3 * z) = 3 ^ (k + 1) * z by ring]

/-- From `c ≡ 3 (mod 4)`: `T^2 (c-1) = T^2 (3c-1)`. -/
theorem two_meet (c : ℕ) (hc : c % 4 = 3) :
    shortcutStep^[2] (c - 1) = shortcutStep^[2] (3 * c - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = 4 * k + 3 := ⟨c / 4, by omega⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show 4 * k + 3 - 1 = 2 * (2 * k + 1) by omega, even_step', odd_step',
    show 3 * (4 * k + 3) - 1 = 2 * (2 * (3 * k + 2)) by omega, even_step', even_step']

private theorem c_mod (a m : ℕ) (h : (3 ^ a * m) % 4 = 3) : (3 ^ (a + 2) * m) % 4 = 3 := by
  rw [show 3 ^ (a + 2) * m = 9 * (3 ^ a * m) by ring]
  generalize 3 ^ a * m = x at h ⊢
  omega

private theorem c_mod81 (a m : ℕ) (h : (3 ^ a * m) % 4 = 3) :
    (81 * (3 ^ (a + 2) * m)) % 4 = 3 := by
  have h2 := c_mod a m h
  generalize 3 ^ (a + 2) * m = x at h2 ⊢
  omega

/-- Lower arms of `2v` and `v` meet, `v = 2^a m`. -/
theorem lower_meet {a m : ℕ} (hm : m % 2 = 1) (h : (3 ^ a * m) % 4 = 3) :
    shortcutStep^[a + 5] (4 * (2 * (2 ^ a * m)) - 1) =
      shortcutStep^[a + 4] (4 * (2 ^ a * m) - 1) := by
  have hm0 : 0 < m := by omega
  have hv : 0 < 2 ^ a * m := Nat.mul_pos (pow_pos (by norm_num) a) hm0
  have hc := c_mod a m h
  have L : shortcutStep^[a + 5] (4 * (2 * (2 ^ a * m)) - 1) =
      shortcutStep^[2] (3 * (3 ^ (a + 2) * m) - 1) := by
    rw [show a + 5 = 2 + (a + 2) + 1 by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one,
      ForwardThreeTransfer.lower_step _ hv,
      show 4 * (3 * (2 ^ a * m)) = 2 ^ (a + 2) * (3 * m) by ring,
      iterate_pow_two (a + 2) (3 * m) (by omega),
      show 3 ^ (a + 2) * (3 * m) = 3 * (3 ^ (a + 2) * m) by ring]
  have R : shortcutStep^[a + 4] (4 * (2 ^ a * m) - 1) =
      shortcutStep^[2] (3 ^ (a + 2) * m - 1) := by
    rw [show a + 4 = 2 + (a + 2) by omega, Function.iterate_add_apply,
      show 4 * (2 ^ a * m) = 2 ^ (a + 2) * m by ring,
      iterate_pow_two (a + 2) m hm0]
  rw [L, R, two_meet _ hc]

/-- Upper arms of `2v` and `v` meet, `v = 2^a m`. -/
theorem upper_meet {a m : ℕ} (hm : m % 2 = 1) (h : (3 ^ a * m) % 4 = 3) :
    shortcutStep^[a + 9] (64 * (2 * (2 ^ a * m)) - 1) =
      shortcutStep^[a + 8] (64 * (2 ^ a * m) - 1) := by
  have hm0 : 0 < m := by omega
  have hv : 0 < 2 ^ a * m := Nat.mul_pos (pow_pos (by norm_num) a) hm0
  have hc := c_mod81 a m h
  have L : shortcutStep^[a + 9] (64 * (2 * (2 ^ a * m)) - 1) =
      shortcutStep^[2] (3 * (81 * (3 ^ (a + 2) * m)) - 1) := by
    rw [show a + 9 = 2 + (a + 6) + 1 by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one,
      ForwardThreeTransfer.upper_step _ hv,
      show 64 * (3 * (2 ^ a * m)) = 2 ^ (a + 6) * (3 * m) by ring,
      iterate_pow_two (a + 6) (3 * m) (by omega),
      show 3 ^ (a + 6) * (3 * m) = 3 * (81 * (3 ^ (a + 2) * m)) by ring]
  have R : shortcutStep^[a + 8] (64 * (2 ^ a * m) - 1) =
      shortcutStep^[2] (81 * (3 ^ (a + 2) * m) - 1) := by
    rw [show a + 8 = 2 + (a + 6) by omega, Function.iterate_add_apply,
      show 64 * (2 ^ a * m) = 2 ^ (a + 6) * m by ring,
      iterate_pow_two (a + 6) m hm0,
      show 3 ^ (a + 6) * m = 81 * (3 ^ (a + 2) * m) by ring]
  rw [L, R, two_meet _ hc]

/-- For shortcut-invariant `P`, the rule at `2v` is the rule at `v = 2^a m`. -/
theorem rule_iff_half {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a m : ℕ}
    (hm : m % 2 = 1) (h : (3 ^ a * m) % 4 = 3) :
    (P (4 * (2 * (2 ^ a * m)) - 1) → P (64 * (2 * (2 ^ a * m)) - 1)) ↔
      (P (4 * (2 ^ a * m) - 1) → P (64 * (2 ^ a * m) - 1)) := by
  have lo : P (4 * (2 * (2 ^ a * m)) - 1) ↔ P (4 * (2 ^ a * m) - 1) := by
    calc _ ↔ P (shortcutStep^[a + 5] (4 * (2 * (2 ^ a * m)) - 1)) :=
          OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[a + 4] (4 * (2 ^ a * m) - 1)) := by rw [lower_meet hm h]
      _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  have up : P (64 * (2 * (2 ^ a * m)) - 1) ↔ P (64 * (2 ^ a * m) - 1) := by
    calc _ ↔ P (shortcutStep^[a + 9] (64 * (2 * (2 ^ a * m)) - 1)) :=
          OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[a + 8] (64 * (2 ^ a * m) - 1)) := by rw [upper_meet hm h]
      _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  rw [lo, up]

/-- The smaller residual source set: `E` minus `FreeHalf`. -/
def E2 (u : ℕ) : Prop := ForwardOnE.E u ∧ ¬ FreeHalf u

/-- **`Forward` only needs the sources in `E2`.** -/
theorem forward_iff_on_E2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Forward P ↔ ∀ u, E2 u → P (4 * u - 1) → P (64 * u - 1) := by
  constructor
  · intro fwd u hE h
    exact fwd u hE.1.1 h
  · intro rule u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu h
      by_cases h3 : 3 ∣ u
      · obtain ⟨q, rfl⟩ := h3
        have hq : 0 < q := by omega
        exact (ForwardThreeTransfer.three_iff inv q hq).mpr (ih (2 * q) (by omega) (by omega)) h
      · by_cases hmt : ∃ t, shortcutStep^[t + 2] (4 * u - 1) = shortcutStep^[t + 6] (64 * u - 1)
        · obtain ⟨t, ht⟩ := hmt
          exact (ForwardOnE.merge_iff inv u t ht).mp h
        · by_cases hf : FreeHalf u
          · obtain ⟨a, m, hm, ham, rfl⟩ := hf
            have hv : 0 < 2 ^ a * m := Nat.mul_pos (pow_pos (by norm_num) a) (by omega)
            exact (rule_iff_half inv hm ham).mpr (ih (2 ^ a * m) (by omega) hv) h
          · push_neg at hmt
            exact rule u ⟨⟨hu, h3, hmt⟩, hf⟩ h

/-- **Collatz ⇔ the directed rule for `ReachesOne` on `E2`.** -/
theorem collatz_iff_forward_on_E2 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u, E2 u → ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1) := by
  rw [DirectedFourForwardCover.collatz_iff_forward,
    forward_iff_on_E2 OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

#print axioms collatz_iff_forward_on_E2

end CollatzConjecture.ForwardFreeHalving

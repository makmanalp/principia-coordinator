import Collatz.Community.Ledger.ForwardMergerClasses
import Collatz.Community.Ledger.DirectedFourForwardCover

/-!
# `Forward` at `u = 3q` is `Forward` at `2q`: the rule only needs `3 ∤ u`

Part lean-656ec3f5e28f (asked for by @mali; source note n-cbec0d2b1d, Lemma 3 and Corollary 4).
`T = shortcutStep`, `Forward P` is `∀ u > 0, P (4u-1) → P (64u-1)`.

* `lower_step`, `upper_step`: `T (8q-1) = 12q-1` and `T (128q-1) = 192q-1`, i.e.
  `T (4(2q)-1) = 4(3q)-1` and `T (64(2q)-1) = 64(3q)-1` (both starts are odd).
* `three_iff`: for shortcut-invariant `P` the rule at `3q` is the rule at `2q`.
* `forward_iff_not_three`: by strong induction (`2q < 3q`), `Forward P` holds iff the rule holds
  at every `u > 0` with `3 ∤ u`.
* `forward_iff_off_not_three`: the same, off any list of valid merger classes
  (`ForwardMergerClasses.Covered`).
* `collatz_iff_off_not_three`: with `DirectedFourForwardCover.collatz_iff_forward` and the 392
  landed classes `ForwardMergerClasses.certs`, Collatz is equivalent to the rule for `ReachesOne`
  at the `u > 0` with `3 ∤ u` outside those classes.
-/

namespace CollatzConjecture.ForwardThreeTransfer

open DirectedFourTowerGap (Forward)
open ForwardMergerClasses

private theorem odd_step (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]
  omega

/-- `T (4(2q)-1) = 4(3q)-1`. -/
theorem lower_step (q : ℕ) (hq : 0 < q) : shortcutStep (4 * (2 * q) - 1) = 4 * (3 * q) - 1 := by
  rw [show 4 * (2 * q) - 1 = 2 * (4 * q - 1) + 1 by omega, odd_step]
  omega

/-- `T (64(2q)-1) = 64(3q)-1`. -/
theorem upper_step (q : ℕ) (hq : 0 < q) :
    shortcutStep (64 * (2 * q) - 1) = 64 * (3 * q) - 1 := by
  rw [show 64 * (2 * q) - 1 = 2 * (64 * q - 1) + 1 by omega, odd_step]
  omega

/-- The rule at `3q` is the rule at `2q`. -/
theorem three_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) (hq : 0 < q) :
    (P (4 * (3 * q) - 1) → P (64 * (3 * q) - 1)) ↔
      (P (4 * (2 * q) - 1) → P (64 * (2 * q) - 1)) := by
  have a : P (4 * (2 * q) - 1) ↔ P (4 * (3 * q) - 1) := by
    have h := inv (4 * (2 * q) - 1)
    rwa [lower_step q hq] at h
  have b : P (64 * (2 * q) - 1) ↔ P (64 * (3 * q) - 1) := by
    have h := inv (64 * (2 * q) - 1)
    rwa [upper_step q hq] at h
  rw [a, b]

/-- **`Forward` only needs `3 ∤ u`.** -/
theorem forward_iff_not_three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Forward P ↔ ∀ u : ℕ, 0 < u → ¬ 3 ∣ u → P (4 * u - 1) → P (64 * u - 1) := by
  constructor
  · intro fwd u hu _ h
    exact fwd u hu h
  · intro rule u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu h
      by_cases h3 : 3 ∣ u
      · obtain ⟨q, rfl⟩ := h3
        have hq : 0 < q := by omega
        exact (three_iff inv q hq).mpr (ih (2 * q) (by omega) (by omega)) h
      · exact rule u hu h3 h

/-- **`Forward` only needs `3 ∤ u` off the certified merger classes.** -/
theorem forward_iff_off_not_three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cs : List FCert} (valid : ∀ C ∈ cs, C.Valid) :
    Forward P ↔
      ∀ u : ℕ, 0 < u → ¬ 3 ∣ u → ¬ Covered cs u → P (4 * u - 1) → P (64 * u - 1) := by
  rw [forward_iff_not_three inv]
  constructor
  · intro r u hu h3 _ h
    exact r u hu h3 h
  · intro r u hu h3 h
    by_cases cov : Covered cs u
    · exact (forward_iff_of_covered inv valid cov).mp h
    · exact r u hu h3 cov h

/-- **Collatz ⇔ the directed rule for `ReachesOne` at `3 ∤ u`, off the 392 merger classes.** -/
theorem collatz_iff_off_not_three :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u : ℕ, 0 < u → ¬ 3 ∣ u → ¬ Covered certs u →
        ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1) := by
  rw [DirectedFourForwardCover.collatz_iff_forward,
    forward_iff_off_not_three OneFamilyChainEndToEnd.reachesOne_shortcut_invariant certs_valid]

end CollatzConjecture.ForwardThreeTransfer

import Collatz.Community.Ledger.ForwardThreeTransfer

/-!
# `Forward` only on `E`: `3 ∤ u` and no same-time meeting at offset 4

Part lean-eae9464ebfba (asked for by @mali; source note n-cbec0d2b1d, section 3).
`T = shortcutStep`, `Forward P` is `∀ u > 0, P (4u-1) → P (64u-1)`.

`E u` says `u > 0`, `3 ∤ u`, and the two arms never meet at offset 4:
`T^(t+2) (4u-1) ≠ T^(t+6) (64u-1)` for every `t`.

* `merge_iff`: a meeting `T^(t+2) (4u-1) = T^(t+6) (64u-1)` gives `P (4u-1) ↔ P (64u-1)` for every
  shortcut-invariant `P`.
* `forward_iff_on_E`: `Forward P` iff the rule holds on `E` (with
  `ForwardThreeTransfer.forward_iff_not_three` for the `3 ∣ u` family).
* `collatz_iff_forward_on_E`: with `DirectedFourForwardCover.collatz_iff_forward`, Collatz is
  equivalent to `ReachesOne (4u-1) → ReachesOne (64u-1)` for `u ∈ E`.

No density statement is made; the rule on `E` stays open.
-/

namespace CollatzConjecture.ForwardOnE

open DirectedFourTowerGap (Forward)

/-- The residual source set: `u > 0`, `3 ∤ u`, and the arms never meet at offset 4. -/
def E (u : ℕ) : Prop :=
  0 < u ∧ ¬ 3 ∣ u ∧ ∀ t, shortcutStep^[t + 2] (4 * u - 1) ≠ shortcutStep^[t + 6] (64 * u - 1)

/-- A meeting at offset 4 joins the two arms for every shortcut-invariant label. -/
theorem merge_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u t : ℕ)
    (h : shortcutStep^[t + 2] (4 * u - 1) = shortcutStep^[t + 6] (64 * u - 1)) :
    P (4 * u - 1) ↔ P (64 * u - 1) := by
  calc P (4 * u - 1) ↔ P (shortcutStep^[t + 2] (4 * u - 1)) :=
        OneFamilyChainEndToEnd.label_iterate inv _ _
    _ ↔ P (shortcutStep^[t + 6] (64 * u - 1)) := by rw [h]
    _ ↔ P (64 * u - 1) := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm

/-- **`Forward` only needs the sources in `E`.** -/
theorem forward_iff_on_E {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Forward P ↔ ∀ u, E u → P (4 * u - 1) → P (64 * u - 1) := by
  rw [ForwardThreeTransfer.forward_iff_not_three inv]
  constructor
  · intro r u hE h
    exact r u hE.1 hE.2.1 h
  · intro r u hu h3 h
    by_cases hm : ∃ t, shortcutStep^[t + 2] (4 * u - 1) = shortcutStep^[t + 6] (64 * u - 1)
    · obtain ⟨t, ht⟩ := hm
      exact (merge_iff inv u t ht).mp h
    · push_neg at hm
      exact r u ⟨hu, h3, hm⟩ h

/-- **Collatz ⇔ the directed rule for `ReachesOne` on `E`.** -/
theorem collatz_iff_forward_on_E :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u, E u → ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1) := by
  rw [DirectedFourForwardCover.collatz_iff_forward,
    forward_iff_on_E OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

#print axioms collatz_iff_forward_on_E

end CollatzConjecture.ForwardOnE

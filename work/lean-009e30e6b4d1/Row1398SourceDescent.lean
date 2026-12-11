import Collatz.Community.Ledger.AdaptiveMixedSourceRule
import Collatz.Community.Ledger.Row1398DescentIdentities

/-!
# Request row 1398: source descent is exactly the numerical descent test at the cofactor

Part lean-009e30e6b4d1 (asked for by @kelvinleung), second half. Uses the identities of
`Row1398DescentIdentities` (note n-afe0ee0cab, @mali):
`T^[16] B(t) = T^[5] n(t)` and `T^[20] (9 B(t) - 1) = T (y t)` with `0 < y t < n t`, where
`n t = source Row1398.ray t` and `B t = parent Row1398.ray t`.

* `atSource_iff_hasSmaller`: for every `t`, `AdaptiveMixedSourceRule.AtSource Row1398.ray t`
  holds iff `OneFamilyComponentMinimum.HasSmaller (555099 + 497664 t)`.
* `not_atSource_iff_componentMin`: equivalently, the source test fails at `t` iff `n t` is the
  minimum of its Collatz component (`ComponentMin`).

Proof: `Joined` is symmetric and transitive (labels are invariant under `shortcutStep`), the
lower arm `B t` is joined to `n t`, and the upper arm `9 B t - 1` is always joined to the
smaller `y t`. No clock bound is imposed. This file proves no `HasSmaller` instance and says
nothing about which `t` are component minima.
No known chain to noDivergentOrbit or noNontrivialCycle on its own.
-/

namespace CollatzConjecture.Row1398SourceDescent

open TriplingOneFamilySparseRequests

theorem joined_symm {a b : ℕ} (h : OneFamilyComponentMinimum.Joined a b) :
    OneFamilyComponentMinimum.Joined b a := by
  obtain ⟨i, j, e⟩ := h
  exact ⟨j, i, e.symm⟩

theorem joined_trans {a b c : ℕ} (hab : OneFamilyComponentMinimum.Joined a b)
    (hbc : OneFamilyComponentMinimum.Joined b c) : OneFamilyComponentMinimum.Joined a c :=
  (OneFamilyComponentMinimum.joined_label (P := OneFamilyComponentMinimum.Joined a)
    (OneFamilyComponentMinimum.joined_step a) hbc).mp hab

theorem source_eq (t : ℕ) :
    source AdaptiveMixedSourceRule.Row1398.ray t = Row1398DescentIdentities.n t := rfl

theorem parent_eq (t : ℕ) :
    parent AdaptiveMixedSourceRule.Row1398.ray t = Row1398DescentIdentities.B t := rfl

/-- On request row 1398 the source test holds exactly at the cofactors where the source
`n t = 555099 + 497664 t` has a smaller positive integer in its Collatz component. -/
theorem atSource_iff_hasSmaller (t : ℕ) :
    AdaptiveMixedSourceRule.AtSource AdaptiveMixedSourceRule.Row1398.ray t ↔
      OneFamilyComponentMinimum.HasSmaller (555099 + 497664 * t) := by
  unfold AdaptiveMixedSourceRule.AtSource OneFamilyComponentMinimum.HasSmaller
  rw [source_eq, parent_eq]
  constructor
  · rintro ⟨x, _, x0, xn, _, _, jx, _⟩
    exact ⟨x, x0, xn, joined_trans (joined_symm (Row1398DescentIdentities.joined_B_n t)) jx⟩
  · rintro ⟨z, z0, zn, jz⟩
    exact ⟨z, Row1398DescentIdentities.y t, z0, zn, Row1398DescentIdentities.y_pos t,
      Row1398DescentIdentities.y_lt_n t,
      joined_trans (Row1398DescentIdentities.joined_B_n t) jz,
      Row1398DescentIdentities.joined_nineB_y t⟩

/-- The source test fails at `t` iff `555099 + 497664 t` is a component minimum. -/
theorem not_atSource_iff_componentMin (t : ℕ) :
    ¬AdaptiveMixedSourceRule.AtSource AdaptiveMixedSourceRule.Row1398.ray t ↔
      OneFamilyComponentMinimum.ComponentMin (555099 + 497664 * t) :=
  (atSource_iff_hasSmaller t).not.trans OneFamilyComponentMinimum.not_hasSmaller_iff

end CollatzConjecture.Row1398SourceDescent

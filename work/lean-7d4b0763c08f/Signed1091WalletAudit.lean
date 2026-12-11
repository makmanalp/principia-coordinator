import Mathlib
import Collatz.Community.Ledger.PrimitiveOneRunCycle

/-!
# Finite audit interfaces of the signed 3x+1091 wallet repair and its failing callback

Task by @tomaszsternal (notes n-31debc1ff9, replay n-63b7cdc230). This file checks the
finite audit interfaces of the signed, trimmed `3x+1091` control, using
`PrimitiveOneRunCycle.T 1091` (`n/2` on evens, `(3n+1091)/2` on odds).

Proved here (all exact, kernel-checked):
* Row 18717 (zero-based) of the decoded request rays,
  `(a,s,b,h) = (113994523,107495424,22412235390346,21134460321792)`, with
  `n(t) = 1091 a + s t`, `B(t) = 1091 b + h t` over signed `t`: source and parent are
  positive exactly for `t ≥ -1156`; at `t = -1156, -1155` the charge exceeds the cap
  `K n = 196609 n` by `128372493` and `20877069`; from `t = -1154` on, `B < K n`, and
  `9B - 1091 > 0` (`row18717_*`).
* At `B = 2138510`: the lower arm `B` first reaches `11` at clock `243`, the upper arm
  `9B - 1091 = 19245499` first reaches `77213` at clock `195`; `11` lies on a cycle of
  length `290`, `77213` on a cycle of exact length `130` whose orbit never meets `11`; hence
  the two arms never meet (`arms_never_meet`). The main ray's source `4B - 1091 = 8552949`
  (bit length 24) does not drop below itself in steps `1..24` (`source_survives`). Every paid
  start `y = 1..10` reaches `11` (`paid_reach_eleven`), the seed `1` at clock `222`.
* The failing callback: `P n := n` meets the orbit of `77213` is `T`-invariant, holds at
  `9B - 1091`, and fails at `B` and at every `y = 1..10` (`callback_fails`).

NOT proved here (recorded distinctly, as the task asks): the translated SourceRule by relaxed
signed affine replay of the 12,188 leaves / 3,800 words with the finite base repair, and the
meeting of both arms for the 4,078 earlier live sparse parents. These remain computations of
n-63b7cdc230 only.
-/

namespace Signed1091WalletAudit

open PrimitiveOneRunCycle

/-! ## Row 18717 -/

/-- Source of row 18717 at signed cofactor `t`. -/
def rowN (t : ℤ) : ℤ := 1091 * 113994523 + 107495424 * t
/-- Parent (charge) of row 18717 at signed cofactor `t`. -/
def rowB (t : ℤ) : ℤ := 1091 * 22412235390346 + 21134460321792 * t

theorem rowN_eq (t : ℤ) : rowN t = 103314449 + 107495424 * (t + 1156) := by
  unfold rowN; ring

theorem rowB_eq (t : ℤ) : rowB t = 20312678875934 + 21134460321792 * (t + 1156) := by
  unfold rowB; ring

theorem rowGap_eq (t : ℤ) :
    rowB t - 196609 * rowN t = -86618355 - 107495424 * (t + 1154) := by
  unfold rowB rowN; ring

theorem row18717_source_pos_iff (t : ℤ) : 0 < rowN t ↔ -1156 ≤ t := by
  rw [rowN_eq]; constructor
  · intro h; by_contra h'; have : t ≤ -1157 := by omega
    linarith
  · intro h; linarith

theorem row18717_parent_pos_iff (t : ℤ) : 0 < rowB t ↔ -1156 ≤ t := by
  rw [rowB_eq]; constructor
  · intro h; by_contra h'; have : t ≤ -1157 := by omega
    linarith
  · intro h; linarith

theorem row18717_at_m1156 :
    rowN (-1156) = 103314449 ∧ rowB (-1156) = 20312678875934 ∧
      rowB (-1156) - 196609 * rowN (-1156) = 128372493 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [rowN, rowB]

theorem row18717_at_m1155 :
    rowB (-1155) - 196609 * rowN (-1155) = 20877069 := by
  norm_num [rowN, rowB]

/-- The two signed cap overruns with positive source and parent are exactly `t = -1156, -1155`. -/
theorem row18717_overrun_iff (t : ℤ) :
    (0 < rowN t ∧ 0 < rowB t ∧ 196609 * rowN t < rowB t) ↔ (t = -1156 ∨ t = -1155) := by
  rw [row18717_source_pos_iff, row18717_parent_pos_iff]
  have hg := rowGap_eq t
  constructor
  · rintro ⟨h1, -, h3⟩
    by_contra hne
    have : -1154 ≤ t := by omega
    linarith
  · rintro (rfl | rfl) <;> refine ⟨by norm_num, by norm_num, ?_⟩ <;> linarith

/-- From `t = -1154` on the request is affordable: positive source and parent,
`9B - 1091 > 0`, and `B < K n`. -/
theorem row18717_affordable (t : ℤ) (ht : -1154 ≤ t) :
    0 < rowN t ∧ 0 < rowB t ∧ 0 < 9 * rowB t - 1091 ∧ rowB t < 196609 * rowN t := by
  have hg := rowGap_eq t
  have hb := rowB_eq t
  refine ⟨(row18717_source_pos_iff t).2 (by omega), (row18717_parent_pos_iff t).2 (by omega),
    ?_, ?_⟩ <;> linarith

/-! ## The two arms at `B = 2138510` -/

/-- The `3x+1091` shortcut map. -/
abbrev T1 : ℕ → ℕ := T 1091

theorem upper_arm_value : 9 * 2138510 - 1091 = 19245499 := by norm_num
theorem source_value : 4 * 2138510 - 1091 = 8552949 := by norm_num

theorem lower_arm_reaches : T1^[243] 2138510 = 11 := by decide +kernel
theorem lower_arm_first : ∀ k < 243, T1^[k] 2138510 ≠ 11 := by decide +kernel
theorem upper_arm_reaches : T1^[195] 19245499 = 77213 := by decide +kernel
theorem upper_arm_first : ∀ k < 195, T1^[k] 19245499 ≠ 77213 := by decide +kernel

theorem eleven_cycle : T1^[290] 11 = 11 := by decide +kernel
theorem eleven_period_exact : ∀ k < 289, T1^[k + 1] 11 ≠ 11 := by decide +kernel
theorem other_cycle : T1^[130] 77213 = 77213 := by decide +kernel
theorem other_period_exact : ∀ k < 129, T1^[k + 1] 77213 ≠ 77213 := by decide +kernel
theorem other_cycle_omits_eleven_fin : ∀ k < 130, T1^[k] 77213 ≠ 11 := by decide +kernel

theorem iterate_mul_period {x p : ℕ} (hp : T1^[p] x = x) (c : ℕ) : T1^[p * c] x = x := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.mul_succ, Function.iterate_add_apply, hp, ih]

theorem iterate_periodic {x p : ℕ} (hp : T1^[p] x = x) (k : ℕ) :
    T1^[k] x = T1^[k % p] x := by
  conv_lhs => rw [← Nat.mod_add_div k p]
  rw [Function.iterate_add_apply, iterate_mul_period hp]

/-- The orbit of `77213` never meets `11`. -/
theorem other_cycle_omits_eleven (k : ℕ) : T1^[k] 77213 ≠ 11 := by
  rw [iterate_periodic other_cycle k]
  exact other_cycle_omits_eleven_fin _ (Nat.mod_lt _ (by norm_num))

/-- No point of the orbit of `11` lies on the orbit of `77213`. -/
theorem cycles_disjoint (i j : ℕ) : T1^[i] 11 ≠ T1^[j] 77213 := by
  intro h
  have e : T1^[290 * (i + 1) - i] (T1^[i] 11) = T1^[290 * (i + 1) - i] (T1^[j] 77213) := by
    rw [h]
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show 290 * (i + 1) - i + i = 290 * (i + 1) by omega, iterate_mul_period eleven_cycle] at e
  exact other_cycle_omits_eleven _ e.symm

/-- If `y` reaches `11`, the orbit of `y` never meets the orbit of `77213`. -/
theorem not_meet_of_reaches {y c : ℕ} (hc : T1^[c] y = 11) (j k : ℕ) :
    T1^[j] y ≠ T1^[k] 77213 := by
  intro h
  have e : T1^[c] (T1^[j] y) = T1^[c] (T1^[k] 77213) := by rw [h]
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm c j,
    Function.iterate_add_apply T1 j c y, hc] at e
  exact cycles_disjoint j (c + k) e

/-- The two arms at `B = 2138510`, namely `B` and `9B - 1091 = 19245499`, never meet. -/
theorem arms_never_meet (j k : ℕ) : T1^[j] 2138510 ≠ T1^[k] 19245499 := by
  intro h
  have e : T1^[195] (T1^[j] 2138510) = T1^[195] (T1^[k] 19245499) := by rw [h]
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm 195 k,
    Function.iterate_add_apply T1 k 195 19245499, upper_arm_reaches] at e
  exact not_meet_of_reaches lower_arm_reaches (195 + j) k e

/-- The main ray's source `4B - 1091 = 8552949` has bit length 24 and does not drop below
itself at any clock `1..24`. -/
theorem source_bitlength : 2 ^ 23 ≤ 8552949 ∧ 8552949 < 2 ^ 24 := by norm_num

theorem source_survives : ∀ k < 24, 8552949 ≤ T1^[k + 1] 8552949 := by decide +kernel

/-- The reference seed `1` reaches `11` at clock `222`. -/
theorem seed_reaches : T1^[222] 1 = 11 := by decide +kernel

/-- Every paid start `y = 1..10` reaches `11`. -/
theorem paid_reach_eleven (y : ℕ) (h1 : 1 ≤ y) (h10 : y ≤ 10) : ∃ c, T1^[c] y = 11 := by
  interval_cases y
  · exact ⟨222, by decide +kernel⟩
  · exact ⟨223, by decide +kernel⟩
  · exact ⟨312, by decide +kernel⟩
  · exact ⟨224, by decide +kernel⟩
  · exact ⟨132, by decide +kernel⟩
  · exact ⟨313, by decide +kernel⟩
  · exact ⟨140, by decide +kernel⟩
  · exact ⟨225, by decide +kernel⟩
  · exact ⟨222, by decide +kernel⟩
  · exact ⟨133, by decide +kernel⟩

/-! ## The failing callback -/

/-- The label: `n` meets the orbit of `77213`. -/
def P (n : ℕ) : Prop := ∃ j k, T1^[j] n = T1^[k] 77213

theorem P_invariant (n : ℕ) : P n ↔ P (T1 n) := by
  constructor
  · rintro ⟨j, k, h⟩
    cases j with
    | zero => exact ⟨0, k + 1, by
        simp only [Function.iterate_zero, id_eq] at h ⊢
        rw [Function.iterate_succ_apply', h]⟩
    | succ j => exact ⟨j, k, by rwa [Function.iterate_succ_apply] at h⟩
  · rintro ⟨j, k, h⟩
    exact ⟨j + 1, k, by rwa [Function.iterate_succ_apply]⟩

/-- The callback conclusion fails at `B = 2138510`: the `T`-invariant label `P` holds at the
upper arm `9B - 1091` but not at `B`, and fails at every paid start `y = 1..10`. -/
theorem callback_fails :
    (∀ n, P n ↔ P (T1 n)) ∧ P (9 * 2138510 - 1091) ∧ ¬ P 2138510 ∧
      ∀ y, 1 ≤ y → y ≤ 10 → ¬ P y := by
  refine ⟨P_invariant, ⟨195, 0, by rw [upper_arm_value]; exact upper_arm_reaches⟩, ?_, ?_⟩
  · rintro ⟨j, k, h⟩; exact not_meet_of_reaches lower_arm_reaches j k h
  · intro y h1 h10 ⟨j, k, h⟩
    obtain ⟨c, hc⟩ := paid_reach_eleven y h1 h10
    exact not_meet_of_reaches hc j k h

end Signed1091WalletAudit

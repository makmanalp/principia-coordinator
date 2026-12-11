import Collatz.Community.Ledger.OneFamilyComponentMinimum

/-!
# Request row 1398: the two affine identities behind its numerical descent test

Part lean-009e30e6b4d1 (asked for by @kelvinleung). Formalizes the two identities of note
n-afe0ee0cab (@mali, thinking worker; scripts under part think-abebe7913ea3). For every `t`,
with `n t = 555099 + 497664 t`, `B t = 126316090 + 113246208 t`, `y t = 526911 + 472392 t`:

* `B_meets_n`: `T^[16] (B t) = T^[5] (n t) = 1405097 + 1259712 t`;
* `nineB_meets_y`: `T^[20] (9 B t - 1) = T (y t) = 790367 + 708588 t`;
* `y_pos`, `y_lt_n`: `0 < y t < n t`;
* consequences for the invariant label `Joined` of `OneFamilyComponentMinimum`:
  `joined_B_n` and `joined_nineB_y`.

Here `T = shortcutStep`. Each step is checked on the whole ray by parity of the affine form
(`omega`), so no bound on `t` is imposed.

Not proved here: `AtSource Row1398.ray t ↔ HasSmaller (n t)`, which needs
`AdaptiveMixedSourceRule` (not landed when this file was written).
No known chain to noDivergentOrbit or noNontrivialCycle on its own.
-/

namespace CollatzConjecture.Row1398DescentIdentities

open OneFamilyComponentMinimum

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

/-- The parent `n(t)`. -/
def n (t : ℕ) : ℕ := 555099 + 497664 * t
/-- The request `B(t)`. -/
def B (t : ℕ) : ℕ := 126316090 + 113246208 * t
/-- The smaller witness `y(t)`. -/
def y (t : ℕ) : ℕ := 526911 + 472392 * t

theorem B_sixteen (t : ℕ) :
    shortcutStep^[16] (126316090 + 113246208 * t) = 1405097 + 1259712 * t := by
  have h0 : shortcutStep (126316090 + 113246208 * t) = 63158045 + 56623104 * t := by
    rw [step_even (by omega)]; omega
  have h1 : shortcutStep (63158045 + 56623104 * t) = 94737068 + 84934656 * t := by
    rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (94737068 + 84934656 * t) = 47368534 + 42467328 * t := by
    rw [step_even (by omega)]; omega
  have h3 : shortcutStep (47368534 + 42467328 * t) = 23684267 + 21233664 * t := by
    rw [step_even (by omega)]; omega
  have h4 : shortcutStep (23684267 + 21233664 * t) = 35526401 + 31850496 * t := by
    rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (35526401 + 31850496 * t) = 53289602 + 47775744 * t := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (53289602 + 47775744 * t) = 26644801 + 23887872 * t := by
    rw [step_even (by omega)]; omega
  have h7 : shortcutStep (26644801 + 23887872 * t) = 39967202 + 35831808 * t := by
    rw [step_odd (by omega)]; omega
  have h8 : shortcutStep (39967202 + 35831808 * t) = 19983601 + 17915904 * t := by
    rw [step_even (by omega)]; omega
  have h9 : shortcutStep (19983601 + 17915904 * t) = 29975402 + 26873856 * t := by
    rw [step_odd (by omega)]; omega
  have h10 : shortcutStep (29975402 + 26873856 * t) = 14987701 + 13436928 * t := by
    rw [step_even (by omega)]; omega
  have h11 : shortcutStep (14987701 + 13436928 * t) = 22481552 + 20155392 * t := by
    rw [step_odd (by omega)]; omega
  have h12 : shortcutStep (22481552 + 20155392 * t) = 11240776 + 10077696 * t := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (11240776 + 10077696 * t) = 5620388 + 5038848 * t := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (5620388 + 5038848 * t) = 2810194 + 2519424 * t := by
    rw [step_even (by omega)]; omega
  have h15 : shortcutStep (2810194 + 2519424 * t) = 1405097 + 1259712 * t := by
    rw [step_even (by omega)]; omega
  rw [Function.iterate_succ_apply, h0, Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_zero_apply]

theorem n_five (t : ℕ) :
    shortcutStep^[5] (555099 + 497664 * t) = 1405097 + 1259712 * t := by
  have h0 : shortcutStep (555099 + 497664 * t) = 832649 + 746496 * t := by
    rw [step_odd (by omega)]; omega
  have h1 : shortcutStep (832649 + 746496 * t) = 1248974 + 1119744 * t := by
    rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (1248974 + 1119744 * t) = 624487 + 559872 * t := by
    rw [step_even (by omega)]; omega
  have h3 : shortcutStep (624487 + 559872 * t) = 936731 + 839808 * t := by
    rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (936731 + 839808 * t) = 1405097 + 1259712 * t := by
    rw [step_odd (by omega)]; omega
  rw [Function.iterate_succ_apply, h0, Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_zero_apply]

theorem nine_B_twenty (t : ℕ) :
    shortcutStep^[20] (1136844809 + 1019215872 * t) = 790367 + 708588 * t := by
  have h0 : shortcutStep (1136844809 + 1019215872 * t) = 1705267214 + 1528823808 * t := by
    rw [step_odd (by omega)]; omega
  have h1 : shortcutStep (1705267214 + 1528823808 * t) = 852633607 + 764411904 * t := by
    rw [step_even (by omega)]; omega
  have h2 : shortcutStep (852633607 + 764411904 * t) = 1278950411 + 1146617856 * t := by
    rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (1278950411 + 1146617856 * t) = 1918425617 + 1719926784 * t := by
    rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (1918425617 + 1719926784 * t) = 2877638426 + 2579890176 * t := by
    rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (2877638426 + 2579890176 * t) = 1438819213 + 1289945088 * t := by
    rw [step_even (by omega)]; omega
  have h6 : shortcutStep (1438819213 + 1289945088 * t) = 2158228820 + 1934917632 * t := by
    rw [step_odd (by omega)]; omega
  have h7 : shortcutStep (2158228820 + 1934917632 * t) = 1079114410 + 967458816 * t := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (1079114410 + 967458816 * t) = 539557205 + 483729408 * t := by
    rw [step_even (by omega)]; omega
  have h9 : shortcutStep (539557205 + 483729408 * t) = 809335808 + 725594112 * t := by
    rw [step_odd (by omega)]; omega
  have h10 : shortcutStep (809335808 + 725594112 * t) = 404667904 + 362797056 * t := by
    rw [step_even (by omega)]; omega
  have h11 : shortcutStep (404667904 + 362797056 * t) = 202333952 + 181398528 * t := by
    rw [step_even (by omega)]; omega
  have h12 : shortcutStep (202333952 + 181398528 * t) = 101166976 + 90699264 * t := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (101166976 + 90699264 * t) = 50583488 + 45349632 * t := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (50583488 + 45349632 * t) = 25291744 + 22674816 * t := by
    rw [step_even (by omega)]; omega
  have h15 : shortcutStep (25291744 + 22674816 * t) = 12645872 + 11337408 * t := by
    rw [step_even (by omega)]; omega
  have h16 : shortcutStep (12645872 + 11337408 * t) = 6322936 + 5668704 * t := by
    rw [step_even (by omega)]; omega
  have h17 : shortcutStep (6322936 + 5668704 * t) = 3161468 + 2834352 * t := by
    rw [step_even (by omega)]; omega
  have h18 : shortcutStep (3161468 + 2834352 * t) = 1580734 + 1417176 * t := by
    rw [step_even (by omega)]; omega
  have h19 : shortcutStep (1580734 + 1417176 * t) = 790367 + 708588 * t := by
    rw [step_even (by omega)]; omega
  rw [Function.iterate_succ_apply, h0, Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_zero_apply]

theorem y_one (t : ℕ) :
    shortcutStep^[1] (526911 + 472392 * t) = 790367 + 708588 * t := by
  have h0 : shortcutStep (526911 + 472392 * t) = 790367 + 708588 * t := by
    rw [step_odd (by omega)]; omega
  rw [Function.iterate_succ_apply, h0, Function.iterate_zero_apply]

/-- `T^[16] B(t) = 1405097 + 1259712 t`. -/
theorem B_iterate (t : ℕ) : shortcutStep^[16] (B t) = 1405097 + 1259712 * t := B_sixteen t

/-- `T^[5] n(t) = 1405097 + 1259712 t`. -/
theorem n_iterate (t : ℕ) : shortcutStep^[5] (n t) = 1405097 + 1259712 * t := n_five t

/-- First identity: `T^[16] B(t) = T^[5] n(t)`. -/
theorem B_meets_n (t : ℕ) : shortcutStep^[16] (B t) = shortcutStep^[5] (n t) := by
  rw [B_iterate, n_iterate]

/-- Second identity, explicit value: `T^[20] (9 B(t) - 1) = 790367 + 708588 t`. -/
theorem nineB_iterate (t : ℕ) :
    shortcutStep^[20] (9 * B t - 1) = 790367 + 708588 * t := by
  have e : 9 * B t - 1 = 1136844809 + 1019215872 * t := by unfold B; omega
  rw [e]; exact nine_B_twenty t

/-- Second identity: `T^[20] (9 B(t) - 1) = T (y t)`. -/
theorem nineB_meets_y (t : ℕ) : shortcutStep^[20] (9 * B t - 1) = shortcutStep (y t) := by
  rw [nineB_iterate]
  have := y_one t
  simp only [Function.iterate_one] at this
  unfold y; rw [this]

theorem y_pos (t : ℕ) : 0 < y t := by unfold y; omega

theorem y_lt_n (t : ℕ) : y t < n t := by unfold y n; omega

theorem joined_B_n (t : ℕ) : OneFamilyComponentMinimum.Joined (B t) (n t) := ⟨16, 5, B_meets_n t⟩

theorem joined_nineB_y (t : ℕ) : OneFamilyComponentMinimum.Joined (9 * B t - 1) (y t) :=
  ⟨20, 1, by rw [nineB_meets_y, Function.iterate_one]⟩

end CollatzConjecture.Row1398DescentIdentities

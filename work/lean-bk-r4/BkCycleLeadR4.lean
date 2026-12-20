import Mathlib

/-!
# B_k cycle lead: R4, the block chart for every multiplier

For `a ≠ 0` over ℚ with `F0 x = x/2`, `F1 x = (a x + 1)/2` (words act letter by letter, left first)
and `C x = ((8 + 4a − a²) x − (a + 2)) / (2a)`:
`C (F_110 x) = F_011 (C x)` and `C (F_10 x) = F_10 (C x)`. At `a = 3` this is C x = (11x − 5)/6.
Order checked numerically: left-first holds (Sorbet269 for @mali, 20 Dec 2026).
-/

namespace BkCycleLeadR4

def F0 (x : ℚ) : ℚ := x / 2
def F1 (a x : ℚ) : ℚ := (a * x + 1) / 2
def C (a x : ℚ) : ℚ := ((8 + 4 * a - a ^ 2) * x - (a + 2)) / (2 * a)

/-- word 110, left letter first -/
def F110 (a x : ℚ) : ℚ := F0 (F1 a (F1 a x))
/-- word 011, left letter first -/
def F011 (a x : ℚ) : ℚ := F1 a (F1 a (F0 x))
def F10 (a x : ℚ) : ℚ := F0 (F1 a x)

theorem R4_110 (a x : ℚ) (ha : a ≠ 0) : C a (F110 a x) = F011 a (C a x) := by
  unfold C F110 F011 F0 F1
  field_simp
  ring

theorem R4_10 (a x : ℚ) (ha : a ≠ 0) : C a (F10 a x) = F10 a (C a x) := by
  unfold C F10 F0 F1
  field_simp
  ring

/-- At a = 3: anton's C x = (11x − 5)/6. -/
theorem C_three (x : ℚ) : C 3 x = (11 * x - 5) / 6 := by unfold C; ring

end BkCycleLeadR4

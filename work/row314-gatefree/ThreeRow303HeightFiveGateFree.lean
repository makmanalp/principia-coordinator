import Collatz.Community.Ledger.ThreeRow303HeightSixOdd

/-! # Row 303 height 5: seven gate-free leaves

For `B = 523 + 576 (r + 2^d k)` with `(r, d)` one of `(2,4), (30,5), (20,6), (23,7), (183,8),
(90,10), (1882,11)`, the orbits of `B` and `9B - 1` reach the same affine value
`M + 3^a · 9 k` after exactly `6 + d` steps of `shortcutStep`. So `P B ↔ P (9B - 1)` holds for
every `shortcutStep`-invariant `P`, with no rank and no helper. Data: n-7b128aac51.
-/

namespace CollatzConjecture.ThreeRow303HeightFiveGateFree

open TriplingNineStackedThree ThreeGradeLadder ThreeSourceNormalForms

private theorem run_2_4 : (shortcutStep^[10] 1675 = 398 ∧ oddc 10 1675 = 5) ∧
    (shortcutStep^[10] 15074 = 398 ∧ oddc 10 15074 = 3) := by decide +kernel

/-- The leaf `B = 523 + 576 (2 + 2^4 k)`: both orbits reach `398 + 3^5 · 9 k` after 10 steps. -/
theorem leaf_2_4 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ) :
    P (523 + 576 * (2 + 2^4 * k)) ↔ P (9 * (523 + 576 * (2 + 2^4 * k)) - 1) := by
  have e1 : 523 + 576 * (2 + 2^4 * k) = 1675 + 2^10 * (9 * k) := by ring
  have e2 : 9 * (523 + 576 * (2 + 2^4 * k)) - 1 = 15074 + 2^10 * (81 * k) := by
    norm_num <;> omega
  rw [e2, e1, affine_run hp 10 1675 (9 * k), affine_run hp 10 15074 (81 * k),
    run_2_4.1.1, run_2_4.1.2, run_2_4.2.1, run_2_4.2.2,
    show (3:ℕ)^5 * (9 * k) = 3^3 * (81 * k) by ring]

private theorem run_30_5 : (shortcutStep^[11] 17803 = 6338 ∧ oddc 11 17803 = 6) ∧
    (shortcutStep^[11] 160226 = 6338 ∧ oddc 11 160226 = 4) := by decide +kernel

/-- The leaf `B = 523 + 576 (30 + 2^5 k)`: both orbits reach `6338 + 3^6 · 9 k` after 11 steps. -/
theorem leaf_30_5 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ) :
    P (523 + 576 * (30 + 2^5 * k)) ↔ P (9 * (523 + 576 * (30 + 2^5 * k)) - 1) := by
  have e1 : 523 + 576 * (30 + 2^5 * k) = 17803 + 2^11 * (9 * k) := by ring
  have e2 : 9 * (523 + 576 * (30 + 2^5 * k)) - 1 = 160226 + 2^11 * (81 * k) := by
    norm_num <;> omega
  rw [e2, e1, affine_run hp 11 17803 (9 * k), affine_run hp 11 160226 (81 * k),
    run_30_5.1.1, run_30_5.1.2, run_30_5.2.1, run_30_5.2.2,
    show (3:ℕ)^6 * (9 * k) = 3^4 * (81 * k) by ring]

private theorem run_20_6 : (shortcutStep^[12] 12043 = 2144 ∧ oddc 12 12043 = 6) ∧
    (shortcutStep^[12] 108386 = 2144 ∧ oddc 12 108386 = 4) := by decide +kernel

/-- The leaf `B = 523 + 576 (20 + 2^6 k)`: both orbits reach `2144 + 3^6 · 9 k` after 12 steps. -/
theorem leaf_20_6 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ) :
    P (523 + 576 * (20 + 2^6 * k)) ↔ P (9 * (523 + 576 * (20 + 2^6 * k)) - 1) := by
  have e1 : 523 + 576 * (20 + 2^6 * k) = 12043 + 2^12 * (9 * k) := by ring
  have e2 : 9 * (523 + 576 * (20 + 2^6 * k)) - 1 = 108386 + 2^12 * (81 * k) := by
    norm_num <;> omega
  rw [e2, e1, affine_run hp 12 12043 (9 * k), affine_run hp 12 108386 (81 * k),
    run_20_6.1.1, run_20_6.1.2, run_20_6.2.1, run_20_6.2.2,
    show (3:ℕ)^6 * (9 * k) = 3^4 * (81 * k) by ring]

private theorem run_23_7 : (shortcutStep^[13] 13771 = 1226 ∧ oddc 13 13771 = 6) ∧
    (shortcutStep^[13] 123938 = 1226 ∧ oddc 13 123938 = 4) := by decide +kernel

/-- The leaf `B = 523 + 576 (23 + 2^7 k)`: both orbits reach `1226 + 3^6 · 9 k` after 13 steps. -/
theorem leaf_23_7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ) :
    P (523 + 576 * (23 + 2^7 * k)) ↔ P (9 * (523 + 576 * (23 + 2^7 * k)) - 1) := by
  have e1 : 523 + 576 * (23 + 2^7 * k) = 13771 + 2^13 * (9 * k) := by ring
  have e2 : 9 * (523 + 576 * (23 + 2^7 * k)) - 1 = 123938 + 2^13 * (81 * k) := by
    norm_num <;> omega
  rw [e2, e1, affine_run hp 13 13771 (9 * k), affine_run hp 13 123938 (81 * k),
    run_23_7.1.1, run_23_7.1.2, run_23_7.2.1, run_23_7.2.2,
    show (3:ℕ)^6 * (9 * k) = 3^4 * (81 * k) by ring]

private theorem run_183_8 : (shortcutStep^[14] 105931 = 14141 ∧ oddc 14 105931 = 7) ∧
    (shortcutStep^[14] 953378 = 14141 ∧ oddc 14 953378 = 5) := by decide +kernel

/-- The leaf `B = 523 + 576 (183 + 2^8 k)`: both orbits reach `14141 + 3^7 · 9 k` after 14 steps. -/
theorem leaf_183_8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ) :
    P (523 + 576 * (183 + 2^8 * k)) ↔ P (9 * (523 + 576 * (183 + 2^8 * k)) - 1) := by
  have e1 : 523 + 576 * (183 + 2^8 * k) = 105931 + 2^14 * (9 * k) := by ring
  have e2 : 9 * (523 + 576 * (183 + 2^8 * k)) - 1 = 953378 + 2^14 * (81 * k) := by
    norm_num <;> omega
  rw [e2, e1, affine_run hp 14 105931 (9 * k), affine_run hp 14 953378 (81 * k),
    run_183_8.1.1, run_183_8.1.2, run_183_8.2.1, run_183_8.2.2,
    show (3:ℕ)^7 * (9 * k) = 3^5 * (81 * k) by ring]

private theorem run_90_10 : (shortcutStep^[16] 52363 = 1748 ∧ oddc 16 52363 = 7) ∧
    (shortcutStep^[16] 471266 = 1748 ∧ oddc 16 471266 = 5) := by decide +kernel

/-- The leaf `B = 523 + 576 (90 + 2^10 k)`: both orbits reach `1748 + 3^7 · 9 k` after 16 steps. -/
theorem leaf_90_10 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ) :
    P (523 + 576 * (90 + 2^10 * k)) ↔ P (9 * (523 + 576 * (90 + 2^10 * k)) - 1) := by
  have e1 : 523 + 576 * (90 + 2^10 * k) = 52363 + 2^16 * (9 * k) := by ring
  have e2 : 9 * (523 + 576 * (90 + 2^10 * k)) - 1 = 471266 + 2^16 * (81 * k) := by
    norm_num <;> omega
  rw [e2, e1, affine_run hp 16 52363 (9 * k), affine_run hp 16 471266 (81 * k),
    run_90_10.1.1, run_90_10.1.2, run_90_10.2.1, run_90_10.2.2,
    show (3:ℕ)^7 * (9 * k) = 3^5 * (81 * k) by ring]

private theorem run_1882_11 : (shortcutStep^[17] 1084555 = 54290 ∧ oddc 17 1084555 = 8) ∧
    (shortcutStep^[17] 9760994 = 54290 ∧ oddc 17 9760994 = 6) := by decide +kernel

/-- The leaf `B = 523 + 576 (1882 + 2^11 k)`: both orbits reach `54290 + 3^8 · 9 k` after 17 steps. -/
theorem leaf_1882_11 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ) :
    P (523 + 576 * (1882 + 2^11 * k)) ↔ P (9 * (523 + 576 * (1882 + 2^11 * k)) - 1) := by
  have e1 : 523 + 576 * (1882 + 2^11 * k) = 1084555 + 2^17 * (9 * k) := by ring
  have e2 : 9 * (523 + 576 * (1882 + 2^11 * k)) - 1 = 9760994 + 2^17 * (81 * k) := by
    norm_num <;> omega
  rw [e2, e1, affine_run hp 17 1084555 (9 * k), affine_run hp 17 9760994 (81 * k),
    run_1882_11.1.1, run_1882_11.1.2, run_1882_11.2.1, run_1882_11.2.2,
    show (3:ℕ)^8 * (9 * k) = 3^6 * (81 * k) by ring]

/-- All seven gate-free leaves of row 303 at height 5. -/
theorem row303_h5_gate_free {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (r d : ℕ) (hrd : (r, d) ∈ [(2, 4), (30, 5), (20, 6), (23, 7), (183, 8), (90, 10), (1882, 11)]) (k : ℕ) :
    P (523 + 576 * (r + 2^d * k)) ↔ P (9 * (523 + 576 * (r + 2^d * k)) - 1) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrd
  rcases hrd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact leaf_2_4 hp k
  · exact leaf_30_5 hp k
  · exact leaf_20_6 hp k
  · exact leaf_23_7 hp k
  · exact leaf_183_8 hp k
  · exact leaf_90_10 hp k
  · exact leaf_1882_11 hp k

#print axioms row303_h5_gate_free

end CollatzConjecture.ThreeRow303HeightFiveGateFree

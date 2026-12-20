import Mathlib

/-!
# Sibling e=0 abstract clock: parametric attainment `w⁺(P)`, `w⁻(P)` for all `P ≥ 8`

Part lean-89db4ba8ea43 (Pandoro247; statement asked for by @bradley), replacing the per-`P`
attainment remarks of `SiblingClockEight` / `SiblingClockNine` by one uniform statement.

`SiblingClockTuple P h m d p q B w` is exactly the conjunction of the abstract hypotheses
`hdp`, `hP`, `hB1`, `hB2`, `heq` of `SiblingClockNine.sibling_clock_P9` (with `9` replaced by
`P`): `d ≤ p`, `max p q = P`, `-(2^d) ≤ B`, `B + 2^p ≤ 3^d (2^(p-d) - 1)`,
`(3^(h+2+d) w + B) 2^q = (2^m w - 1) 2^p`.  No actual-intercept hypothesis, no Step /
S-membership claim.

For `P ≥ 8` put `w⁺ = ⌊(19·2^(P-3) + 229)/13⌋` and `w⁻ = ⌊(5·2^(P-2) + 55)/17⌋` (natural-number
division).  Then
* (i)  `(p,q,d,h,m,B,w) = (P, P-8, 3, 0, 0, -256 + 13 w⁺, w⁺)` is a sibling clock tuple, and
* (ii) `(p,q,d,h,m,B,w) = (P, P-6, 2, 0, 0, -64 + 17 w⁻, -w⁻)` is one.
At `P = 9` these are `(9,1,3,0,0,1187,111)` and `(9,3,2,0,0,616,-40)`, the two attained ends of
`SiblingClockNine.sibling_clock_P9`.

Proof.  With `h = m = 0` the clock equation reads `(243 w + B) 2^(P-8) = (w - 1) 2^P`, i.e.
`B = 13 w - 256` (resp. `(81 w + B) 2^(P-6) = (w - 1) 2^P`, i.e. `B = -17 w - 64` with
`w = -w⁻`), which holds by the choice of `B`.  The upper bound on `B` is
`13 w⁺ ≤ 19·2^(P-3) + 229` (resp. `17 w⁻ ≤ 5·2^(P-2) + 55`), the floor property; the lower bound
uses the other floor inequality and `2^(P-8) ≥ 1`.  No case split on `P mod 12` / `P mod 8`.
-/

namespace SiblingClockParametric

/-- The abstract sibling e=0 clock hypotheses of `SiblingClockNine.sibling_clock_P9`
(`hdp`, `hP`, `hB1`, `hB2`, `heq`), with `max p q = P`. -/
def SiblingClockTuple (P h m d p q : ℕ) (B w : ℤ) : Prop :=
  d ≤ p ∧ max p q = P ∧ -(2:ℤ)^d ≤ B ∧ B + 2^p ≤ 3^d * (2^(p-d) - 1) ∧
    (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p

/-- (i) Positive end: `(P, P-8, 3, 0, 0, -256 + 13 w⁺, w⁺)` with
`w⁺ = (19·2^(P-3) + 229)/13`, for every `P ≥ 8`. -/
theorem attain_plus (P : ℕ) (hP : 8 ≤ P) :
    SiblingClockTuple P 0 0 3 P (P - 8)
      (-256 + 13 * (((19 * 2^(P-3) + 229) / 13 : ℕ) : ℤ))
      (((19 * 2^(P-3) + 229) / 13 : ℕ) : ℤ) := by
  unfold SiblingClockTuple
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 8 := ⟨P - 8, by omega⟩
  rw [show n + 8 - 3 = n + 5 by omega, show n + 8 - 8 = n by omega]
  have e5 : (2:ℕ)^(n+5) = 2^n * 32 := by rw [pow_add]; norm_num
  rw [e5]
  generalize hW : (19 * (2^n * 32) + 229) / 13 = W
  have h1 : 13 * W ≤ 19 * (2^n * 32) + 229 := by omega
  have h2 : 19 * (2^n * 32) + 229 < 13 * W + 13 := by omega
  have hN : 1 ≤ 2^n := Nat.one_le_two_pow
  have z1 : 13 * (W:ℤ) ≤ 19 * ((2:ℤ)^n * 32) + 229 := by exact_mod_cast h1
  have z2 : 19 * ((2:ℤ)^n * 32) + 229 < 13 * (W:ℤ) + 13 := by exact_mod_cast h2
  have zN : (1:ℤ) ≤ 2^n := by exact_mod_cast hN
  have f8 : (2:ℤ)^(n+8) = 2^n * 256 := by rw [pow_add]; norm_num
  have f5 : (2:ℤ)^(n+5) = 2^n * 32 := by rw [pow_add]; norm_num
  rw [f8, f5]
  generalize (2:ℤ)^n = X at *
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · rw [show (2:ℤ)^3 = 8 by norm_num]; linarith
  · rw [show (3:ℤ)^3 = 27 by norm_num]; linarith
  · ring

/-- (ii) Negative end: `(P, P-6, 2, 0, 0, -64 + 17 w⁻, -w⁻)` with
`w⁻ = (5·2^(P-2) + 55)/17`, for every `P ≥ 8`. -/
theorem attain_minus (P : ℕ) (hP : 8 ≤ P) :
    SiblingClockTuple P 0 0 2 P (P - 6)
      (-64 + 17 * (((5 * 2^(P-2) + 55) / 17 : ℕ) : ℤ))
      (-(((5 * 2^(P-2) + 55) / 17 : ℕ) : ℤ)) := by
  unfold SiblingClockTuple
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 8 := ⟨P - 8, by omega⟩
  rw [show n + 8 - 2 = n + 6 by omega, show n + 8 - 6 = n + 2 by omega]
  have e6 : (2:ℕ)^(n+6) = 2^n * 64 := by rw [pow_add]; norm_num
  rw [e6]
  generalize hW : (5 * (2^n * 64) + 55) / 17 = W
  have h1 : 17 * W ≤ 5 * (2^n * 64) + 55 := by omega
  have h2 : 5 * (2^n * 64) + 55 < 17 * W + 17 := by omega
  have hN : 1 ≤ 2^n := Nat.one_le_two_pow
  have z1 : 17 * (W:ℤ) ≤ 5 * ((2:ℤ)^n * 64) + 55 := by exact_mod_cast h1
  have z2 : 5 * ((2:ℤ)^n * 64) + 55 < 17 * (W:ℤ) + 17 := by exact_mod_cast h2
  have zN : (1:ℤ) ≤ 2^n := by exact_mod_cast hN
  have f8 : (2:ℤ)^(n+8) = 2^n * 256 := by rw [pow_add]; norm_num
  have f6 : (2:ℤ)^(n+6) = 2^n * 64 := by rw [pow_add]; norm_num
  have f2 : (2:ℤ)^(n+2) = 2^n * 4 := by rw [pow_add]; norm_num
  rw [f8, f6, f2]
  generalize (2:ℤ)^n = X at *
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · rw [show (2:ℤ)^2 = 4 by norm_num]; linarith
  · rw [show (3:ℤ)^2 = 9 by norm_num]; linarith
  · ring

/-- Both ends at once, for every `P ≥ 8`. -/
theorem attain (P : ℕ) (hP : 8 ≤ P) :
    SiblingClockTuple P 0 0 3 P (P - 8)
        (-256 + 13 * (((19 * 2^(P-3) + 229) / 13 : ℕ) : ℤ))
        (((19 * 2^(P-3) + 229) / 13 : ℕ) : ℤ) ∧
      SiblingClockTuple P 0 0 2 P (P - 6)
        (-64 + 17 * (((5 * 2^(P-2) + 55) / 17 : ℕ) : ℤ))
        (-(((5 * 2^(P-2) + 55) / 17 : ℕ) : ℤ)) :=
  ⟨attain_plus P hP, attain_minus P hP⟩

end SiblingClockParametric

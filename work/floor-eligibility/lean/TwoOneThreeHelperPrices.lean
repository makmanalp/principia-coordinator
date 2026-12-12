import Mathlib

/-! # Affine helper prices for the 507-cell relative (2;1,3) certificate (n-f3781917ab)

For a gate with parent `c(t) = C + S t` inside a target progression `B(t) = A + D t`, a price bound
`p * c ≤ q * B` holds for every `t` as soon as it holds for the intercepts and the slopes. The
extreme gate (helper class 303, left arm of `k = 3 + 24 t`, letter 65) has
`B(t) = 478 + 3456 t`, `c(t) = 1102987 + 7962624 t`: it satisfies `478 c ≤ 1102987 B` and
`c < 2308 B` for every `t`, and violates `c < 2307 B` at `t = 0`. So 2308 is the least integer
cap that is uniformly strict on these words. -/

namespace CollatzConjecture.TwoOneThreeHelperPrices

/-- Intercept and slope bounds give the bound along the whole affine gate. -/
theorem affine_price {p q C S A D : ℕ} (h0 : p * C ≤ q * A) (h1 : p * S ≤ q * D) (t : ℕ) :
    p * (C + S * t) ≤ q * (A + D * t) := by
  have := Nat.mul_le_mul_right t h1
  nlinarith

theorem affine_price_strict {p q C S A D : ℕ} (h0 : p * C < q * A) (h1 : p * S ≤ q * D) (t : ℕ) :
    p * (C + S * t) < q * (A + D * t) := by
  have := Nat.mul_le_mul_right t h1
  nlinarith

/-- The class-303 gate meets its listed price `478 c ≤ 1102987 B` for every `t`. -/
theorem gate303_price (t : ℕ) :
    478 * (1102987 + 7962624 * t) ≤ 1102987 * (478 + 3456 * t) :=
  affine_price (by norm_num) (by norm_num) t

/-- The cap 2308 is strict along the whole gate. -/
theorem gate303_cap (t : ℕ) : 1102987 + 7962624 * t < 2308 * (478 + 3456 * t) := by
  have := affine_price_strict (p := 1) (q := 2308) (C := 1102987) (S := 7962624) (A := 478)
    (D := 3456) (by norm_num) (by norm_num) t
  simpa using this

/-- 2307 fails at `t = 0` (`k = 3`, `B = 478`, `c = 1102987`). -/
theorem gate303_not_2307 : ¬ (1102987 < 2307 * 478) := by norm_num

/-- The listed class ratios, as reduced fractions, are each at most 2308 (`< 2308` strictly),
so 2308 caps every external class of the table, and `243/256 < 1` for the earlier same-row calls. -/
theorem table_below_cap :
    1964282 < 2308 * 959 ∧ 2048 < 2308 * 9 ∧ 65536 < 2308 * 243 ∧ 1102987 < 2308 * 478 ∧
    3143723 < 2308 * 1535 ∧ 1024 < 2308 ∧ 512 < 2308 ∧ 243 < 256 := by norm_num

#print axioms affine_price
#print axioms gate303_cap
#print axioms table_below_cap
end CollatzConjecture.TwoOneThreeHelperPrices

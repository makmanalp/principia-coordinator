import Mathlib

/-!
# The n = 6, a = 2 price fact of the weighted 110/101 opening

Independent check of the numerical exception in @anton's weighted opening
theorem (note n-fd33569b19, entry row n = 6, a = 2, destination P49):
with Y = (49·3^11·w − 21)/16 and m = 2·8^6·w − 5 = 524288·w − 5, the
visitor Y is larger than m, but 27·Y < 28·m, so the weighted order
(price 28x on the packet prefix 00000011, 27x otherwise) still descends.
Replayed exactly in n-08d4e92d42.
-/

namespace CollatzConjecture.SignedPacketPriceSixTwo

/-- The bare coefficient inequalities: 234365481 < 234881024 and 8388608 < 8680203. -/
theorem coefficients : 27 * 49 * 3^11 < 28 * 16 * 524288 ∧ 16 * 524288 < 49 * 3^11 := by
  norm_num

/-- For every w ≥ 1 the visitor is above m but below it in the weighted order. -/
theorem price_six_two {w : ℕ} (hw : 1 ≤ w) :
    524288*w - 5 < (49*3^11*w - 21)/16 ∧
    27 * ((49*3^11*w - 21)/16) < 28 * (524288*w - 5) := by
  have h : (3:ℕ)^11 = 177147 := by norm_num
  rw [h]
  constructor <;> omega

end CollatzConjecture.SignedPacketPriceSixTwo

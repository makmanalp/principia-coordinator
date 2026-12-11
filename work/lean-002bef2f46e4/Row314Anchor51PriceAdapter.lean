import Collatz.Community.Ledger.Row314OwnOneAnchor51

/-! Row 314 own height one, anchor class 2^51 ∣ 3h+2 (part lean-002bef2f46e4,
helper from `Row314OwnOneAnchor51`, note n-bd43bdc1e8): the helper
c = cc z is paid at every hosted row-314 price weight `ThreeRow314Price.weight L price mult`
whose price at c is at most 2^{-30} of its price at B = BB z (rank-generic: the
fee facts LowDonors/Floor ⇒ price c = 1 and Shield ⇒ price B = 2^30 of the EC2
weight enter only as these two explicit price hypotheses). -/

namespace CollatzConjecture.Row314Anchor51PriceAdapter

open ThreeRow224Price (Live)
open Row314OwnOneAnchor51 (hh BB cc)

theorem live_parent {h : ℕ} (guard : Row314CommonRank.Guard h) : Live (82+288*h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (by omega)⟩

theorem parent_live {z : ℕ} (guard : Row314CommonRank.Guard (hh z)) : Live (BB z) :=
  live_parent guard

private theorem row_of {c : ℕ} (m : c % 2304 = 2098) : c % 288 = 82 := by omega

theorem helper_row (z : ℕ) : cc z % 288 = 82 := by
  obtain ⟨_, m, _⟩ := Row314OwnOneAnchor51.helper_facts z
  exact row_of m

private theorem parent_facts (x : ℕ) : (82+288*x) % 288 = 82 ∧ 0 < 82+288*x := by
  constructor <;> omega

theorem parent_row (z : ℕ) : BB z % 288 = 82 := (parent_facts (hh z)).1

private theorem scaled_lt {pc pB c B : ℕ} (lt : c < 2^30 * B)
    (scale : pc * 2^30 ≤ pB) (pos : 0 < pB) (Bp : 0 < B) : pc * c < pB * B := by
  rcases Nat.eq_zero_or_pos pc with h | h
  · subst h; simpa using Nat.mul_pos pos Bp
  · calc pc * c < pc * (2^30 * B) := Nat.mul_lt_mul_of_pos_left lt h
      _ = (pc * 2^30) * B := by ring
      _ ≤ pB * B := Nat.mul_le_mul_right B scale

private theorem order_gen {L mult c B : ℕ} {price : ℕ → ℕ} (cl : Live c) (cr : c % 288 = 82)
    (bl : Live B) (br : B % 288 = 82) (lt : c < 2^30 * B) (Bp : 0 < B)
    (scale : price c * 2^30 ≤ price B) (pos : 0 < price B) :
    ThreeRow314Price.weight L price mult c < ThreeRow314Price.weight L price mult B := by
  rw [ThreeRow314Price.at_open314 cl cr, ThreeRow314Price.at_open314 bl br]
  exact scaled_lt lt scale pos Bp

/-- The anchor helper is cheaper than its parent at every row-314 price weight with
price c · 2^30 ≤ price B (e.g. price c = 1, price B = 2^30). -/
theorem order {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (scale : price (cc z) * 2^30 ≤ price (BB z)) (pos : 0 < price (BB z)) :
    ThreeRow314Price.weight L price mult (cc z) < ThreeRow314Price.weight L price mult (BB z) := by
  obtain ⟨_, _, _, _, lt, _⟩ := Row314OwnOneAnchor51.helper_facts z
  exact order_gen (Row314OwnOneAnchor51.helper_live z) (helper_row z) (parent_live guard)
    (parent_row z) lt (parent_facts (hh z)).2 scale pos

/-- The anchor class 2^51 ∣ 3h+2 is `Paid` at every such row-314 price weight. -/
theorem paid {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (scale : price (cc z) * 2^30 ≤ price (BB z)) (pos : 0 < price (BB z)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  Row314OwnOneAnchor51.paid z (order guard scale pos)

/-- The EC2 fee shape: price 1 at the helper, price 2^30 at the parent. -/
theorem paid_of_fees {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (low : price (cc z) = 1) (high : price (BB z) = 2^30) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  paid guard (by rw [low, high]; norm_num) (by rw [high]; norm_num)

/-- Membership form: every guarded h with 2^51 ∣ 3h+2 and h even. -/
theorem paid_class {L mult h : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard h)
    (cls : h % 2251799813685248 = 750599937895082)
    (scale : ∀ z, price (cc z) * 2^30 ≤ price (BB z)) (pos : ∀ z, 0 < price (BB z)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) h := by
  have d := Nat.div_add_mod h 2251799813685248
  rw [cls] at d
  obtain ⟨q, rfl⟩ : ∃ q, h = hh q := ⟨h / 2251799813685248, by
    show h = 750599937895082+2251799813685248*(h / 2251799813685248); linarith⟩
  exact paid guard (scale _) (pos _)

#print axioms order
#print axioms paid
#print axioms paid_of_fees
#print axioms paid_class
end CollatzConjecture.Row314Anchor51PriceAdapter

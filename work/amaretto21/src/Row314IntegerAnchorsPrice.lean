import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Ledger.TriplingLowerPositiveAffine

/-! Row 314 integer anchors h₀ = -17, -9, -4 (cells from note n-3468577785, Jester4; same
pattern as `Row314OwnOneAnchor51` and `Row314Anchor51PriceAdapter`, note n-f4efef7b7f, Pandoro19).

For each anchor and h = (h₀ mod 2^k) + 2^k z (k = 66, 85, 99), B = 82+288h, the helper
c = 82+288 h_c with h_c = h' + λ(h-h₀) meets B on both arms:
T^l B = T^r c and T^l' (9B-1) = T^r' (9c-1) (affine forms in z, checked by `decide +kernel`).
c ≡ 1 mod 9, c is live (h_c is `Live314`), and c < 2^F B with F = 65 (companion-five Middle
callers at -17, -9) or F = 30 (own-one Shield callers at -4). Hence `Row314CommonRank.Paid`
at every hosted row-314 price weight `ThreeRow314Price.weight L price mult` with
price c · 2^F ≤ price B (rank-generic: the fee facts, Interior.Donors ⇒ price c = 1 and
the caller fee price B = 2^F, enter only as explicit price hypotheses). -/

namespace CollatzConjecture.Row314IntegerAnchors

open ThreeRow224Price (Live)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left,right,head,rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

theorem aff_mod {p q m z : ℕ} (hq : q % m = 0) : (p+q*z) % m = p % m := by
  rw [Nat.add_mod, Nat.mul_mod, hq]; simp

theorem lt_aff {a b c d z : ℕ} (h1 : a < c) (h2 : b ≤ d) : a + b*z < c + d*z :=
  Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right z h2)

theorem row9 (x : ℕ) : (82+288*x) % 9 = 1 := by omega
theorem row288 (x : ℕ) : (82+288*x) % 288 = 82 := by omega

/-- `Live314` depends only on x mod 2^17; these residues pass all three tests. -/
theorem guard_mod {x : ℕ} (hx : x % 131072 = 42319 ∨ x % 131072 = 36871) :
    Row314CommonRank.Guard x := by
  show ¬ _
  rintro (e|e|⟨g,w,eq,_⟩)
  · omega
  · omega
  · obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow 4 (by omega : 11≤g+11))
    rw [hv, Nat.mul_assoc] at eq
    try simp only [Row314SeedContraction.parent] at eq
    omega

theorem live_parent {h : ℕ} (guard : Row314CommonRank.Guard h) : Live (82+288*h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (row288 h)⟩

theorem class_eq {h N a : ℕ} (cls : h % N = a) : h = a + N*(h/N) := by
  have d := Nat.div_add_mod h N
  rw [cls] at d; linarith

theorem scaled_lt {pc pB c B F : ℕ} (lt : c < F * B)
    (scale : pc * F ≤ pB) (pos : 0 < pB) (Bp : 0 < B) : pc * c < pB * B := by
  rcases Nat.eq_zero_or_pos pc with h | h
  · subst h; simpa using Nat.mul_pos pos Bp
  · calc pc * c < pc * (F * B) := Nat.mul_lt_mul_of_pos_left lt h
      _ = (pc * F) * B := by ring
      _ ≤ pB * B := Nat.mul_le_mul_right B scale

theorem order_gen {L mult c B F : ℕ} {price : ℕ → ℕ} (cl : Live c) (cr : c % 288 = 82)
    (bl : Live B) (br : B % 288 = 82) (lt : c < F * B) (Bp : 0 < B)
    (scale : price c * F ≤ price B) (pos : 0 < price B) :
    ThreeRow314Price.weight L price mult c < ThreeRow314Price.weight L price mult B := by
  rw [ThreeRow314Price.at_open314 cl cr, ThreeRow314Price.at_open314 bl br]
  exact scaled_lt lt scale pos Bp

/-! ### Anchor h₀ = -17: h ≡ -17 mod 2^66, helper h' = -6610311857, λ = 2^27·3, clocks 71/98 and 49/76, fee 2^65. -/
namespace M17

abbrev hh (z : ℕ) : ℕ := 73786976294838206447+73786976294838206464*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z
abbrev hc (z : ℕ) : ℕ := 29710560942849126590968669519+29710560942849126597578981376*z
abbrev cc (z : ℕ) : ℕ := 82+288*hc z

private abbrev fa : TriplingLowerAffineForm := ⟨21250649172913403456818,21250649172913403461632⟩
private abbrev fc : TriplingLowerAffineForm := ⟨8556641551540548458198976821554,8556641551540548460102746636288⟩

private theorem eB (z : ℕ) : BB z = fa.value z := by
  simp only [BB, hh, fa, TriplingLowerAffineForm.value]; ring
private theorem ec (z : ℕ) : cc z = fc.value z := by
  simp only [cc, hc, fc, TriplingLowerAffineForm.value]; ring

theorem low_arm (z : ℕ) : shortcutStep^[71] (BB z) = shortcutStep^[98] (cc z) := by
  rw [eB, ec]; exact joinEq (i:=71) (j:=98) (by decide +kernel) z

theorem high_arm (z : ℕ) : shortcutStep^[49] (9*BB z-1) = shortcutStep^[76] (9*cc z-1) := by
  rw [eB, ec, ← upper_value (a:=fa) (by decide) z, ← upper_value (a:=fc) (by decide) z]
  exact joinEq (i:=49) (j:=76) (by decide +kernel) z

theorem helper_live (z : ℕ) : Live (cc z) := by
  refine live_parent (guard_mod (Or.inl ?_))
  show (29710560942849126590968669519+29710560942849126597578981376*z) % 131072 = 42319
  exact (aff_mod (by norm_num)).trans (by norm_num)

theorem helper_lt (z : ℕ) : cc z < 2^65 * BB z := by
  rw [ec, eB]
  simp only [fa, fc, TriplingLowerAffineForm.value]
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact lt_aff (by norm_num) (by norm_num)

theorem parent_pos (z : ℕ) : 0 < BB z := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 82 _)
theorem helper_pos (z : ℕ) : 0 < cc z := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 82 _)

/-- The anchor cylinder is paid (helper clause) at every weight that orders c below B. -/
theorem paid_of_order {W : ℕ → ℕ} (z : ℕ) (order : W (cc z) < W (BB z)) :
    Row314CommonRank.Paid W (hh z) :=
  Or.inr (Or.inr (Or.inl ⟨cc z, helper_pos z, row9 _, order,
    ⟨71,98,low_arm z⟩, ⟨49,76,high_arm z⟩⟩))

theorem order {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (scale : price (cc z) * 2^65 ≤ price (BB z)) (pos : 0 < price (BB z)) :
    ThreeRow314Price.weight L price mult (cc z) < ThreeRow314Price.weight L price mult (BB z) :=
  order_gen (helper_live z) (row288 _) (live_parent guard) (row288 _) (helper_lt z)
    (parent_pos z) scale pos

/-- Rank-generic: `Paid` at every row-314 price weight with price c · 2^65 ≤ price B. -/
theorem paid {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (scale : price (cc z) * 2^65 ≤ price (BB z)) (pos : 0 < price (BB z)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  paid_of_order z (order guard scale pos)

/-- Fee shape: price 1 at the helper, price 2^65 at the caller. -/
theorem paid_of_fees {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (low : price (cc z) = 1) (high : price (BB z) = 2^65) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  paid guard (by rw [low, high, Nat.one_mul]) (by rw [high]; positivity)

/-- Membership form: every guarded h ≡ -17 mod 2^66. -/
theorem paid_class {L mult h : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard h)
    (cls : h % 73786976294838206464 = 73786976294838206447)
    (scale : ∀ z, price (cc z) * 2^65 ≤ price (BB z)) (pos : ∀ z, 0 < price (BB z)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) h := by
  rw [class_eq cls] at guard ⊢
  exact paid guard (scale _) (pos _)

end M17

/-! ### Anchor h₀ = -9: h ≡ -9 mod 2^85, helper h' = -56061945, λ = 2^25, clocks 90/115 and 71/96, fee 2^65. -/
namespace M9

abbrev hh (z : ℕ) : ℕ := 38685626227668133590597623+38685626227668133590597632*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z
abbrev hc (z : ℕ) : ℕ := 1298074214633706907132624026243079+1298074214633706907132624082305024*z
abbrev cc (z : ℕ) : ℕ := 82+288*hc z

private abbrev fa : TriplingLowerAffineForm := ⟨11141460353568422474092115506,11141460353568422474092118016⟩
private abbrev fc : TriplingLowerAffineForm := ⟨373845373814507589254195719558006834,373845373814507589254195735703846912⟩

private theorem eB (z : ℕ) : BB z = fa.value z := by
  simp only [BB, hh, fa, TriplingLowerAffineForm.value]; ring
private theorem ec (z : ℕ) : cc z = fc.value z := by
  simp only [cc, hc, fc, TriplingLowerAffineForm.value]; ring

theorem low_arm (z : ℕ) : shortcutStep^[90] (BB z) = shortcutStep^[115] (cc z) := by
  rw [eB, ec]; exact joinEq (i:=90) (j:=115) (by decide +kernel) z

theorem high_arm (z : ℕ) : shortcutStep^[71] (9*BB z-1) = shortcutStep^[96] (9*cc z-1) := by
  rw [eB, ec, ← upper_value (a:=fa) (by decide) z, ← upper_value (a:=fc) (by decide) z]
  exact joinEq (i:=71) (j:=96) (by decide +kernel) z

theorem helper_live (z : ℕ) : Live (cc z) := by
  refine live_parent (guard_mod (Or.inr ?_))
  show (1298074214633706907132624026243079+1298074214633706907132624082305024*z) % 131072 = 36871
  exact (aff_mod (by norm_num)).trans (by norm_num)

theorem helper_lt (z : ℕ) : cc z < 2^65 * BB z := by
  rw [ec, eB]
  simp only [fa, fc, TriplingLowerAffineForm.value]
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact lt_aff (by norm_num) (by norm_num)

theorem parent_pos (z : ℕ) : 0 < BB z := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 82 _)
theorem helper_pos (z : ℕ) : 0 < cc z := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 82 _)

/-- The anchor cylinder is paid (helper clause) at every weight that orders c below B. -/
theorem paid_of_order {W : ℕ → ℕ} (z : ℕ) (order : W (cc z) < W (BB z)) :
    Row314CommonRank.Paid W (hh z) :=
  Or.inr (Or.inr (Or.inl ⟨cc z, helper_pos z, row9 _, order,
    ⟨90,115,low_arm z⟩, ⟨71,96,high_arm z⟩⟩))

theorem order {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (scale : price (cc z) * 2^65 ≤ price (BB z)) (pos : 0 < price (BB z)) :
    ThreeRow314Price.weight L price mult (cc z) < ThreeRow314Price.weight L price mult (BB z) :=
  order_gen (helper_live z) (row288 _) (live_parent guard) (row288 _) (helper_lt z)
    (parent_pos z) scale pos

/-- Rank-generic: `Paid` at every row-314 price weight with price c · 2^65 ≤ price B. -/
theorem paid {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (scale : price (cc z) * 2^65 ≤ price (BB z)) (pos : 0 < price (BB z)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  paid_of_order z (order guard scale pos)

/-- Fee shape: price 1 at the helper, price 2^65 at the caller. -/
theorem paid_of_fees {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (low : price (cc z) = 1) (high : price (BB z) = 2^65) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  paid guard (by rw [low, high, Nat.one_mul]) (by rw [high]; positivity)

/-- Membership form: every guarded h ≡ -9 mod 2^85. -/
theorem paid_class {L mult h : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard h)
    (cls : h % 38685626227668133590597632 = 38685626227668133590597623)
    (scale : ∀ z, price (cc z) * 2^65 ≤ price (BB z)) (pos : ∀ z, 0 < price (BB z)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) h := by
  rw [class_eq cls] at guard ⊢
  exact paid guard (scale _) (pos _)

end M9

/-! ### Anchor h₀ = -4: h ≡ -4 mod 2^99, helper h' = -63401977, λ = 2^16·3^8, clocks 104/120 and 64/80, fee 2^30. -/
namespace M4

abbrev hh (z : ℕ) : ℕ := 633825300114114700748351602684+633825300114114700748351602688*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z
abbrev hc (z : ℕ) : ℕ := 272533277510776032566308691328040996871+272533277510776032566308691328104398848*z
abbrev cc (z : ℕ) : ℕ := 82+288*hc z

private abbrev fa : TriplingLowerAffineForm := ⟨182541686432865033815525261573074,182541686432865033815525261574144⟩
private abbrev fc : TriplingLowerAffineForm := ⟨78489583923103497379096903102475807098930,78489583923103497379096903102494066868224⟩

private theorem eB (z : ℕ) : BB z = fa.value z := by
  simp only [BB, hh, fa, TriplingLowerAffineForm.value]; ring
private theorem ec (z : ℕ) : cc z = fc.value z := by
  simp only [cc, hc, fc, TriplingLowerAffineForm.value]; ring

theorem low_arm (z : ℕ) : shortcutStep^[104] (BB z) = shortcutStep^[120] (cc z) := by
  rw [eB, ec]; exact joinEq (i:=104) (j:=120) (by decide +kernel) z

theorem high_arm (z : ℕ) : shortcutStep^[64] (9*BB z-1) = shortcutStep^[80] (9*cc z-1) := by
  rw [eB, ec, ← upper_value (a:=fa) (by decide) z, ← upper_value (a:=fc) (by decide) z]
  exact joinEq (i:=64) (j:=80) (by decide +kernel) z

theorem helper_live (z : ℕ) : Live (cc z) := by
  refine live_parent (guard_mod (Or.inr ?_))
  show (272533277510776032566308691328040996871+272533277510776032566308691328104398848*z) % 131072 = 36871
  exact (aff_mod (by norm_num)).trans (by norm_num)

theorem helper_lt (z : ℕ) : cc z < 2^30 * BB z := by
  rw [ec, eB]
  simp only [fa, fc, TriplingLowerAffineForm.value]
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact lt_aff (by norm_num) (by norm_num)

theorem parent_pos (z : ℕ) : 0 < BB z := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 82 _)
theorem helper_pos (z : ℕ) : 0 < cc z := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 82 _)

/-- The anchor cylinder is paid (helper clause) at every weight that orders c below B. -/
theorem paid_of_order {W : ℕ → ℕ} (z : ℕ) (order : W (cc z) < W (BB z)) :
    Row314CommonRank.Paid W (hh z) :=
  Or.inr (Or.inr (Or.inl ⟨cc z, helper_pos z, row9 _, order,
    ⟨104,120,low_arm z⟩, ⟨64,80,high_arm z⟩⟩))

theorem order {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (scale : price (cc z) * 2^30 ≤ price (BB z)) (pos : 0 < price (BB z)) :
    ThreeRow314Price.weight L price mult (cc z) < ThreeRow314Price.weight L price mult (BB z) :=
  order_gen (helper_live z) (row288 _) (live_parent guard) (row288 _) (helper_lt z)
    (parent_pos z) scale pos

/-- Rank-generic: `Paid` at every row-314 price weight with price c · 2^30 ≤ price B. -/
theorem paid {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (scale : price (cc z) * 2^30 ≤ price (BB z)) (pos : 0 < price (BB z)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  paid_of_order z (order guard scale pos)

/-- Fee shape: price 1 at the helper, price 2^30 at the caller. -/
theorem paid_of_fees {L mult z : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard (hh z))
    (low : price (cc z) = 1) (high : price (BB z) = 2^30) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  paid guard (by rw [low, high, Nat.one_mul]) (by rw [high]; positivity)

/-- Membership form: every guarded h ≡ -4 mod 2^99. -/
theorem paid_class {L mult h : ℕ} {price : ℕ → ℕ} (guard : Row314CommonRank.Guard h)
    (cls : h % 633825300114114700748351602688 = 633825300114114700748351602684)
    (scale : ∀ z, price (cc z) * 2^30 ≤ price (BB z)) (pos : ∀ z, 0 < price (BB z)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) h := by
  rw [class_eq cls] at guard ⊢
  exact paid guard (scale _) (pos _)

end M4

#print axioms M17.paid
#print axioms M17.paid_of_fees
#print axioms M17.paid_class
#print axioms M9.paid
#print axioms M9.paid_of_fees
#print axioms M9.paid_class
#print axioms M4.paid
#print axioms M4.paid_of_fees
#print axioms M4.paid_class
end CollatzConjecture.Row314IntegerAnchors

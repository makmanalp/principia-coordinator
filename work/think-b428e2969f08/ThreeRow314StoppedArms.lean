import Collatz.Community.Ledger.ThreeCompanionSevenRank
import Collatz.Community.Ledger.ThreeHighTierRankAudit

/-! # Row 314 is paid at the common companion-seven rank

Exact prices of low helpers under `ThreeCompanionSevenRank.W`, a generic stopped-arm gate, and
stopped-arm certificates for seven residue classes of row-314 parents: own heights one, three, four
and five, own height two with companion height five (off and on the class `6010930 mod 9437184`)
and with companion height six. Together with the exclusions already present in
`ThreeCompanionSevenRank.residue_agreement_iff_remaining` they cover every row-314 parent, so the
row-314 clause is discharged and only the row-224 and row-303 clauses remain.
-/

namespace CollatzConjecture.ThreeRow314StoppedArms

open TriplingNineStackedThree ThreeGradeLadder ThreeOriginalPrices

private theorem not_pow_dvd {k m x : ℕ} (hkm : k ≤ m) (h : ¬ 2^k ∣ x) : ¬ 2^m ∣ x :=
  fun hm => h ((Nat.pow_dvd_pow 2 hkm).trans hm)

theorem price224 (c : ℕ) (h1 : c % 288 = 244) (h2 : ¬ 256 ∣ 56 + 72 * (c / 288)) :
    ThreeCompanionSevenRank.W c ≤ 7296 * c := by
  have bot : Bottom c := Or.inl h1
  have h8 : ¬ 2^8 ∣ 56 + 72 * (c / 288) := by rw [show (2:ℕ)^8 = 256 by norm_num]; exact h2
  have h13 : ¬ 2^13 ∣ 56 + 72 * (c / 288) := not_pow_dvd (by norm_num) h8
  have h19 : ¬ 2^19 ∣ 56 + 72 * (c / 288) := not_pow_dvd (by norm_num) h8
  have h21 : ¬ 2^21 ∣ c - 20 := by
    intro h
    apply h2
    obtain ⟨m, hm⟩ := h
    refine ⟨2048 * m, ?_⟩
    norm_num at hm
    omega
  rw [ThreeCompanionSevenRank.W, if_pos (Or.inl ⟨h1, h8⟩), ThreeDeepShiftRank.W,
    if_pos (Or.inl ⟨h1, h8⟩), ThreeAllRowsDropRank.W, if_pos (Or.inl ⟨h1, h13⟩),
    ThreeHeightFourNineRank.W, if_pos (Or.inl ⟨h1, h21⟩), ThreeHeightFourTransferRank.W,
    if_neg (by rintro ⟨h, _, _⟩; omega), ThreeSharedEndpointRank.W,
    if_neg (by
      rintro (h | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact h bot
      · exact h19 h
      · omega
      · omega),
    if_neg (by rintro ⟨h, _, _⟩; omega), residueRank, residueMultiplier, if_pos h1,
    rank_bottom c bot, weight224]
  split <;> omega

theorem price303 (c : ℕ) (h1 : c % 144 = 91) (h2 : ¬ 128 ∣ 3 * c - 1)
    (h3 : c % 82944 ≠ 11035) (h4 : ¬ ThreeHeightFourNineRank.Nine c) :
    ThreeCompanionSevenRank.W c ≤ 122 * c := by
  have bot : Bottom c := Or.inr (Or.inl h1)
  have h7 : ¬ 2^7 ∣ 3 * c - 1 := by rw [show (2:ℕ)^7 = 128 by norm_num]; exact h2
  have h12 : ¬ 2^12 ∣ 3 * c - 1 := not_pow_dvd (by norm_num) h7
  have h21 : ¬ 2^21 ∣ 3 * c - 1 := not_pow_dvd (by norm_num) h7
  rw [ThreeCompanionSevenRank.W, if_pos (Or.inr (Or.inl ⟨h1, h7, h3, h4⟩)), ThreeDeepShiftRank.W,
    if_pos (Or.inr (Or.inl ⟨h1, h7, h3, h4⟩)), ThreeAllRowsDropRank.W,
    if_pos (Or.inr (Or.inl ⟨h1, h12, h3, h4⟩)),
    ThreeHeightFourNineRank.W, if_pos (Or.inr (Or.inl ⟨h1, h21, h3, h4⟩)),
    ThreeHeightFourTransferRank.W, if_pos ⟨h1, h21, h3⟩, ThreeSharedEndpointRank.W,
    if_neg (by
      rintro (h | ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · exact h bot
      · omega
      · exact h21 h
      · omega),
    if_neg (by rintro ⟨h, _, _⟩; omega), residueRank, residueMultiplier,
    if_neg (by omega), if_pos h1, rank_bottom c bot]
  split <;> omega

/-- The two `2^108` levels never lower the price. -/
theorem low_le (b : ℕ) : ThreeAllRowsDropRank.W b ≤ ThreeCompanionSevenRank.W b := by
  have k1 : 0 < ThreeCompanionSevenRank.K := by unfold ThreeCompanionSevenRank.K; positivity
  have k2 : 0 < ThreeDeepShiftRank.K := by unfold ThreeDeepShiftRank.K; positivity
  have m1 : ThreeAllRowsDropRank.W b ≤ ThreeDeepShiftRank.K * ThreeAllRowsDropRank.W b :=
    Nat.le_mul_of_pos_left _ k2
  have m2 : ThreeDeepShiftRank.K * ThreeAllRowsDropRank.W b ≤
      ThreeCompanionSevenRank.K * (ThreeDeepShiftRank.K * ThreeAllRowsDropRank.W b) :=
    Nat.le_mul_of_pos_left _ k1
  have m3 : ThreeAllRowsDropRank.W b ≤ ThreeCompanionSevenRank.K * ThreeAllRowsDropRank.W b :=
    Nat.le_mul_of_pos_left _ k1
  rw [ThreeCompanionSevenRank.W, ThreeDeepShiftRank.W]
  split <;> split <;> omega

/-- Caller price floor of a row-314 parent outside own height two and own heights `>= 20`,
outside the special class `6010930 mod 9437184`, with `h ≢ 3 mod 4`. -/
theorem price314ge (b : ℕ) (h1 : b % 288 = 82)
    (hn2 : ¬ (4 ∣ 46 + 162 * (b / 288) ∧ ¬ 8 ∣ 46 + 162 * (b / 288)))
    (h20 : ¬ 1048576 ∣ 46 + 162 * (b / 288)) (hsp : b % 9437184 ≠ 6010930)
    (hh : (b / 288) % 4 ≠ 3) :
    16777216 * (1048576 * (57 * (243 * b))) ≤ ThreeCompanionSevenRank.W b := by
  have bot : Bottom b := Or.inr (Or.inr h1)
  have e20 : ¬ 2^20 ∣ 46 + 162 * (b / 288) := by
    rw [show (2:ℕ)^20 = 1048576 by norm_num]; exact h20
  have low := low_le b
  refine le_trans (le_of_eq ?_) low
  rw [ThreeAllRowsDropRank.W, if_neg (by rintro (⟨h, _⟩ | ⟨h, _, _, _⟩ | h) <;> omega),
    ThreeHeightFourNineRank.W, if_neg (by rintro (⟨h, _⟩ | ⟨h, _, _, _⟩ | h) <;> omega),
    ThreeHeightFourTransferRank.W, if_neg (by rintro ⟨h, _, _⟩; omega),
    ThreeSharedEndpointRank.W,
    if_neg (by
      rintro (h | ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
      · exact h bot
      · omega
      · omega
      · exact e20 h),
    if_neg (by rintro ⟨_, h4, h8⟩; exact hn2 ⟨h4, h8⟩), residueRank, residueMultiplier,
    if_neg (by omega), if_neg (by omega), if_pos h1, rank_bottom b bot, weight224,
    if_neg (by omega)]

/-- Level-zero floor of an own-height-two row-314 parent. -/
theorem own_two_floor (b : ℕ) (h1 : b % 288 = 82) (h4 : 4 ∣ 46 + 162 * (b / 288))
    (h8 : ¬ 8 ∣ 46 + 162 * (b / 288)) : 16384 * b ≤ ThreeSharedEndpointRank.W b := by
  have bot : Bottom b := Or.inr (Or.inr h1)
  rw [ThreeSharedEndpointRank.W, rank_bottom b bot]
  split
  · omega
  · split
    · omega
    · rename_i hc2
      exact (hc2 ⟨by omega, h4, h8⟩).elim

/-- Caller price floor of a row-314 parent of own height exactly two, outside the special class
`6010930 mod 9437184`. -/
theorem price314two (b : ℕ) (h1 : b % 288 = 82) (h4 : 4 ∣ 46 + 162 * (b / 288))
    (h8 : ¬ 8 ∣ 46 + 162 * (b / 288)) (hsp : b % 9437184 ≠ 6010930) :
    16777216 * (1048576 * (57 * (16384 * b))) ≤ ThreeCompanionSevenRank.W b := by
  have low := low_le b
  have l0 := own_two_floor b h1 h4 h8
  have l1 := Nat.mul_le_mul_left 57 l0
  have l2 := Nat.mul_le_mul_left 1048576 l1
  have l3 := Nat.mul_le_mul_left 16777216 l2
  refine le_trans (le_trans l3 (le_of_eq ?_)) low
  rw [ThreeAllRowsDropRank.W, if_neg (by rintro (⟨h, _⟩ | ⟨h, _, _, _⟩ | h) <;> omega),
    ThreeHeightFourNineRank.W, if_neg (by rintro (⟨h, _⟩ | ⟨h, _, _, _⟩ | h) <;> omega),
    ThreeHeightFourTransferRank.W, if_neg (by rintro ⟨h, _, _⟩; omega)]

/-- Caller price floor on the special class `b ≡ 6010930 mod 9437184` of row 314
(own height two; the two `2^20`, `2^24` levels do not charge it). -/
theorem price314sp (b : ℕ) (h1 : b % 288 = 82) (h4 : 4 ∣ 46 + 162 * (b / 288))
    (h8 : ¬ 8 ∣ 46 + 162 * (b / 288)) (hsp : b % 9437184 = 6010930) :
    57 * (16384 * b) ≤ ThreeCompanionSevenRank.W b := by
  have low := low_le b
  have l0 := own_two_floor b h1 h4 h8
  have l1 := Nat.mul_le_mul_left 57 l0
  refine le_trans (le_trans l1 (le_of_eq ?_)) low
  rw [ThreeAllRowsDropRank.W, if_pos (by right; right; omega),
    ThreeHeightFourNineRank.W, if_pos (by right; right; omega),
    ThreeHeightFourTransferRank.W, if_neg (by rintro ⟨h, _, _⟩; omega)]

/-- A stopped-arm gate: one cheaper helper family identifies its two stopped arms. -/
theorem gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b c0 A e K t M1 o1 M2 o2 x1 x2 : ℕ}
    (hK : 2^A * 3^e = K)
    (r1 : shortcutStep^[A] c0 = M1 ∧ oddc A c0 = o1)
    (r2 : shortcutStep^[A] (9 * c0 - 1) = M2 ∧ oddc A (9 * c0 - 1) = o2)
    (hx1 : e + o1 = x1) (hx2 : e + 2 + o2 = x2)
    (hc0 : 0 < c0) (h9 : (c0 + K * t) % 9 = 1)
    (price : ThreeCompanionSevenRank.W (c0 + K * t) < ThreeCompanionSevenRank.W b)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P b) :
    P (M1 + 3^x1 * t) ↔ P (M2 + 3^x2 * t) := by
  have hq := below (c0 + K * t) (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9 price
  have lo : P (c0 + K * t) ↔ P (M1 + 3^x1 * t) := by
    have h := affine_run hp A c0 (3^e * t)
    rw [r1.1, r1.2] at h
    have e1 : c0 + 2^A * (3^e * t) = c0 + K * t := by rw [← hK]; ring
    have e2 : M1 + 3^o1 * (3^e * t) = M1 + 3^x1 * t := by rw [← hx1]; ring
    rw [e1, e2] at h
    exact h
  have hi : P (9 * (c0 + K * t) - 1) ↔ P (M2 + 3^x2 * t) := by
    have h := affine_run hp A (9 * c0 - 1) (3^(e + 2) * t)
    rw [r2.1, r2.2] at h
    have e1 : 9 * c0 - 1 + 2^A * (3^(e + 2) * t) = 9 * (c0 + K * t) - 1 := by
      have hm : 2^A * (3^(e + 2) * t) = 9 * (K * t) := by rw [← hK]; ring
      rw [hm]
      generalize K * t = X
      omega
    have e2 : M2 + 3^o2 * (3^(e + 2) * t) = M2 + 3^x2 * t := by rw [← hx2]; ring
    rw [e1, e2] at h
    exact h
  exact (lo.symm.trans hq).trans hi

theorem callerOne (t : ℕ) :
    16777216 * (1048576 * (57 * (243 * (82 + 576 * t)))) ≤
      ThreeCompanionSevenRank.W (82 + 576 * t) :=
  price314ge _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem callerFour (t : ℕ) :
    16777216 * (1048576 * (57 * (243 * (370 + 4608 * t)))) ≤
      ThreeCompanionSevenRank.W (370 + 4608 * t) :=
  price314ge _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem callerTwoSix (t : ℕ) :
    16777216 * (1048576 * (57 * (16384 * (946 + 4608 * t)))) ≤
      ThreeCompanionSevenRank.W (946 + 4608 * t) :=
  price314two _ (by omega) (by omega) (by omega) (by omega)

theorem callerTwoFive (t : ℕ) (hsp : (2098 + 2304 * t) % 9437184 ≠ 6010930) :
    16777216 * (1048576 * (57 * (16384 * (2098 + 2304 * t)))) ≤
      ThreeCompanionSevenRank.W (2098 + 2304 * t) :=
  price314two _ (by omega) (by omega) (by omega) hsp

theorem callerThree (t : ℕ) :
    16777216 * (1048576 * (57 * (243 * (1522 + 2304 * t)))) ≤
      ThreeCompanionSevenRank.W (1522 + 2304 * t) :=
  price314ge _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem callerSpecial (t : ℕ) :
    57 * (16384 * (6010930 + 9437184 * t)) ≤ ThreeCompanionSevenRank.W (6010930 + 9437184 * t) :=
  price314sp _ (by omega) (by omega) (by omega) (by omega)

theorem callerFive (t : ℕ) :
    16777216 * (1048576 * (57 * (243 * (2674 + 9216 * t)))) ≤
      ThreeCompanionSevenRank.W (2674 + 9216 * t) :=
  price314ge _ (by omega) (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 8000000 in
theorem ownOne_stopped {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (82 + 576 * t)) :
    P (82 + 576 * t) ↔ P (9 * (82 + 576 * t) - 1) := by
  have hb := callerOne t
  have arm0 : P (82 + 576 * t) ↔ P (107 + 3^6 * t) := by
    have h := affine_run hp 6 82 (9 * t)
    rw [show shortcutStep^[6] 82 = 107 by decide +kernel, show oddc 6 82 = 4 by decide +kernel] at h
    have e1 : 82 + 2^6 * (9 * t) = 82 + 576 * t := by ring
    have e2 : 107 + 3^4 * (9 * t) = 107 + 3^6 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (82 + 576 * t) - 1) ↔ P (935 + 3^8 * t) := by
    have h := affine_run hp 6 737 (81 * t)
    rw [show shortcutStep^[6] 737 = 935 by decide +kernel, show oddc 6 737 = 4 by decide +kernel] at h
    have e1 : 737 + 2^6 * (81 * t) = 9 * (82 + 576 * t) - 1 := by norm_num <;> omega
    have e2 : 935 + 3^4 * (81 * t) = 935 + 3^8 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (107 + 3^6 * t) ↔ P (686441 + 3^14 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 169300) (A := 17) (e := 2) (K := 1179648) (t := t)
      (M1 := 107) (o1 := 4) (M2 := 686441) (o2 := 10) (x1 := 6) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (169300 + 1179648 * t) (by omega) (by omega); omega) below
  have g1 : P (2059334 + 3^15 * t) ↔ P (686441 + 3^14 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 4160722708) (A := 30) (e := 3) (K := 28991029248) (t := t)
      (M1 := 2059334) (o1 := 12) (M2 := 686441) (o2 := 9) (x1 := 15) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (4160722708 + 28991029248 * t) (by omega) (by omega); omega) below
  have g2 : P (2059334 + 3^15 * t) ↔ P (6177869 + 3^16 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 5417524) (A := 22) (e := 2) (K := 37748736) (t := t)
      (M1 := 2059334) (o1 := 13) (M2 := 6177869) (o2 := 12) (x1 := 15) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (5417524 + 37748736 * t) (by omega) (by omega); omega) below
  have g3 : P (76270 + 3^12 * t) ↔ P (6177869 + 3^16 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 97515451) (A := 23) (e := 4) (K := 679477248) (t := t)
      (M1 := 76270) (o1 := 8) (M2 := 6177869) (o2 := 10) (x1 := 12) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (97515451 + 679477248 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g4 : P (76270 + 3^12 * t) ↔ P (25424 + 3^11 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 86679316) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 76270) (o1 := 10) (M2 := 25424) (o2 := 7) (x1 := 12) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (86679316 + 603979776 * t) (by omega) (by omega); omega) below
  have g5 : P (76274 + 3^12 * t) ↔ P (25424 + 3^11 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 173365012) (A := 27) (e := 2) (K := 1207959552) (t := t)
      (M1 := 76274) (o1 := 10) (M2 := 25424) (o2 := 7) (x1 := 12) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (173365012 + 1207959552 * t) (by omega) (by omega); omega) below
  have g6 : P (76274 + 3^12 * t) ↔ P (6178078 + 3^16 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 86683348) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 76274) (o1 := 10) (M2 := 6178078) (o2 := 12) (x1 := 12) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (86683348 + 603979776 * t) (by omega) (by omega); omega) below
  have g7 : P (228824 + 3^13 * t) ↔ P (6178078 + 3^16 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 97518772) (A := 23) (e := 4) (K := 679477248) (t := t)
      (M1 := 228824) (o1 := 9) (M2 := 6178078) (o2 := 10) (x1 := 13) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (97518772 + 679477248 * t) (by omega) (by omega); omega) below
  have g8 : P (25427 + 3^11 * t) ↔ P (228824 + 3^13 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 8126740) (A := 21) (e := 3) (K := 56623104) (t := t)
      (M1 := 25427) (o1 := 8) (M2 := 228824) (o2 := 8) (x1 := 11) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (8126740 + 56623104 * t) (by omega) (by omega); omega) below
  have g9 : P (686531 + 3^14 * t) ↔ P (25427 + 3^11 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 1523899) (A := 17) (e := 4) (K := 10616832) (t := t)
      (M1 := 686531) (o1 := 10) (M2 := 25427) (o2 := 5) (x1 := 14) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (1523899 + 10616832 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g10 : P (314 + 3^7 * t) ↔ P (686531 + 3^14 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 338644) (A := 18) (e := 2) (K := 2359296) (t := t)
      (M1 := 314) (o1 := 5) (M2 := 686531) (o2 := 10) (x1 := 7) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (338644 + 2359296 * t) (by omega) (by omega); omega) below
  have g11 : P (314 + 3^7 * t) ↔ P (75815 + 3^12 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 1972) (A := 9) (e := 3) (K := 13824) (t := t)
      (M1 := 314) (o1 := 4) (M2 := 75815) (o2 := 7) (x1 := 7) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (1972 + 13824 * t) (by omega) (by omega); omega) below
  have g12 : P (75815 + 3^12 * t) ↔ P (227441 + 3^13 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 3101825332) (A := 28) (e := 4) (K := 21743271936) (t := t)
      (M1 := 75815) (o1 := 8) (M2 := 227441) (o2 := 7) (x1 := 12) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (3101825332 + 21743271936 * t) (by omega) (by omega); omega) below
  have g13 : P (227447 + 3^13 * t) ↔ P (227441 + 3^13 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 168283) (A := 17) (e := 2) (K := 1179648) (t := t)
      (M1 := 227447) (o1 := 11) (M2 := 227441) (o2 := 9) (x1 := 13) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (168283 + 1179648 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g14 : P (104 + 3^6 * t) ↔ P (227447 + 3^13 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 21540628) (A := 24) (e := 2) (K := 150994944) (t := t)
      (M1 := 104) (o1 := 4) (M2 := 227447) (o2 := 9) (x1 := 6) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (21540628 + 150994944 * t) (by omega) (by omega); omega) below
  have g15 : P (104 + 3^6 * t) ↔ P (2044777 + 3^15 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 84052) (A := 16) (e := 2) (K := 589824) (t := t)
      (M1 := 104) (o1 := 4) (M2 := 2044777) (o2 := 11) (x1 := 6) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (84052 + 589824 * t) (by omega) (by omega); omega) below
  have g16 : P (935 + 3^8 * t) ↔ P (2044777 + 3^15 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 2065667860) (A := 29) (e := 3) (K := 14495514624) (t := t)
      (M1 := 935) (o1 := 5) (M2 := 2044777) (o2 := 10) (x1 := 8) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (2065667860 + 14495514624 * t) (by omega) (by omega); omega) below
  exact ((((((((((((((((((arm0).trans g0).trans g1.symm).trans g2).trans g3.symm).trans g4).trans g5.symm).trans g6).trans g7.symm).trans g8.symm).trans g9.symm).trans g10.symm).trans g11).trans g12).trans g13.symm).trans g14.symm).trans g15).trans g16.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem ownFour_stopped {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (370 + 4608 * t)) :
    P (370 + 4608 * t) ↔ P (9 * (370 + 4608 * t) - 1) := by
  have hb := callerFour t
  have arm0 : P (370 + 4608 * t) ↔ P (59 + 3^6 * t) := by
    have h := affine_run hp 9 370 (9 * t)
    rw [show shortcutStep^[9] 370 = 59 by decide +kernel, show oddc 9 370 = 4 by decide +kernel] at h
    have e1 : 370 + 2^9 * (9 * t) = 370 + 4608 * t := by ring
    have e2 : 59 + 3^4 * (9 * t) = 59 + 3^6 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (370 + 4608 * t) - 1) ↔ P (527 + 3^8 * t) := by
    have h := affine_run hp 9 3329 (81 * t)
    rw [show shortcutStep^[9] 3329 = 527 by decide +kernel, show oddc 9 3329 = 4 by decide +kernel] at h
    have e1 : 3329 + 2^9 * (81 * t) = 9 * (370 + 4608 * t) - 1 := by norm_num <;> omega
    have e2 : 527 + 3^4 * (81 * t) = 527 + 3^8 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (59 + 3^6 * t) ↔ P (14329 + 3^11 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 3053332) (A := 22) (e := 2) (K := 37748736) (t := t)
      (M1 := 59) (o1 := 4) (M2 := 14329) (o2 := 7) (x1 := 6) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (3053332 + 37748736 * t) (by omega) (by omega); omega) below
  have g1 : P (14330 + 3^11 * t) ↔ P (14329 + 3^11 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 6106699) (A := 23) (e := 2) (K := 75497472) (t := t)
      (M1 := 14330) (o1 := 9) (M2 := 14329) (o2 := 7) (x1 := 11) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (6106699 + 75497472 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g2 : P (14330 + 3^11 * t) ↔ P (128951 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 286228) (A := 17) (e := 3) (K := 3538944) (t := t)
      (M1 := 14330) (o1 := 8) (M2 := 128951) (o2 := 8) (x1 := 11) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (286228 + 3538944 * t) (by omega) (by omega); omega) below
  have g3 : P (128951 + 3^13 * t) ↔ P (42983 + 3^12 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 286219) (A := 17) (e := 3) (K := 3538944) (t := t)
      (M1 := 128951) (o1 := 10) (M2 := 42983) (o2 := 7) (x1 := 13) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (286219 + 3538944 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g4 : P (1592 + 3^9 * t) ↔ P (42983 + 3^12 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 362260) (A := 11) (e := 7) (K := 4478976) (t := t)
      (M1 := 1592) (o1 := 2) (M2 := 42983) (o2 := 3) (x1 := 9) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (362260 + 4478976 * t) (by omega) (by omega); omega) below
  have g5 : P (1592 + 3^9 * t) ↔ P (530 + 3^8 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 1675) (A := 8) (e := 4) (K := 20736) (t := t)
      (M1 := 1592) (o1 := 5) (M2 := 530) (o2 := 2) (x1 := 9) (x2 := 8)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (1675 + 20736 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g6 : P (530 + 3^8 * t) ↔ P (385049 + 3^14 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 2279188) (A := 20) (e := 3) (K := 28311552) (t := t)
      (M1 := 530) (o1 := 5) (M2 := 385049) (o2 := 9) (x1 := 8) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (2279188 + 28311552 * t) (by omega) (by omega); omega) below
  have g7 : P (128350 + 3^13 * t) ↔ P (385049 + 3^14 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 583474708) (A := 28) (e := 3) (K := 7247757312) (t := t)
      (M1 := 128350) (o1 := 10) (M2 := 385049) (o2 := 9) (x1 := 13) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (583474708 + 7247757312 * t) (by omega) (by omega); omega) below
  have g8 : P (4754 + 3^10 * t) ↔ P (128350 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 3038932) (A := 22) (e := 2) (K := 37748736) (t := t)
      (M1 := 4754) (o1 := 8) (M2 := 128350) (o2 := 9) (x1 := 10) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (3038932 + 37748736 * t) (by omega) (by omega); omega) below
  have g9 : P (4754 + 3^10 * t) ↔ P (384895 + 3^14 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 48603412) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 4754) (o1 := 8) (M2 := 384895) (o2 := 10) (x1 := 10) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (48603412 + 603979776 * t) (by omega) (by omega); omega) below
  have g10 : P (128299 + 3^13 * t) ↔ P (384895 + 3^14 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 145810324) (A := 26) (e := 3) (K := 1811939328) (t := t)
      (M1 := 128299) (o1 := 10) (M2 := 384895) (o2 := 9) (x1 := 13) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (145810324 + 1811939328 * t) (by omega) (by omega); omega) below
  have g11 : P (128299 + 3^13 * t) ↔ P (128296 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 3417364) (A := 19) (e := 4) (K := 42467328) (t := t)
      (M1 := 128299) (o1 := 9) (M2 := 128296) (o2 := 7) (x1 := 13) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (3417364 + 42467328 * t) (by omega) (by omega); omega) below
  have g12 : P (128296 + 3^13 * t) ↔ P (128297 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 3417355) (A := 19) (e := 4) (K := 42467328) (t := t)
      (M1 := 128296) (o1 := 9) (M2 := 128297) (o2 := 7) (x1 := 13) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (3417355 + 42467328 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g13 : P (42767 + 3^12 * t) ↔ P (128297 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 4325140) (A := 13) (e := 8) (K := 53747712) (t := t)
      (M1 := 42767) (o1 := 4) (M2 := 128297) (o2 := 3) (x1 := 12) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (4325140 + 53747712 * t) (by omega) (by omega); omega) below
  have g14 : P (176 + 3^7 * t) ↔ P (42767 + 3^12 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 284788) (A := 17) (e := 3) (K := 3538944) (t := t)
      (M1 := 176) (o1 := 4) (M2 := 42767) (o2 := 7) (x1 := 7) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (284788 + 3538944 * t) (by omega) (by omega); omega) below
  have g15 : P (176 + 3^7 * t) ↔ P (42692 + 3^12 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 8884) (A := 12) (e := 3) (K := 110592) (t := t)
      (M1 := 176) (o1 := 4) (M2 := 42692) (o2 := 7) (x1 := 7) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (8884 + 110592 * t) (by omega) (by omega); omega) below
  have g16 : P (42692 + 3^12 * t) ↔ P (42691 + 3^12 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 5117140) (A := 18) (e := 5) (K := 63700992) (t := t)
      (M1 := 42692) (o1 := 7) (M2 := 42691) (o2 := 5) (x1 := 12) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (5117140 + 63700992 * t) (by omega) (by omega); omega) below
  have g17 : P (42691 + 3^12 * t) ↔ P (14231 + 3^11 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 213211) (A := 15) (e := 4) (K := 2654208) (t := t)
      (M1 := 42691) (o1 := 8) (M2 := 14231) (o2 := 5) (x1 := 12) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (213211 + 2654208 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g18 : P (14231 + 3^11 * t) ↔ P (128060 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 1515988) (A := 21) (e := 2) (K := 18874368) (t := t)
      (M1 := 14231) (o1 := 9) (M2 := 128060) (o2 := 9) (x1 := 11) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (1515988 + 18874368 * t) (by omega) (by omega); omega) below
  have g19 : P (384182 + 3^14 * t) ↔ P (128060 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 3032011) (A := 22) (e := 2) (K := 37748736) (t := t)
      (M1 := 384182) (o1 := 12) (M2 := 128060) (o2 := 9) (x1 := 14) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (3032011 + 37748736 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g20 : P (384182 + 3^14 * t) ↔ P (42686 + 3^12 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 1705492) (A := 18) (e := 4) (K := 21233664) (t := t)
      (M1 := 384182) (o1 := 10) (M2 := 42686) (o2 := 6) (x1 := 14) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (1705492 + 21233664 * t) (by omega) (by omega); omega) below
  have g21 : P (128051 + 3^13 * t) ↔ P (42686 + 3^12 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 568459) (A := 18) (e := 3) (K := 7077888) (t := t)
      (M1 := 128051) (o1 := 10) (M2 := 42686) (o2 := 7) (x1 := 13) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (568459 + 7077888 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g22 : P (128051 + 3^13 * t) ↔ P (128050 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 327438100) (A := 24) (e := 5) (K := 4076863488) (t := t)
      (M1 := 128051) (o1 := 8) (M2 := 128050) (o2 := 6) (x1 := 13) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (327438100 + 4076863488 * t) (by omega) (by omega); omega) below
  have g23 : P (527 + 3^8 * t) ↔ P (128050 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 568468) (A := 18) (e := 3) (K := 7077888) (t := t)
      (M1 := 527) (o1 := 5) (M2 := 128050) (o2 := 8) (x1 := 8) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (568468 + 7077888 * t) (by omega) (by omega); omega) below
  exact (((((((((((((((((((((((((arm0).trans g0).trans g1.symm).trans g2).trans g3).trans g4.symm).trans g5).trans g6).trans g7.symm).trans g8.symm).trans g9).trans g10.symm).trans g11).trans g12).trans g13.symm).trans g14.symm).trans g15).trans g16).trans g17).trans g18).trans g19.symm).trans g20).trans g21.symm).trans g22).trans g23.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem ownFive_stopped {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (2674 + 9216 * t)) :
    P (2674 + 9216 * t) ↔ P (9 * (2674 + 9216 * t) - 1) := by
  have hb := callerFive t
  have arm0 : P (2674 + 9216 * t) ↔ P (1907 + 3^8 * t) := by
    have h := affine_run hp 10 2674 (9 * t)
    rw [show shortcutStep^[10] 2674 = 1907 by decide +kernel, show oddc 10 2674 = 6 by decide +kernel] at h
    have e1 : 2674 + 2^10 * (9 * t) = 2674 + 9216 * t := by ring
    have e2 : 1907 + 3^6 * (9 * t) = 1907 + 3^8 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (2674 + 9216 * t) - 1) ↔ P (17135 + 3^10 * t) := by
    have h := affine_run hp 10 24065 (81 * t)
    rw [show shortcutStep^[10] 24065 = 17135 by decide +kernel, show oddc 10 24065 = 6 by decide +kernel] at h
    have e1 : 24065 + 2^10 * (81 * t) = 9 * (2674 + 9216 * t) - 1 := by norm_num <;> omega
    have e2 : 17135 + 3^6 * (81 * t) = 17135 + 3^10 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (1907 + 3^8 * t) ↔ P (154286 + 3^12 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 256852) (A := 15) (e := 3) (K := 884736) (t := t)
      (M1 := 1907) (o1 := 5) (M2 := 154286) (o2 := 7) (x1 := 8) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (256852 + 884736 * t) (by omega) (by omega); omega) below
  have g1 : P (462860 + 3^13 * t) ↔ P (154286 + 3^12 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 2805509908) (A := 30) (e := 2) (K := 9663676416) (t := t)
      (M1 := 462860) (o1 := 11) (M2 := 154286) (o2 := 8) (x1 := 13) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (2805509908 + 9663676416 * t) (by omega) (by omega); omega) below
  have g2 : P (462860 + 3^13 * t) ↔ P (462854 + 3^13 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 43835860) (A := 24) (e := 2) (K := 150994944) (t := t)
      (M1 := 462860) (o1 := 11) (M2 := 462854) (o2 := 9) (x1 := 13) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (43835860 + 150994944 * t) (by omega) (by omega); omega) below
  have g3 : P (462854 + 3^13 * t) ↔ P (4165673 + 3^15 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 65753659) (A := 23) (e := 3) (K := 226492416) (t := t)
      (M1 := 462854) (o1 := 10) (M2 := 4165673) (o2 := 10) (x1 := 13) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (65753659 + 226492416 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g4 : P (4165673 + 3^15 * t) ↔ P (17144 + 3^10 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 16438411) (A := 21) (e := 3) (K := 56623104) (t := t)
      (M1 := 4165673) (o1 := 12) (M2 := 17144) (o2 := 5) (x1 := 15) (x2 := 10)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (16438411 + 56623104 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g5 : P (17144 + 3^10 * t) ↔ P (5714 + 3^9 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 21403) (A := 13) (e := 2) (K := 73728) (t := t)
      (M1 := 17144) (o1 := 8) (M2 := 5714) (o2 := 5) (x1 := 10) (x2 := 9)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (21403 + 73728 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g6 : P (5714 + 3^9 * t) ↔ P (462619 + 3^13 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 64180) (A := 13) (e := 3) (K := 221184) (t := t)
      (M1 := 5714) (o1 := 6) (M2 := 462619) (o2 := 8) (x1 := 9) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (64180 + 221184 * t) (by omega) (by omega); omega) below
  have g7 : P (1904 + 3^8 * t) ↔ P (462619 + 3^13 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 701017876) (A := 28) (e := 2) (K := 2415919104) (t := t)
      (M1 := 1904) (o1 := 6) (M2 := 462619) (o2 := 9) (x1 := 8) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (701017876 + 2415919104 * t) (by omega) (by omega); omega) below
  have g8 : P (1904 + 3^8 * t) ↔ P (12490286 + 3^16 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 2738260) (A := 20) (e := 2) (K := 9437184) (t := t)
      (M1 := 1904) (o1 := 6) (M2 := 12490286) (o2 := 12) (x1 := 8) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (2738260 + 9437184 * t) (by omega) (by omega); omega) below
  have g9 : P (51401 + 3^11 * t) ↔ P (12490286 + 3^16 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 110899540) (A := 19) (e := 6) (K := 382205952) (t := t)
      (M1 := 51401) (o1 := 5) (M2 := 12490286) (o2 := 8) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (110899540 + 382205952 * t) (by omega) (by omega); omega) below
  have g10 : P (51401 + 3^11 * t) ↔ P (154198 + 3^12 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 175245076) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 51401) (o1 := 9) (M2 := 154198) (o2 := 8) (x1 := 11) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (175245076 + 603979776 * t) (by omega) (by omega); omega) below
  have g11 : P (17135 + 3^10 * t) ↔ P (154198 + 3^12 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 1369099) (A := 19) (e := 2) (K := 4718592) (t := t)
      (M1 := 17135) (o1 := 8) (M2 := 154198) (o2 := 8) (x1 := 10) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (1369099 + 4718592 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  exact (((((((((((((arm0).trans g0).trans g1.symm).trans g2).trans g3).trans g4).trans g5).trans g6).trans g7.symm).trans g8).trans g9.symm).trans g10).trans g11.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem ownTwoSix_stopped {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (946 + 4608 * t)) :
    P (946 + 4608 * t) ↔ P (9 * (946 + 4608 * t) - 1) := by
  have hb := callerTwoSix t
  have arm0 : P (946 + 4608 * t) ↔ P (50 + 3^5 * t) := by
    have h := affine_run hp 9 946 (9 * t)
    rw [show shortcutStep^[9] 946 = 50 by decide +kernel, show oddc 9 946 = 3 by decide +kernel] at h
    have e1 : 946 + 2^9 * (9 * t) = 946 + 4608 * t := by ring
    have e2 : 50 + 3^3 * (9 * t) = 50 + 3^5 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (946 + 4608 * t) - 1) ↔ P (449 + 3^7 * t) := by
    have h := affine_run hp 9 8513 (81 * t)
    rw [show shortcutStep^[9] 8513 = 449 by decide +kernel, show oddc 9 8513 = 3 by decide +kernel] at h
    have e1 : 8513 + 2^9 * (81 * t) = 9 * (946 + 4608 * t) - 1 := by norm_num <;> omega
    have e2 : 449 + 3^3 * (81 * t) = 449 + 3^7 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (50 + 3^5 * t) ↔ P (1346 + 3^8 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 2836) (A := 9) (e := 3) (K := 13824) (t := t)
      (M1 := 50) (o1 := 2) (M2 := 1346) (o2 := 3) (x1 := 5) (x2 := 8)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (2836 + 13824 * t) (by omega) (by omega); omega) below
  have g1 : P (1346 + 3^8 * t) ↔ P (2943296 + 3^15 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 15486292) (A := 23) (e := 2) (K := 75497472) (t := t)
      (M1 := 1346) (o1 := 6) (M2 := 2943296) (o2 := 11) (x1 := 8) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (15486292 + 75497472 * t) (by omega) (by omega); omega) below
  have g2 : P (36337 + 3^11 * t) ↔ P (2943296 + 3^15 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 11614708) (A := 21) (e := 3) (K := 56623104) (t := t)
      (M1 := 36337) (o1 := 8) (M2 := 2943296) (o2 := 10) (x1 := 11) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (11614708 + 56623104 * t) (by omega) (by omega); omega) below
  have g3 : P (36337 + 3^11 * t) ↔ P (2943242 + 3^15 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 15486004) (A := 23) (e := 2) (K := 75497472) (t := t)
      (M1 := 36337) (o1 := 9) (M2 := 2943242) (o2 := 11) (x1 := 11) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (15486004 + 75497472 * t) (by omega) (by omega); omega) below
  have g4 : P (981080 + 3^14 * t) ↔ P (2943242 + 3^15 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 61943995) (A := 25) (e := 2) (K := 301989888) (t := t)
      (M1 := 981080) (o1 := 12) (M2 := 2943242) (o2 := 11) (x1 := 14) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (61943995 + 301989888 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g5 : P (981080 + 3^14 * t) ↔ P (981079 + 3^14 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 991102987) (A := 29) (e := 2) (K := 4831838208) (t := t)
      (M1 := 981080) (o1 := 12) (M2 := 981079) (o2 := 10) (x1 := 14) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (991102987 + 4831838208 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g6 : P (109009 + 3^12 * t) ↔ P (981079 + 3^14 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 5946617620) (A := 30) (e := 3) (K := 28991029248) (t := t)
      (M1 := 109009) (o1 := 9) (M2 := 981079) (o2 := 9) (x1 := 12) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (5946617620 + 28991029248 * t) (by omega) (by omega); omega) below
  have g7 : P (109009 + 3^12 * t) ↔ P (327026 + 3^13 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 247774996) (A := 27) (e := 2) (K := 1207959552) (t := t)
      (M1 := 109009) (o1 := 10) (M2 := 327026) (o2 := 9) (x1 := 12) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (247774996 + 1207959552 * t) (by omega) (by omega); omega) below
  have g8 : P (327026 + 3^13 * t) ↔ P (327025 + 3^13 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 26132491) (A := 19) (e := 5) (K := 127401984) (t := t)
      (M1 := 327026) (o1 := 8) (M2 := 327025) (o2 := 6) (x1 := 13) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (26132491 + 127401984 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g9 : P (4040 + 3^9 * t) ↔ P (327025 + 3^13 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 11614420) (A := 21) (e := 3) (K := 56623104) (t := t)
      (M1 := 4040) (o1 := 6) (M2 := 327025) (o2 := 8) (x1 := 9) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (11614420 + 56623104 * t) (by omega) (by omega); omega) below
  have g10 : P (4040 + 3^9 * t) ↔ P (2945153 + 3^15 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 743810932) (A := 27) (e := 3) (K := 3623878656) (t := t)
      (M1 := 4040) (o1 := 6) (M2 := 2945153) (o2 := 10) (x1 := 9) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (743810932 + 3623878656 * t) (by omega) (by omega); omega) below
  have g11 : P (2945153 + 3^15 * t) ↔ P (2945159 + 3^15 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 11622043) (A := 21) (e := 3) (K := 56623104) (t := t)
      (M1 := 2945153) (o1 := 12) (M2 := 2945159) (o2 := 10) (x1 := 15) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (11622043 + 56623104 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g12 : P (2945159 + 3^15 * t) ↔ P (327239 + 3^13 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 991745812) (A := 29) (e := 2) (K := 4831838208) (t := t)
      (M1 := 2945159) (o1 := 13) (M2 := 327239) (o2 := 9) (x1 := 15) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (991745812 + 4831838208 * t) (by omega) (by omega); omega) below
  have g13 : P (981715 + 3^14 * t) ↔ P (327239 + 3^13 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 139463956) (A := 23) (e := 4) (K := 679477248) (t := t)
      (M1 := 981715) (o1 := 10) (M2 := 327239) (o2 := 7) (x1 := 14) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (139463956 + 679477248 * t) (by omega) (by omega); omega) below
  have g14 : P (12122 + 3^10 * t) ↔ P (981715 + 3^14 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 968500) (A := 19) (e := 2) (K := 4718592) (t := t)
      (M1 := 12122) (o1 := 8) (M2 := 981715) (o2 := 10) (x1 := 10) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (968500 + 4718592 * t) (by omega) (by omega); omega) below
  have g15 : P (449 + 3^7 * t) ↔ P (12122 + 3^10 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 2905876) (A := 19) (e := 3) (K := 14155776) (t := t)
      (M1 := 449) (o1 := 4) (M2 := 12122) (o2 := 5) (x1 := 7) (x2 := 10)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (2905876 + 14155776 * t) (by omega) (by omega); omega) below
  exact (((((((((((((((((arm0).trans g0).trans g1).trans g2.symm).trans g3).trans g4.symm).trans g5).trans g6.symm).trans g7).trans g8).trans g9.symm).trans g10).trans g11).trans g12).trans g13.symm).trans g14.symm).trans g15.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem ownTwoFive_stopped {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (hsp : (2098 + 2304 * t) % 9437184 ≠ 6010930)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (2098 + 2304 * t)) :
    P (2098 + 2304 * t) ↔ P (9 * (2098 + 2304 * t) - 1) := by
  have hb := callerTwoFive t hsp
  have arm0 : P (2098 + 2304 * t) ↔ P (665 + 3^6 * t) := by
    have h := affine_run hp 8 2098 (9 * t)
    rw [show shortcutStep^[8] 2098 = 665 by decide +kernel, show oddc 8 2098 = 4 by decide +kernel] at h
    have e1 : 2098 + 2^8 * (9 * t) = 2098 + 2304 * t := by ring
    have e2 : 665 + 3^4 * (9 * t) = 665 + 3^6 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (2098 + 2304 * t) - 1) ↔ P (5975 + 3^8 * t) := by
    have h := affine_run hp 8 18881 (81 * t)
    rw [show shortcutStep^[8] 18881 = 5975 by decide +kernel, show oddc 8 18881 = 4 by decide +kernel] at h
    have e1 : 18881 + 2^8 * (81 * t) = 9 * (2098 + 2304 * t) - 1 := by norm_num <;> omega
    have e2 : 5975 + 3^4 * (81 * t) = 5975 + 3^8 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (665 + 3^6 * t) ↔ P (39210374 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 4298068) (A := 19) (e := 2) (K := 4718592) (t := t)
      (M1 := 665) (o1 := 4) (M2 := 39210374) (o2 := 12) (x1 := 6) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (4298068 + 4718592 * t) (by omega) (by omega); omega) below
  have g1 : P (39210374 + 3^16 * t) ↔ P (39210373 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 9902749627) (A := 27) (e := 4) (K := 10871635968) (t := t)
      (M1 := 39210374) (o1 := 12) (M2 := 39210373) (o2 := 10) (x1 := 16) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (9902749627 + 10871635968 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g2 : P (4356710 + 3^14 * t) ↔ P (39210373 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 232095691) (A := 20) (e := 5) (K := 254803968) (t := t)
      (M1 := 4356710) (o1 := 9) (M2 := 39210373) (o2 := 9) (x1 := 14) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (232095691 + 254803968 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g3 : P (4356710 + 3^14 * t) ↔ P (4356706 + 3^14 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 58023892) (A := 18) (e := 5) (K := 63700992) (t := t)
      (M1 := 4356710) (o1 := 9) (M2 := 4356706) (o2 := 7) (x1 := 14) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (58023892 + 63700992 * t) (by omega) (by omega); omega) below
  have g4 : P (4356706 + 3^14 * t) ↔ P (161360 + 3^11 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 2200608532) (A := 28) (e := 2) (K := 2415919104) (t := t)
      (M1 := 4356706) (o1 := 12) (M2 := 161360) (o2 := 7) (x1 := 14) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (2200608532 + 2415919104 * t) (by omega) (by omega); omega) below
  have g5 : P (161360 + 3^11 * t) ↔ P (39210470 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 3300924628) (A := 27) (e := 3) (K := 3623878656) (t := t)
      (M1 := 161360) (o1 := 8) (M2 := 39210470) (o2 := 11) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (3300924628 + 3623878656 * t) (by omega) (by omega); omega) below
  have g6 : P (17929 + 3^9 * t) ↔ P (39210470 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 825231124) (A := 25) (e := 3) (K := 905969664) (t := t)
      (M1 := 17929) (o1 := 6) (M2 := 39210470) (o2 := 11) (x1 := 9) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (825231124 + 905969664 * t) (by omega) (by omega); omega) below
  have g7 : P (17929 + 3^9 * t) ↔ P (39208306 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 550123732) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 17929) (o1 := 7) (M2 := 39208306) (o2 := 12) (x1 := 9) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (550123732 + 603979776 * t) (by omega) (by omega); omega) below
  have g8 : P (39208306 + 3^16 * t) ↔ P (13069433 + 3^15 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 137530900) (A := 24) (e := 2) (K := 150994944) (t := t)
      (M1 := 39208306) (o1 := 14) (M2 := 13069433) (o2 := 11) (x1 := 16) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (137530900 + 150994944 * t) (by omega) (by omega); omega) below
  have g9 : P (13069433 + 3^15 * t) ↔ P (1452161 + 3^13 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 137530891) (A := 24) (e := 2) (K := 150994944) (t := t)
      (M1 := 13069433) (o1 := 13) (M2 := 1452161) (o2 := 9) (x1 := 15) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (137530891 + 150994944 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g10 : P (1452161 + 3^13 * t) ↔ P (1452158 + 3^13 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 43515604) (A := 16) (e := 6) (K := 47775744) (t := t)
      (M1 := 1452161) (o1 := 7) (M2 := 1452158) (o2 := 5) (x1 := 13) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (43515604 + 47775744 * t) (by omega) (by omega); omega) below
  have g11 : P (484055 + 3^12 * t) ↔ P (1452158 + 3^13 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 32636692) (A := 14) (e := 7) (K := 35831808) (t := t)
      (M1 := 484055) (o1 := 5) (M2 := 1452158) (o2 := 4) (x1 := 12) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (32636692 + 35831808 * t) (by omega) (by omega); omega) below
  have g12 : P (13069511 + 3^15 * t) ↔ P (484055 + 3^12 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 412593940) (A := 24) (e := 3) (K := 452984832) (t := t)
      (M1 := 13069511) (o1 := 12) (M2 := 484055) (o2 := 7) (x1 := 15) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (412593940 + 452984832 * t) (by omega) (by omega); omega) below
  have g13 : P (13069511 + 3^15 * t) ↔ P (4356499 + 3^14 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 9902272276) (A := 27) (e := 4) (K := 10871635968) (t := t)
      (M1 := 13069511) (o1 := 11) (M2 := 4356499) (o2 := 8) (x1 := 15) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (9902272276 + 10871635968 * t) (by omega) (by omega); omega) below
  have g14 : P (664 + 3^6 * t) ↔ P (4356499 + 3^14 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 906580) (A := 12) (e := 5) (K := 995328) (t := t)
      (M1 := 664) (o1 := 1) (M2 := 4356499) (o2 := 7) (x1 := 6) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (906580 + 995328 * t) (by omega) (by omega); omega) below
  have g15 : P (664 + 3^6 * t) ↔ P (483965 + 3^12 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 50356) (A := 11) (e := 3) (K := 55296) (t := t)
      (M1 := 664) (o1 := 3) (M2 := 483965) (o2 := 7) (x1 := 6) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (50356 + 55296 * t) (by omega) (by omega); omega) below
  have g16 : P (483965 + 3^12 * t) ↔ P (39201164 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 26401128724) (A := 30) (e := 3) (K := 28991029248) (t := t)
      (M1 := 483965) (o1 := 9) (M2 := 39201164) (o2 := 11) (x1 := 12) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (26401128724 + 28991029248 * t) (by omega) (by omega); omega) below
  have g17 : P (161324 + 3^11 * t) ↔ P (39201164 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 550023508) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 161324) (o1 := 9) (M2 := 39201164) (o2 := 12) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (550023508 + 603979776 * t) (by omega) (by omega); omega) below
  have g18 : P (161324 + 3^11 * t) ↔ P (13067201 + 3^15 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 11138101588) (A := 24) (e := 6) (K := 12230590464) (t := t)
      (M1 := 161324) (o1 := 5) (M2 := 13067201) (o2 := 7) (x1 := 11) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (11138101588 + 12230590464 * t) (by omega) (by omega); omega) below
  have g19 : P (39201602 + 3^16 * t) ↔ P (13067201 + 3^15 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 2475133588) (A := 25) (e := 4) (K := 2717908992) (t := t)
      (M1 := 39201602) (o1 := 12) (M2 := 13067201) (o2 := 9) (x1 := 16) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (2475133588 + 2717908992 * t) (by omega) (by omega); omega) below
  have g20 : P (5975 + 3^8 * t) ↔ P (39201602 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 3300178132) (A := 27) (e := 3) (K := 3623878656) (t := t)
      (M1 := 5975) (o1 := 5) (M2 := 39201602) (o2 := 11) (x1 := 8) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (3300178132 + 3623878656 * t) (by omega) (by omega); omega) below
  exact ((((((((((((((((((((((arm0).trans g0).trans g1).trans g2.symm).trans g3).trans g4).trans g5).trans g6.symm).trans g7).trans g8).trans g9).trans g10).trans g11.symm).trans g12.symm).trans g13).trans g14.symm).trans g15).trans g16).trans g17.symm).trans g18).trans g19.symm).trans g20.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem ownThree_stopped {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (1522 + 2304 * t)) :
    P (1522 + 2304 * t) ↔ P (9 * (1522 + 2304 * t) - 1) := by
  have hb := callerThree t
  have arm0 : P (1522 + 2304 * t) ↔ P (1448 + 3^7 * t) := by
    have h := affine_run hp 8 1522 (9 * t)
    rw [show shortcutStep^[8] 1522 = 1448 by decide +kernel, show oddc 8 1522 = 5 by decide +kernel] at h
    have e1 : 1522 + 2^8 * (9 * t) = 1522 + 2304 * t := by ring
    have e2 : 1448 + 3^5 * (9 * t) = 1448 + 3^7 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (1522 + 2304 * t) - 1) ↔ P (13004 + 3^9 * t) := by
    have h := affine_run hp 8 13697 (81 * t)
    rw [show shortcutStep^[8] 13697 = 13004 by decide +kernel, show oddc 8 13697 = 5 by decide +kernel] at h
    have e1 : 13697 + 2^8 * (81 * t) = 9 * (1522 + 2304 * t) - 1 := by norm_num <;> omega
    have e2 : 13004 + 3^5 * (81 * t) = 13004 + 3^9 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (1448 + 3^7 * t) ↔ P (85383470 + 3^17 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 399332692) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 1448) (o1 := 5) (M2 := 85383470) (o2 := 13) (x1 := 7) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (399332692 + 603979776 * t) (by omega) (by omega); omega) below
  have g1 : P (85383470 + 3^17 * t) ↔ P (28461158 + 3^16 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 4791992212) (A := 28) (e := 3) (K := 7247757312) (t := t)
      (M1 := 85383470) (o1 := 14) (M2 := 28461158) (o2 := 11) (x1 := 17) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (4791992212 + 7247757312 * t) (by omega) (by omega); omega) below
  have g2 : P (28461158 + 3^16 * t) ↔ P (28461152 + 3^16 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 898498324) (A := 24) (e := 4) (K := 1358954496) (t := t)
      (M1 := 28461158) (o1 := 12) (M2 := 28461152) (o2 := 10) (x1 := 16) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (898498324 + 1358954496 * t) (by omega) (by omega); omega) below
  have g3 : P (28461152 + 3^16 * t) ↔ P (3162350 + 3^14 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 189526987) (A := 17) (e := 7) (K := 286654464) (t := t)
      (M1 := 28461152) (o1 := 9) (M2 := 3162350) (o2 := 5) (x1 := 16) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (189526987 + 286654464 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g4 : P (3162350 + 3^14 * t) ↔ P (85383418 + 3^17 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 6389319124) (A := 30) (e := 2) (K := 9663676416) (t := t)
      (M1 := 3162350) (o1 := 12) (M2 := 85383418) (o2 := 13) (x1 := 14) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (6389319124 + 9663676416 * t) (by omega) (by omega); omega) below
  have g5 : P (85383418 + 3^17 * t) ↔ P (351373 + 3^12 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 6389319115) (A := 30) (e := 2) (K := 9663676416) (t := t)
      (M1 := 85383418) (o1 := 15) (M2 := 351373) (o2 := 8) (x1 := 17) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (6389319115 + 9663676416 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g6 : P (351373 + 3^12 * t) ↔ P (39041 + 3^10 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 49916116) (A := 23) (e := 2) (K := 75497472) (t := t)
      (M1 := 351373) (o1 := 10) (M2 := 39041) (o2 := 6) (x1 := 12) (x2 := 10)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (49916116 + 75497472 * t) (by omega) (by omega); omega) below
  have g7 : P (9486395 + 3^15 * t) ↔ P (39041 + 3^10 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 1597218580) (A := 28) (e := 2) (K := 2415919104) (t := t)
      (M1 := 9486395) (o1 := 13) (M2 := 39041) (o2 := 6) (x1 := 15) (x2 := 10)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (1597218580 + 2415919104 * t) (by omega) (by omega); omega) below
  have g8 : P (9486395 + 3^15 * t) ↔ P (117116 + 3^11 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 42114187) (A := 18) (e := 5) (K := 63700992) (t := t)
      (M1 := 9486395) (o1 := 10) (M2 := 117116) (o2 := 4) (x1 := 15) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (42114187 + 63700992 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g9 : P (482 + 3^6 * t) ↔ P (117116 + 3^11 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 2339668) (A := 17) (e := 3) (K := 3538944) (t := t)
      (M1 := 482) (o1 := 3) (M2 := 117116) (o2 := 6) (x1 := 6) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (2339668 + 3538944 * t) (by omega) (by omega); omega) below
  have g10 : P (482 + 3^6 * t) ↔ P (3161582 + 3^14 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 9357076) (A := 19) (e := 3) (K := 14155776) (t := t)
      (M1 := 482) (o1 := 3) (M2 := 3161582) (o2 := 9) (x1 := 6) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (9357076 + 14155776 * t) (by omega) (by omega); omega) below
  have g11 : P (3161582 + 3^14 * t) ↔ P (1053856 + 3^13 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 6238027) (A := 20) (e := 2) (K := 9437184) (t := t)
      (M1 := 3161582) (o1 := 12) (M2 := 1053856) (o2 := 9) (x1 := 14) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (6238027 + 9437184 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g12 : P (1053856 + 3^13 * t) ↔ P (3161567 + 3^14 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 31580011) (A := 16) (e := 6) (K := 47775744) (t := t)
      (M1 := 1053856) (o1 := 7) (M2 := 3161567) (o2 := 6) (x1 := 13) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (31580011 + 47775744 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g13 : P (351287 + 3^12 * t) ↔ P (3161567 + 3^14 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 399233611) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 351287) (o1 := 10) (M2 := 3161567) (o2 := 10) (x1 := 12) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (399233611 + 603979776 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g14 : P (4337 + 3^8 * t) ↔ P (351287 + 3^12 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 6238036) (A := 20) (e := 2) (K := 9437184) (t := t)
      (M1 := 4337) (o1 := 6) (M2 := 351287) (o2 := 8) (x1 := 8) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (6238036 + 9437184 * t) (by omega) (by omega); omega) below
  have g15 : P (4337 + 3^8 * t) ↔ P (1053314 + 3^13 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 36532) (A := 11) (e := 3) (K := 55296) (t := t)
      (M1 := 4337) (o1 := 5) (M2 := 1053314) (o2 := 8) (x1 := 8) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (36532 + 55296 * t) (by omega) (by omega); omega) below
  have g16 : P (85318433 + 3^17 * t) ↔ P (1053314 + 3^13 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 6384455947) (A := 30) (e := 2) (K := 9663676416) (t := t)
      (M1 := 85318433) (o1 := 15) (M2 := 1053314) (o2 := 9) (x1 := 17) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (6384455947 + 9663676416 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  have g17 : P (9479828 + 3^15 * t) ↔ P (85318433 + 3^17 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 3192227956) (A := 29) (e := 2) (K := 4831838208) (t := t)
      (M1 := 9479828) (o1 := 13) (M2 := 85318433) (o2 := 13) (x1 := 15) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (3192227956 + 4831838208 * t) (by omega) (by omega); omega) below
  have g18 : P (13004 + 3^9 * t) ↔ P (9479828 + 3^15 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 399028564) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 13004) (o1 := 7) (M2 := 9479828) (o2 := 11) (x1 := 9) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (399028564 + 603979776 * t) (by omega) (by omega); omega) below
  exact ((((((((((((((((((((arm0).trans g0).trans g1).trans g2).trans g3).trans g4).trans g5).trans g6).trans g7.symm).trans g8).trans g9.symm).trans g10).trans g11).trans g12).trans g13.symm).trans g14.symm).trans g15).trans g16.symm).trans g17.symm).trans g18.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem special_stopped {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (6010930 + 9437184 * t)) :
    P (6010930 + 9437184 * t) ↔ P (9 * (6010930 + 9437184 * t) - 1) := by
  have hb := callerSpecial t
  have arm0 : P (6010930 + 9437184 * t) ↔ P (1015492 + 3^13 * t) := by
    have h := affine_run hp 20 6010930 (9 * t)
    rw [show shortcutStep^[20] 6010930 = 1015492 by decide +kernel, show oddc 20 6010930 = 11 by decide +kernel] at h
    have e1 : 6010930 + 2^20 * (9 * t) = 6010930 + 9437184 * t := by ring
    have e2 : 1015492 + 3^11 * (9 * t) = 1015492 + 3^13 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (6010930 + 9437184 * t) - 1) ↔ P (1015490 + 3^13 * t) := by
    have h := affine_run hp 20 54098369 (81 * t)
    rw [show shortcutStep^[20] 54098369 = 1015490 by decide +kernel, show oddc 20 54098369 = 9 by decide +kernel] at h
    have e1 : 54098369 + 2^20 * (81 * t) = 9 * (6010930 + 9437184 * t) - 1 := by norm_num <;> omega
    have e2 : 1015490 + 3^9 * (81 * t) = 1015490 + 3^13 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (1015492 + 3^13 * t) ↔ P (27418223 + 3^16 * t) :=
    gate hp (b := 6010930 + 9437184 * t) (c0 := 18032788) (A := 20) (e := 3) (K := 28311552) (t := t)
      (M1 := 1015492) (o1 := 10) (M2 := 27418223) (o2 := 11) (x1 := 13) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 (18032788 + 28311552 * t) (by omega) (by omega); omega) below
  have g1 : P (27418223 + 3^16 * t) ↔ P (1015490 + 3^13 * t) :=
    gate hp (b := 6010930 + 9437184 * t) (c0 := 81147547) (A := 19) (e := 5) (K := 127401984) (t := t)
      (M1 := 27418223) (o1 := 11) (M2 := 1015490) (o2 := 6) (x1 := 16) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price303 (81147547 + 127401984 * t) (by omega) (by omega) (by omega) (by intro h; simp [ThreeHeightFourNineRank.Nine] at h; omega); omega) below
  exact (((arm0).trans g0).trans g1).trans arm1.symm

/-- Every row-314 parent of own height exactly one (`h` even), i.e. half of row 314,
is paid at `ThreeCompanionSevenRank.W` by 17 cheaper low row-224/303 helper families. -/
theorem own_one {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ) (hh : h % 2 = 0)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t := ⟨h / 2, by omega⟩
  have e : 82 + 288 * (2 * t) = 82 + 576 * t := by ring
  rw [e] at below ⊢
  exact ownOne_stopped hp t below

/-- Every row-314 parent of own height exactly four (`2^4 ∥ 46 + 162 h`, i.e. `h ≡ 1 mod 16`)
is paid at `ThreeCompanionSevenRank.W` by 24 cheaper low row-224/303 helper families. -/
theorem own_four {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ) (hh : h % 16 = 1)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, h = 1 + 16 * t := ⟨h / 16, by omega⟩
  have e : 82 + 288 * (1 + 16 * t) = 370 + 4608 * t := by ring
  rw [e] at below ⊢
  exact ownFour_stopped hp t below

/-- Every row-314 parent of own height exactly five (`2^5 ∥ 46 + 162 h`, i.e. `h ≡ 9 mod 32`)
is paid at `ThreeCompanionSevenRank.W` by 12 cheaper low row-224/303 helper families. -/
theorem own_five {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ) (hh : h % 32 = 9)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, h = 9 + 32 * t := ⟨h / 32, by omega⟩
  have e : 82 + 288 * (9 + 32 * t) = 2674 + 9216 * t := by ring
  rw [e] at below ⊢
  exact ownFive_stopped hp t below

/-- Every row-314 parent of own height exactly two and companion height exactly six
(`h ≡ 3 mod 16`) is paid at `ThreeCompanionSevenRank.W` by 16 cheaper low row-224/303 helper families. -/
theorem own_two_six {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ) (hh : h % 16 = 3)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, h = 3 + 16 * t := ⟨h / 16, by omega⟩
  have e : 82 + 288 * (3 + 16 * t) = 946 + 4608 * t := by ring
  rw [e] at below ⊢
  exact ownTwoSix_stopped hp t below

/-- Every row-314 parent of own height exactly two and companion height exactly five
(`h ≡ 7 mod 8`), outside the special class `h ≡ 20871 mod 32768` (that is, `b ≡ 6010930 mod 9437184`),
is paid at `ThreeCompanionSevenRank.W` by 21 cheaper low row-224/303 helper families. -/
theorem own_two_five {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ) (hh : h % 8 = 7)
    (hs : h % 32768 ≠ 20871)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, h = 7 + 8 * t := ⟨h / 8, by omega⟩
  have e : 82 + 288 * (7 + 8 * t) = 2098 + 2304 * t := by ring
  rw [e] at below ⊢
  exact ownTwoFive_stopped hp t (by omega) below

/-- The own-two/companion-five class: `2^2 ∥ 46 + 162 h` and `2^2 ∥ 7 + 27 h`. -/
theorem own_two_five_iff (h : ℕ) :
    ((4 ∣ 46 + 162 * h ∧ ¬ 8 ∣ 46 + 162 * h) ∧ (4 ∣ 7 + 27 * h ∧ ¬ 8 ∣ 7 + 27 * h)) ↔
      h % 8 = 7 := by omega

/-- The special class of row 314 is `h ≡ 20871 mod 32768`. -/
theorem special_iff (h : ℕ) : (82 + 288 * h) % 9437184 = 6010930 ↔ h % 32768 = 20871 := by omega

/-- The own-two/companion-six class: `2^2 ∥ 46 + 162 h` and `2^3 ∥ 7 + 27 h`. -/
theorem own_two_six_iff (h : ℕ) :
    ((4 ∣ 46 + 162 * h ∧ ¬ 8 ∣ 46 + 162 * h) ∧ (8 ∣ 7 + 27 * h ∧ ¬ 16 ∣ 7 + 27 * h)) ↔
      h % 16 = 3 := by omega

/-- Own heights one, four and five of row 314 as residue classes of `h`. -/
theorem own_height_one_iff (h : ℕ) :
    (2 ∣ 46 + 162 * h ∧ ¬ 4 ∣ 46 + 162 * h) ↔ h % 2 = 0 := by omega

theorem own_height_four_iff (h : ℕ) :
    (16 ∣ 46 + 162 * h ∧ ¬ 32 ∣ 46 + 162 * h) ↔ h % 16 = 1 := by omega

theorem own_height_five_iff (h : ℕ) :
    (32 ∣ 46 + 162 * h ∧ ¬ 64 ∣ 46 + 162 * h) ↔ h % 32 = 9 := by omega

/-- Every row-314 parent of own height exactly three (`h ≡ 5 mod 8`) is paid at
`ThreeCompanionSevenRank.W` by 19 cheaper low row-224/303 helper families. -/
theorem own_three {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ) (hh : h % 8 = 5)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, h = 5 + 8 * t := ⟨h / 8, by omega⟩
  have e : 82 + 288 * (5 + 8 * t) = 1522 + 2304 * t := by ring
  rw [e] at below ⊢
  exact ownThree_stopped hp t below

theorem own_height_three_iff (h : ℕ) :
    (8 ∣ 46 + 162 * h ∧ ¬ 16 ∣ 46 + 162 * h) ↔ h % 8 = 5 := by omega

/-- The special class `h ≡ 20871 mod 32768` (`b ≡ 6010930 mod 9437184`) is paid at
`ThreeCompanionSevenRank.W` by 2 cheaper low helper families (one row-224, one row-303). -/
theorem special_class {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ)
    (hh : h % 32768 = 20871)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, h = 20871 + 32768 * t := ⟨h / 32768, by omega⟩
  have e : 82 + 288 * (20871 + 32768 * t) = 6010930 + 9437184 * t := by ring
  rw [e] at below ⊢
  exact special_stopped hp t below

/-- Every row-314 parent left open by `ThreeCompanionSevenRank.residue_agreement_iff_remaining`
is paid at the unchanged rank `ThreeCompanionSevenRank.W`. -/
theorem row314 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ)
    (hn : ¬ ((2^6 ∣ 46 + 162 * h) ∨ (2^7 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19)))
    (bl : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  by_cases h1 : h % 2 = 0
  · exact own_one hp h h1 bl
  by_cases h4 : h % 16 = 1
  · exact own_four hp h h4 bl
  by_cases h5 : h % 32 = 9
  · exact own_five hp h h5 bl
  by_cases h3 : h % 8 = 5
  · exact own_three hp h h3 bl
  by_cases h26 : h % 16 = 3
  · exact own_two_six hp h h26 bl
  by_cases hs : h % 32768 = 20871
  · exact special_class hp h hs bl
  by_cases h25 : h % 8 = 7
  · exact own_two_five hp h h25 hs bl
  exfalso
  apply hn
  by_cases h11 : h % 16 = 11
  · right; left
    obtain ⟨k, rfl⟩ : ∃ k, h = 11 + 16 * k := ⟨h / 16, by omega⟩
    exact ⟨19 + 27 * k, by ring⟩
  · left
    obtain ⟨k, rfl⟩ : ∃ k, h = 25 + 32 * k := ⟨h / 32, by omega⟩
    exact ⟨64 + 81 * k, by ring⟩

/-- `ThreeCompanionSevenRank.residue_agreement_iff_remaining` with its row-314 clause discharged:
the tripling agreement for every `n ≡ 1 mod 9` is equivalent to the row-224 and row-303 clauses
alone, at the same rank `ThreeCompanionSevenRank.W`. -/
theorem residue_agreement_iff_two_rows
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2^8 ∣ 56 + 72 * k →
        TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2^7 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ ThreeHeightFourNineRank.Nine (91 + 144 * i) →
        TriplingAgreementBelowWith ThreeCompanionSevenRank.W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1)))) := by
  rw [ThreeCompanionSevenRank.residue_agreement_iff_remaining hp]
  constructor
  · rintro ⟨r224, r303, _⟩
    exact ⟨r224, r303⟩
  · rintro ⟨r224, r303⟩
    exact ⟨r224, r303, fun h hn bl => row314 hp h hn bl⟩

#print axioms row314
#print axioms residue_agreement_iff_two_rows

end CollatzConjecture.ThreeRow314StoppedArms

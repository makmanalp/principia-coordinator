import Collatz.Community.Ledger.ThreeSourceNormalForms

/-! # Original Three prices for the 7444 ladder gates (n-c407df3af1, item 4, D-gate case)

At `TriplingNineStackedThree.rank`, every bottom parent (rows 224, 303, 314) has rank equal to
itself, as does every 7444 ladder parent `D G n` (`G ≥ 26`), which lies in row 224. The gates
used by `ThreeSourceNormalForms.q224/q303/q314_of_ladders` lie strictly below their source
`B` under these sharp cutoffs:
row 224 for `j ≥ 61`, row 303 for `a ≥ 74`, row 314 for `a ≥ 73`. A numeric check shows the
cutoffs are sharp for `n = 1`: 60, 73 and 72 fail. The parity-base recurrence enters as
`gap` (`K 3^F < 4^F` propagates from `F` to `F+1`), so every height is covered. Consumers: `Q(B)`
follows from `TriplingAgreementBelowWith rank P B` at the original wallet. -/

namespace CollatzConjecture.ThreeOriginalPrices
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms

theorem free9_mod576 (n : ℕ) : Free9 (n%576) ↔ Free9 n := by
  have divs : TriplingClockTwoNine.marks.all (fun c => decide (c.1 ∣ 576)) = true := by decide
  constructor
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc

theorem free_mod576 (n : ℕ) : Free (n%576) ↔ Free n := by
  simp only [Free, free9_mod576, Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576)]

theorem free_bottom (n : ℕ) (h : Bottom n) : Free n := by
  have finite : ∀ i : Fin 576, Bottom i.val → Free i.val := by decide +kernel
  rw [← free_mod576]
  apply finite ⟨n % 576, Nat.mod_lt _ (by decide)⟩
  show Bottom (n % 576)
  unfold Bottom at h ⊢
  simp only [Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576)]
  exact h

theorem tier_bottom (n : ℕ) (h : Bottom n) : tier n = 0 := by
  unfold Bottom at h
  simp only [tier]
  split_ifs <;> omega

theorem rank_bottom (n : ℕ) (h : Bottom n) : rank n = n := by
  simp only [rank, if_pos (free_bottom n h), tier_bottom n h]
  rw [show weight 0 = 1 from rfl, one_mul]

theorem D_facts (G n : ℕ) (hG : 26 ≤ G) : 0 < D G n ∧ D G n % 9 = 1 ∧ Bottom (D G n) := by
  obtain ⟨f, hf⟩ : ∃ f, (G - 22 - G % 2)/2 = f + 2 := ⟨(G - 22 - G % 2)/2 - 2, by omega⟩
  unfold D
  rw [hf]
  have e : 2^(31 + G % 2)*3^(f+2)*n = 576*(2^(25 + G % 2)*3^f*n) := by ring
  rw [e]
  refine ⟨by omega, by omega, ?_⟩
  unfold Bottom; omega

/-- Parity-base recurrence: `K 3^F < 4^F` propagates upward. -/
theorem gap (K F0 F : ℕ) (h0 : K*3^F0 < 4^F0) (h : F0 ≤ F) : K*3^F < 4^F := by
  induction F, h using Nat.le_induction with
  | base => exact h0
  | succ F _ ih =>
    calc K*3^(F+1) = 3*(K*3^F) := by ring
      _ < 3*4^F := by omega
      _ ≤ 4^(F+1) := by rw [pow_succ]; omega

theorem key (s t F0 F m : ℕ) (h0 : 2^s*3^t*3^(F0+1) < 4^(F0+1)) (hlow : 3^t*3^F0 < 2^m)
    (hm : 2*F ≤ m + s) : 3^t*3^F < 2^m := by
  by_cases hF : F ≤ F0
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hF)) hlow
  · have g : 2^s*3^t*3^F < 4^F := gap _ (F0+1) F h0 (by omega)
    have h4 : 4^F ≤ 2^s*2^m := by
      rw [show (4:ℕ)^F = 2^(2*F) by rw [pow_mul]; norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2^s*(3^t*3^F) < 2^s*2^m := by
      calc 2^s*(3^t*3^F) = 2^s*3^t*3^F := by ring
        _ < 4^F := g
        _ ≤ 2^s*2^m := h4
    exact Nat.lt_of_mul_lt_mul_left this

theorem price (t r F m n K : ℕ) (hn : 1 ≤ n) (hK : K < 2^31) (hkey : 3^t*3^F < 2^m) :
    K + 3^t*(2^(31+r)*3^F*n) < 2^(31+r+m)*n := by
  have h1 := Nat.mul_le_mul_right (2^(31+r)*n) (Nat.succ_le_of_lt hkey)
  have e1 : (3^t*3^F).succ*(2^(31+r)*n) = 3^t*(2^(31+r)*3^F*n) + 2^(31+r)*n := by
    rw [Nat.succ_eq_add_one]; ring
  have e2 : 2^m*(2^(31+r)*n) = 2^(31+r+m)*n := by ring
  have h2 : 2^31 ≤ 2^(31+r)*n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.le_mul_of_pos_right _ hn)
  rw [e1, e2] at h1
  omega

/-- Shape of a ladder parent: `D G n = 7444 + 2^(31+r) 3^F n` with `G = 2F + 22 + r`, `r ≤ 1`. -/
theorem D_shape (G n : ℕ) (hG : 26 ≤ G) : ∃ r F, r ≤ 1 ∧ G = 2*F + 22 + r ∧
    D G n = 7444 + 2^(31+r)*3^F*n :=
  ⟨G % 2, (G - 22 - G % 2)/2, by omega, by omega, rfl⟩

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- Row 224 at the original wallet, `j ≥ 61`. -/
theorem q224_original (k j n : ℕ) (hj : 61 ≤ j) (h : 56 + 72*k = 2^j*n)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  apply q224_of_ladders hp k j n (by omega) h
  intro G h1 h2
  obtain ⟨pos, m9, bot⟩ := D_facts G n (by omega)
  apply below (D G n) pos m9
  rw [rank_bottom _ bot, rank_bottom (244 + 288*k) (by unfold Bottom; omega)]
  obtain ⟨r, F, hr, hGF, hD⟩ := D_shape G n (by omega)
  rw [hD]
  have hB : 244 + 288*k = 20 + 2^(31+r+(j-29-r))*n := by
    have : 2^(31+r+(j-29-r))*n = 4*(2^j*n) := by
      rw [show 31+r+(j-29-r) = j+2 by omega]; ring
    rw [this, ← h]; ring
  rw [hB]
  have kk : 3^0*3^F < 2^(j-29-r) :=
    key 8 0 19 F _ (by norm_num) (lt_of_lt_of_le (show 3^0*3^19 < 2^31 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
  have := price 0 r F (j-29-r) n 7424 hn (by norm_num) kk
  simp only [pow_zero, one_mul] at this
  omega

/-- Row 303 at the original wallet, `a ≥ 74`. -/
theorem q303_original (i a n : ℕ) (ha : 74 ≤ a) (h : 272 + 432*i = 2^a*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  apply q303_of_ladders hp i a n (by omega) h
  intro G h1 h2
  obtain ⟨pos, m9, bot⟩ := D_facts G n (by omega)
  apply below (D G n) pos m9
  rw [rank_bottom _ bot, rank_bottom (91 + 144*i) (by unfold Bottom; omega)]
  obtain ⟨r, F, hr, hGF, hD⟩ := D_shape G n (by omega)
  rw [hD]
  have h3 : 3*(91 + 144*i) = 1 + 2^(31+r+(a-31-r))*n := by
    rw [show 31+r+(a-31-r) = a by omega, ← h]; ring
  have kk : 3^1*3^F < 2^(a-31-r) :=
    key 9 1 25 F _ (by norm_num) (lt_of_lt_of_le (show 3^1*3^25 < 2^42 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
  have := price 1 r F (a-31-r) n 22332 hn (by norm_num) kk
  simp only [pow_one] at this
  omega

/-- Row 314 at the original wallet, `a ≥ 73`. -/
theorem q314_original (h a n : ℕ) (ha : 73 ≤ a) (hh : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at hh; omega
    · exact h0
  apply q314_of_ladders hp h a n (by omega) hh
  intro G h1 h2
  obtain ⟨pos, m9, bot⟩ := D_facts G n (by omega)
  apply below (D G n) pos m9
  rw [rank_bottom _ bot, rank_bottom (82 + 288*h) (by unfold Bottom; omega)]
  obtain ⟨r, F, hr, hGF, hD⟩ := D_shape G n (by omega)
  rw [hD]
  have h9 : 9*(82 + 288*h) = 2 + 2^(31+r+(a+4-31-r))*n := by
    have : 2^(31+r+(a+4-31-r))*n = 16*(2^a*n) := by
      rw [show 31+r+(a+4-31-r) = a+4 by omega]; ring
    rw [this, ← hh]; ring
  have kk : 3^2*3^F < 2^(a+4-31-r) :=
    key 8 2 26 F _ (by norm_num) (lt_of_lt_of_le (show 3^2*3^26 < 2^45 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
  have := price 2 r F (a+4-31-r) n 66996 hn (by norm_num) kk
  simp only [show (3:ℕ)^2 = 9 by norm_num] at this
  omega

end CollatzConjecture.ThreeOriginalPrices

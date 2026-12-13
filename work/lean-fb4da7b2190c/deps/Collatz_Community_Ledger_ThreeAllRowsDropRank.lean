import Collatz.Community.Ledger.ThreeHeightFourRow314Drop

/-! # Dropping 70 whole heights across all three remaining rows at one common rank

Lifting `ThreeHeightFourNineRank.W` by `16777216` (`2^24`) outside the remaining low-height
bottom classes (row 224 `< 13`, row 303 `< 12` off `11035 mod 82944` and `Nine`, and the single
row-314 helper ray `6010930 mod 9437184`) preserves every prior paid family via `prior_below`
(`selected_paid`, `Nine`, `seed`, `ThreeHeightFourRow314Drop.q314_from11`, and
`ThreeHeightFourRow314Drop.companion_from15`) while closing:
* **Row 224 from height `13`**: `2^13 ∣ 56 + 72 * k` (6 whole heights `13..18` closed via 21
  cheap bottom helpers, all of row-224 height `≤ 7` and row-303 height `≤ 9`);
* **Row 303 from height `12`**: `2^12 ∣ 272 + 432 * i` (9 whole heights `12..20` closed via 19
  cheap bottom helpers, all of row-224 height `≤ 7` and row-303 height `≤ 5`);
* **Row 314 from own height `11` and companion height `15`** (55 whole heights via
  `ThreeHeightFourRow314Drop`).

Total: 70 whole height families removed relative to `ThreeHeightFourNineRank`, at one single
well-founded rank `W`. All remaining lower heights and global open steps stay open.
-/

namespace CollatzConjecture.ThreeAllRowsDropRank

open TriplingNineStackedThree ThreeGradeLadder ThreeSourceNormalForms
open ThreeHeightFourNineRank (Nine)
open private cap fixed nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank
open private bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree

def W (b : ℕ) : ℕ :=
  if (b % 288 = 244 ∧ ¬ 2^13 ∣ 56 + 72 * (b / 288)) ∨
      (b % 144 = 91 ∧ ¬ 2^12 ∣ 3 * b - 1 ∧ b % 82944 ≠ 11035 ∧ ¬ Nine b) ∨
      b % 9437184 = 6010930 then
    ThreeHeightFourNineRank.W b
  else 16777216 * ThreeHeightFourNineRank.W b

private abbrev Cheap (b : ℕ) : Prop :=
  (b % 288 = 244 ∧ ¬ 2^13 ∣ 56 + 72 * (b / 288)) ∨
  (b % 144 = 91 ∧ ¬ 2^12 ∣ 3 * b - 1 ∧ b % 82944 ≠ 11035 ∧ ¬ Nine b) ∨
  b % 9437184 = 6010930

private theorem rank_bottom' {b : ℕ} (hb : Bottom b) : rank b = b := by
  obtain ⟨fb, _, tb⟩ := bottom_data b hb
  simp [rank, fb, tb, weight]

private theorem not_mark_or_nine_of_mod32 (c : ℕ) (h32 : c % 32 = 11) :
    c % 82944 ≠ 11035 ∧ ¬ Nine c := by
  constructor
  · omega
  · simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]
    omega

private theorem bound (b : ℕ) : W b ≤ 16777216 * ThreeHeightFourNineRank.W b := by
  unfold W
  split <;> omega

private theorem full (b : ℕ) (h : ¬ Cheap b) :
    W b = 16777216 * ThreeHeightFourNineRank.W b :=
  ite_eq_right h

private theorem prior_below {P : ℕ → Prop} {b : ℕ}
    (eqn : W b = 16777216 * ThreeHeightFourNineRank.W b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeHeightFourNineRank.W P b := by
  intro c pc ac lt
  apply below c pc ac
  calc W c ≤ 16777216 * ThreeHeightFourNineRank.W c := bound c
       _ < 16777216 * ThreeHeightFourNineRank.W b :=
         Nat.mul_lt_mul_of_pos_left lt (by decide)
       _ = W b := eqn.symm

private theorem w_cap (b : ℕ) : W b ≤ 2102928824402888884224 * rank b := by
  calc W b ≤ 16777216 * ThreeHeightFourNineRank.W b := bound b
       _ ≤ 16777216 * (125344325566464 * rank b) := Nat.mul_le_mul_left _ (cap b)
       _ = 2102928824402888884224 * rank b := by ring

private theorem w_fixed (b : ℕ) (off : ¬ Bottom b) :
    W b = 2102928824402888884224 * rank b := by
  have nc : ¬ Cheap b := by
    rintro (⟨h, _⟩ | ⟨h, _, _, _⟩ | h)
    · exact off (Or.inl h)
    · exact off (Or.inr (Or.inl h))
    · exact off (Or.inr (Or.inr (by omega)))
  rw [full b nc, fixed b off]
  ring

private theorem w224_le (k : ℕ) (lo : ¬ 2^13 ∣ 56 + 72 * k) :
    W (244 + 288 * k) ≤ 7296 * (244 + 288 * k) := by
  let b := 244 + 288 * k
  have hbot : Bottom b := Or.inl (by dsimp [b]; omega)
  have hq : b / 288 = k := by dsimp [b]; omega
  have hlo19 : ¬ 2^19 ∣ 56 + 72 * k := fun hd => lo ((Nat.pow_dvd_pow 2 (by decide : 13 ≤ 19)).trans hd)
  have hlo21 : ¬ 2^21 ∣ b - 20 := by
    intro hd
    apply hlo19
    obtain ⟨m, hm⟩ := hd
    refine ⟨m, ?_⟩
    dsimp [b] at hm
    norm_num at hm ⊢
    omega
  have h0 : W b = ThreeHeightFourNineRank.W b := by
    unfold W
    exact ite_eq_left (Or.inl ⟨by dsimp [b]; omega, by simpa only [hq] using lo⟩)
  have h1 : ThreeHeightFourNineRank.W b = ThreeHeightFourTransferRank.W b := by
    unfold ThreeHeightFourNineRank.W
    exact ite_eq_left (Or.inl ⟨by dsimp [b]; omega, hlo21⟩)
  have h2 : ThreeHeightFourTransferRank.W b = 57 * ThreeSharedEndpointRank.W b := by
    unfold ThreeHeightFourTransferRank.W
    exact ite_eq_right (by rintro ⟨bad, _, _⟩; dsimp [b] at bad; omega)
  have h3 : ThreeSharedEndpointRank.W b = residueRank b := by
    unfold ThreeSharedEndpointRank.W
    rw [ite_eq_right (by
      rintro (off | ⟨_, hi, _⟩ | ⟨bad, _⟩ | ⟨bad, _⟩)
      · exact off hbot
      · exact hlo19 (hq ▸ hi)
      · dsimp [b] at bad; omega
      · dsimp [b] at bad; omega)]
    exact ite_eq_right (by rintro ⟨bad, _, _⟩; dsimp [b] at bad; omega)
  rw [h0, h1, h2, h3]
  dsimp [b]
  rw [residueRank_224]
  split <;> omega

private theorem w303_le (i : ℕ) (lo : ¬ 2^12 ∣ 272 + 432 * i)
    (m1 : (91 + 144 * i) % 82944 ≠ 11035) (m2 : ¬ Nine (91 + 144 * i)) :
    W (91 + 144 * i) ≤ 122 * (91 + 144 * i) := by
  let b := 91 + 144 * i
  have hbot : Bottom b := Or.inr (Or.inl (by dsimp [b]; omega))
  have hlo12' : ¬ 2^12 ∣ 3 * b - 1 := by
    simpa only [show 3 * b - 1 = 272 + 432 * i by dsimp [b]; omega] using lo
  have hlo21' : ¬ 2^21 ∣ 3 * b - 1 := fun hd =>
    hlo12' ((Nat.pow_dvd_pow 2 (by decide : 12 ≤ 21)).trans hd)
  have h0 : W b = ThreeHeightFourNineRank.W b := by
    unfold W
    exact ite_eq_left (Or.inr (Or.inl ⟨by dsimp [b]; omega, hlo12', m1, m2⟩))
  have h1 : ThreeHeightFourNineRank.W b = ThreeHeightFourTransferRank.W b := by
    unfold ThreeHeightFourNineRank.W
    exact ite_eq_left (Or.inr (Or.inl ⟨by dsimp [b]; omega, hlo21', m1, m2⟩))
  have h2 : ThreeHeightFourTransferRank.W b = ThreeSharedEndpointRank.W b := by
    unfold ThreeHeightFourTransferRank.W
    exact ite_eq_left ⟨by dsimp [b]; omega, hlo21', m1⟩
  have h3 : ThreeSharedEndpointRank.W b = residueRank b := by
    unfold ThreeSharedEndpointRank.W
    rw [ite_eq_right (by
      rintro (off | ⟨bad, _, _⟩ | ⟨_, hi⟩ | ⟨bad, _⟩)
      · exact off hbot
      · dsimp [b] at bad; omega
      · exact hlo21' hi
      · dsimp [b] at bad; omega)]
    exact ite_eq_right (by rintro ⟨bad, _, _⟩; dsimp [b] at bad; omega)
  rw [h0, h1, h2, h3]
  dsimp [b]
  rw [residueRank_303]
  split <;> omega

private theorem w224_caller_floor (k : ℕ) (hi : 2^13 ∣ 56 + 72 * k) :
    77460406272 * (244 + 288 * k) ≤ W (244 + 288 * k) := by
  let b := 244 + 288 * k
  have hbot : Bottom b := Or.inl (by dsimp [b]; omega)
  have hq : b / 288 = k := by dsimp [b]; omega
  have hfull : W b = 16777216 * ThreeHeightFourNineRank.W b := by
    apply full
    rintro (⟨_, lo⟩ | ⟨bad, _, _, _⟩ | bad)
    · exact lo (by simpa only [hq] using hi)
    · dsimp [b] at bad; omega
    · dsimp [b] at bad; omega
  have h1 : ThreeHeightFourTransferRank.W b ≤ ThreeHeightFourNineRank.W b := by
    unfold ThreeHeightFourNineRank.W
    split <;> omega
  have h2 : ThreeHeightFourTransferRank.W b = 57 * ThreeSharedEndpointRank.W b := by
    unfold ThreeHeightFourTransferRank.W
    exact ite_eq_right (by rintro ⟨bad, _, _⟩; dsimp [b] at bad; omega)
  have h3 : 81 * b ≤ ThreeSharedEndpointRank.W b := by
    unfold ThreeSharedEndpointRank.W
    split
    · rw [rank_bottom' hbot]; omega
    · split
      · rw [rank_bottom' hbot]; omega
      · dsimp [b]; rw [residueRank_224]; split <;> omega
  rw [hfull]
  omega

private theorem w303_caller_floor (i : ℕ) (hi : 2^12 ∣ 272 + 432 * i) :
    1358954496 * (91 + 144 * i) ≤ W (91 + 144 * i) := by
  let b := 91 + 144 * i
  have hbot : Bottom b := Or.inr (Or.inl (by dsimp [b]; omega))
  have hhi' : 2^12 ∣ 3 * b - 1 := by
    simpa only [show 3 * b - 1 = 272 + 432 * i by dsimp [b]; omega] using hi
  have hfull : W b = 16777216 * ThreeHeightFourNineRank.W b := by
    apply full
    rintro (⟨bad, _⟩ | ⟨_, lo, _, _⟩ | bad)
    · dsimp [b] at bad; omega
    · exact lo hhi'
    · dsimp [b] at bad; omega
  have h1 : ThreeHeightFourTransferRank.W b ≤ ThreeHeightFourNineRank.W b := by
    unfold ThreeHeightFourNineRank.W
    split <;> omega
  have h2 : ThreeSharedEndpointRank.W b ≤ ThreeHeightFourTransferRank.W b := by
    unfold ThreeHeightFourTransferRank.W
    split <;> omega
  have h3 : 81 * b ≤ ThreeSharedEndpointRank.W b := by
    unfold ThreeSharedEndpointRank.W
    split
    · rw [rank_bottom' hbot]; omega
    · split
      · rw [rank_bottom' hbot]; omega
      · dsimp [b]; rw [residueRank_303]; split <;> omega
  rw [hfull]
  omega

private theorem gate_step {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {c0 e rsh a n s1 o1 M1 s2 o2 M2 : ℕ}
    (h1 : shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1)
    (h2 : shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2)
    (hs1 : s1 ≤ a + rsh) (hs2 : s2 ≤ a + rsh) (hc0 : 0 < c0)
    (hq : P (c0 + 2^(a + rsh) * 3^e * n) ↔ P (9 * (c0 + 2^(a + rsh) * 3^e * n) - 1)) :
    P (M1 + 2^(a + rsh - s1) * 3^(e + o1) * n) ↔
    P (M2 + 2^(a + rsh - s2) * 3^(e + 2 + o2) * n) := by
  have lo : P (c0 + 2^(a + rsh) * 3^e * n) ↔ P (M1 + 2^(a + rsh - s1) * 3^(e + o1) * n) := by
    have ea : c0 + 2^(a + rsh) * 3^e * n = c0 + 2^s1 * (2^(a + rsh - s1) * 3^e * n) := by
      have hp1 : 2^s1 * 2^(a + rsh - s1) = 2^(a + rsh) := by rw [← pow_add, Nat.add_sub_of_le hs1]
      calc c0 + 2^(a + rsh) * 3^e * n
          = c0 + (2^s1 * 2^(a + rsh - s1)) * (3^e * n) := by rw [hp1]; ring
        _ = c0 + 2^s1 * (2^(a + rsh - s1) * 3^e * n) := by ring
    have eb : M1 + 3^o1 * (2^(a + rsh - s1) * 3^e * n) = M1 + 2^(a + rsh - s1) * 3^(e + o1) * n := by
      rw [pow_add]; ring
    rw [ea, affine_run hp s1, h1.1, h1.2, eb]
  have hi : P (9 * (c0 + 2^(a + rsh) * 3^e * n) - 1) ↔
      P (M2 + 2^(a + rsh - s2) * 3^(e + 2 + o2) * n) := by
    have e9 : 9 * (c0 + 2^(a + rsh) * 3^e * n) - 1 =
        (9 * c0 - 1) + 2^s2 * (2^(a + rsh - s2) * 3^(e + 2) * n) := by
      have hp2 : 2^s2 * 2^(a + rsh - s2) = 2^(a + rsh) := by rw [← pow_add, Nat.add_sub_of_le hs2]
      have h3 : (3 : ℕ)^(e + 2) = 9 * 3^e := by rw [pow_add]; ring
      have hmul : 2^s2 * (2^(a + rsh - s2) * 3^(e + 2) * n) = 9 * (2^(a + rsh) * 3^e * n) := by
        calc 2^s2 * (2^(a + rsh - s2) * 3^(e + 2) * n)
            = (2^s2 * 2^(a + rsh - s2)) * (3^(e + 2) * n) := by ring
          _ = 2^(a + rsh) * (9 * 3^e * n) := by rw [hp2, h3]
          _ = 9 * (2^(a + rsh) * 3^e * n) := by ring
      rw [hmul]; omega
    have eb : M2 + 3^o2 * (2^(a + rsh - s2) * 3^(e + 2) * n) =
        M2 + 2^(a + rsh - s2) * 3^(e + 2 + o2) * n := by
      rw [pow_add]; ring
    rw [e9, affine_run hp s2, h2.1, h2.2, eb]
  exact (lo.symm.trans hq).trans hi


/-! ## Part 1: Row 224 from height `13` (21 cheap helpers) -/

private theorem r224_run_0 : (shortcutStep^[21] 25812 = 1 ∧ oddc 21 25812 = 4) ∧ (shortcutStep^[13] 232307 = 2297 ∧ oddc 13 232307 = 4) := by decide +kernel
private theorem r224_g0 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (1 + 2^(a - 10) * 3^4 * n) ↔ P (2297 + 2^(a - 2) * 3^6 * n) := by
  let c0 := 25812
  have hform : c0 + 2^(a + 11) * 3^0 * n = 244 + 288 * (487 + 512 * idx) := by
    have hm : 2^(a + 11) * 3^0 * n = 2048 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (487 + 512 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 11) * 3^0 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (487 + 512 * idx)) + 20 = c0 + 2^(a + 11) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (487 + 512 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 11) r224_run_0.1 r224_run_0.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 21 = a - 10 := by omega
  have he2 : a + 11 - 13 = a - 2 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_1 : (shortcutStep^[13] 25803 = 2297 ∧ oddc 13 25803 = 6) ∧ (shortcutStep^[21] 232226 = 19622 ∧ oddc 21 232226 = 11) := by decide +kernel
private theorem r224_g1 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (2297 + 2^(a - 2) * 3^6 * n) ↔ P (19622 + 2^(a - 10) * 3^13 * n) := by
  let c0 := 25803
  have hform : c0 + 2^(a + 11) * 3^0 * n = 91 + 144 * (975 + 1024 * idx) := by
    have hm : 2^(a + 11) * 3^0 * n = 2048 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (975 + 1024 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 11) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (975 + 1024 * idx) + 1 = 3 * (c0 + 2^(a + 11) * 3^0 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (975 + 1024 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 11) * 3^0 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (975 + 1024 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 11) r224_run_1.1 r224_run_1.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 13 = a - 2 := by omega
  have he2 : a + 11 - 21 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_2 : (shortcutStep^[20] 29035 = 182 ∧ oddc 20 29035 = 8) ∧ (shortcutStep^[18] 261314 = 19622 ∧ oddc 18 261314 = 9) := by decide +kernel
private theorem r224_g2 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (19622 + 2^(a - 10) * 3^13 * n) ↔ P (182 + 2^(a - 12) * 3^10 * n) := by
  let c0 := 29035
  have hform : c0 + 2^(a + 8) * 3^2 * n = 91 + 144 * (1097 + 1152 * idx) := by
    have hm : 2^(a + 8) * 3^2 * n = 2304 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (1097 + 1152 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^12).trans hd
      have hdiv : 128 ∣ 2^(a + 8) * 3^2 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (1097 + 1152 * idx) + 1 = 3 * (c0 + 2^(a + 8) * 3^2 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (1097 + 1152 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 8) * 3^2 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (1097 + 1152 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 2) (rsh := 8) r224_run_2.1 r224_run_2.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 20 = a - 12 := by omega
  have he2 : a + 8 - 18 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r224_run_3 : (shortcutStep^[17] 1195 = 182 ∧ oddc 17 1195 = 9) ∧ (shortcutStep^[17] 10754 = 1619 ∧ oddc 17 10754 = 9) := by decide +kernel
private theorem r224_g3 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (182 + 2^(a - 12) * 3^10 * n) ↔ P (1619 + 2^(a - 12) * 3^12 * n) := by
  let c0 := 1195
  have hform : c0 + 2^(a + 5) * 3^1 * n = 91 + 144 * (45 + 48 * idx) := by
    have hm : 2^(a + 5) * 3^1 * n = 96 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 5) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 5) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (45 + 48 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (1024 : ℕ) ∣ 2^12).trans hd
      have hdiv : 1024 ∣ 2^(a + 5) * 3^1 * n :=
        ((by decide : (1024 : ℕ) ∣ 2^10).trans
          (Nat.pow_dvd_pow 2 (by omega : 10 ≤ a + 5))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (45 + 48 * idx) + 1 = 3 * (c0 + 2^(a + 5) * 3^1 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (45 + 48 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 5) * 3^1 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 5))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (45 + 48 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 1) (rsh := 5) r224_run_3.1 r224_run_3.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 5 - 17 = a - 12 := by omega
  rw [he1] at hstep
  exact hstep
private theorem r224_run_4 : (shortcutStep^[25] 102219 = 20 ∧ oddc 25 102219 = 8) ∧ (shortcutStep^[25] 919970 = 1619 ∧ oddc 25 919970 = 10) := by decide +kernel
private theorem r224_g4 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (1619 + 2^(a - 12) * 3^12 * n) ↔ P (20 + 2^(a - 12) * 3^8 * n) := by
  let c0 := 102219
  have hform : c0 + 2^(a + 13) * 3^0 * n = 91 + 144 * (3895 + 4096 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (3895 + 4096 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (3895 + 4096 * idx) + 1 = 3 * (c0 + 2^(a + 13) * 3^0 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (3895 + 4096 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (3895 + 4096 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r224_run_4.1 r224_run_4.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 25 = a - 12 := by omega
  rw [he1] at hstep
  exact hstep.symm
private theorem r224_run_5 : (shortcutStep^[19] 1428 = 20 ∧ oddc 19 1428 = 8) ∧ (shortcutStep^[17] 12851 = 215 ∧ oddc 17 12851 = 7) := by decide +kernel
private theorem r224_g5 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (20 + 2^(a - 12) * 3^8 * n) ↔ P (215 + 2^(a - 10) * 3^9 * n) := by
  let c0 := 1428
  have hform : c0 + 2^(a + 7) * 3^0 * n = 244 + 288 * (29 + 32 * idx) := by
    have hm : 2^(a + 7) * 3^0 * n = 128 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 7) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 7) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (29 + 32 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 7) * 3^0 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 7))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (29 + 32 * idx)) + 20 = c0 + 2^(a + 7) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (29 + 32 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 7) r224_run_5.1 r224_run_5.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 7 - 19 = a - 12 := by omega
  have he2 : a + 7 - 17 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_6 : (shortcutStep^[20] 103060 = 215 ∧ oddc 20 103060 = 7) ∧ (shortcutStep^[17] 927539 = 5159 ∧ oddc 17 927539 = 6) := by decide +kernel
private theorem r224_g6 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (215 + 2^(a - 10) * 3^9 * n) ↔ P (5159 + 2^(a - 7) * 3^10 * n) := by
  let c0 := 103060
  have hform : c0 + 2^(a + 10) * 3^2 * n = 244 + 288 * (2149 + 2304 * idx) := by
    have hm : 2^(a + 10) * 3^2 * n = 9216 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 10) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 10) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (2149 + 2304 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 10) * 3^2 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 10))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (2149 + 2304 * idx)) + 20 = c0 + 2^(a + 10) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (2149 + 2304 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 10) r224_run_6.1 r224_run_6.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 10 - 20 = a - 10 := by omega
  have he2 : a + 10 - 17 = a - 7 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_7 : (shortcutStep^[20] 91572 = 5159 ∧ oddc 20 91572 = 10) ∧ (shortcutStep^[18] 824147 = 20627 ∧ oddc 18 824147 = 8) := by decide +kernel
private theorem r224_g7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (5159 + 2^(a - 7) * 3^10 * n) ↔ P (20627 + 2^(a - 5) * 3^10 * n) := by
  let c0 := 91572
  have hform : c0 + 2^(a + 13) * 3^0 * n = 244 + 288 * (1910 + 2048 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (1910 + 2048 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (1910 + 2048 * idx)) + 20 = c0 + 2^(a + 13) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (1910 + 2048 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r224_run_7.1 r224_run_7.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 20 = a - 7 := by omega
  have he2 : a + 13 - 18 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_8 : (shortcutStep^[19] 51508 = 1937 ∧ oddc 19 51508 = 9) ∧ (shortcutStep^[14] 463571 = 20627 ∧ oddc 14 463571 = 6) := by decide +kernel
private theorem r224_g8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (20627 + 2^(a - 5) * 3^10 * n) ↔ P (1937 + 2^(a - 10) * 3^11 * n) := by
  let c0 := 51508
  have hform : c0 + 2^(a + 9) * 3^2 * n = 244 + 288 * (1074 + 1152 * idx) := by
    have hm : 2^(a + 9) * 3^2 * n = 4608 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (1074 + 1152 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 9) * 3^2 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (1074 + 1152 * idx)) + 20 = c0 + 2^(a + 9) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (1074 + 1152 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 9) r224_run_8.1 r224_run_8.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 19 = a - 10 := by omega
  have he2 : a + 9 - 14 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r224_run_9 : (shortcutStep^[21] 22923 = 1937 ∧ oddc 21 22923 = 11) ∧ (shortcutStep^[24] 206306 = 1 ∧ oddc 24 206306 = 4) := by decide +kernel
private theorem r224_g9 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (1937 + 2^(a - 10) * 3^11 * n) ↔ P (1 + 2^(a - 13) * 3^6 * n) := by
  let c0 := 22923
  have hform : c0 + 2^(a + 11) * 3^0 * n = 91 + 144 * (955 + 1024 * idx) := by
    have hm : 2^(a + 11) * 3^0 * n = 2048 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (955 + 1024 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 11) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (955 + 1024 * idx) + 1 = 3 * (c0 + 2^(a + 11) * 3^0 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (955 + 1024 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 11) * 3^0 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (955 + 1024 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 11) r224_run_9.1 r224_run_9.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 21 = a - 10 := by omega
  have he2 : a + 11 - 24 = a - 13 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_10 : (shortcutStep^[17] 14548 = 1 ∧ oddc 17 14548 = 2) ∧ (shortcutStep^[15] 130931 = 971 ∧ oddc 15 130931 = 5) := by decide +kernel
private theorem r224_g10 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (1 + 2^(a - 7) * 3^3 * n) ↔ P (971 + 2^(a - 5) * 3^8 * n) := by
  let c0 := 14548
  have hform : c0 + 2^(a + 10) * 3^1 * n = 244 + 288 * (647 + 768 * idx) := by
    have hm : 2^(a + 10) * 3^1 * n = 3072 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 10) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 10) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (647 + 768 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 10) * 3^1 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 10))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (647 + 768 * idx)) + 20 = c0 + 2^(a + 10) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (647 + 768 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 10) r224_run_10.1 r224_run_10.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 10 - 17 = a - 7 := by omega
  have he2 : a + 10 - 15 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_11 : (shortcutStep^[13] 3604 = 971 ∧ oddc 13 3604 = 7) ∧ (shortcutStep^[15] 32435 = 722 ∧ oddc 15 32435 = 6) := by decide +kernel
private theorem r224_g11 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (971 + 2^(a - 5) * 3^8 * n) ↔ P (722 + 2^(a - 7) * 3^9 * n) := by
  let c0 := 3604
  have hform : c0 + 2^(a + 8) * 3^1 * n = 244 + 288 * (161 + 192 * idx) := by
    have hm : 2^(a + 8) * 3^1 * n = 768 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (161 + 192 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (256 : ℕ) ∣ 2^13).trans hd
      have hdiv : 1024 ∣ 2^(a + 8) * 3^1 * n :=
        ((by decide : (1024 : ℕ) ∣ 2^10).trans
          (Nat.pow_dvd_pow 2 (by omega : 10 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (161 + 192 * idx)) + 20 = c0 + 2^(a + 8) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (161 + 192 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 8) r224_run_11.1 r224_run_11.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 13 = a - 5 := by omega
  have he2 : a + 8 - 15 = a - 7 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_12 : (shortcutStep^[15] 3595 = 722 ∧ oddc 15 3595 = 8) ∧ (shortcutStep^[15] 32354 = 80 ∧ oddc 15 32354 = 4) := by decide +kernel
private theorem r224_g12 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (722 + 2^(a - 7) * 3^9 * n) ↔ P (80 + 2^(a - 7) * 3^7 * n) := by
  let c0 := 3595
  have hform : c0 + 2^(a + 8) * 3^1 * n = 91 + 144 * (323 + 384 * idx) := by
    have hm : 2^(a + 8) * 3^1 * n = 768 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (323 + 384 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 8) * 3^1 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (323 + 384 * idx) + 1 = 3 * (c0 + 2^(a + 8) * 3^1 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (323 + 384 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 8) * 3^1 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (323 + 384 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 1) (rsh := 8) r224_run_12.1 r224_run_12.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 15 = a - 7 := by omega
  rw [he1] at hstep
  exact hstep
private theorem r224_run_13 : (shortcutStep^[19] 56596 = 80 ∧ oddc 19 56596 = 6) ∧ (shortcutStep^[25] 509363 = 299 ∧ oddc 25 509363 = 9) := by decide +kernel
private theorem r224_g13 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (80 + 2^(a - 7) * 3^7 * n) ↔ P (299 + 2^(a - 13) * 3^12 * n) := by
  let c0 := 56596
  have hform : c0 + 2^(a + 12) * 3^1 * n = 244 + 288 * (2585 + 3072 * idx) := by
    have hm : 2^(a + 12) * 3^1 * n = 12288 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 12) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 12) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (2585 + 3072 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^13).trans hd
      have hdiv : 512 ∣ 2^(a + 12) * 3^1 * n :=
        ((by decide : (512 : ℕ) ∣ 2^9).trans
          (Nat.pow_dvd_pow 2 (by omega : 9 ≤ a + 12))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (2585 + 3072 * idx)) + 20 = c0 + 2^(a + 12) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (2585 + 3072 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 12) r224_run_13.1 r224_run_13.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 12 - 19 = a - 7 := by omega
  have he2 : a + 12 - 25 = a - 13 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_14 : (shortcutStep^[17] 1172 = 182 ∧ oddc 17 1172 = 9) ∧ (shortcutStep^[21] 10547 = 299 ∧ oddc 21 10547 = 10) := by decide +kernel
private theorem r224_g14 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (299 + 2^(a - 13) * 3^12 * n) ↔ P (182 + 2^(a - 9) * 3^9 * n) := by
  let c0 := 1172
  have hform : c0 + 2^(a + 8) * 3^0 * n = 244 + 288 * (53 + 64 * idx) := by
    have hm : 2^(a + 8) * 3^0 * n = 256 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (53 + 64 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 8) * 3^0 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (53 + 64 * idx)) + 20 = c0 + 2^(a + 8) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (53 + 64 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 8) r224_run_14.1 r224_run_14.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 17 = a - 9 := by omega
  have he2 : a + 8 - 21 = a - 13 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r224_run_15 : (shortcutStep^[17] 10900 = 14762 ∧ oddc 17 10900 = 11) ∧ (shortcutStep^[17] 98099 = 182 ∧ oddc 17 98099 = 5) := by decide +kernel
private theorem r224_g15 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (182 + 2^(a - 9) * 3^9 * n) ↔ P (14762 + 2^(a - 9) * 3^13 * n) := by
  let c0 := 10900
  have hform : c0 + 2^(a + 8) * 3^2 * n = 244 + 288 * (485 + 576 * idx) := by
    have hm : 2^(a + 8) * 3^2 * n = 2304 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (485 + 576 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 8) * 3^2 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (485 + 576 * idx)) + 20 = c0 + 2^(a + 8) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (485 + 576 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 8) r224_run_15.1 r224_run_15.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 17 = a - 9 := by omega
  rw [he1] at hstep
  exact hstep.symm
private theorem r224_run_16 : (shortcutStep^[18] 21835 = 14762 ∧ oddc 18 21835 = 11) ∧ (shortcutStep^[19] 196514 = 7379 ∧ oddc 19 196514 = 9) := by decide +kernel
private theorem r224_g16 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (14762 + 2^(a - 9) * 3^13 * n) ↔ P (7379 + 2^(a - 10) * 3^13 * n) := by
  let c0 := 21835
  have hform : c0 + 2^(a + 9) * 3^2 * n = 91 + 144 * (1943 + 2304 * idx) := by
    have hm : 2^(a + 9) * 3^2 * n = 4608 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (1943 + 2304 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 9) * 3^2 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (1943 + 2304 * idx) + 1 = 3 * (c0 + 2^(a + 9) * 3^2 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (1943 + 2304 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 9) * 3^2 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (1943 + 2304 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 2) (rsh := 9) r224_run_16.1 r224_run_16.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 18 = a - 9 := by omega
  have he2 : a + 9 - 19 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_17 : (shortcutStep^[25] 19412 = 35 ∧ oddc 25 19412 = 10) ∧ (shortcutStep^[22] 174707 = 7379 ∧ oddc 22 174707 = 11) := by decide +kernel
private theorem r224_g17 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (7379 + 2^(a - 10) * 3^13 * n) ↔ P (35 + 2^(a - 13) * 3^10 * n) := by
  let c0 := 19412
  have hform : c0 + 2^(a + 12) * 3^0 * n = 244 + 288 * (863 + 1024 * idx) := by
    have hm : 2^(a + 12) * 3^0 * n = 4096 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 12) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 12) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (863 + 1024 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 12) * 3^0 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 12))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (863 + 1024 * idx)) + 20 = c0 + 2^(a + 12) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (863 + 1024 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 12) r224_run_17.1 r224_run_17.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 12 - 25 = a - 13 := by omega
  have he2 : a + 12 - 22 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r224_run_18 : (shortcutStep^[24] 89236 = 35 ∧ oddc 24 89236 = 8) ∧ (shortcutStep^[19] 803123 = 30152 ∧ oddc 19 803123 = 9) := by decide +kernel
private theorem r224_g18 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (35 + 2^(a - 13) * 3^10 * n) ↔ P (30152 + 2^(a - 8) * 3^13 * n) := by
  let c0 := 89236
  have hform : c0 + 2^(a + 11) * 3^2 * n = 244 + 288 * (3893 + 4608 * idx) := by
    have hm : 2^(a + 11) * 3^2 * n = 18432 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (3893 + 4608 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 11) * 3^2 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (3893 + 4608 * idx)) + 20 = c0 + 2^(a + 11) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (3893 + 4608 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 11) r224_run_18.1 r224_run_18.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 24 = a - 13 := by omega
  have he2 : a + 11 - 19 = a - 8 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_19 : (shortcutStep^[19] 89227 = 30152 ∧ oddc 19 89227 = 11) ∧ (shortcutStep^[23] 803042 = 629 ∧ oddc 23 803042 = 8) := by decide +kernel
private theorem r224_g19 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (30152 + 2^(a - 8) * 3^13 * n) ↔ P (629 + 2^(a - 12) * 3^12 * n) := by
  let c0 := 89227
  have hform : c0 + 2^(a + 11) * 3^2 * n = 91 + 144 * (7787 + 9216 * idx) := by
    have hm : 2^(a + 11) * 3^2 * n = 18432 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (7787 + 9216 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 11) * 3^2 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (7787 + 9216 * idx) + 1 = 3 * (c0 + 2^(a + 11) * 3^2 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (7787 + 9216 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 11) * 3^2 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (7787 + 9216 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 2) (rsh := 11) r224_run_19.1 r224_run_19.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 19 = a - 8 := by omega
  have he2 : a + 11 - 23 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r224_run_20 : (shortcutStep^[15] 1396 = 11 ∧ oddc 15 1396 = 5) ∧ (shortcutStep^[17] 12563 = 629 ∧ oddc 17 12563 = 8) := by decide +kernel
private theorem r224_g20 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (629 + 2^(a - 12) * 3^12 * n) ↔ P (11 + 2^(a - 10) * 3^7 * n) := by
  let c0 := 1396
  have hform : c0 + 2^(a + 5) * 3^2 * n = 244 + 288 * (60 + 72 * idx) := by
    have hm : 2^(a + 5) * 3^2 * n = 288 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 5) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 5) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (60 + 72 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 5) * 3^2 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 5))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (60 + 72 * idx)) + 20 = c0 + 2^(a + 5) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (60 + 72 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 5) r224_run_20.1 r224_run_20.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 5 - 15 = a - 10 := by omega
  have he2 : a + 5 - 17 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem run179_12 : shortcutStep^[12] 179 = 11 ∧ oddc 12 179 = 5 := by decide +kernel

theorem q224_from13 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (k j n : ℕ) (hj : 13 ≤ j) (heq : 56 + 72 * k = 2^j * n)
    (below : TriplingAgreementBelowWith W P (244 + 288 * k)) :
    P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1) := by
  have h13 : 2^13 ∣ 56 + 72 * k :=
    (Nat.pow_dvd_pow 2 hj).trans (heq ▸ dvd_mul_right _ _)
  have hfl := w224_caller_floor k h13
  have s0 := r224_g0 hp k j n hj heq hfl below
  have s1 := r224_g1 hp k j n hj heq hfl below
  have s2 := r224_g2 hp k j n hj heq hfl below
  have s3 := r224_g3 hp k j n hj heq hfl below
  have s4 := r224_g4 hp k j n hj heq hfl below
  have s5 := r224_g5 hp k j n hj heq hfl below
  have s6 := r224_g6 hp k j n hj heq hfl below
  have s7 := r224_g7 hp k j n hj heq hfl below
  have s8 := r224_g8 hp k j n hj heq hfl below
  have s9 := r224_g9 hp k j n hj heq hfl below
  have s10 := r224_g10 hp k j n hj heq hfl below
  have s11 := r224_g11 hp k j n hj heq hfl below
  have s12 := r224_g12 hp k j n hj heq hfl below
  have s13 := r224_g13 hp k j n hj heq hfl below
  have s14 := r224_g14 hp k j n hj heq hfl below
  have s15 := r224_g15 hp k j n hj heq hfl below
  have s16 := r224_g16 hp k j n hj heq hfl below
  have s17 := r224_g17 hp k j n hj heq hfl below
  have s18 := r224_g18 hp k j n hj heq hfl below
  have s19 := r224_g19 hp k j n hj heq hfl below
  have s20 := r224_g20 hp k j n hj heq hfl below
  have hlo : P (244 + 288 * k) ↔ P (1 + 2^(j - 2) * n) := by
    have e1 : 244 + 288 * k = 20 + 2^(6 + (j - 4)) * 3^0 * n := by
      have hp1 : 2^(6 + (j - 4)) * 3^0 * n = 4 * (2^j * n) := by
        rw [show 6 + (j - 4) = 2 + j by omega, pow_add]; ring
      rw [hp1, ← heq]; ring
    rw [e1, centre_one hp run20.1 run20.2, show j - 4 + 2 * (0 + 1) = j - 2 by omega]
  have hup : P (9 * (244 + 288 * k) - 1) ↔ P (11 + 2^(j - 10) * 3^7 * n) := by
    have e1 : 9 * (244 + 288 * k) - 1 = 179 + 2^12 * (2^(j - 10) * 3^2 * n) := by
      have hp1 : 2^12 * 2^(j - 10) = 4 * 2^j := by
        rw [← pow_add, show 12 + (j - 10) = 2 + j by omega, pow_add]; ring
      have hmul : 2^12 * (2^(j - 10) * 3^2 * n) = 36 * (2^j * n) := by
        calc 2^12 * (2^(j - 10) * 3^2 * n)
            = (2^12 * 2^(j - 10)) * (3^2 * n) := by ring
          _ = (4 * 2^j) * (9 * n) := by rw [hp1]; ring
          _ = 36 * (2^j * n) := by ring
      rw [hmul, ← heq]; omega
    have e2 : 11 + 3^5 * (2^(j - 10) * 3^2 * n) = 11 + 2^(j - 10) * 3^7 * n := by ring
    rw [e1, affine_run hp 12, run179_12.1, run179_12.2, e2]
  have e01 : P (1 + 2^(j - 2) * n) ↔ P (1 + 2^(j - 1) * n) := by
    have a0 := grade_transport hp 4 (j - 10) n
    rw [show j - 10 + 2 * 4 = j - 2 by omega] at a0
    have a1 := grade_transport hp 6 (j - 13) n
    rw [show j - 13 + 2 * 6 = j - 1 by omega] at a1
    exact a0.symm.trans ((s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))))))).trans a1)
  have e12 : P (1 + 2^(j - 1) * n) ↔ P (11 + 2^(j - 10) * 3^7 * n) := by
    have a0 := grade_transport hp 3 (j - 7) n
    rw [show j - 7 + 2 * 3 = j - 1 by omega] at a0
    exact a0.symm.trans (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans (s17.trans (s18.trans (s19.trans s20))))))))))
  exact hlo.trans ((e01.trans e12).trans hup.symm)


/-! ## Part 2: Row 303 from height `12` (19 cheap helpers) -/

private theorem r303_run_0 : (shortcutStep^[14] 1812 = 1 ∧ oddc 14 1812 = 2) ∧ (shortcutStep^[16] 16307 = 182 ∧ oddc 16 16307 = 6) := by decide +kernel
private theorem r303_g0 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1 + 2^(a - 5) * 3^2 * n) ↔ P (182 + 2^(a - 7) * 3^8 * n) := by
  let c0 := 1812
  have hform : c0 + 2^(a + 9) * 3^0 * n = 244 + 288 * (489 + 768 * idx) := by
    have hm : 2^(a + 9) * 3^0 * n = 512 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (489 + 768 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^13).trans hd
      have hdiv : 512 ∣ 2^(a + 9) * 3^0 * n :=
        ((by decide : (512 : ℕ) ∣ 2^9).trans
          (Nat.pow_dvd_pow 2 (by omega : 9 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (489 + 768 * idx)) + 20 = c0 + 2^(a + 9) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (489 + 768 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 9) r303_run_0.1 r303_run_0.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 14 = a - 5 := by omega
  have he2 : a + 9 - 16 = a - 7 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r303_run_1 : (shortcutStep^[19] 42772 = 182 ∧ oddc 19 42772 = 7) ∧ (shortcutStep^[20] 384947 = 7229 ∧ oddc 20 384947 = 9) := by decide +kernel
private theorem r303_g1 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (182 + 2^(a - 7) * 3^8 * n) ↔ P (7229 + 2^(a - 8) * 3^12 * n) := by
  let c0 := 42772
  have hform : c0 + 2^(a + 12) * 3^1 * n = 244 + 288 * (11753 + 18432 * idx) := by
    have hm : 2^(a + 12) * 3^1 * n = 12288 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 12) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 12) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (11753 + 18432 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^13).trans hd
      have hdiv : 512 ∣ 2^(a + 12) * 3^1 * n :=
        ((by decide : (512 : ℕ) ∣ 2^9).trans
          (Nat.pow_dvd_pow 2 (by omega : 9 ≤ a + 12))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (11753 + 18432 * idx)) + 20 = c0 + 2^(a + 12) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (11753 + 18432 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 12) r303_run_1.1 r303_run_1.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 12 - 19 = a - 7 := by omega
  have he2 : a + 12 - 20 = a - 8 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r303_run_2 : (shortcutStep^[23] 57044 = 1208 ∧ oddc 23 57044 = 11) ∧ (shortcutStep^[22] 513395 = 7229 ∧ oddc 22 513395 = 10) := by decide +kernel
private theorem r303_g2 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (7229 + 2^(a - 8) * 3^12 * n) ↔ P (1208 + 2^(a - 9) * 3^11 * n) := by
  let c0 := 57044
  have hform : c0 + 2^(a + 14) * 3^0 * n = 244 + 288 * (15671 + 24576 * idx) := by
    have hm : 2^(a + 14) * 3^0 * n = 16384 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 14) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 14) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (15671 + 24576 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 14) * 3^0 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 14))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (15671 + 24576 * idx)) + 20 = c0 + 2^(a + 14) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (15671 + 24576 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 14) r303_run_2.1 r303_run_2.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 14 - 23 = a - 9 := by omega
  have he2 : a + 14 - 22 = a - 8 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r303_run_3 : (shortcutStep^[16] 16084 = 1619 ∧ oddc 16 16084 = 8) ∧ (shortcutStep^[18] 144755 = 1208 ∧ oddc 18 144755 = 7) := by decide +kernel
private theorem r303_g3 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1208 + 2^(a - 9) * 3^11 * n) ↔ P (1619 + 2^(a - 7) * 3^10 * n) := by
  let c0 := 16084
  have hform : c0 + 2^(a + 9) * 3^2 * n = 244 + 288 * (4407 + 6912 * idx) := by
    have hm : 2^(a + 9) * 3^2 * n = 4608 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (4407 + 6912 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 9) * 3^2 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (4407 + 6912 * idx)) + 20 = c0 + 2^(a + 9) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (4407 + 6912 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 9) r303_run_3.1 r303_run_3.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 16 = a - 7 := by omega
  have he2 : a + 9 - 18 = a - 9 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r303_run_4 : (shortcutStep^[25] 114996 = 8 ∧ oddc 25 114996 = 7) ∧ (shortcutStep^[22] 1034963 = 1619 ∧ oddc 22 1034963 = 8) := by decide +kernel
private theorem r303_g4 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1619 + 2^(a - 7) * 3^10 * n) ↔ P (8 + 2^(a - 10) * 3^7 * n) := by
  let c0 := 114996
  have hform : c0 + 2^(a + 15) * 3^0 * n = 244 + 288 * (31346 + 49152 * idx) := by
    have hm : 2^(a + 15) * 3^0 * n = 32768 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 15) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 15) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (31346 + 49152 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 15) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 15))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (31346 + 49152 * idx)) + 20 = c0 + 2^(a + 15) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (31346 + 49152 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 15) r303_run_4.1 r303_run_4.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 15 - 25 = a - 10 := by omega
  have he2 : a + 15 - 22 = a - 7 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r303_run_5 : (shortcutStep^[23] 91348 = 8 ∧ oddc 23 91348 = 6) ∧ (shortcutStep^[13] 822131 = 8129 ∧ oddc 13 822131 = 4) := by decide +kernel
private theorem r303_g5 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (8 + 2^(a - 10) * 3^7 * n) ↔ P (8129 + 2^(a + 0) * 3^7 * n) := by
  let c0 := 91348
  have hform : c0 + 2^(a + 13) * 3^1 * n = 244 + 288 * (23527 + 36864 * idx) := by
    have hm : 2^(a + 13) * 3^1 * n = 24576 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (23527 + 36864 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 13) * 3^1 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (23527 + 36864 * idx)) + 20 = c0 + 2^(a + 13) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (23527 + 36864 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 13) r303_run_5.1 r303_run_5.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 23 = a - 10 := by omega
  have he2 : a + 13 - 13 = a + 0 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r303_run_6 : (shortcutStep^[13] 91339 = 8129 ∧ oddc 13 91339 = 6) ∧ (shortcutStep^[22] 822050 = 1286 ∧ oddc 22 822050 = 8) := by decide +kernel
private theorem r303_g6 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (8129 + 2^(a + 0) * 3^7 * n) ↔ P (1286 + 2^(a - 9) * 3^11 * n) := by
  let c0 := 91339
  have hform : c0 + 2^(a + 13) * 3^1 * n = 91 + 144 * (47055 + 73728 * idx) := by
    have hm : 2^(a + 13) * 3^1 * n = 24576 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (47055 + 73728 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 13) * 3^1 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (47055 + 73728 * idx) + 1 = 3 * (c0 + 2^(a + 13) * 3^1 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (47055 + 73728 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 13) * 3^1 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (47055 + 73728 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 1) (rsh := 13) r303_run_6.1 r303_run_6.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 13 = a + 0 := by omega
  have he2 : a + 13 - 22 = a - 9 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r303_run_7 : (shortcutStep^[20] 22795 = 1286 ∧ oddc 20 22795 = 10) ∧ (shortcutStep^[22] 205154 = 107 ∧ oddc 22 205154 = 7) := by decide +kernel
private theorem r303_g7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1286 + 2^(a - 9) * 3^11 * n) ↔ P (107 + 2^(a - 11) * 3^10 * n) := by
  let c0 := 22795
  have hform : c0 + 2^(a + 11) * 3^1 * n = 91 + 144 * (11763 + 18432 * idx) := by
    have hm : 2^(a + 11) * 3^1 * n = 6144 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (11763 + 18432 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 11) * 3^1 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (11763 + 18432 * idx) + 1 = 3 * (c0 + 2^(a + 11) * 3^1 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (11763 + 18432 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 11) * 3^1 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (11763 + 18432 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 1) (rsh := 11) r303_run_7.1 r303_run_7.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 20 = a - 9 := by omega
  have he2 : a + 11 - 22 = a - 11 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r303_run_8 : (shortcutStep^[13] 30228 = 2693 ∧ oddc 13 30228 = 6) ∧ (shortcutStep^[24] 272051 = 107 ∧ oddc 24 272051 = 8) := by decide +kernel
private theorem r303_g8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (107 + 2^(a - 11) * 3^10 * n) ↔ P (2693 + 2^(a + 0) * 3^6 * n) := by
  let c0 := 30228
  have hform : c0 + 2^(a + 13) * 3^0 * n = 244 + 288 * (7841 + 12288 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (7841 + 12288 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (256 : ℕ) ∣ 2^13).trans hd
      have hdiv : 1024 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (1024 : ℕ) ∣ 2^10).trans
          (Nat.pow_dvd_pow 2 (by omega : 10 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (7841 + 12288 * idx)) + 20 = c0 + 2^(a + 13) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (7841 + 12288 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r303_run_8.1 r303_run_8.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 13 = a + 0 := by omega
  have he2 : a + 13 - 24 = a - 11 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r303_run_9 : (shortcutStep^[10] 532 = 44 ∧ oddc 10 532 = 4) ∧ (shortcutStep^[4] 4787 = 2693 ∧ oddc 4 4787 = 2) := by decide +kernel
private theorem r303_g9 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (2693 + 2^(a + 0) * 3^6 * n) ↔ P (44 + 2^(a - 6) * 3^6 * n) := by
  let c0 := 532
  have hform : c0 + 2^(a + 4) * 3^2 * n = 244 + 288 * (137 + 216 * idx) := by
    have hm : 2^(a + 4) * 3^2 * n = 144 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 4) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 4) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (137 + 216 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (256 : ℕ) ∣ 2^13).trans hd
      have hdiv : 1024 ∣ 2^(a + 4) * 3^2 * n :=
        ((by decide : (1024 : ℕ) ∣ 2^10).trans
          (Nat.pow_dvd_pow 2 (by omega : 10 ≤ a + 4))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (137 + 216 * idx)) + 20 = c0 + 2^(a + 4) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (137 + 216 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 4) r303_run_9.1 r303_run_9.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 4 - 10 = a - 6 := by omega
  have he2 : a + 4 - 4 = a + 0 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r303_run_10 : (shortcutStep^[8] 1483 = 470 ∧ oddc 8 1483 = 4) ∧ (shortcutStep^[13] 13346 = 44 ∧ oddc 13 13346 = 3) := by decide +kernel
private theorem r303_g10 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (44 + 2^(a - 6) * 3^6 * n) ↔ P (470 + 2^(a - 1) * 3^5 * n) := by
  let c0 := 1483
  have hform : c0 + 2^(a + 7) * 3^1 * n = 91 + 144 * (735 + 1152 * idx) := by
    have hm : 2^(a + 7) * 3^1 * n = 384 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 7) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 7) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (735 + 1152 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 7) * 3^1 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 7))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (735 + 1152 * idx) + 1 = 3 * (c0 + 2^(a + 7) * 3^1 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (735 + 1152 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 7) * 3^1 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 7))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (735 + 1152 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 1) (rsh := 7) r303_run_10.1 r303_run_10.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 7 - 8 = a - 1 := by omega
  have he2 : a + 7 - 13 = a - 6 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r303_run_11 : (shortcutStep^[10] 17812 = 470 ∧ oddc 10 17812 = 3) ∧ (shortcutStep^[21] 160307 = 1505 ∧ oddc 21 160307 = 9) := by decide +kernel
private theorem r303_g11 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (470 + 2^(a - 1) * 3^5 * n) ↔ P (1505 + 2^(a - 12) * 3^13 * n) := by
  let c0 := 17812
  have hform : c0 + 2^(a + 9) * 3^2 * n = 244 + 288 * (4413 + 6912 * idx) := by
    have hm : 2^(a + 9) * 3^2 * n = 4608 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (4413 + 6912 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 9) * 3^2 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (4413 + 6912 * idx)) + 20 = c0 + 2^(a + 9) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (4413 + 6912 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 9) r303_run_11.1 r303_run_11.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 10 = a - 1 := by omega
  have he2 : a + 9 - 21 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r303_run_12 : (shortcutStep^[12] 3956 = 236 ∧ oddc 12 3956 = 5) ∧ (shortcutStep^[22] 35603 = 1505 ∧ oddc 22 35603 = 11) := by decide +kernel
private theorem r303_g12 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1505 + 2^(a - 12) * 3^13 * n) ↔ P (236 + 2^(a - 2) * 3^5 * n) := by
  let c0 := 3956
  have hform : c0 + 2^(a + 10) * 3^0 * n = 244 + 288 * (980 + 1536 * idx) := by
    have hm : 2^(a + 10) * 3^0 * n = 1024 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 10) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 10) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (980 + 1536 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 10) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 10))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (980 + 1536 * idx)) + 20 = c0 + 2^(a + 10) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (980 + 1536 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 10) r303_run_12.1 r303_run_12.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 10 - 12 = a - 2 := by omega
  have he2 : a + 10 - 22 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r303_run_13 : (shortcutStep^[21] 7956 = 1 ∧ oddc 21 7956 = 5) ∧ (shortcutStep^[13] 71603 = 236 ∧ oddc 13 71603 = 3) := by decide +kernel
private theorem r303_g13 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (236 + 2^(a - 2) * 3^5 * n) ↔ P (1 + 2^(a - 10) * 3^5 * n) := by
  let c0 := 7956
  have hform : c0 + 2^(a + 11) * 3^0 * n = 244 + 288 * (1961 + 3072 * idx) := by
    have hm : 2^(a + 11) * 3^0 * n = 2048 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (1961 + 3072 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^13).trans hd
      have hdiv : 512 ∣ 2^(a + 11) * 3^0 * n :=
        ((by decide : (512 : ℕ) ∣ 2^9).trans
          (Nat.pow_dvd_pow 2 (by omega : 9 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (1961 + 3072 * idx)) + 20 = c0 + 2^(a + 11) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (1961 + 3072 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 11) r303_run_13.1 r303_run_13.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 21 = a - 10 := by omega
  have he2 : a + 11 - 13 = a - 2 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r303_run_14 : (shortcutStep^[19] 19284 = 1 ∧ oddc 19 19284 = 3) ∧ (shortcutStep^[18] 173555 = 1448 ∧ oddc 18 173555 = 7) := by decide +kernel
private theorem r303_g14 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1 + 2^(a - 6) * 3^3 * n) ↔ P (1448 + 2^(a - 5) * 3^9 * n) := by
  let c0 := 19284
  have hform : c0 + 2^(a + 13) * 3^0 * n = 244 + 288 * (7803 + 12288 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (7803 + 12288 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (7803 + 12288 * idx)) + 20 = c0 + 2^(a + 13) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (7803 + 12288 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r303_run_14.1 r303_run_14.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 19 = a - 6 := by omega
  have he2 : a + 13 - 18 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem r303_run_15 : (shortcutStep^[24] 19275 = 206 ∧ oddc 24 19275 = 11) ∧ (shortcutStep^[18] 173474 = 1448 ∧ oddc 18 173474 = 7) := by decide +kernel
private theorem r303_g15 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1448 + 2^(a - 5) * 3^9 * n) ↔ P (206 + 2^(a - 11) * 3^11 * n) := by
  let c0 := 19275
  have hform : c0 + 2^(a + 13) * 3^0 * n = 91 + 144 * (15607 + 24576 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (15607 + 24576 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (15607 + 24576 * idx) + 1 = 3 * (c0 + 2^(a + 13) * 3^0 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have h32 : (91 + 144 * (15607 + 24576 * idx)) % 32 = 11 := by
      have hd32 : 32 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (32 : ℕ) ∣ 2^5).trans
          (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq32⟩ := hd32
      rw [← hform, hq32]; dsimp [c0]; omega
    obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod32 _ h32
    have hup := w303_le (15607 + 24576 * idx) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r303_run_15.1 r303_run_15.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 24 = a - 11 := by omega
  have he2 : a + 13 - 18 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r303_run_16 : (shortcutStep^[24] 58516 = 620 ∧ oddc 24 58516 = 11) ∧ (shortcutStep^[24] 526643 = 206 ∧ oddc 24 526643 = 8) := by decide +kernel
private theorem r303_g16 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (206 + 2^(a - 11) * 3^11 * n) ↔ P (620 + 2^(a - 11) * 3^12 * n) := by
  let c0 := 58516
  have hform : c0 + 2^(a + 13) * 3^1 * n = 244 + 288 * (23413 + 36864 * idx) := by
    have hm : 2^(a + 13) * 3^1 * n = 24576 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (23413 + 36864 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 13) * 3^1 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (23413 + 36864 * idx)) + 20 = c0 + 2^(a + 13) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (23413 + 36864 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 13) r303_run_16.1 r303_run_16.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 24 = a - 11 := by omega
  rw [he1] at hstep
  exact hstep.symm
private theorem r303_run_17 : (shortcutStep^[23] 19572 = 47 ∧ oddc 23 19572 = 9) ∧ (shortcutStep^[24] 176147 = 620 ∧ oddc 24 176147 = 10) := by decide +kernel
private theorem r303_g17 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (620 + 2^(a - 11) * 3^12 * n) ↔ P (47 + 2^(a - 10) * 3^9 * n) := by
  let c0 := 19572
  have hform : c0 + 2^(a + 13) * 3^0 * n = 244 + 288 * (7804 + 12288 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (7804 + 12288 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (7804 + 12288 * idx)) + 20 = c0 + 2^(a + 13) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (7804 + 12288 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r303_run_17.1 r303_run_17.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 23 = a - 10 := by omega
  have he2 : a + 13 - 24 = a - 11 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem r303_run_18 : (shortcutStep^[20] 1236 = 1 ∧ oddc 20 1236 = 6) ∧ (shortcutStep^[19] 11123 = 47 ∧ oddc 19 11123 = 7) := by decide +kernel
private theorem r303_g18 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (47 + 2^(a - 10) * 3^9 * n) ↔ P (1 + 2^(a - 11) * 3^6 * n) := by
  let c0 := 1236
  have hform : c0 + 2^(a + 9) * 3^0 * n = 244 + 288 * (487 + 768 * idx) := by
    have hm : 2^(a + 9) * 3^0 * n = 512 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (487 + 768 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 9) * 3^0 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (487 + 768 * idx)) + 20 = c0 + 2^(a + 9) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (487 + 768 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 9) r303_run_18.1 r303_run_18.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 20 = a - 11 := by omega
  have he2 : a + 9 - 19 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

theorem q303_from12 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (i a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * i = 2^a * n)
    (below : TriplingAgreementBelowWith W P (91 + 144 * i)) :
    P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1) := by
  have h12 : 2^12 ∣ 272 + 432 * i :=
    (Nat.pow_dvd_pow 2 ha).trans (heq ▸ dvd_mul_right _ _)
  have hfl := w303_caller_floor i h12
  have s0 := r303_g0 hp i a n ha heq hfl below
  have s1 := r303_g1 hp i a n ha heq hfl below
  have s2 := r303_g2 hp i a n ha heq hfl below
  have s3 := r303_g3 hp i a n ha heq hfl below
  have s4 := r303_g4 hp i a n ha heq hfl below
  have s5 := r303_g5 hp i a n ha heq hfl below
  have s6 := r303_g6 hp i a n ha heq hfl below
  have s7 := r303_g7 hp i a n ha heq hfl below
  have s8 := r303_g8 hp i a n ha heq hfl below
  have s9 := r303_g9 hp i a n ha heq hfl below
  have s10 := r303_g10 hp i a n ha heq hfl below
  have s11 := r303_g11 hp i a n ha heq hfl below
  have s12 := r303_g12 hp i a n ha heq hfl below
  have s13 := r303_g13 hp i a n ha heq hfl below
  have s14 := r303_g14 hp i a n ha heq hfl below
  have s15 := r303_g15 hp i a n ha heq hfl below
  have s16 := r303_g16 hp i a n ha heq hfl below
  have s17 := r303_g17 hp i a n ha heq hfl below
  have s18 := r303_g18 hp i a n ha heq hfl below
  have e01 : P (1 + 2^(a - 1) * n) ↔ P (1 + 2^a * n) := by
    have a0 := grade_transport hp 2 (a - 5) n
    rw [show a - 5 + 2 * 2 = a - 1 by omega] at a0
    have a1 := grade_transport hp 5 (a - 10) n
    rw [show a - 10 + 2 * 5 = a by omega] at a1
    exact a0.symm.trans ((s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans (s12.trans s13))))))))))))).trans a1)
  have e12 : P (1 + 2^a * n) ↔ P (1 + 2^(a + 1) * n) := by
    have a0 := grade_transport hp 3 (a - 6) n
    rw [show a - 6 + 2 * 3 = a by omega] at a0
    have a1 := grade_transport hp 6 (a - 11) n
    rw [show a - 11 + 2 * 6 = a + 1 by omega] at a1
    exact a0.symm.trans ((s14.trans (s15.trans (s16.trans (s17.trans s18)))).trans a1)
  exact (src303 hp i a n (by omega) heq).mpr (e01.trans e12)

private theorem full_mark (i : ℕ) (mark : i % 576 = 76) :
    W (91 + 144 * i) = 16777216 * ThreeHeightFourNineRank.W (91 + 144 * i) := by
  apply full
  rintro (⟨bad, _⟩ | ⟨_, _, bad, _⟩ | bad)
  · omega
  · apply bad; omega
  · omega

private theorem full_nine (i : ℕ) (hn : Nine (91 + 144 * i)) :
    W (91 + 144 * i) = 16777216 * ThreeHeightFourNineRank.W (91 + 144 * i) := by
  apply full
  rintro (⟨bad, _⟩ | ⟨_, _, _, bad⟩ | bad)
  · omega
  · exact bad hn
  · omega

private theorem full314_of_ns (h : ℕ) (ns : (82 + 288 * h) % 9437184 ≠ 6010930) :
    W (82 + 288 * h) = 16777216 * ThreeHeightFourNineRank.W (82 + 288 * h) := by
  apply full
  rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | bad)
  · omega
  · omega
  · exact ns bad

private theorem nine_full_mark (i : ℕ) (mark : i % 576 = 76) :
    ThreeHeightFourNineRank.W (91 + 144 * i) = 1048576 * ThreeHeightFourTransferRank.W (91 + 144 * i) := by
  unfold ThreeHeightFourNineRank.W
  apply ite_eq_right
  rintro (⟨bad, _⟩ | ⟨_, _, bad, _⟩ | bad)
  · omega
  · apply bad; omega
  · omega

private theorem nine_full314 (h : ℕ) (ns : (82 + 288 * h) % 9437184 ≠ 6010930) :
    ThreeHeightFourNineRank.W (82 + 288 * h) = 1048576 * ThreeHeightFourTransferRank.W (82 + 288 * h) := by
  unfold ThreeHeightFourNineRank.W
  apply ite_eq_right
  rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | bad)
  · omega
  · omega
  · exact ns bad

private theorem nine_prior_below {P : ℕ → Prop} {b : ℕ}
    (eqn : ThreeHeightFourNineRank.W b = 1048576 * ThreeHeightFourTransferRank.W b)
    (below : TriplingAgreementBelowWith ThreeHeightFourNineRank.W P b) :
    TriplingAgreementBelowWith ThreeHeightFourTransferRank.W P b := by
  intro c pc ac lt
  apply below c pc ac
  have hb : ThreeHeightFourNineRank.W c ≤ 1048576 * ThreeHeightFourTransferRank.W c := by
    unfold ThreeHeightFourNineRank.W; split <;> omega
  calc ThreeHeightFourNineRank.W c ≤ 1048576 * ThreeHeightFourTransferRank.W c := hb
       _ < 1048576 * ThreeHeightFourTransferRank.W b :=
         Nat.mul_lt_mul_of_pos_left lt (by decide)
       _ = ThreeHeightFourNineRank.W b := eqn.symm

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2^13 ∣ 56 + 72 * k →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2^12 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ Nine (91 + 144 * i) →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2^11 ∣ 46 + 162 * h) ∨ (2^15 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224, row303, row314⟩ n positive unit
    apply agreement_of_rank_change hp (W := W) (M := 2102928824402888884224) (by decide)
      (fun c _ _ => w_cap c) (fun b _ _ off => w_fixed b off) ?_ positive unit
    intro b _ _ _ bottom below
    rcases bottom with row | row | row
    · obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
      by_cases hi13 : 2^13 ∣ 56 + 72 * k
      · obtain ⟨m, eqn⟩ := hi13
        exact q224_from13 hp k 13 m le_rfl eqn below
      · exact row224 k hi13 below
    · obtain ⟨i, rfl⟩ : ∃ i, b = 91 + 144 * i := ⟨b / 144, by omega⟩
      by_cases hi12 : 2^12 ∣ 272 + 432 * i
      · obtain ⟨m, eqn⟩ := hi12
        exact q303_from12 hp i 12 m le_rfl eqn below
      · by_cases mark : i % 576 = 76
        · have b9 := prior_below (full_mark i mark) below
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u, hu⟩ : ∃ u, i = 76 + 576 * u := ⟨i / 576, by omega⟩
          have hb : 91 + 144 * i = 11035 + 82944 * u := by omega
          rw [hb] at bt ⊢
          exact selected_paid hp u bt
        · by_cases hn : Nine (91 + 144 * i)
          · have b9 := prior_below (full_nine i hn) below
            exact nine_paid hp _ hn b9
          · exact row303 i hi12 mark hn below
    · obtain ⟨h, rfl⟩ : ∃ h, b = 82 + 288 * h := ⟨b / 288, by omega⟩
      by_cases h11 : 2^11 ∣ 46 + 162 * h
      · obtain ⟨m, eqn⟩ := h11
        have hns : (82 + 288 * h) % 9437184 ≠ 6010930 := by
          obtain ⟨q, hq⟩ : 8 ∣ 46 + 162 * h :=
            (by decide : (8 : ℕ) ∣ 2^11).trans (eqn ▸ dvd_mul_right _ _)
          omega
        exact ThreeHeightFourRow314Drop.q314_from11 hp h 11 m le_rfl eqn
          (prior_below (full314_of_ns h hns) below)
      · by_cases h15 : 2^15 ∣ 56 + 216 * h
        · obtain ⟨m, eqn⟩ := h15
          have hns : (82 + 288 * h) % 9437184 ≠ 6010930 := by
            obtain ⟨q, hq⟩ : 64 ∣ 56 + 216 * h :=
              (by decide : (64 : ℕ) ∣ 2^15).trans (eqn ▸ dvd_mul_right _ _)
            omega
          exact ThreeHeightFourRow314Drop.companion_from15 hp h 15 m le_rfl eqn
            (prior_below (full314_of_ns h hns) below)
        · by_cases hseed : ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19
          · rcases hseed with ⟨g, w, eqn, phase⟩
            have hns : (82 + 288 * h) % 9437184 ≠ 6010930 := by
              have dv : 256 ∣ 4^(g + 11) := by
                have d := Nat.pow_dvd_pow (4 : ℕ) (by omega : 4 ≤ g + 11)
                norm_num at d
                exact d
              obtain ⟨z, hz⟩ := dv
              rw [hz, Nat.mul_assoc] at eqn
              omega
            have b9 := prior_below (full314_of_ns h hns) below
            have bt := nine_prior_below (nine_full314 h hns) b9
            have bse := original_below (scale314 h) bt
            exact seed_paid hp h g w eqn phase bse
          · exact row314 h (fun bad => bad.elim h11 (fun bad2 => bad2.elim h15 hseed)) below

#print axioms W
#print axioms q224_from13
#print axioms q303_from12
#print axioms residue_agreement_iff_remaining

end CollatzConjecture.ThreeAllRowsDropRank

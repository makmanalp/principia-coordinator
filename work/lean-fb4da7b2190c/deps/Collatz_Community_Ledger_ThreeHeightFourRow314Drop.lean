import Collatz.Community.Ledger.ThreeHeightFourNineRank
import Collatz.Community.Ledger.ThreeAlignedDefect

/-! # Dropping 55 whole heights on row 314 at the unchanged `ThreeHeightFourNineRank.W`

Under `ThreeHeightFourNineRank.W`, every row-314 parent `b = 82 + 288 * h` outside the single
ray `b % 9437184 = 6010930` carries the full `1048576 * 57` scaling above open row-224 and
row-303 helpers (`W b ≥ 14523826176 * b`, and `W b ≥ 979252543488 * b` on `h % 4 = 3`),
whereas open row-224 helpers cost at most `7296 * c` and open row-303 helpers cost at most
`122 * c`.

Without changing `ThreeHeightFourNineRank.W` at all, this file closes:
* **Row 314 own height `a ≥ 11`** (`2^11 ∣ 46 + 162 * h`, down from `2^20`: 9 whole heights
  `a = 11..19` closed via 15 cheap row-224/row-303 helpers);
* **Row 314 aligned-companion height `j ≥ 15`** (`2^15 ∣ 56 + 216 * h`, down from `2^61`:
  46 whole heights `j = 15..60` closed via 18 cheap row-224/row-303 helpers, bypassing
  `up314`'s `j ≥ 17` floor by matching `shortcutStep^[16] (9b - 1)` directly).

Both families automatically avoid `b % 9437184 = 6010930`, and `residue_agreement_iff_remaining`
strictly tightens `ThreeHeightFourNineRank.residue_agreement_iff_remaining` at the identical rank.
-/

namespace CollatzConjecture.ThreeHeightFourRow314Drop

open TriplingNineStackedThree ThreeGradeLadder ThreeSourceNormalForms
open ThreeHeightFourNineRank
open private bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree

private theorem rank_bottom' {b : ℕ} (hb : Bottom b) : rank b = b := by
  obtain ⟨fb, _, tb⟩ := bottom_data b hb
  simp [rank, fb, tb, weight]

private theorem w314_floor (h : ℕ) (ns : (82 + 288 * h) % 9437184 ≠ 6010930) :
    14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h) := by
  let b := 82 + 288 * h
  have hbot : Bottom b := Or.inr (Or.inr (by dsimp [b]; omega))
  have h1 : W b = 1048576 * ThreeHeightFourTransferRank.W b := by
    unfold W
    exact ite_eq_right (by rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | bad) <;> dsimp [b] at * <;> omega)
  have h2 : ThreeHeightFourTransferRank.W b = 57 * ThreeSharedEndpointRank.W b := by
    unfold ThreeHeightFourTransferRank.W
    exact ite_eq_right (by rintro ⟨bad, _, _⟩; dsimp [b] at bad; omega)
  have h3 : 243 * b ≤ ThreeSharedEndpointRank.W b := by
    unfold ThreeSharedEndpointRank.W
    split
    · rw [rank_bottom' hbot]; omega
    · split
      · rw [rank_bottom' hbot]; omega
      · dsimp [b]; rw [residueRank_314]; split <;> omega
  rw [h1, h2]
  omega

private theorem w314_floor_h3 (h : ℕ) (h4 : h % 4 = 3)
    (ns : (82 + 288 * h) % 9437184 ≠ 6010930) :
    979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h) := by
  let b := 82 + 288 * h
  have hbot : Bottom b := Or.inr (Or.inr (by dsimp [b]; omega))
  have h1 : W b = 1048576 * ThreeHeightFourTransferRank.W b := by
    unfold W
    exact ite_eq_right (by rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | bad) <;> dsimp [b] at * <;> omega)
  have h2 : ThreeHeightFourTransferRank.W b = 57 * ThreeSharedEndpointRank.W b := by
    unfold ThreeHeightFourTransferRank.W
    exact ite_eq_right (by rintro ⟨bad, _, _⟩; dsimp [b] at bad; omega)
  have h3 : 16384 * b ≤ ThreeSharedEndpointRank.W b := by
    unfold ThreeSharedEndpointRank.W
    split
    · rw [rank_bottom' hbot]; omega
    · split
      · rw [rank_bottom' hbot]
      · rename_i hnot
        exfalso
        apply hnot
        have hq : b / 288 = h := by dsimp [b]; omega
        rw [hq]
        exact ⟨by dsimp [b]; omega, ⟨133 + 162 * (h / 4), by omega⟩, by rintro ⟨m, hm⟩; omega⟩
  rw [h1, h2]
  omega

private theorem w224_le (k : ℕ) (lo : ¬ 2^19 ∣ 56 + 72 * k) :
    W (244 + 288 * k) ≤ 7296 * (244 + 288 * k) := by
  let b := 244 + 288 * k
  have hbot : Bottom b := Or.inl (by dsimp [b]; omega)
  have hlo' : ¬ 2^21 ∣ b - 20 := by
    intro hd
    apply lo
    obtain ⟨m, hm⟩ := hd
    refine ⟨m, ?_⟩
    dsimp [b] at hm
    norm_num at hm ⊢
    omega
  have h1 : W b = ThreeHeightFourTransferRank.W b := by
    unfold W
    exact ite_eq_left (Or.inl ⟨by dsimp [b]; omega, hlo'⟩)
  have h2 : ThreeHeightFourTransferRank.W b = 57 * ThreeSharedEndpointRank.W b := by
    unfold ThreeHeightFourTransferRank.W
    exact ite_eq_right (by rintro ⟨bad, _, _⟩; dsimp [b] at bad; omega)
  have h3 : ThreeSharedEndpointRank.W b = residueRank b := by
    unfold ThreeSharedEndpointRank.W
    have hq : b / 288 = k := by dsimp [b]; omega
    rw [ite_eq_right (by
      rintro (off | ⟨_, hi, _⟩ | ⟨bad, _⟩ | ⟨bad, _⟩)
      · exact off hbot
      · exact lo (hq ▸ hi)
      · dsimp [b] at bad; omega
      · dsimp [b] at bad; omega)]
    exact ite_eq_right (by rintro ⟨bad, _, _⟩; dsimp [b] at bad; omega)
  rw [h1, h2, h3]
  dsimp [b]
  rw [residueRank_224]
  split <;> omega

private theorem w303_le (i : ℕ) (lo : ¬ 2^21 ∣ 272 + 432 * i)
    (m1 : (91 + 144 * i) % 82944 ≠ 11035) (m2 : ¬ Nine (91 + 144 * i)) :
    W (91 + 144 * i) ≤ 122 * (91 + 144 * i) := by
  let b := 91 + 144 * i
  have hbot : Bottom b := Or.inr (Or.inl (by dsimp [b]; omega))
  have hlo' : ¬ 2^21 ∣ 3 * b - 1 := by
    simpa only [show 3 * b - 1 = 272 + 432 * i by dsimp [b]; omega] using lo
  have h1 : W b = ThreeHeightFourTransferRank.W b := by
    unfold W
    exact ite_eq_left (Or.inr (Or.inl ⟨by dsimp [b]; omega, hlo', m1, m2⟩))
  have h2 : ThreeHeightFourTransferRank.W b = ThreeSharedEndpointRank.W b := by
    unfold ThreeHeightFourTransferRank.W
    exact ite_eq_left ⟨by dsimp [b]; omega, hlo', m1⟩
  have h3 : ThreeSharedEndpointRank.W b = residueRank b := by
    unfold ThreeSharedEndpointRank.W
    rw [ite_eq_right (by
      rintro (off | ⟨bad, _, _⟩ | ⟨_, hi⟩ | ⟨bad, _⟩)
      · exact off hbot
      · dsimp [b] at bad; omega
      · exact hlo' hi
      · dsimp [b] at bad; omega)]
    exact ite_eq_right (by rintro ⟨bad, _, _⟩; dsimp [b] at bad; omega)
  rw [h1, h2, h3]
  dsimp [b]
  rw [residueRank_303]
  split <;> omega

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


/-! ## Part 1: Row 314 own height `a ≥ 11` (15 cheap helpers) -/

private theorem own_run_0 : (shortcutStep^[14] 180 = 1 ∧ oddc 14 180 = 4) ∧ (shortcutStep^[1] 1619 = 2429 ∧ oddc 1 1619 = 1) := by decide +kernel
private theorem own_g0 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1 + 2^(a - 8) * 3^4 * n) ↔ P (2429 + 2^(a + 5) * 3^3 * n) := by
  let c0 := 180
  have hform : c0 + 2^(a + 6) * 3^0 * n = 244 + 288 * (10 + 36 * h) := by
    have hm : 2^(a + 6) * 3^0 * n = 64 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 6) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 6) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (10 + 36 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (10 + 36 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 6) own_run_0.1 own_run_0.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 6 - 14 = a - 8 := by omega
  have he2 : a + 6 - 1 = a + 5 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem own_run_1 : (shortcutStep^[7] 103636 = 2429 ∧ oddc 7 103636 = 1) ∧ (shortcutStep^[18] 932723 = 2594 ∧ oddc 18 932723 = 6) := by decide +kernel
private theorem own_g1 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (2429 + 2^(a + 5) * 3^3 * n) ↔ P (2594 + 2^(a - 6) * 3^10 * n) := by
  let c0 := 103636
  have hform : c0 + 2^(a + 12) * 3^2 * n = 244 + 288 * (6247 + 20736 * h) := by
    have hm : 2^(a + 12) * 3^2 * n = 36864 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 12) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 12) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (6247 + 20736 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (6247 + 20736 * h) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 12) own_run_1.1 own_run_1.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 12 - 7 = a + 5 := by omega
  have he2 : a + 12 - 18 = a - 6 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem own_run_2 : (shortcutStep^[15] 4315 = 2594 ∧ oddc 15 4315 = 9) ∧ (shortcutStep^[20] 38834 = 1 ∧ oddc 20 38834 = 3) := by decide +kernel
private theorem own_g2 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (2594 + 2^(a - 6) * 3^10 * n) ↔ P (1 + 2^(a - 11) * 3^6 * n) := by
  let c0 := 4315
  have hform : c0 + 2^(a + 9) * 3^1 * n = 91 + 144 * (520 + 1728 * h) := by
    have hm : 2^(a + 9) * 3^1 * n = 1536 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (520 + 1728 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (520 + 1728 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (520 + 1728 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (520 + 1728 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 1) (rsh := 9) own_run_2.1 own_run_2.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 15 = a - 6 := by omega
  have he2 : a + 9 - 20 = a - 11 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem own_run_3 : (shortcutStep^[19] 19284 = 1 ∧ oddc 19 19284 = 3) ∧ (shortcutStep^[18] 173555 = 1448 ∧ oddc 18 173555 = 7) := by decide +kernel
private theorem own_g3 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1 + 2^(a - 5) * 3^3 * n) ↔ P (1448 + 2^(a - 4) * 3^9 * n) := by
  let c0 := 19284
  have hform : c0 + 2^(a + 14) * 3^0 * n = 244 + 288 * (2683 + 9216 * h) := by
    have hm : 2^(a + 14) * 3^0 * n = 16384 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 14) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 14) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (2683 + 9216 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (2683 + 9216 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 14) own_run_3.1 own_run_3.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 14 - 19 = a - 5 := by omega
  have he2 : a + 14 - 18 = a - 4 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem own_run_4 : (shortcutStep^[24] 19275 = 206 ∧ oddc 24 19275 = 11) ∧ (shortcutStep^[18] 173474 = 1448 ∧ oddc 18 173474 = 7) := by decide +kernel
private theorem own_g4 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1448 + 2^(a - 4) * 3^9 * n) ↔ P (206 + 2^(a - 10) * 3^11 * n) := by
  let c0 := 19275
  have hform : c0 + 2^(a + 14) * 3^0 * n = 91 + 144 * (5367 + 18432 * h) := by
    have hm : 2^(a + 14) * 3^0 * n = 16384 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 14) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 14) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (5367 + 18432 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (5367 + 18432 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (5367 + 18432 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (5367 + 18432 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 14) own_run_4.1 own_run_4.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 14 - 24 = a - 10 := by omega
  have he2 : a + 14 - 18 = a - 4 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem own_run_5 : (shortcutStep^[24] 58516 = 620 ∧ oddc 24 58516 = 11) ∧ (shortcutStep^[24] 526643 = 206 ∧ oddc 24 526643 = 8) := by decide +kernel
private theorem own_g5 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (206 + 2^(a - 10) * 3^11 * n) ↔ P (620 + 2^(a - 10) * 3^12 * n) := by
  let c0 := 58516
  have hform : c0 + 2^(a + 14) * 3^1 * n = 244 + 288 * (8053 + 27648 * h) := by
    have hm : 2^(a + 14) * 3^1 * n = 49152 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 14) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 14) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (8053 + 27648 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (8053 + 27648 * h) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 14) own_run_5.1 own_run_5.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 14 - 24 = a - 10 := by omega
  rw [he1] at hstep
  exact hstep.symm
private theorem own_run_6 : (shortcutStep^[23] 19572 = 47 ∧ oddc 23 19572 = 9) ∧ (shortcutStep^[24] 176147 = 620 ∧ oddc 24 176147 = 10) := by decide +kernel
private theorem own_g6 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (620 + 2^(a - 10) * 3^12 * n) ↔ P (47 + 2^(a - 9) * 3^9 * n) := by
  let c0 := 19572
  have hform : c0 + 2^(a + 14) * 3^0 * n = 244 + 288 * (2684 + 9216 * h) := by
    have hm : 2^(a + 14) * 3^0 * n = 16384 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 14) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 14) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (2684 + 9216 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (2684 + 9216 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 14) own_run_6.1 own_run_6.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 14 - 23 = a - 9 := by omega
  have he2 : a + 14 - 24 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem own_run_7 : (shortcutStep^[20] 1236 = 1 ∧ oddc 20 1236 = 6) ∧ (shortcutStep^[19] 11123 = 47 ∧ oddc 19 11123 = 7) := by decide +kernel
private theorem own_g7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (47 + 2^(a - 9) * 3^9 * n) ↔ P (1 + 2^(a - 10) * 3^6 * n) := by
  let c0 := 1236
  have hform : c0 + 2^(a + 10) * 3^0 * n = 244 + 288 * (167 + 576 * h) := by
    have hm : 2^(a + 10) * 3^0 * n = 1024 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 10) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 10) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (167 + 576 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (167 + 576 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 10) own_run_7.1 own_run_7.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 10 - 20 = a - 10 := by omega
  have he2 : a + 10 - 19 = a - 9 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem own_run_8 : (shortcutStep^[22] 47316 = 1 ∧ oddc 22 47316 = 4) ∧ (shortcutStep^[26] 425843 = 125 ∧ oddc 26 425843 = 9) := by decide +kernel
private theorem own_g8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1 + 2^(a - 6) * 3^4 * n) ↔ P (125 + 2^(a - 10) * 3^11 * n) := by
  let c0 := 47316
  have hform : c0 + 2^(a + 16) * 3^0 * n = 244 + 288 * (10631 + 36864 * h) := by
    have hm : 2^(a + 16) * 3^0 * n = 65536 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 16) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 16) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (10631 + 36864 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (10631 + 36864 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 16) own_run_8.1 own_run_8.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 16 - 22 = a - 6 := by omega
  have he2 : a + 16 - 26 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem own_run_9 : (shortcutStep^[23] 17419 = 125 ∧ oddc 23 17419 = 10) ∧ (shortcutStep^[19] 156770 = 218 ∧ oddc 19 156770 = 6) := by decide +kernel
private theorem own_g9 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (125 + 2^(a - 10) * 3^11 * n) ↔ P (218 + 2^(a - 6) * 3^9 * n) := by
  let c0 := 17419
  have hform : c0 + 2^(a + 13) * 3^1 * n = 91 + 144 * (7971 + 27648 * h) := by
    have hm : 2^(a + 13) * 3^1 * n = 24576 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (7971 + 27648 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (7971 + 27648 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (7971 + 27648 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (7971 + 27648 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 1) (rsh := 13) own_run_9.1 own_run_9.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 23 = a - 10 := by omega
  have he2 : a + 13 - 19 = a - 6 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem own_run_10 : (shortcutStep^[21] 23060 = 218 ∧ oddc 21 23060 = 9) ∧ (shortcutStep^[26] 207539 = 548 ∧ oddc 26 207539 = 11) := by decide +kernel
private theorem own_g10 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (218 + 2^(a - 6) * 3^9 * n) ↔ P (548 + 2^(a - 11) * 3^13 * n) := by
  let c0 := 23060
  have hform : c0 + 2^(a + 15) * 3^0 * n = 244 + 288 * (5313 + 18432 * h) := by
    have hm : 2^(a + 15) * 3^0 * n = 32768 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 15) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 15) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (5313 + 18432 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (256 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (5313 + 18432 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 15) own_run_10.1 own_run_10.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 15 - 21 = a - 6 := by omega
  have he2 : a + 15 - 26 = a - 11 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem own_run_11 : (shortcutStep^[22] 4315 = 548 ∧ oddc 22 4315 = 12) ∧ (shortcutStep^[20] 38834 = 1 ∧ oddc 20 38834 = 3) := by decide +kernel
private theorem own_g11 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (548 + 2^(a - 11) * 3^13 * n) ↔ P (1 + 2^(a - 9) * 3^6 * n) := by
  let c0 := 4315
  have hform : c0 + 2^(a + 11) * 3^1 * n = 91 + 144 * (1992 + 6912 * h) := by
    have hm : 2^(a + 11) * 3^1 * n = 6144 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (1992 + 6912 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (1992 + 6912 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (1992 + 6912 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (1992 + 6912 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 1) (rsh := 11) own_run_11.1 own_run_11.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 22 = a - 11 := by omega
  have he2 : a + 11 - 20 = a - 9 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem own_run_12 : (shortcutStep^[27] 103563 = 3692 ∧ oddc 27 103563 = 14) ∧ (shortcutStep^[23] 932066 = 1 ∧ oddc 23 932066 = 2) := by decide +kernel
private theorem own_g12 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1 + 2^(a - 5) * 3^4 * n) ↔ P (3692 + 2^(a - 9) * 3^14 * n) := by
  let c0 := 103563
  have hform : c0 + 2^(a + 18) * 3^0 * n = 91 + 144 * (84459 + 294912 * h) := by
    have hm : 2^(a + 18) * 3^0 * n = 262144 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 18) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 18) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (84459 + 294912 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (84459 + 294912 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (84459 + 294912 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (84459 + 294912 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 18) own_run_12.1 own_run_12.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 18 - 27 = a - 9 := by omega
  have he2 : a + 18 - 23 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem own_run_13 : (shortcutStep^[22] 103572 = 1460 ∧ oddc 22 103572 = 10) ∧ (shortcutStep^[27] 932147 = 3692 ∧ oddc 27 932147 = 12) := by decide +kernel
private theorem own_g13 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (3692 + 2^(a - 9) * 3^14 * n) ↔ P (1460 + 2^(a - 4) * 3^10 * n) := by
  let c0 := 103572
  have hform : c0 + 2^(a + 18) * 3^0 * n = 244 + 288 * (42229 + 147456 * h) := by
    have hm : 2^(a + 18) * 3^0 * n = 262144 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 18) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 18) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (42229 + 147456 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (42229 + 147456 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 18) own_run_13.1 own_run_13.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 18 - 22 = a - 4 := by omega
  have he2 : a + 18 - 27 = a - 9 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem own_run_14 : (shortcutStep^[22] 1620 = 1 ∧ oddc 22 1620 = 7) ∧ (shortcutStep^[16] 14579 = 1460 ∧ oddc 16 14579 = 8) := by decide +kernel
private theorem own_g14 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (hfloor : 14523826176 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1460 + 2^(a - 4) * 3^10 * n) ↔ P (1 + 2^(a - 10) * 3^7 * n) := by
  let c0 := 1620
  have hform : c0 + 2^(a + 12) * 3^0 * n = 244 + 288 * (659 + 2304 * h) := by
    have hm : 2^(a + 12) * 3^0 * n = 4096 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 12) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 12) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (659 + 2304 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (659 + 2304 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 12) own_run_14.1 own_run_14.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 12 - 22 = a - 10 := by omega
  have he2 : a + 12 - 16 = a - 4 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

theorem q314_from11 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 11 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  have hns : (82 + 288 * h) % 9437184 ≠ 6010930 := by
    obtain ⟨m, hm⟩ : 8 ∣ 46 + 162 * h := (by decide : (8 : ℕ) ∣ 2^11).trans ((Nat.pow_dvd_pow 2 ha).trans (heq ▸ dvd_mul_right _ _))
    omega
  have hfl := w314_floor h hns
  have s0 := own_g0 hp h a n ha heq hfl below
  have s1 := own_g1 hp h a n ha heq hfl below
  have s2 := own_g2 hp h a n ha heq hfl below
  have s3 := own_g3 hp h a n ha heq hfl below
  have s4 := own_g4 hp h a n ha heq hfl below
  have s5 := own_g5 hp h a n ha heq hfl below
  have s6 := own_g6 hp h a n ha heq hfl below
  have s7 := own_g7 hp h a n ha heq hfl below
  have s8 := own_g8 hp h a n ha heq hfl below
  have s9 := own_g9 hp h a n ha heq hfl below
  have s10 := own_g10 hp h a n ha heq hfl below
  have s11 := own_g11 hp h a n ha heq hfl below
  have s12 := own_g12 hp h a n ha heq hfl below
  have s13 := own_g13 hp h a n ha heq hfl below
  have s14 := own_g14 hp h a n ha heq hfl below
  have e01 : P (1 + 2^a * n) ↔ P (1 + 2^(a + 1) * n) := by
    have a0 := grade_transport hp 4 (a - 8) n
    rw [show a - 8 + 2 * 4 = a by omega] at a0
    have a1 := grade_transport hp 6 (a - 11) n
    rw [show a - 11 + 2 * 6 = a + 1 by omega] at a1
    exact a0.symm.trans ((s0.trans (s1.trans s2)).trans a1)
  have e12 : P (1 + 2^(a + 1) * n) ↔ P (1 + 2^(a + 2) * n) := by
    have a0 := grade_transport hp 3 (a - 5) n
    rw [show a - 5 + 2 * 3 = a + 1 by omega] at a0
    have a1 := grade_transport hp 6 (a - 10) n
    rw [show a - 10 + 2 * 6 = a + 2 by omega] at a1
    exact a0.symm.trans ((s3.trans (s4.trans (s5.trans (s6.trans s7)))).trans a1)
  have e23 : P (1 + 2^(a + 2) * n) ↔ P (1 + 2^(a + 3) * n) := by
    have a0 := grade_transport hp 4 (a - 6) n
    rw [show a - 6 + 2 * 4 = a + 2 by omega] at a0
    have a1 := grade_transport hp 6 (a - 9) n
    rw [show a - 9 + 2 * 6 = a + 3 by omega] at a1
    exact a0.symm.trans ((s8.trans (s9.trans (s10.trans s11))).trans a1)
  have e34 : P (1 + 2^(a + 3) * n) ↔ P (1 + 2^(a + 4) * n) := by
    have a0 := grade_transport hp 4 (a - 5) n
    rw [show a - 5 + 2 * 4 = a + 3 by omega] at a0
    have a1 := grade_transport hp 7 (a - 10) n
    rw [show a - 10 + 2 * 7 = a + 4 by omega] at a1
    exact a0.symm.trans ((s12.trans (s13.trans s14)).trans a1)
  exact (src314 hp h a n heq).mpr (e01.trans (e12.trans (e23.trans e34)))


/-! ## Part 2: Row 314 companion height `j ≥ 15` (18 cheap helpers) -/

private theorem comp_run_0 : (shortcutStep^[17] 468 = 1 ∧ oddc 17 468 = 5) ∧ (shortcutStep^[13] 4211 = 125 ∧ oddc 13 4211 = 5) := by decide +kernel
private theorem comp_g0 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1 + 2^(a - 12) * 3^5 * n) ↔ P (125 + 2^(a - 8) * 3^7 * n) := by
  let c0 := 468
  have hform : c0 + 2^(a + 5) * 3^0 * n = 244 + 288 * (7 + 24 * h) := by
    have hm : 2^(a + 5) * 3^0 * n = 32 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 5) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 5) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (7 + 24 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (7 + 24 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 5) comp_run_0.1 comp_run_0.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 5 - 17 = a - 12 := by omega
  have he2 : a + 5 - 13 = a - 8 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem comp_run_1 : (shortcutStep^[15] 16660 = 125 ∧ oddc 15 16660 = 5) ∧ (shortcutStep^[19] 149939 = 209 ∧ oddc 19 149939 = 6) := by decide +kernel
private theorem comp_g1 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (125 + 2^(a - 8) * 3^7 * n) ↔ P (209 + 2^(a - 12) * 3^10 * n) := by
  let c0 := 16660
  have hform : c0 + 2^(a + 7) * 3^2 * n = 244 + 288 * (281 + 864 * h) := by
    have hm : 2^(a + 7) * 3^2 * n = 1152 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 7) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 7) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (281 + 864 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (281 + 864 * h) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 7) comp_run_1.1 comp_run_1.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 7 - 15 = a - 8 := by omega
  have he2 : a + 7 - 19 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem comp_run_2 : (shortcutStep^[18] 8308 = 209 ∧ oddc 18 8308 = 8) ∧ (shortcutStep^[21] 74771 = 26 ∧ oddc 21 74771 = 6) := by decide +kernel
private theorem comp_g2 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (209 + 2^(a - 12) * 3^10 * n) ↔ P (26 + 2^(a - 15) * 3^10 * n) := by
  let c0 := 8308
  have hform : c0 + 2^(a + 6) * 3^2 * n = 244 + 288 * (140 + 432 * h) := by
    have hm : 2^(a + 6) * 3^2 * n = 576 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 6) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 6) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (140 + 432 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (140 + 432 * h) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 6) comp_run_2.1 comp_run_2.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 6 - 18 = a - 12 := by omega
  have he2 : a + 6 - 21 = a - 15 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem comp_run_3 : (shortcutStep^[19] 203 = 26 ∧ oddc 19 203 = 10) ∧ (shortcutStep^[18] 1826 = 47 ∧ oddc 18 1826 = 8) := by decide +kernel
private theorem comp_g3 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (26 + 2^(a - 15) * 3^10 * n) ↔ P (47 + 2^(a - 14) * 3^10 * n) := by
  let c0 := 203
  have hform : c0 + 2^(a + 4) * 3^0 * n = 91 + 144 * (7 + 24 * h) := by
    have hm : 2^(a + 4) * 3^0 * n = 16 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 4) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 4) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (7 + 24 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (7 + 24 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (7 + 24 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (7 + 24 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 4) comp_run_3.1 comp_run_3.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 4 - 19 = a - 15 := by omega
  have he2 : a + 4 - 18 = a - 14 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem comp_run_4 : (shortcutStep^[24] 13163 = 47 ∧ oddc 24 13163 = 10) ∧ (shortcutStep^[25] 118466 = 209 ∧ oddc 25 118466 = 10) := by decide +kernel
private theorem comp_g4 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (47 + 2^(a - 14) * 3^10 * n) ↔ P (209 + 2^(a - 15) * 3^12 * n) := by
  let c0 := 13163
  have hform : c0 + 2^(a + 10) * 3^0 * n = 91 + 144 * (489 + 1536 * h) := by
    have hm : 2^(a + 10) * 3^0 * n = 1024 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 10) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 10) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (489 + 1536 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (489 + 1536 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (489 + 1536 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (489 + 1536 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 10) comp_run_4.1 comp_run_4.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 10 - 24 = a - 14 := by omega
  have he2 : a + 10 - 25 = a - 15 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem comp_run_5 : (shortcutStep^[19] 5563 = 1883 ∧ oddc 19 5563 = 11) ∧ (shortcutStep^[19] 50066 = 209 ∧ oddc 19 50066 = 7) := by decide +kernel
private theorem comp_g5 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (209 + 2^(a - 15) * 3^12 * n) ↔ P (1883 + 2^(a - 15) * 3^14 * n) := by
  let c0 := 5563
  have hform : c0 + 2^(a + 4) * 3^3 * n = 91 + 144 * (206 + 648 * h) := by
    have hm : 2^(a + 4) * 3^3 * n = 432 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 4) * 3^3 * n) ↔ P (9 * (c0 + 2^(a + 4) * 3^3 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (206 + 648 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (206 + 648 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (206 + 648 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (206 + 648 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 3) (rsh := 4) comp_run_5.1 comp_run_5.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 4 - 19 = a - 15 := by omega
  rw [he1] at hstep
  exact hstep.symm
private theorem comp_run_6 : (shortcutStep^[22] 4948 = 1 ∧ oddc 22 4948 = 6) ∧ (shortcutStep^[22] 44531 = 1883 ∧ oddc 22 44531 = 11) := by decide +kernel
private theorem comp_g6 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1883 + 2^(a - 15) * 3^14 * n) ↔ P (1 + 2^(a - 15) * 3^7 * n) := by
  let c0 := 4948
  have hform : c0 + 2^(a + 7) * 3^1 * n = 244 + 288 * (91 + 288 * h) := by
    have hm : 2^(a + 7) * 3^1 * n = 384 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 7) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 7) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (91 + 288 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (91 + 288 * h) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 7) comp_run_6.1 comp_run_6.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 7 - 22 = a - 15 := by omega
  rw [he1] at hstep
  exact hstep.symm
private theorem comp_run_7 : (shortcutStep^[16] 7252 = 1 ∧ oddc 16 7252 = 2) ∧ (shortcutStep^[21] 65267 = 1838 ∧ oddc 21 65267 = 10) := by decide +kernel
private theorem comp_g7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1 + 2^(a - 7) * 3^3 * n) ↔ P (1838 + 2^(a - 12) * 3^13 * n) := by
  let c0 := 7252
  have hform : c0 + 2^(a + 9) * 3^1 * n = 244 + 288 * (323 + 1152 * h) := by
    have hm : 2^(a + 9) * 3^1 * n = 1536 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (323 + 1152 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (323 + 1152 * h) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 9) comp_run_7.1 comp_run_7.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 16 = a - 7 := by omega
  have he2 : a + 9 - 21 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem comp_run_8 : (shortcutStep^[20] 28987 = 182 ∧ oddc 20 28987 = 8) ∧ (shortcutStep^[23] 260882 = 1838 ∧ oddc 23 260882 = 10) := by decide +kernel
private theorem comp_g8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1838 + 2^(a - 12) * 3^13 * n) ↔ P (182 + 2^(a - 9) * 3^9 * n) := by
  let c0 := 28987
  have hform : c0 + 2^(a + 11) * 3^1 * n = 91 + 144 * (2590 + 9216 * h) := by
    have hm : 2^(a + 11) * 3^1 * n = 6144 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (2590 + 9216 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (2590 + 9216 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (2590 + 9216 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (2590 + 9216 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 1) (rsh := 11) comp_run_8.1 comp_run_8.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 20 = a - 9 := by omega
  have he2 : a + 11 - 23 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem comp_run_9 : (shortcutStep^[17] 1172 = 182 ∧ oddc 17 1172 = 9) ∧ (shortcutStep^[19] 10547 = 398 ∧ oddc 19 10547 = 9) := by decide +kernel
private theorem comp_g9 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (182 + 2^(a - 9) * 3^9 * n) ↔ P (398 + 2^(a - 11) * 3^11 * n) := by
  let c0 := 1172
  have hform : c0 + 2^(a + 8) * 3^0 * n = 244 + 288 * (53 + 192 * h) := by
    have hm : 2^(a + 8) * 3^0 * n = 256 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (53 + 192 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (53 + 192 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 8) comp_run_9.1 comp_run_9.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 17 = a - 9 := by omega
  have he2 : a + 8 - 19 = a - 11 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem comp_run_10 : (shortcutStep^[23] 18827 = 398 ∧ oddc 23 18827 = 11) ∧ (shortcutStep^[25] 169442 = 101 ∧ oddc 25 169442 = 9) := by decide +kernel
private theorem comp_g10 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (398 + 2^(a - 11) * 3^11 * n) ↔ P (101 + 2^(a - 13) * 3^11 * n) := by
  let c0 := 18827
  have hform : c0 + 2^(a + 12) * 3^0 * n = 91 + 144 * (1723 + 6144 * h) := by
    have hm : 2^(a + 12) * 3^0 * n = 4096 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 12) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 12) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (1723 + 6144 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (1723 + 6144 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (1723 + 6144 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (1723 + 6144 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 12) comp_run_10.1 comp_run_10.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 12 - 23 = a - 11 := by omega
  have he2 : a + 12 - 25 = a - 13 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem comp_run_11 : (shortcutStep^[21] 2388 = 1 ∧ oddc 21 2388 = 6) ∧ (shortcutStep^[22] 21491 = 101 ∧ oddc 22 21491 = 9) := by decide +kernel
private theorem comp_g11 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (101 + 2^(a - 13) * 3^11 * n) ↔ P (1 + 2^(a - 12) * 3^6 * n) := by
  let c0 := 2388
  have hform : c0 + 2^(a + 9) * 3^0 * n = 244 + 288 * (107 + 384 * h) := by
    have hm : 2^(a + 9) * 3^0 * n = 512 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (107 + 384 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (107 + 384 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 9) comp_run_11.1 comp_run_11.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 21 = a - 12 := by omega
  have he2 : a + 9 - 22 = a - 13 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem comp_run_12 : (shortcutStep^[25] 13140 = 1 ∧ oddc 25 13140 = 7) ∧ (shortcutStep^[21] 118259 = 371 ∧ oddc 21 118259 = 8) := by decide +kernel
private theorem comp_g12 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1 + 2^(a - 14) * 3^7 * n) ↔ P (371 + 2^(a - 10) * 3^10 * n) := by
  let c0 := 13140
  have hform : c0 + 2^(a + 11) * 3^0 * n = 244 + 288 * (443 + 1536 * h) := by
    have hm : 2^(a + 11) * 3^0 * n = 2048 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (443 + 1536 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (443 + 1536 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 11) comp_run_12.1 comp_run_12.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 25 = a - 14 := by omega
  have he2 : a + 11 - 21 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem comp_run_13 : (shortcutStep^[21] 19732 = 62 ∧ oddc 21 19732 = 8) ∧ (shortcutStep^[20] 177587 = 371 ∧ oddc 20 177587 = 7) := by decide +kernel
private theorem comp_g13 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (371 + 2^(a - 10) * 3^10 * n) ↔ P (62 + 2^(a - 11) * 3^9 * n) := by
  let c0 := 19732
  have hform : c0 + 2^(a + 10) * 3^1 * n = 244 + 288 * (665 + 2304 * h) := by
    have hm : 2^(a + 10) * 3^1 * n = 3072 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 10) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 10) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (665 + 2304 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (665 + 2304 * h) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 10) comp_run_13.1 comp_run_13.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 10 - 21 = a - 11 := by omega
  have he2 : a + 10 - 20 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem comp_run_14 : (shortcutStep^[19] 14644 = 62 ∧ oddc 19 14644 = 7) ∧ (shortcutStep^[22] 131795 = 1856 ∧ oddc 22 131795 = 10) := by decide +kernel
private theorem comp_g14 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (62 + 2^(a - 11) * 3^9 * n) ↔ P (1856 + 2^(a - 14) * 3^14 * n) := by
  let c0 := 14644
  have hform : c0 + 2^(a + 8) * 3^2 * n = 244 + 288 * (498 + 1728 * h) := by
    have hm : 2^(a + 8) * 3^2 * n = 2304 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (498 + 1728 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (498 + 1728 * h) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 8) comp_run_14.1 comp_run_14.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 19 = a - 11 := by omega
  have he2 : a + 8 - 22 = a - 14 := by omega
  rw [he1, he2] at hstep
  exact hstep
private theorem comp_run_15 : (shortcutStep^[21] 3252 = 11 ∧ oddc 21 3252 = 8) ∧ (shortcutStep^[23] 29267 = 1856 ∧ oddc 23 29267 = 12) := by decide +kernel
private theorem comp_g15 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (1856 + 2^(a - 14) * 3^14 * n) ↔ P (11 + 2^(a - 12) * 3^8 * n) := by
  let c0 := 3252
  have hform : c0 + 2^(a + 9) * 3^0 * n = 244 + 288 * (110 + 384 * h) := by
    have hm : 2^(a + 9) * 3^0 * n = 512 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^19 ∣ 56 + 72 * (110 + 384 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^19).trans hd
      omega
    have hup := w224_le (110 + 384 * h) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 9) comp_run_15.1 comp_run_15.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 21 = a - 12 := by omega
  have he2 : a + 9 - 23 = a - 14 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm
private theorem comp_run_16 : (shortcutStep^[19] 843 = 11 ∧ oddc 19 843 = 8) ∧ (shortcutStep^[19] 7586 = 287 ∧ oddc 19 7586 = 9) := by decide +kernel
private theorem comp_g16 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (11 + 2^(a - 12) * 3^8 * n) ↔ P (287 + 2^(a - 12) * 3^11 * n) := by
  let c0 := 843
  have hform : c0 + 2^(a + 7) * 3^0 * n = 91 + 144 * (55 + 192 * h) := by
    have hm : 2^(a + 7) * 3^0 * n = 128 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 7) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 7) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (55 + 192 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (55 + 192 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (55 + 192 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (55 + 192 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 7) comp_run_16.1 comp_run_16.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 7 - 19 = a - 12 := by omega
  rw [he1] at hstep
  exact hstep
private theorem comp_run_17 : (shortcutStep^[26] 27179 = 8 ∧ oddc 26 27179 = 9) ∧ (shortcutStep^[24] 244610 = 287 ∧ oddc 24 244610 = 9) := by decide +kernel
private theorem comp_g17 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 15 ≤ a) (heq : 56 + 216 * h = 2^a * n)
    (hfloor : 979252543488 * (82 + 288 * h) ≤ W (82 + 288 * h)) (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (287 + 2^(a - 12) * 3^11 * n) ↔ P (8 + 2^(a - 14) * 3^9 * n) := by
  let c0 := 27179
  have hform : c0 + 2^(a + 12) * 3^0 * n = 91 + 144 * (1781 + 6144 * h) := by
    have hm : 2^(a + 12) * 3^0 * n = 4096 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 12) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 12) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^21 ∣ 272 + 432 * (1781 + 6144 * h) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (256 : ℕ) ∣ 2^21).trans hd
      omega
    have hm1 : (91 + 144 * (1781 + 6144 * h)) % 82944 ≠ 11035 := by omega
    have hm2 : ¬ Nine (91 + 144 * (1781 + 6144 * h)) := by
      simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hup := w303_le (1781 + 6144 * h) hlo hm1 hm2
    omega
  have hstep := gate_step hp (e := 0) (rsh := 12) comp_run_17.1 comp_run_17.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 12 - 26 = a - 14 := by omega
  have he2 : a + 12 - 24 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem run65_16 : shortcutStep^[16] 65 = 8 ∧ oddc 16 65 = 8 := by decide +kernel

theorem companion_from15 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h j n : ℕ) (hj : 15 ≤ j) (heq : 56 + 216 * h = 2^j * n)
    (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  obtain ⟨m, hm⟩ : 64 ∣ 56 + 216 * h := (by decide : (64 : ℕ) ∣ 2^15).trans ((Nat.pow_dvd_pow 2 hj).trans (heq ▸ dvd_mul_right _ _))
  have h4 : h % 4 = 3 := by omega
  have hns : (82 + 288 * h) % 9437184 ≠ 6010930 := by omega
  have hfl := w314_floor_h3 h h4 hns
  have s0 := comp_g0 hp h j n hj heq hfl below
  have s1 := comp_g1 hp h j n hj heq hfl below
  have s2 := comp_g2 hp h j n hj heq hfl below
  have s3 := comp_g3 hp h j n hj heq hfl below
  have s4 := comp_g4 hp h j n hj heq hfl below
  have s5 := comp_g5 hp h j n hj heq hfl below
  have s6 := comp_g6 hp h j n hj heq hfl below
  have s7 := comp_g7 hp h j n hj heq hfl below
  have s8 := comp_g8 hp h j n hj heq hfl below
  have s9 := comp_g9 hp h j n hj heq hfl below
  have s10 := comp_g10 hp h j n hj heq hfl below
  have s11 := comp_g11 hp h j n hj heq hfl below
  have s12 := comp_g12 hp h j n hj heq hfl below
  have s13 := comp_g13 hp h j n hj heq hfl below
  have s14 := comp_g14 hp h j n hj heq hfl below
  have s15 := comp_g15 hp h j n hj heq hfl below
  have s16 := comp_g16 hp h j n hj heq hfl below
  have s17 := comp_g17 hp h j n hj heq hfl below
  have hlo : P (82 + 288 * h) ↔ P (1 + 2^(j - 2) * n) :=
    ThreeAlignedDefect.lo314 hp h j n (by omega) heq
  have hup : P (9 * (82 + 288 * h) - 1) ↔ P (8 + 2^(j - 14) * 3^9 * n) := by
    have e1 : 9 * (82 + 288 * h) - 1 = 65 + 2^16 * (2^(j - 14) * 3 * n) := by
      have hp1 : 2^16 * 2^(j - 14) = 4 * 2^j := by
        rw [← pow_add, show 16 + (j - 14) = 2 + j by omega, pow_add]; ring
      have hmul : 2^16 * (2^(j - 14) * 3 * n) = 12 * (2^j * n) := by
        calc 2^16 * (2^(j - 14) * 3 * n)
            = (2^16 * 2^(j - 14)) * (3 * n) := by ring
          _ = (4 * 2^j) * (3 * n) := by rw [hp1]
          _ = 12 * (2^j * n) := by ring
      rw [hmul, ← heq]; omega
    have e2 : 8 + 3^8 * (2^(j - 14) * 3 * n) = 8 + 2^(j - 14) * 3^9 * n := by ring
    rw [e1, affine_run hp 16, run65_16.1, run65_16.2, e2]
  have e01 : P (1 + 2^(j - 2) * n) ↔ P (1 + 2^(j - 1) * n) := by
    have a0 := grade_transport hp 5 (j - 12) n
    rw [show j - 12 + 2 * 5 = j - 2 by omega] at a0
    have a1 := grade_transport hp 7 (j - 15) n
    rw [show j - 15 + 2 * 7 = j - 1 by omega] at a1
    exact a0.symm.trans ((s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))))).trans a1)
  have e12 : P (1 + 2^(j - 1) * n) ↔ P (1 + 2^j * n) := by
    have a0 := grade_transport hp 3 (j - 7) n
    rw [show j - 7 + 2 * 3 = j - 1 by omega] at a0
    have a1 := grade_transport hp 6 (j - 12) n
    rw [show j - 12 + 2 * 6 = j by omega] at a1
    exact a0.symm.trans ((s7.trans (s8.trans (s9.trans (s10.trans s11)))).trans a1)
  have e23 : P (1 + 2^j * n) ↔ P (8 + 2^(j - 14) * 3^9 * n) := by
    have a0 := grade_transport hp 7 (j - 14) n
    rw [show j - 14 + 2 * 7 = j by omega] at a0
    exact a0.symm.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans s17)))))
  exact hlo.trans ((e01.trans (e12.trans e23)).trans hup.symm)

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2^19 ∣ 56 + 72 * k →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2^21 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ Nine (91 + 144 * i) →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2^11 ∣ 46 + 162 * h) ∨ (2^15 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  rw [ThreeHeightFourNineRank.residue_agreement_iff_remaining hp]
  constructor
  · rintro ⟨r224, r303, r314⟩
    refine ⟨r224, r303, fun h hnot below => r314 h ?_ below⟩
    rintro (h20 | h61 | hseed)
    · exact hnot (Or.inl ((Nat.pow_dvd_pow 2 (by decide : 11 ≤ 20)).trans h20))
    · exact hnot (Or.inr (Or.inl ((Nat.pow_dvd_pow 2 (by decide : 15 ≤ 61)).trans h61)))
    · exact hnot (Or.inr (Or.inr hseed))
  · rintro ⟨r224, r303, r314⟩
    refine ⟨r224, r303, fun h hnot below => ?_⟩
    by_cases h11 : 2^11 ∣ 46 + 162 * h
    · obtain ⟨n, hn⟩ := h11
      exact q314_from11 hp h 11 n le_rfl hn below
    · by_cases h15 : 2^15 ∣ 56 + 216 * h
      · obtain ⟨n, hn⟩ := h15
        exact companion_from15 hp h 15 n le_rfl hn below
      · exact r314 h (by
          rintro (bad | bad | hseed)
          · exact h11 bad
          · exact h15 bad
          · exact hnot (Or.inr (Or.inr hseed))) below

#print axioms q314_from11
#print axioms companion_from15
#print axioms residue_agreement_iff_remaining

end CollatzConjecture.ThreeHeightFourRow314Drop

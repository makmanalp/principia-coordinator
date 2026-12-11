import Collatz.Community.Ledger.ThreeCompanionSevenRank

/-! # Row 303 height 6, odd cofactor: `Q(1387 + 2304 k)` from five `Cheap7` gates

The leaf `B = 1387 + 2304 k` of row 303 at height 6 (`2^6 ∥ 3B − 1`) is closed by five
gates at `Cheap7` helpers, all of size at most `2^30 · B`:

* `T^8 B = 1318 + 3^7 k` and `T^8 (9B − 1) = 11852 + 3^9 k`;
* helper `22730068 + 2^22 3^2 k` joins `1318 + 3^7 k` with `8640068 + 3^15 k`;
* helper `744818857300 + 2^37 3^2 k` joins `8640068 + 3^15 k` with `6298609207 + 3^21 k`;
* helper `690425803 + 2^19 3^7 k` joins `320003 + 3^12 k` with `6298609207 + 3^21 k`;
* helper `46551249748 + 2^33 3^2 k` joins `2880029 + 3^14 k` with `320003 + 3^12 k`;
* helper `505684 + 2^7 3^8 k` joins `11852 + 3^9 k` with `2880029 + 3^14 k`.

The rank `W` removes the leaf from `Cheap7` (lifting it by `ThreeCompanionSevenRank.K`), which keeps every helper cheap
and makes the leaf's own callback strictly more expensive than every helper. The criterion is
`ThreeCompanionSevenRank.residue_agreement_iff_remaining` with row 303 additionally excluding
`i % 16 = 9`.
-/

namespace CollatzConjecture.ThreeRow303HeightSixOdd

open TriplingNineStackedThree ThreeGradeLadder ThreeSourceNormalForms
open ThreeHeightFourNineRank (Nine)
open private shared_bottom_ge from Collatz.Community.Ledger.ThreeDeepShiftRank
open private full_mark full_nine full314_of_ns nine_full_mark nine_full314 nine_prior_below
  from Collatz.Community.Ledger.ThreeAllRowsDropRank
open private all_prior_below nc_mark nc_nine nc_seed
  from Collatz.Community.Ledger.ThreeDeepDropRank
open private nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank
open private cheap7_imp_cheap bound full prior_below w_cap7 w_fixed7 w_cheap7_le
  from Collatz.Community.Ledger.ThreeCompanionSevenRank

abbrev Cheap8 (b : ℕ) : Prop := ThreeCompanionSevenRank.Cheap7 b ∧ ¬ (b % 2304 = 1387)

def W (b : ℕ) : ℕ :=
  if Cheap8 b then ThreeCompanionSevenRank.W b else ThreeCompanionSevenRank.K * ThreeCompanionSevenRank.W b

private theorem bound8 (b : ℕ) : W b ≤ ThreeCompanionSevenRank.K * ThreeCompanionSevenRank.W b := by
  unfold W
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  · exact le_rfl

private theorem full8 (b : ℕ) (h : ¬ Cheap8 b) : W b = ThreeCompanionSevenRank.K * ThreeCompanionSevenRank.W b := by
  unfold W; rw [if_neg h]

private theorem prior_below8 {P : ℕ → Prop} {b : ℕ}
    (eqn : W b = ThreeCompanionSevenRank.K * ThreeCompanionSevenRank.W b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeCompanionSevenRank.W P b := by
  intro c pc ac lt
  apply below c pc ac
  calc W c ≤ ThreeCompanionSevenRank.K * ThreeCompanionSevenRank.W c := bound8 c
       _ < ThreeCompanionSevenRank.K * ThreeCompanionSevenRank.W b := Nat.mul_lt_mul_of_pos_left lt (by decide)
       _ = W b := eqn.symm

private theorem w_cap8 (b : ℕ) :
    W b ≤ 71869259302223530083196969142661951580465444429328974722337687169344196511210912155219621648910086128831289454319632384 * rank b := by
  calc W b ≤ ThreeCompanionSevenRank.K * ThreeCompanionSevenRank.W b := bound8 b
       _ ≤ ThreeCompanionSevenRank.K * (221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 * rank b) :=
          Nat.mul_le_mul_left _ (w_cap7 b)
       _ = 71869259302223530083196969142661951580465444429328974722337687169344196511210912155219621648910086128831289454319632384 * rank b := by
          simp only [ThreeCompanionSevenRank.K]; ring

private theorem w_fixed8 (b : ℕ) (off : ¬ Bottom b) :
    W b = 71869259302223530083196969142661951580465444429328974722337687169344196511210912155219621648910086128831289454319632384 * rank b := by
  have nc : ¬ Cheap8 b := fun hc =>
    off (ThreeDeepShiftRank.cheap_bottom b (cheap7_imp_cheap b hc.1))
  rw [full8 b nc, w_fixed7 b off]
  simp only [ThreeCompanionSevenRank.K]; ring

private theorem w_cheap8_le (c : ℕ) (hc : Cheap8 c) : W c ≤ 2102928824402888884224 * c := by
  have h0 : W c = ThreeCompanionSevenRank.W c := by unfold W; rw [if_pos hc]
  rw [h0]
  exact w_cheap7_le c hc.1

/-- Every bottom parent costs at least `81 b` at the companion-seven rank. -/
private theorem w7_floor (b : ℕ) (hb : Bottom b) : 81 * b ≤ ThreeCompanionSevenRank.W b := by
  have h1 : ThreeSharedEndpointRank.W b ≤ ThreeHeightFourTransferRank.W b := by
    unfold ThreeHeightFourTransferRank.W; split <;> omega
  have h2 : ThreeHeightFourTransferRank.W b ≤ ThreeHeightFourNineRank.W b := by
    unfold ThreeHeightFourNineRank.W; split <;> omega
  have h3 : ThreeHeightFourNineRank.W b ≤ ThreeAllRowsDropRank.W b := by
    unfold ThreeAllRowsDropRank.W; split <;> omega
  have h4 : ThreeAllRowsDropRank.W b ≤ ThreeDeepShiftRank.W b := by
    unfold ThreeDeepShiftRank.W
    split
    · exact le_rfl
    · exact Nat.le_mul_of_pos_left _ (by decide)
  have h5 : ThreeDeepShiftRank.W b ≤ ThreeCompanionSevenRank.W b := by
    unfold ThreeCompanionSevenRank.W
    split
    · exact le_rfl
    · exact Nat.le_mul_of_pos_left _ (by decide)
  exact (shared_bottom_ge b hb).trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))

/-- One gate at a `Cheap8` helper `c0 + 2^A 3^e n` of size at most `2^34 B`. -/
private theorem gate8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B c0 A e n s1 o1 M1 s2 o2 M2 : ℕ}
    (hB : 0 < B)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hs1 : s1 ≤ A) (hs2 : s2 ≤ A) (hc0 : 0 < c0)
    (hcheap : Cheap8 (c0 + 2^A * 3^e * n))
    (hbd : c0 + 2^A * 3^e * n ≤ 2^34 * B)
    (hfl : 81 * ThreeCompanionSevenRank.K * B ≤ W B) (below : TriplingAgreementBelowWith W P B) :
    P (M1 + 2^(A - s1) * 3^(e + o1) * n) ↔
    P (M2 + 2^(A - s2) * 3^(e + 2 + o2) * n) := by
  let c := c0 + 2^A * 3^e * n
  have hconst : 2102928824402888884224 * 2^34 < 81 * ThreeCompanionSevenRank.K := by decide
  have hlt : W c < W B := by
    calc W c ≤ 2102928824402888884224 * c := w_cheap8_le c hcheap
         _ ≤ 2102928824402888884224 * (2^34 * B) := Nat.mul_le_mul_left _ hbd
         _ = (2102928824402888884224 * 2^34) * B := by ring
         _ < (81 * ThreeCompanionSevenRank.K) * B := Nat.mul_lt_mul_of_pos_right hconst hB
         _ = 81 * ThreeCompanionSevenRank.K * B := by ring
         _ ≤ W B := hfl
  have hq : P c ↔ P (9 * c - 1) :=
    below c (by dsimp [c]; omega)
      (ThreeDeepShiftRank.cheap_mod9 c (cheap7_imp_cheap c hcheap.1)) hlt
  have lo : P c ↔ P (M1 + 2^(A - s1) * 3^(e + o1) * n) := by
    have ea : c = c0 + 2^s1 * (2^(A - s1) * 3^e * n) := by
      have hp1 : 2^s1 * 2^(A - s1) = 2^A := by rw [← pow_add, Nat.add_sub_of_le hs1]
      dsimp [c]
      calc c0 + 2^A * 3^e * n = c0 + (2^s1 * 2^(A - s1)) * (3^e * n) := by rw [hp1]; ring
        _ = c0 + 2^s1 * (2^(A - s1) * 3^e * n) := by ring
    have eb : M1 + 3^o1 * (2^(A - s1) * 3^e * n) = M1 + 2^(A - s1) * 3^(e + o1) * n := by
      rw [pow_add]; ring
    rw [ea, affine_run hp s1, hrun.1.1, hrun.1.2, eb]
  have hi : P (9 * c - 1) ↔ P (M2 + 2^(A - s2) * 3^(e + 2 + o2) * n) := by
    have e9 : 9 * c - 1 = (9 * c0 - 1) + 2^s2 * (2^(A - s2) * 3^(e + 2) * n) := by
      have hp2 : 2^s2 * 2^(A - s2) = 2^A := by rw [← pow_add, Nat.add_sub_of_le hs2]
      have h3 : (3 : ℕ)^(e + 2) = 9 * 3^e := by rw [pow_add]; ring
      have hmul : 2^s2 * (2^(A - s2) * 3^(e + 2) * n) = 9 * (2^A * 3^e * n) := by
        calc 2^s2 * (2^(A - s2) * 3^(e + 2) * n) = (2^s2 * 2^(A - s2)) * (3^(e + 2) * n) := by ring
          _ = 2^A * (9 * 3^e * n) := by rw [hp2, h3]
          _ = 9 * (2^A * 3^e * n) := by ring
      dsimp [c]; rw [hmul]; omega
    have eb : M2 + 3^o2 * (2^(A - s2) * 3^(e + 2) * n) = M2 + 2^(A - s2) * 3^(e + 2 + o2) * n := by
      rw [pow_add]; ring
    rw [e9, affine_run hp s2, hrun.2.1, hrun.2.2, eb]
  exact (lo.symm.trans hq).trans hi

private theorem run_b : (shortcutStep^[8] 1387 = 1318 ∧ oddc 8 1387 = 5) ∧
    (shortcutStep^[8] 12482 = 11852 ∧ oddc 8 12482 = 5) := by decide +kernel
private theorem run_h1 : (shortcutStep^[22] 22730068 = 1318 ∧ oddc 22 22730068 = 5) ∧
    (shortcutStep^[22] (9 * 22730068 - 1) = 8640068 ∧ oddc 22 (9 * 22730068 - 1) = 11) := by
  decide +kernel
private theorem run_h2 : (shortcutStep^[37] 744818857300 = 8640068 ∧ oddc 37 744818857300 = 13) ∧
    (shortcutStep^[37] (9 * 744818857300 - 1) = 6298609207 ∧
      oddc 37 (9 * 744818857300 - 1) = 17) := by decide +kernel
private theorem run_h3 : (shortcutStep^[19] 690425803 = 320003 ∧ oddc 19 690425803 = 5) ∧
    (shortcutStep^[19] (9 * 690425803 - 1) = 6298609207 ∧ oddc 19 (9 * 690425803 - 1) = 12) := by
  decide +kernel
private theorem run_h4 : (shortcutStep^[33] 46551249748 = 2880029 ∧ oddc 33 46551249748 = 12) ∧
    (shortcutStep^[33] (9 * 46551249748 - 1) = 320003 ∧ oddc 33 (9 * 46551249748 - 1) = 8) := by
  decide +kernel
private theorem run_h5 : (shortcutStep^[7] 505684 = 11852 ∧ oddc 7 505684 = 1) ∧
    (shortcutStep^[7] (9 * 505684 - 1) = 2880029 ∧ oddc 7 (9 * 505684 - 1) = 4) := by
  decide +kernel

private theorem cheap_h1 (k : ℕ) : Cheap8 (22730068 + 2^22 * 3^2 * k) := by
  have e : 22730068 + 2^22 * 3^2 * k = 22730068 + 37748736 * k := by norm_num
  rw [e]
  refine ⟨Or.inl ⟨by omega, ?_⟩, by omega⟩
  norm_num <;> omega

private theorem cheap_h2 (k : ℕ) : Cheap8 (744818857300 + 2^37 * 3^2 * k) := by
  have e : 744818857300 + 2^37 * 3^2 * k = 744818857300 + 1236950581248 * k := by norm_num
  rw [e]
  refine ⟨Or.inl ⟨by omega, ?_⟩, by omega⟩
  norm_num <;> omega

private theorem cheap_h4 (k : ℕ) : Cheap8 (46551249748 + 2^33 * 3^2 * k) := by
  have e : 46551249748 + 2^33 * 3^2 * k = 46551249748 + 77309411328 * k := by norm_num
  rw [e]
  refine ⟨Or.inl ⟨by omega, ?_⟩, by omega⟩
  norm_num <;> omega

private theorem cheap_h5 (k : ℕ) : Cheap8 (505684 + 2^7 * 3^8 * k) := by
  have e : 505684 + 2^7 * 3^8 * k = 505684 + 839808 * k := by norm_num
  rw [e]
  refine ⟨Or.inl ⟨by omega, ?_⟩, by omega⟩
  norm_num <;> omega

private theorem cheap_h3 (k : ℕ) : Cheap8 (690425803 + 2^19 * 3^7 * k) := by
  have e : 690425803 + 2^19 * 3^7 * k = 690425803 + 1146617856 * k := by norm_num
  rw [e]
  have hnine : ¬ Nine (690425803 + 1146617856 * k) := by
    have hm : (690425803 + 1146617856 * k) % 248832 = 690425803 % 248832 := by omega
    unfold Nine; rw [hm]; decide
  refine ⟨Or.inr (Or.inl ⟨by omega, ?_, by omega, hnine⟩), by omega⟩
  norm_num <;> omega

/-- The leaf `1387 + 2304 k` of row 303 at height 6, closed by five cheap gates. -/
theorem row303_h6_odd {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (1387 + 2304 * k)) :
    P (1387 + 2304 * k) ↔ P (9 * (1387 + 2304 * k) - 1) := by
  let B := 1387 + 2304 * k
  have hB : 0 < B := by dsimp [B]; omega
  have hnc : ¬ Cheap8 B := fun h => h.2 (by dsimp [B]; omega)
  have hfl : 81 * ThreeCompanionSevenRank.K * B ≤ W B := by
    rw [full8 B hnc]
    have := w7_floor B (Or.inr (Or.inl (by dsimp [B]; omega)))
    calc 81 * ThreeCompanionSevenRank.K * B = ThreeCompanionSevenRank.K * (81 * B) := by ring
         _ ≤ ThreeCompanionSevenRank.K * ThreeCompanionSevenRank.W B := Nat.mul_le_mul_left _ this
  have lo : P B ↔ P (1318 + 2187 * k) := by
    have e : B = 1387 + 2^8 * (9 * k) := by dsimp [B]; ring
    have t := affine_run hp 8 1387 (9 * k)
    rw [run_b.1.1, run_b.1.2] at t
    rw [e, t, show (3:ℕ)^5 * (9 * k) = 2187 * k by ring]
  have hi : P (9 * B - 1) ↔ P (11852 + 19683 * k) := by
    have e : 9 * B - 1 = 12482 + 2^8 * (81 * k) := by dsimp [B]; omega
    have t := affine_run hp 8 12482 (81 * k)
    rw [run_b.2.1, run_b.2.2] at t
    rw [e, t, show (3:ℕ)^5 * (81 * k) = 19683 * k by ring]
  have g1 : P (1318 + 2187 * k) ↔ P (8640068 + 14348907 * k) := by
    have t := gate8 hp hB run_h1 le_rfl le_rfl (by decide) (cheap_h1 k)
      (by dsimp [B]; norm_num <;> omega) hfl below
    norm_num at t; exact t
  have g2 : P (8640068 + 14348907 * k) ↔ P (6298609207 + 10460353203 * k) := by
    have t := gate8 hp hB run_h2 le_rfl le_rfl (by decide) (cheap_h2 k)
      (by dsimp [B]; norm_num <;> omega) hfl below
    norm_num at t; exact t
  have g3 : P (320003 + 531441 * k) ↔ P (6298609207 + 10460353203 * k) := by
    have t := gate8 hp hB run_h3 le_rfl le_rfl (by decide) (cheap_h3 k)
      (by dsimp [B]; norm_num <;> omega) hfl below
    norm_num at t; exact t
  have g4 : P (2880029 + 4782969 * k) ↔ P (320003 + 531441 * k) := by
    have t := gate8 hp hB run_h4 le_rfl le_rfl (by decide) (cheap_h4 k)
      (by dsimp [B]; norm_num <;> omega) hfl below
    norm_num at t; exact t
  have g5 : P (11852 + 19683 * k) ↔ P (2880029 + 4782969 * k) := by
    have t := gate8 hp hB run_h5 le_rfl le_rfl (by decide) (cheap_h5 k)
      (by dsimp [B]; norm_num <;> omega) hfl below
    norm_num at t; exact t
  exact lo.trans (g1.trans (g2.trans (g3.symm.trans (g4.symm.trans (g5.symm.trans hi.symm)))))

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2^8 ∣ 56 + 72 * k →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2^7 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ Nine (91 + 144 * i) → i % 16 ≠ 9 →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2^6 ∣ 46 + 162 * h) ∨ (2^7 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224, row303, row314⟩ n positive unit
    apply agreement_of_rank_change hp (W := W)
      (M := 71869259302223530083196969142661951580465444429328974722337687169344196511210912155219621648910086128831289454319632384)
      (by decide) (fun c _ _ => w_cap8 c) (fun b _ _ off => w_fixed8 b off) ?_ positive unit
    intro b _ _ _ bottom below
    -- `Cheap7`-failure transfers the hypothesis down to the companion-seven rank.
    have down : ¬ ThreeCompanionSevenRank.Cheap7 b → TriplingAgreementBelowWith ThreeCompanionSevenRank.W P b :=
      fun nc => prior_below8 (full8 b (fun h => nc h.1)) below
    rcases bottom with row | row | row
    · obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
      by_cases hi8 : 2^8 ∣ 56 + 72 * k
      · have ⟨m, eqn⟩ := hi8
        have hnc : ¬ ThreeCompanionSevenRank.Cheap7 (244 + 288 * k) := by
          rintro (⟨_, lo⟩ | ⟨bad, _, _, _⟩ | ⟨bad, _, _, _⟩)
          · apply lo; simpa only [show (244 + 288 * k) / 288 = k by omega] using hi8
          · omega
          · omega
        exact ThreeDeepDropRank.q224_from8 hp k 8 m le_rfl eqn (prior_below (full _ hnc) (down hnc))
      · exact row224 k hi8 below
    · obtain ⟨i, rfl⟩ : ∃ i, b = 91 + 144 * i := ⟨b / 144, by omega⟩
      by_cases hi7 : 2^7 ∣ 272 + 432 * i
      · have ⟨m, eqn⟩ := hi7
        have hnc : ¬ ThreeCompanionSevenRank.Cheap7 (91 + 144 * i) := by
          rintro (⟨bad, _⟩ | ⟨_, lo, _, _⟩ | ⟨bad, _, _, _⟩)
          · omega
          · apply lo; simpa only [show 3 * (91 + 144 * i) - 1 = 272 + 432 * i by omega] using hi7
          · omega
        exact ThreeDeepShiftRank.q303_from7 hp i 7 m le_rfl eqn (prior_below (full _ hnc) (down hnc))
      · by_cases mark : i % 576 = 76
        · have hnc : ¬ ThreeCompanionSevenRank.Cheap7 (91 + 144 * i) :=
            fun hc => nc_mark i mark (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ hnc) (down hnc)
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_mark i mark)) bd
          have b9 := all_prior_below (full_mark i mark) ba
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u, hu⟩ : ∃ u, i = 76 + 576 * u := ⟨i / 576, by omega⟩
          have hb : 91 + 144 * i = 11035 + 82944 * u := by omega
          rw [hb] at bt ⊢
          exact selected_paid hp u bt
        · by_cases hn : Nine (91 + 144 * i)
          · have hnc : ¬ ThreeCompanionSevenRank.Cheap7 (91 + 144 * i) :=
              fun hc => nc_nine i hn (cheap7_imp_cheap _ hc)
            have bd := prior_below (full _ hnc) (down hnc)
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_nine i hn)) bd
            have b9 := all_prior_below (full_nine i hn) ba
            exact nine_paid hp _ hn b9
          · by_cases leaf : i % 16 = 9
            · obtain ⟨k, hk⟩ : ∃ k, i = 9 + 16 * k := ⟨i / 16, by omega⟩
              have hb : 91 + 144 * i = 1387 + 2304 * k := by omega
              rw [hb] at below ⊢
              exact row303_h6_odd hp k below
            · exact row303 i hi7 mark hn leaf below
    · obtain ⟨h, rfl⟩ : ∃ h, b = 82 + 288 * h := ⟨b / 288, by omega⟩
      by_cases h6 : 2^6 ∣ 46 + 162 * h
      · have ⟨m, eqn⟩ := h6
        have hnc : ¬ ThreeCompanionSevenRank.Cheap7 (82 + 288 * h) := by
          rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, lo, _, _⟩)
          · omega
          · omega
          · apply lo; simpa only [show (82 + 288 * h) / 288 = h by omega] using h6
        exact ThreeDeepShiftRank.q314_from6 hp h 6 m le_rfl eqn (prior_below (full _ hnc) (down hnc))
      · by_cases h7 : 2^7 ∣ 56 + 216 * h
        · obtain ⟨m, eqn⟩ := h7
          have hnc : ¬ ThreeCompanionSevenRank.Cheap7 (82 + 288 * h) := by
            rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, _, lo, _⟩)
            · omega
            · omega
            · apply lo; rw [show (82 + 288 * h) / 288 = h by omega]; exact ⟨m, eqn⟩
          exact ThreeCompanionSevenRank.companion_from7 hp h 7 m le_rfl eqn (down hnc)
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
            have hnc : ¬ ThreeCompanionSevenRank.Cheap7 (82 + 288 * h) :=
              fun hc => nc_seed h g w eqn (cheap7_imp_cheap _ hc)
            have bd := prior_below (full _ hnc) (down hnc)
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_seed h g w eqn)) bd
            have b9 := all_prior_below (full314_of_ns h hns) ba
            have bt := nine_prior_below (nine_full314 h hns) b9
            have bse := original_below (scale314 h) bt
            exact seed_paid hp h g w eqn phase bse
          · exact row314 h (fun bad => bad.elim h6 (fun bad2 => bad2.elim h7 hseed)) below

#print axioms row303_h6_odd
#print axioms residue_agreement_iff_remaining

end CollatzConjecture.ThreeRow303HeightSixOdd

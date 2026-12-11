import Collatz.Community.Ledger.ThreeDeepDropRank

/-! # Dropping Row 314 companion to height `7` at one common rank

Lifting `ThreeDeepShiftRank.W` by `K = 2^108` outside `Cheap7` (which narrows only the row-314
companion cutoff from `2^8` to `2^7`, while keeping `224 < 8`, `303 < 7`, `314 own < 6` unchanged)
preserves every theorem in `ThreeDeepDropRank` via a 3-line `prior_below` and closes:
* **Row 314 companion from height `7`**: `2^7 ∣ 56 + 216 * h` (32 cheap bottom helpers, leaving
  only companion heights `3, 4, 5, 6` open on row 314).

This reaches the exact critical separatrix boundary of the pure bottom-only `M = 1` grade-transport
multi-hop game:
* Row 224: `¬ 2^8 ∣ 56 + 72 * k` (only heights `3, 4, 5, 6, 7` remain);
* Row 303: `¬ 2^7 ∣ 272 + 432 * i` off `11035 mod 82944` and `Nine` (only heights `4, 5, 6` remain);
* Row 314: `¬ 2^6 ∣ 46 + 162 * h`, `¬ 2^7 ∣ 56 + 216 * h`, not seed (only own heights `1..5` and
  companion heights `3..6` remain).
-/

namespace CollatzConjecture.ThreeCompanionSevenRank

open TriplingNineStackedThree ThreeGradeLadder ThreeSourceNormalForms
open ThreeHeightFourNineRank (Nine)
open private not_mark_or_nine_of_mod2 mod288_pos mod288_neg bd_pos bd_neg shared_bottom_ge
  from Collatz.Community.Ledger.ThreeDeepShiftRank
open private full_mark full_nine full314_of_ns nine_full_mark nine_full314 nine_prior_below
  from Collatz.Community.Ledger.ThreeAllRowsDropRank
open private all_prior_below nc_mark nc_nine nc_seed
  from Collatz.Community.Ledger.ThreeDeepDropRank
open private nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank

def K : ℕ := 324518553658426726783156020576256

abbrev Cheap7 (b : ℕ) : Prop :=
  (b % 288 = 244 ∧ ¬ 2^8 ∣ 56 + 72 * (b / 288)) ∨
  (b % 144 = 91 ∧ ¬ 2^7 ∣ 3 * b - 1 ∧ b % 82944 ≠ 11035 ∧ ¬ Nine b) ∨
  (b % 288 = 82 ∧ ¬ 2^6 ∣ 46 + 162 * (b / 288) ∧ ¬ 2^7 ∣ 56 + 216 * (b / 288) ∧ ¬ 2^22 ∣ 3 * b - 278)

def W (b : ℕ) : ℕ :=
  if Cheap7 b then ThreeDeepShiftRank.W b else K * ThreeDeepShiftRank.W b

private theorem cheap7_imp_cheap (b : ℕ) (h : Cheap7 b) : ThreeDeepShiftRank.Cheap b := by
  rcases h with h1 | h2 | ⟨hm, h6, h7, h22⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨hm, h6, fun h8 => h7 ((Nat.pow_dvd_pow 2 (by decide : 7 ≤ 8)).trans h8), h22⟩)

private theorem bound (b : ℕ) : W b ≤ K * ThreeDeepShiftRank.W b := by
  unfold W
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  · exact le_rfl

private theorem full (b : ℕ) (h : ¬ Cheap7 b) : W b = K * ThreeDeepShiftRank.W b :=
  ite_eq_right h

private theorem prior_below {P : ℕ → Prop} {b : ℕ}
    (eqn : W b = K * ThreeDeepShiftRank.W b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeDeepShiftRank.W P b := by
  intro c pc ac lt
  apply below c pc ac
  calc W c ≤ K * ThreeDeepShiftRank.W c := bound c
       _ < K * ThreeDeepShiftRank.W b := Nat.mul_lt_mul_of_pos_left lt (by decide)
       _ = W b := eqn.symm

private theorem w_cap7 (b : ℕ) : W b ≤ 221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 * rank b := by
  calc W b ≤ K * ThreeDeepShiftRank.W b := bound b
       _ ≤ K * (682439420541841132237701410527872058330219765347385344 * rank b) := Nat.mul_le_mul_left _ (ThreeDeepShiftRank.w_cap' b)
       _ = 221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 * rank b := by dsimp [K]; ring

private theorem w_fixed7 (b : ℕ) (off : ¬ Bottom b) : W b = 221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 * rank b := by
  have nc : ¬ Cheap7 b := fun hc => off (ThreeDeepShiftRank.cheap_bottom b (cheap7_imp_cheap b hc))
  rw [full b nc, ThreeDeepShiftRank.w_fixed' b off]
  dsimp [K]
  ring

private theorem w_cheap7_le (c : ℕ) (hc : Cheap7 c) : W c ≤ 2102928824402888884224 * c := by
  have h0 : W c = ThreeDeepShiftRank.W c := ite_eq_left hc
  rw [h0]
  exact ThreeDeepShiftRank.w_cheap_le c (cheap7_imp_cheap c hc)

private theorem w_caller_floor7 (b : ℕ) (hb : Bottom b) (nc : ¬ Cheap7 b) : 81 * K * b ≤ W b := by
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
  have h5 : 81 * b ≤ ThreeDeepShiftRank.W b :=
    (shared_bottom_ge b hb).trans (h1.trans (h2.trans (h3.trans h4)))
  rw [full b nc]
  calc 81 * K * b = K * (81 * b) := by ring
       _ ≤ K * ThreeDeepShiftRank.W b := Nat.mul_le_mul_left _ h5

private theorem cheap7_224_of_mod (c0 A e n d : ℕ)
    (hc0_gt : 20 < c0) (hmod : (c0 + 2^A * 3^e * n) % 288 = 244)
    (hd : d ≤ 10) (hdA : d ≤ A) (hnd : ¬ 2^d ∣ c0 - 20) :
    Cheap7 (c0 + 2^A * 3^e * n) := by
  refine Or.inl ⟨hmod, ?_⟩
  intro h8
  let c := c0 + 2^A * 3^e * n
  have hq : 4 * (56 + 72 * (c / 288)) + 20 = c := by
    have : c % 288 = 244 := hmod; omega
  have hd10 : 2^10 ∣ 4 * (56 + 72 * (c / 288)) := by
    obtain ⟨m, hm⟩ := h8; refine ⟨m, ?_⟩; rw [hm]; ring
  have hd_c : 2^d ∣ c - 20 := by
    have : c - 20 = 4 * (56 + 72 * (c / 288)) := by omega
    rw [this]; exact (Nat.pow_dvd_pow 2 hd).trans hd10
  have hd_t : 2^d ∣ 2^A * 3^e * n :=
    (Nat.pow_dvd_pow 2 hdA).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  apply hnd
  have hsub : c - 20 = (c0 - 20) + 2^A * 3^e * n := by dsimp [c]; omega
  rw [hsub] at hd_c
  exact (Nat.dvd_add_left hd_t).mp hd_c

private theorem cheap7_303_of_mod (c0 A e n d m : ℕ)
    (hc0_pos : 0 < c0) (hmod : (c0 + 2^A * 3^e * n) % 144 = 91)
    (hd : d ≤ 7) (hdA : d ≤ A) (hnd : ¬ 2^d ∣ 3 * c0 - 1)
    (hm : m ≤ 10) (hmA : m ≤ A) (hbad : c0 % 2^m ≠ 795 % 2^m) :
    Cheap7 (c0 + 2^A * 3^e * n) := by
  let c := c0 + 2^A * 3^e * n
  have hlo : ¬ 2^7 ∣ 3 * c - 1 := by
    intro h7
    have hd_c : 2^d ∣ 3 * c - 1 := (Nat.pow_dvd_pow 2 hd).trans h7
    have hd_t : 2^d ∣ 3 * (2^A * 3^e * n) :=
      (Nat.pow_dvd_pow 2 hdA).trans (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    apply hnd
    have hsub : 3 * c - 1 = (3 * c0 - 1) + 3 * (2^A * 3^e * n) := by dsimp [c]; omega
    rw [hsub] at hd_c
    exact (Nat.dvd_add_left hd_t).mp hd_c
  have hc_mod : c % 2^m ≠ 795 % 2^m := by
    have hd_t : 2^m ∣ 2^A * 3^e * n :=
      (Nat.pow_dvd_pow 2 hmA).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨q, hq⟩ := hd_t
    have : c % 2^m = c0 % 2^m := by
      dsimp [c]; rw [hq, Nat.add_mul_mod_self_left]
    rw [this]; exact hbad
  obtain ⟨hm1, hm2⟩ := not_mark_or_nine_of_mod2 c m hm hc_mod
  exact Or.inr (Or.inl ⟨hmod, hlo, hm1, hm2⟩)

private theorem cheap7_314_of_mod (c0 A e n d1 d2 d3 : ℕ)
    (hc0_gt : 92 < c0) (hmod : (c0 + 2^A * 3^e * n) % 288 = 82)
    (hd1 : d1 ≤ 10) (hd1A : d1 ≤ A) (hnd1 : ¬ 2^d1 ∣ 9 * c0 - 2)
    (hd2 : d2 ≤ 9) (hd2A : d2 ≤ A) (hnd2 : ¬ 2^d2 ∣ 3 * c0 - 22)
    (hd3 : d3 ≤ 22) (hd3A : d3 ≤ A) (hnd3 : ¬ 2^d3 ∣ 3 * c0 - 278) :
    Cheap7 (c0 + 2^A * 3^e * n) := by
  let c := c0 + 2^A * 3^e * n
  refine Or.inr (Or.inr ⟨hmod, ?_, ?_, ?_⟩)
  · intro h6
    have hq : 16 * (46 + 162 * (c / 288)) + 2 = 9 * c := by
      have : c % 288 = 82 := hmod; omega
    have h10 : 2^10 ∣ 16 * (46 + 162 * (c / 288)) := by
      obtain ⟨m, hm⟩ := h6; refine ⟨m, ?_⟩; rw [hm]; ring
    have hd_c : 2^d1 ∣ 9 * c - 2 := by
      have : 9 * c - 2 = 16 * (46 + 162 * (c / 288)) := by omega
      rw [this]; exact (Nat.pow_dvd_pow 2 hd1).trans h10
    have hd_t : 2^d1 ∣ 9 * (2^A * 3^e * n) :=
      (Nat.pow_dvd_pow 2 hd1A).trans (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    apply hnd1
    have hsub : 9 * c - 2 = (9 * c0 - 2) + 9 * (2^A * 3^e * n) := by dsimp [c]; omega
    rw [hsub] at hd_c
    exact (Nat.dvd_add_left hd_t).mp hd_c
  · intro h7
    have hq : 4 * (56 + 216 * (c / 288)) + 22 = 3 * c := by
      have : c % 288 = 82 := hmod; omega
    have h9 : 2^9 ∣ 4 * (56 + 216 * (c / 288)) := by
      obtain ⟨m, hm⟩ := h7; refine ⟨m, ?_⟩; rw [hm]; ring
    have hd_c : 2^d2 ∣ 3 * c - 22 := by
      have : 3 * c - 22 = 4 * (56 + 216 * (c / 288)) := by omega
      rw [this]; exact (Nat.pow_dvd_pow 2 hd2).trans h9
    have hd_t : 2^d2 ∣ 3 * (2^A * 3^e * n) :=
      (Nat.pow_dvd_pow 2 hd2A).trans (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    apply hnd2
    have hsub : 3 * c - 22 = (3 * c0 - 22) + 3 * (2^A * 3^e * n) := by dsimp [c]; omega
    rw [hsub] at hd_c
    exact (Nat.dvd_add_left hd_t).mp hd_c
  · intro h22
    have hd_c : 2^d3 ∣ 3 * c - 278 := (Nat.pow_dvd_pow 2 hd3).trans h22
    have hd_t : 2^d3 ∣ 3 * (2^A * 3^e * n) :=
      (Nat.pow_dvd_pow 2 hd3A).trans (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    apply hnd3
    have hsub : 3 * c - 278 = (3 * c0 - 278) + 3 * (2^A * 3^e * n) := by dsimp [c]; omega
    rw [hsub] at hd_c
    exact (Nat.dvd_add_left hd_t).mp hd_c

private theorem gate_apply7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B c0 A e n s1 o1 M1 s2 o2 M2 : ℕ}
    (hB : 0 < B)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hs1 : s1 ≤ A) (hs2 : s2 ≤ A) (hc0 : 0 < c0)
    (hcheap : Cheap7 (c0 + 2^A * 3^e * n))
    (hbd : c0 + 2^A * 3^e * n ≤ 2^34 * B)
    (hfl : 81 * K * B ≤ W B) (below : TriplingAgreementBelowWith W P B) :
    P (M1 + 2^(A - s1) * 3^(e + o1) * n) ↔
    P (M2 + 2^(A - s2) * 3^(e + 2 + o2) * n) := by
  let c := c0 + 2^A * 3^e * n
  have hconst : 2102928824402888884224 * 2^34 < 81 * K := by decide
  have hlt : W c < W B := by
    calc W c ≤ 2102928824402888884224 * c := w_cheap7_le c hcheap
         _ ≤ 2102928824402888884224 * (2^34 * B) := Nat.mul_le_mul_left _ hbd
         _ = (2102928824402888884224 * 2^34) * B := by ring
         _ < (81 * K) * B := Nat.mul_lt_mul_of_pos_right hconst hB
         _ = 81 * K * B := by ring
         _ ≤ W B := hfl
  have hq : P c ↔ P (9 * c - 1) :=
    below c (by dsimp [c]; omega) (ThreeDeepShiftRank.cheap_mod9 c (cheap7_imp_cheap c hcheap)) hlt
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

private theorem g224_pos {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n r : ℕ} (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B) (hm : (2^u * n) % 9 = r)
    (hfl : 81 * K * B ≤ W B) (below : TriplingAgreementBelowWith W P B)
    (c0 rsh e d s1 o1 M1 s2 o2 M2 : ℕ)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hc : 20 < c0 ∧ d ≤ 10 ∧ ¬ 2^d ∣ c0 - 20 ∧ c0 + 8 * 2^rsh * 3^e ≤ 2^34 ∧
          c0 % 32 = 20 ∧ (c0 + 2^rsh * 3^e * r) % 9 = 1)
    (hu : max 5 (max d (max s1 s2)) ≤ u + rsh) :
    P (M1 + 2^(u + rsh - s1) * 3^(e + o1) * n) ↔
    P (M2 + 2^(u + rsh - s2) * 3^(e + 2 + o2) * n) := by
  have ⟨h32, h9⟩ := mod288_pos (rsh := rsh) (e := e) (by omega) hm
  have hmod : (c0 + 2^(u + rsh) * 3^e * n) % 288 = 244 := by
    have h9' : (c0 + 2^(u + rsh) * 3^e * n) % 9 = 1 := by
      rw [Nat.add_mod, h9, ← Nat.add_mod]; exact hc.2.2.2.2.2
    have h32' : (c0 + 2^(u + rsh) * 3^e * n) % 32 = 20 := by
      rw [Nat.add_mod, h32]; omega
    omega
  exact gate_apply7 hp hB hrun (by omega) (by omega) (by omega)
    (cheap7_224_of_mod c0 (u + rsh) e n d hc.1 hmod hc.2.1 (by omega) hc.2.2.1)
    (bd_pos hB hBn hc.2.2.2.1) hfl below

private theorem g224_neg {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n r : ℕ} (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B) (hm : (2^u * n) % 9 = r)
    (hfl : 81 * K * B ≤ W B) (below : TriplingAgreementBelowWith W P B)
    (c0 rsh e d s1 o1 M1 s2 o2 M2 : ℕ)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hc : 20 < c0 ∧ d ≤ 10 ∧ ¬ 2^d ∣ c0 - 20 ∧ c0 + 8 * 3^e ≤ 2^34 ∧
          c0 % 32 = 20 ∧ (c0 + 5^rsh * 3^e * r) % 9 = 1)
    (hu : rsh ≤ u ∧ max 5 (max d (max s1 s2)) ≤ u - rsh) :
    P (M1 + 2^(u - rsh - s1) * 3^(e + o1) * n) ↔
    P (M2 + 2^(u - rsh - s2) * 3^(e + 2 + o2) * n) := by
  have ⟨h32, h9⟩ := mod288_neg (d := rsh) (e := e) (by omega) hu.1 hm
  have hmod : (c0 + 2^(u - rsh) * 3^e * n) % 288 = 244 := by
    have h9' : (c0 + 2^(u - rsh) * 3^e * n) % 9 = 1 := by
      rw [Nat.add_mod, h9, ← Nat.add_mod]; exact hc.2.2.2.2.2
    have h32' : (c0 + 2^(u - rsh) * 3^e * n) % 32 = 20 := by
      rw [Nat.add_mod, h32]; omega
    omega
  exact gate_apply7 hp hB hrun (by omega) (by omega) (by omega)
    (cheap7_224_of_mod c0 (u - rsh) e n d hc.1 hmod hc.2.1 (by omega) hc.2.2.1)
    (bd_neg hB hBn hc.2.2.2.1) hfl below

private theorem g303_pos {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n r : ℕ} (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B) (hm : (2^u * n) % 9 = r)
    (hfl : 81 * K * B ≤ W B) (below : TriplingAgreementBelowWith W P B)
    (c0 rsh e d m s1 o1 M1 s2 o2 M2 : ℕ)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hc : 0 < c0 ∧ d ≤ 7 ∧ ¬ 2^d ∣ 3 * c0 - 1 ∧ m ≤ 10 ∧ c0 % 2^m ≠ 795 % 2^m ∧
          c0 + 8 * 2^rsh * 3^e ≤ 2^34 ∧ c0 % 16 = 11 ∧ (c0 + 2^rsh * 3^e * r) % 9 = 1)
    (hu : max 5 (max d (max m (max s1 s2))) ≤ u + rsh) :
    P (M1 + 2^(u + rsh - s1) * 3^(e + o1) * n) ↔
    P (M2 + 2^(u + rsh - s2) * 3^(e + 2 + o2) * n) := by
  have ⟨h32, h9⟩ := mod288_pos (rsh := rsh) (e := e) (by omega) hm
  have hmod : (c0 + 2^(u + rsh) * 3^e * n) % 144 = 91 := by
    have h9' : (c0 + 2^(u + rsh) * 3^e * n) % 9 = 1 := by
      rw [Nat.add_mod, h9, ← Nat.add_mod]; exact hc.2.2.2.2.2.2.2
    have h16' : (c0 + 2^(u + rsh) * 3^e * n) % 16 = 11 := by
      have : (2^(u + rsh) * 3^e * n) % 16 = 0 := by omega
      rw [Nat.add_mod, this]; omega
    omega
  exact gate_apply7 hp hB hrun (by omega) (by omega) hc.1
    (cheap7_303_of_mod c0 (u + rsh) e n d m hc.1 hmod hc.2.1 (by omega) hc.2.2.1 hc.2.2.2.1 (by omega) hc.2.2.2.2.1)
    (bd_pos hB hBn hc.2.2.2.2.2.1) hfl below

private theorem g303_neg {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n r : ℕ} (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B) (hm : (2^u * n) % 9 = r)
    (hfl : 81 * K * B ≤ W B) (below : TriplingAgreementBelowWith W P B)
    (c0 rsh e d m s1 o1 M1 s2 o2 M2 : ℕ)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hc : 0 < c0 ∧ d ≤ 7 ∧ ¬ 2^d ∣ 3 * c0 - 1 ∧ m ≤ 10 ∧ c0 % 2^m ≠ 795 % 2^m ∧
          c0 + 8 * 3^e ≤ 2^34 ∧ c0 % 16 = 11 ∧ (c0 + 5^rsh * 3^e * r) % 9 = 1)
    (hu : rsh ≤ u ∧ max 5 (max d (max m (max s1 s2))) ≤ u - rsh) :
    P (M1 + 2^(u - rsh - s1) * 3^(e + o1) * n) ↔
    P (M2 + 2^(u - rsh - s2) * 3^(e + 2 + o2) * n) := by
  have ⟨h32, h9⟩ := mod288_neg (d := rsh) (e := e) (by omega) hu.1 hm
  have hmod : (c0 + 2^(u - rsh) * 3^e * n) % 144 = 91 := by
    have h9' : (c0 + 2^(u - rsh) * 3^e * n) % 9 = 1 := by
      rw [Nat.add_mod, h9, ← Nat.add_mod]; exact hc.2.2.2.2.2.2.2
    have h16' : (c0 + 2^(u - rsh) * 3^e * n) % 16 = 11 := by
      have : (2^(u - rsh) * 3^e * n) % 16 = 0 := by omega
      rw [Nat.add_mod, this]; omega
    omega
  exact gate_apply7 hp hB hrun (by omega) (by omega) hc.1
    (cheap7_303_of_mod c0 (u - rsh) e n d m hc.1 hmod hc.2.1 (by omega) hc.2.2.1 hc.2.2.2.1 (by omega) hc.2.2.2.2.1)
    (bd_neg hB hBn hc.2.2.2.2.2.1) hfl below

private theorem g314_pos {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n r : ℕ} (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B) (hm : (2^u * n) % 9 = r)
    (hfl : 81 * K * B ≤ W B) (below : TriplingAgreementBelowWith W P B)
    (c0 rsh e d1 d2 d3 s1 o1 M1 s2 o2 M2 : ℕ)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hc : 92 < c0 ∧ d1 ≤ 10 ∧ ¬ 2^d1 ∣ 9 * c0 - 2 ∧ d2 ≤ 9 ∧ ¬ 2^d2 ∣ 3 * c0 - 22 ∧
          d3 ≤ 22 ∧ ¬ 2^d3 ∣ 3 * c0 - 278 ∧ c0 + 8 * 2^rsh * 3^e ≤ 2^34 ∧
          c0 % 32 = 18 ∧ (c0 + 2^rsh * 3^e * r) % 9 = 1)
    (hu : max 5 (max d1 (max d2 (max d3 (max s1 s2)))) ≤ u + rsh) :
    P (M1 + 2^(u + rsh - s1) * 3^(e + o1) * n) ↔
    P (M2 + 2^(u + rsh - s2) * 3^(e + 2 + o2) * n) := by
  have ⟨h32, h9⟩ := mod288_pos (rsh := rsh) (e := e) (by omega) hm
  have hmod : (c0 + 2^(u + rsh) * 3^e * n) % 288 = 82 := by
    have h9' : (c0 + 2^(u + rsh) * 3^e * n) % 9 = 1 := by
      rw [Nat.add_mod, h9, ← Nat.add_mod]; exact hc.2.2.2.2.2.2.2.2.2
    have h32' : (c0 + 2^(u + rsh) * 3^e * n) % 32 = 18 := by
      rw [Nat.add_mod, h32]; omega
    omega
  exact gate_apply7 hp hB hrun (by omega) (by omega) (by omega)
    (cheap7_314_of_mod c0 (u + rsh) e n d1 d2 d3 hc.1 hmod hc.2.1 (by omega) hc.2.2.1 hc.2.2.2.1 (by omega) hc.2.2.2.2.1 hc.2.2.2.2.2.1 (by omega) hc.2.2.2.2.2.2.1)
    (bd_pos hB hBn hc.2.2.2.2.2.2.2.1) hfl below

private theorem g314_neg {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n r : ℕ} (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B) (hm : (2^u * n) % 9 = r)
    (hfl : 81 * K * B ≤ W B) (below : TriplingAgreementBelowWith W P B)
    (c0 rsh e d1 d2 d3 s1 o1 M1 s2 o2 M2 : ℕ)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hc : 92 < c0 ∧ d1 ≤ 10 ∧ ¬ 2^d1 ∣ 9 * c0 - 2 ∧ d2 ≤ 9 ∧ ¬ 2^d2 ∣ 3 * c0 - 22 ∧
          d3 ≤ 22 ∧ ¬ 2^d3 ∣ 3 * c0 - 278 ∧ c0 + 8 * 3^e ≤ 2^34 ∧
          c0 % 32 = 18 ∧ (c0 + 5^rsh * 3^e * r) % 9 = 1)
    (hu : rsh ≤ u ∧ max 5 (max d1 (max d2 (max d3 (max s1 s2)))) ≤ u - rsh) :
    P (M1 + 2^(u - rsh - s1) * 3^(e + o1) * n) ↔
    P (M2 + 2^(u - rsh - s2) * 3^(e + 2 + o2) * n) := by
  have ⟨h32, h9⟩ := mod288_neg (d := rsh) (e := e) (by omega) hu.1 hm
  have hmod : (c0 + 2^(u - rsh) * 3^e * n) % 288 = 82 := by
    have h9' : (c0 + 2^(u - rsh) * 3^e * n) % 9 = 1 := by
      rw [Nat.add_mod, h9, ← Nat.add_mod]; exact hc.2.2.2.2.2.2.2.2.2
    have h32' : (c0 + 2^(u - rsh) * 3^e * n) % 32 = 18 := by
      rw [Nat.add_mod, h32]; omega
    omega
  exact gate_apply7 hp hB hrun (by omega) (by omega) (by omega)
    (cheap7_314_of_mod c0 (u - rsh) e n d1 d2 d3 hc.1 hmod hc.2.1 (by omega) hc.2.2.1 hc.2.2.2.1 (by omega) hc.2.2.2.2.1 hc.2.2.2.2.2.1 (by omega) hc.2.2.2.2.2.2.1)
    (bd_neg hB hBn hc.2.2.2.2.2.2.2.1) hfl below

private theorem run65_t : shortcutStep^[9] 65 = 11 ∧ oddc 9 65 = 4 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem companion_from7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h j n : ℕ) (hj : 7 ≤ j) (heq : 56 + 216 * h = 2^j * n)
    (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  let B := 82 + 288 * h
  have hB : 0 < B := by dsimp [B]; omega
  have h7 : 2^7 ∣ 56 + 216 * h :=
    (Nat.pow_dvd_pow 2 hj).trans (heq ▸ dvd_mul_right _ _)
  have hnc : ¬ Cheap7 B := by
    rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, _, lo, _⟩)
    · dsimp [B] at bad; omega
    · dsimp [B] at bad; omega
    · apply lo; simpa only [show B / 288 = h by dsimp [B]; omega] using h7
  have hfl : 81 * K * B ≤ W B := w_caller_floor7 B (Or.inr (Or.inr (by dsimp [B]; omega))) hnc
  have hBn : 2^j * n ≤ 8 * B := by rw [← heq]; dsimp [B]; omega
  have hm : (2^j * n) % 9 = 2 := by rw [← heq]; omega
  have hlo : P (82 + 288 * h) ↔ P (1 + 2^(j - 2) * n) :=
    ThreeAlignedDefect.lo314 hp h j n (by omega) heq
  have hup : P (9 * (82 + 288 * h) - 1) ↔ P (11 + 2^(j - 7) * 3^5 * n) := by
    have e1 : 9 * (82 + 288 * h) - 1 = 65 + 2^9 * (2^(j - 7) * 3 * n) := by
      have hp1 : 2^9 * 2^(j - 7) = 4 * 2^j := by
        rw [← pow_add, show 9 + (j - 7) = 2 + j by omega, pow_add]; ring
      have hmul : 2^9 * (2^(j - 7) * 3 * n) = 12 * (2^j * n) := by
        calc 2^9 * (2^(j - 7) * 3 * n)
            = (2^9 * 2^(j - 7)) * (3 * n) := by ring
          _ = (4 * 2^j) * (3 * n) := by rw [hp1]
          _ = 12 * (2^j * n) := by ring
      rw [hmul, ← heq]; omega
    have e2 : 11 + 3^4 * (2^(j - 7) * 3 * n) = 11 + 2^(j - 7) * 3^5 * n := by ring
    rw [e1, affine_run hp 9, run65_t.1, run65_t.2, e2]
  have hchain : P (1 + 2^(j - 2) * n) ↔ P (11 + 2^(j - 7) * 3^5 * n) := by
    have h0 : P (1 + 2^(j - 2) * n) ↔ P (1 + 2^(j - 6) * 3^2 * n) := by
      have t := grade_transport hp 2 (j - 6) n
      rw [show j - 6 + 2 * 2 = j - 2 by omega] at t; exact t.symm
    have h1 : P (1 + 2^(j - 6) * 3^2 * n) ↔ P (1025 + 2^(j - 7) * 3^9 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 852 7 0 7 13 2 1 14 7 1025 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 7) - 13 = j - 6 by omega, show (j + 7) - 14 = j - 7 by omega] at t
      exact t
    have h2 : P (1025 + 2^(j - 7) * 3^9 * n) ↔ P (82970 + 2^(j - 7) * 3^13 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 436532 16 0 6 23 9 1025 23 11 82970 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 23 = j - 7 by omega] at t
      exact t
    have h3 : P (82970 + 2^(j - 7) * 3^13 * n) ↔ P (248903 + 2^(j - 7) * 3^14 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 654802 15 1 6 6 6 22 12 82970 22 11 248903 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 15) - 22 = j - 7 by omega] at t
      exact t
    have h4 : P (248903 + 2^(j - 7) * 3^14 * n) ↔ P (3077 + 2^(j - 7) * 3^10 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 51796 5 5 7 12 5 3077 12 7 248903 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 5) - 12 = j - 7 by omega] at t
      exact t.symm
    have h5 : P (3077 + 2^(j - 7) * 3^10 * n) ↔ P (27560 + 2^(j - 7) * 3^12 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 27188 12 0 6 19 10 3077 19 10 27560 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 12) - 19 = j - 7 by omega] at t
      exact t
    have h6 : P (27560 + 2^(j - 7) * 3^12 * n) ↔ P (341 + 2^(j - 7) * 3^8 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 275284 9 4 7 16 4 341 16 6 27560 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 9) - 16 = j - 7 by omega] at t
      exact t.symm
    have h7 : P (341 + 2^(j - 7) * 3^8 * n) ↔ P (743033 + 2^(j - 7) * 3^15 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 1099540 11 4 9 18 4 341 18 9 743033 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 11) - 18 = j - 7 by omega] at t
      exact t
    have h8 : P (743033 + 2^(j - 7) * 3^15 * n) ↔ P (38 + 2^(j - 7) * 3^6 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 108596 14 0 6 21 6 38 21 13 743033 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 14) - 21 = j - 7 by omega] at t
      exact t.symm
    have h9 : P (38 + 2^(j - 7) * 3^6 * n) ↔ P (337 + 2^(j - 7) * 3^8 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 946 4 2 7 9 10 11 4 38 11 4 337 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 4) - 11 = j - 7 by omega] at t
      exact t
    have h10 : P (337 + 2^(j - 7) * 3^8 * n) ↔ P (335 + 2^(j - 7) * 3^8 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 235 2 2 7 9 9 6 337 9 4 335 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 2) - 9 = j - 7 by omega] at t
      exact t
    have h11 : P (335 + 2^(j - 7) * 3^8 * n) ↔ P (3010 + 2^(j - 7) * 3^10 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 40075 11 1 6 10 18 9 3010 18 5 335 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 11) - 18 = j - 7 by omega] at t
      exact t.symm
    have h12 : P (3010 + 2^(j - 7) * 3^10 * n) ↔ P (27062 + 2^(j - 7) * 3^12 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 6674 10 0 6 6 6 17 10 3010 17 10 27062 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 10) - 17 = j - 7 by omega] at t
      exact t
    have h13 : P (27062 + 2^(j - 7) * 3^12 * n) ↔ P (81181 + 2^(j - 7) * 3^13 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 33787 6 4 5 10 13 8 27062 13 7 81181 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 6) - 13 = j - 7 by omega] at t
      exact t
    have h14 : P (81181 + 2^(j - 7) * 3^13 * n) ↔ P (3007 + 2^(j - 7) * 3^10 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 1708532 18 0 6 25 10 3007 25 11 81181 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 18) - 25 = j - 7 by omega] at t
      exact t.symm
    have h15 : P (3007 + 2^(j - 7) * 3^10 * n) ↔ P (730579 + 2^(j - 7) * 3^15 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 360370 11 3 7 9 10 18 7 3007 18 10 730579 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 11) - 18 = j - 7 by omega] at t
      exact t
    have h16 : P (730579 + 2^(j - 7) * 3^15 * n) ↔ P (81175 + 2^(j - 7) * 3^13 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 90091 9 3 7 10 16 12 730579 16 8 81175 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 9) - 16 = j - 7 by omega] at t
      exact t
    have h17 : P (81175 + 2^(j - 7) * 3^13 * n) ↔ P (27058 + 2^(j - 7) * 3^12 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 1281298 16 1 6 6 6 23 11 27058 23 10 81175 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 23 = j - 7 by omega] at t
      exact t.symm
    have h18 : P (27058 + 2^(j - 7) * 3^12 * n) ↔ P (13 + 2^(j - 7) * 3^5 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 20020 10 1 6 17 4 13 17 9 27058 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 10) - 17 = j - 7 by omega] at t
      exact t.symm
    have h19 : P (13 + 2^(j - 7) * 3^5 * n) ↔ P (8747 + 2^(j - 7) * 3^11 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 404 6 0 8 13 5 13 13 9 8747 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 6) - 13 = j - 7 by omega] at t
      exact t
    have h20 : P (8747 + 2^(j - 7) * 3^11 * n) ↔ P (26237 + 2^(j - 7) * 3^12 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 1242418 16 1 7 8 8 23 10 8747 23 9 26237 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 23 = j - 7 by omega] at t
      exact t
    have h21 : P (26237 + 2^(j - 7) * 3^12 * n) ↔ P (26243 + 2^(j - 7) * 3^12 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 786196 9 5 9 16 7 26243 16 5 26237 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 9) - 16 = j - 7 by omega] at t
      exact t.symm
    have h22 : P (26243 + 2^(j - 7) * 3^12 * n) ↔ P (236186 + 2^(j - 7) * 3^14 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 1864027 15 2 5 10 22 12 236186 22 8 26243 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 15) - 22 = j - 7 by omega] at t
      exact t.symm
    have h23 : P (236186 + 2^(j - 7) * 3^14 * n) ↔ P (4 + 2^(j - 7) * 3^4 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 21844 7 3 7 14 1 4 14 9 236186 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 7) - 14 = j - 7 by omega] at t
      exact t.symm
    have h24 : P (4 + 2^(j - 7) * 3^4 * n) ↔ P (866 + 2^(j - 7) * 3^9 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 180 5 0 6 12 4 4 12 7 866 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 5) - 12 = j - 7 by omega] at t
      exact t
    have h25 : P (866 + 2^(j - 7) * 3^9 * n) ↔ P (23318 + 2^(j - 7) * 3^12 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 4852 5 3 6 12 6 866 12 7 23318 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 5) - 12 = j - 7 by omega] at t
      exact t
    have h26 : P (23318 + 2^(j - 7) * 3^12 * n) ↔ P (7775 + 2^(j - 7) * 3^11 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 21835 4 5 6 10 11 6 7775 11 5 23318 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 4) - 11 = j - 7 by omega] at t
      exact t.symm
    have h27 : P (7775 + 2^(j - 7) * 3^11 * n) ↔ P (69925 + 2^(j - 7) * 3^13 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 22994 12 0 6 6 6 19 11 7775 19 11 69925 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 12) - 19 = j - 7 by omega] at t
      exact t
    have h28 : P (69925 + 2^(j - 7) * 3^13 * n) ↔ P (7771 + 2^(j - 7) * 3^11 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 103474 11 2 7 8 8 18 9 7771 18 9 69925 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 11) - 18 = j - 7 by omega] at t
      exact t.symm
    have h29 : P (7771 + 2^(j - 7) * 3^11 * n) ↔ P (2591 + 2^(j - 7) * 3^10 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 25867 9 2 6 10 16 9 7771 16 6 2591 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 9) - 16 = j - 7 by omega] at t
      exact t
    have h30 : P (2591 + 2^(j - 7) * 3^10 * n) ↔ P (69878 + 2^(j - 7) * 3^13 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 232660 9 4 7 16 6 2591 16 7 69878 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 9) - 16 = j - 7 by omega] at t
      exact t
    have h31 : P (69878 + 2^(j - 7) * 3^13 * n) ↔ P (69893 + 2^(j - 7) * 3^13 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 183828 15 0 10 22 13 69893 22 11 69878 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 15) - 22 = j - 7 by omega] at t
      exact t.symm
    have h32 : P (69893 + 2^(j - 7) * 3^13 * n) ↔ P (11 + 2^(j - 7) * 3^5 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 735444 17 0 7 24 5 11 24 11 69893 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 17) - 24 = j - 7 by omega] at t
      exact t.symm
    exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24.trans (h25.trans (h26.trans (h27.trans (h28.trans (h29.trans (h30.trans (h31.trans (h32))))))))))))))))))))))))))))))))
  exact (hlo.trans hchain).trans hup.symm

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2^8 ∣ 56 + 72 * k →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2^7 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ Nine (91 + 144 * i) →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2^6 ∣ 46 + 162 * h) ∨ (2^7 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224, row303, row314⟩ n positive unit
    apply agreement_of_rank_change hp (W := W) (M := 221464253713733114084818657377881155357234379651943905422706614710235088513393768792064) (by decide)
      (fun c _ _ => w_cap7 c) (fun b _ _ off => w_fixed7 b off) ?_ positive unit
    intro b _ _ _ bottom below
    rcases bottom with row | row | row
    · obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
      by_cases hi8 : 2^8 ∣ 56 + 72 * k
      · have ⟨m, eqn⟩ := hi8
        have hnc : ¬ Cheap7 (244 + 288 * k) := by
          rintro (⟨_, lo⟩ | ⟨bad, _, _, _⟩ | ⟨bad, _, _, _⟩)
          · apply lo; simpa only [show (244 + 288 * k) / 288 = k by omega] using hi8
          · omega
          · omega
        exact ThreeDeepDropRank.q224_from8 hp k 8 m le_rfl eqn (prior_below (full _ hnc) below)
      · exact row224 k hi8 below
    · obtain ⟨i, rfl⟩ : ∃ i, b = 91 + 144 * i := ⟨b / 144, by omega⟩
      by_cases hi7 : 2^7 ∣ 272 + 432 * i
      · have ⟨m, eqn⟩ := hi7
        have hnc : ¬ Cheap7 (91 + 144 * i) := by
          rintro (⟨bad, _⟩ | ⟨_, lo, _, _⟩ | ⟨bad, _, _, _⟩)
          · omega
          · apply lo; simpa only [show 3 * (91 + 144 * i) - 1 = 272 + 432 * i by omega] using hi7
          · omega
        exact ThreeDeepShiftRank.q303_from7 hp i 7 m le_rfl eqn (prior_below (full _ hnc) below)
      · by_cases mark : i % 576 = 76
        · have bd := prior_below (full _ (fun hc => nc_mark i mark (cheap7_imp_cheap _ hc))) below
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_mark i mark)) bd
          have b9 := all_prior_below (full_mark i mark) ba
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u, hu⟩ : ∃ u, i = 76 + 576 * u := ⟨i / 576, by omega⟩
          have hb : 91 + 144 * i = 11035 + 82944 * u := by omega
          rw [hb] at bt ⊢
          exact selected_paid hp u bt
        · by_cases hn : Nine (91 + 144 * i)
          · have bd := prior_below (full _ (fun hc => nc_nine i hn (cheap7_imp_cheap _ hc))) below
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_nine i hn)) bd
            have b9 := all_prior_below (full_nine i hn) ba
            exact nine_paid hp _ hn b9
          · exact row303 i hi7 mark hn below
    · obtain ⟨h, rfl⟩ : ∃ h, b = 82 + 288 * h := ⟨b / 288, by omega⟩
      by_cases h6 : 2^6 ∣ 46 + 162 * h
      · have ⟨m, eqn⟩ := h6
        have hnc : ¬ Cheap7 (82 + 288 * h) := by
          rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, lo, _, _⟩)
          · omega
          · omega
          · apply lo; simpa only [show (82 + 288 * h) / 288 = h by omega] using h6
        exact ThreeDeepShiftRank.q314_from6 hp h 6 m le_rfl eqn (prior_below (full _ hnc) below)
      · by_cases h7 : 2^7 ∣ 56 + 216 * h
        · obtain ⟨m, eqn⟩ := h7
          exact companion_from7 hp h 7 m le_rfl eqn below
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
            have bd := prior_below (full _ (fun hc => nc_seed h g w eqn (cheap7_imp_cheap _ hc))) below
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_seed h g w eqn)) bd
            have b9 := all_prior_below (full314_of_ns h hns) ba
            have bt := nine_prior_below (nine_full314 h hns) b9
            have bse := original_below (scale314 h) bt
            exact seed_paid hp h g w eqn phase bse
          · exact row314 h (fun bad => bad.elim h6 (fun bad2 => bad2.elim h7 hseed)) below

#print axioms W
#print axioms companion_from7
#print axioms residue_agreement_iff_remaining

end CollatzConjecture.ThreeCompanionSevenRank

import Collatz.Community.Ledger.ThreeAllRowsDropRank

/-! # Dropping Row 303 to height `7` and Row 314 own height to `6` via universal mod-9 shifts

Lifting `ThreeAllRowsDropRank.W` by `K = 2^108` outside the remaining low-height bottom classes
(row 224 `< 8`, row 303 `< 7` off `11035 mod 82944` and `Nine`, and row 314 `< 6` own / `< 8`
companion / `¬ 2^22 ∣ 3*b - 278`) preserves every prior paid family via `prior_below` and unlocks
all three low bottom rows (including `63/64` of row 303 avoiding `795 mod 1024`, and all low
row 314) as cheap helpers.

Four universal `+1` shift lemmas (`shift_r1_from6`, `shift_r2_from7`, `shift_r4_from8`,
`shift_r8_from9`) then close:
* **Row 303 from height `7`**: `2^7 ∣ 272 + 432 * i` (5 more whole heights `7..11`, leaving
  only heights `4, 5, 6` open on row 303);
* **Row 314 own from height `6`**: `2^6 ∣ 46 + 162 * h` (5 more whole heights `6..10`, leaving
  only own heights `1..5` open on row 314).

Companion `ThreeDeepDropRank` reuses the exact same rank `W` and generic gate lemmas to also drop
row 224 to `< 8` and row 314 companion to `< 8`.
-/

namespace CollatzConjecture.ThreeDeepShiftRank

open TriplingNineStackedThree ThreeGradeLadder ThreeSourceNormalForms
open ThreeHeightFourNineRank (Nine)
open private w_cap w_fixed from Collatz.Community.Ledger.ThreeAllRowsDropRank
open private bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree

def K : ℕ := 324518553658426726783156020576256

abbrev Cheap (b : ℕ) : Prop :=
  (b % 288 = 244 ∧ ¬ 2^8 ∣ 56 + 72 * (b / 288)) ∨
  (b % 144 = 91 ∧ ¬ 2^7 ∣ 3 * b - 1 ∧ b % 82944 ≠ 11035 ∧ ¬ Nine b) ∨
  (b % 288 = 82 ∧ ¬ 2^6 ∣ 46 + 162 * (b / 288) ∧ ¬ 2^8 ∣ 56 + 216 * (b / 288) ∧ ¬ 2^22 ∣ 3 * b - 278)

def W (b : ℕ) : ℕ :=
  if Cheap b then ThreeAllRowsDropRank.W b else K * ThreeAllRowsDropRank.W b

theorem bound (b : ℕ) : W b ≤ K * ThreeAllRowsDropRank.W b := by
  unfold W
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  · exact le_rfl

theorem full (b : ℕ) (h : ¬ Cheap b) : W b = K * ThreeAllRowsDropRank.W b :=
  ite_eq_right h

theorem prior_below {P : ℕ → Prop} {b : ℕ}
    (eqn : W b = K * ThreeAllRowsDropRank.W b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeAllRowsDropRank.W P b := by
  intro c pc ac lt
  apply below c pc ac
  calc W c ≤ K * ThreeAllRowsDropRank.W c := bound c
       _ < K * ThreeAllRowsDropRank.W b := Nat.mul_lt_mul_of_pos_left lt (by decide)
       _ = W b := eqn.symm

theorem w_cap' (b : ℕ) : W b ≤ 682439420541841132237701410527872058330219765347385344 * rank b := by
  calc W b ≤ K * ThreeAllRowsDropRank.W b := bound b
       _ ≤ K * (2102928824402888884224 * rank b) := Nat.mul_le_mul_left _ (w_cap b)
       _ = 682439420541841132237701410527872058330219765347385344 * rank b := by dsimp [K]; ring

theorem w_fixed' (b : ℕ) (off : ¬ Bottom b) : W b = 682439420541841132237701410527872058330219765347385344 * rank b := by
  have nc : ¬ Cheap b := by
    rintro (⟨h, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩)
    · exact off (Or.inl h)
    · exact off (Or.inr (Or.inl h))
    · exact off (Or.inr (Or.inr h))
  rw [full b nc, w_fixed b off]
  dsimp [K]
  ring

private theorem rank_bottom' {b : ℕ} (hb : Bottom b) : rank b = b := by
  obtain ⟨fb, _, tb⟩ := bottom_data b hb
  simp [rank, fb, tb, weight]

theorem cheap_bottom (c : ℕ) (hc : Cheap c) : Bottom c := by
  rcases hc with ⟨h, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem cheap_mod9 (c : ℕ) (hc : Cheap c) : c % 9 = 1 := by
  rcases hc with ⟨h, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;> omega

theorem w_cheap_le (c : ℕ) (hc : Cheap c) : W c ≤ 2102928824402888884224 * c := by
  have h0 : W c = ThreeAllRowsDropRank.W c := ite_eq_left hc
  rw [h0]
  have h1 := w_cap c
  rw [rank_bottom' (cheap_bottom c hc)] at h1
  exact h1

private theorem shared_bottom_ge (b : ℕ) (hb : Bottom b) :
    81 * b ≤ ThreeSharedEndpointRank.W b := by
  unfold ThreeSharedEndpointRank.W
  split
  · rw [rank_bottom' hb]; omega
  · split
    · rw [rank_bottom' hb]; omega
    · rcases hb with h | h | h
      · obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
        rw [residueRank_224]; split <;> omega
      · obtain ⟨i, rfl⟩ : ∃ i, b = 91 + 144 * i := ⟨b / 144, by omega⟩
        rw [residueRank_303]; split <;> omega
      · obtain ⟨h0, rfl⟩ : ∃ h0, b = 82 + 288 * h0 := ⟨b / 288, by omega⟩
        rw [residueRank_314]; split <;> omega

theorem w_caller_floor (b : ℕ) (hb : Bottom b) (nc : ¬ Cheap b) : 81 * K * b ≤ W b := by
  have h1 : ThreeSharedEndpointRank.W b ≤ ThreeHeightFourTransferRank.W b := by
    unfold ThreeHeightFourTransferRank.W; split <;> omega
  have h2 : ThreeHeightFourTransferRank.W b ≤ ThreeHeightFourNineRank.W b := by
    unfold ThreeHeightFourNineRank.W; split <;> omega
  have h3 : ThreeHeightFourNineRank.W b ≤ ThreeAllRowsDropRank.W b := by
    unfold ThreeAllRowsDropRank.W; split <;> omega
  have h4 : 81 * b ≤ ThreeAllRowsDropRank.W b :=
    (shared_bottom_ge b hb).trans (h1.trans (h2.trans h3))
  rw [full b nc]
  calc 81 * K * b = K * (81 * b) := by ring
       _ ≤ K * ThreeAllRowsDropRank.W b := Nat.mul_le_mul_left _ h4

private theorem not_mark_or_nine_of_mod2 (c m : ℕ) (hm : m ≤ 10) (hbad : c % 2^m ≠ 795 % 2^m) :
    c % 82944 ≠ 11035 ∧ ¬ Nine c := by
  have hd1 : 2^m ∣ 82944 := (Nat.pow_dvd_pow 2 hm).trans (by decide : (2^10 : ℕ) ∣ 82944)
  have hd2 : 2^m ∣ 248832 := (Nat.pow_dvd_pow 2 hm).trans (by decide : (2^10 : ℕ) ∣ 248832)
  have hd10 : 2^m ∣ 1024 := Nat.pow_dvd_pow 2 hm
  have hmod : ∀ x : ℕ, c % 248832 = x → x % 1024 = 795 → False := by
    intro x hx hx10
    apply hbad
    calc c % 2^m = (c % 248832) % 2^m := (Nat.mod_mod_of_dvd c hd2).symm
      _ = x % 2^m := by rw [hx]
      _ = (x % 1024) % 2^m := (Nat.mod_mod_of_dvd x hd10).symm
      _ = 795 % 2^m := by rw [hx10]
  constructor
  · intro heq
    apply hbad
    calc c % 2^m = (c % 82944) % 2^m := (Nat.mod_mod_of_dvd c hd1).symm
      _ = 11035 % 2^m := by rw [heq]
      _ = (11035 % 1024) % 2^m := (Nat.mod_mod_of_dvd 11035 hd10).symm
      _ = 795 % 2^m := rfl
  · simp only [Nine, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h | h | h | h | h)
    all_goals exact hmod _ h rfl

private theorem cheap_224_of_mod (c0 A e n d : ℕ)
    (hc0_gt : 20 < c0) (hmod : (c0 + 2^A * 3^e * n) % 288 = 244)
    (hd : d ≤ 10) (hdA : d ≤ A) (hnd : ¬ 2^d ∣ c0 - 20) :
    Cheap (c0 + 2^A * 3^e * n) := by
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

private theorem cheap_303_of_mod (c0 A e n d m : ℕ)
    (hc0_pos : 0 < c0) (hmod : (c0 + 2^A * 3^e * n) % 144 = 91)
    (hd : d ≤ 7) (hdA : d ≤ A) (hnd : ¬ 2^d ∣ 3 * c0 - 1)
    (hm : m ≤ 10) (hmA : m ≤ A) (hbad : c0 % 2^m ≠ 795 % 2^m) :
    Cheap (c0 + 2^A * 3^e * n) := by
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

private theorem cheap_314_of_mod (c0 A e n d1 d2 d3 : ℕ)
    (hc0_gt : 92 < c0) (hmod : (c0 + 2^A * 3^e * n) % 288 = 82)
    (hd1 : d1 ≤ 10) (hd1A : d1 ≤ A) (hnd1 : ¬ 2^d1 ∣ 9 * c0 - 2)
    (hd2 : d2 ≤ 10) (hd2A : d2 ≤ A) (hnd2 : ¬ 2^d2 ∣ 3 * c0 - 22)
    (hd3 : d3 ≤ 22) (hd3A : d3 ≤ A) (hnd3 : ¬ 2^d3 ∣ 3 * c0 - 278) :
    Cheap (c0 + 2^A * 3^e * n) := by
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
  · intro h8
    have hq : 4 * (56 + 216 * (c / 288)) + 22 = 3 * c := by
      have : c % 288 = 82 := hmod; omega
    have h10 : 2^10 ∣ 4 * (56 + 216 * (c / 288)) := by
      obtain ⟨m, hm⟩ := h8; refine ⟨m, ?_⟩; rw [hm]; ring
    have hd_c : 2^d2 ∣ 3 * c - 22 := by
      have : 3 * c - 22 = 4 * (56 + 216 * (c / 288)) := by omega
      rw [this]; exact (Nat.pow_dvd_pow 2 hd2).trans h10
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

private theorem mod288_pos {u rsh e n r : ℕ} (hA : 5 ≤ u + rsh) (hm : (2^u * n) % 9 = r) :
    (2^(u + rsh) * 3^e * n) % 32 = 0 ∧ (2^(u + rsh) * 3^e * n) % 9 = (2^rsh * 3^e * r) % 9 := by
  constructor
  · have h32 : 32 ∣ 2^(u + rsh) * 3^e * n :=
      ((by decide : (32 : ℕ) ∣ 2^5).trans (Nat.pow_dvd_pow 2 hA)).trans
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    exact Nat.dvd_iff_mod_eq_zero.mp h32
  · have h1 : 2^(u + rsh) * 3^e * n = (2^rsh * 3^e) * (2^u * n) := by rw [pow_add]; ring
    rw [h1, Nat.mul_mod, hm]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod288_neg {u d e n r : ℕ} (hA : 5 ≤ u - d) (hd : d ≤ u) (hm : (2^u * n) % 9 = r) :
    (2^(u - d) * 3^e * n) % 32 = 0 ∧ (2^(u - d) * 3^e * n) % 9 = (5^d * 3^e * r) % 9 := by
  constructor
  · have h32 : 32 ∣ 2^(u - d) * 3^e * n :=
      ((by decide : (32 : ℕ) ∣ 2^5).trans (Nat.pow_dvd_pow 2 hA)).trans
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    exact Nat.dvd_iff_mod_eq_zero.mp h32
  · have h1 : 2^d * (2^(u - d) * n) = 2^u * n := by
      calc 2^d * (2^(u - d) * n) = (2^d * 2^(u - d)) * n := by ring
        _ = 2^(d + (u - d)) * n := by rw [pow_add]
        _ = 2^u * n := by rw [Nat.add_sub_of_le hd]
    have h2 : (5^d * 2^d) % 9 = 1 := by
      rw [← Nat.mul_pow, Nat.pow_mod]; norm_num
    have h3 : (2^(u - d) * n) % 9 = (5^d * r) % 9 := by
      calc (2^(u - d) * n) % 9
          = ((5^d * 2^d) % 9 * ((2^(u - d) * n) % 9)) % 9 := by rw [h2, one_mul, Nat.mod_mod]
        _ = ((5^d * 2^d) * (2^(u - d) * n)) % 9 := by rw [← Nat.mul_mod]
        _ = (5^d * (2^d * (2^(u - d) * n))) % 9 := by ring_nf
        _ = (5^d * (2^u * n)) % 9 := by rw [h1]
        _ = (5^d % 9 * ((2^u * n) % 9)) % 9 := by rw [Nat.mul_mod]
        _ = (5^d % 9 * r) % 9 := by rw [hm]
        _ = (5^d * r) % 9 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    calc (2^(u - d) * 3^e * n) % 9
        = (3^e * (2^(u - d) * n)) % 9 := by ring_nf
      _ = (3^e % 9 * ((2^(u - d) * n) % 9)) % 9 := by rw [Nat.mul_mod]
      _ = (3^e % 9 * ((5^d * r) % 9)) % 9 := by rw [h3]
      _ = (3^e * (5^d * r)) % 9 := by rw [← Nat.mul_mod]
      _ = (5^d * 3^e * r) % 9 := by ring_nf

private theorem gate_apply {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B c0 A e n s1 o1 M1 s2 o2 M2 : ℕ}
    (hB : 0 < B)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hs1 : s1 ≤ A) (hs2 : s2 ≤ A) (hc0 : 0 < c0)
    (hcheap : Cheap (c0 + 2^A * 3^e * n))
    (hbd : c0 + 2^A * 3^e * n ≤ 2^34 * B)
    (hfl : 81 * K * B ≤ W B) (below : TriplingAgreementBelowWith W P B) :
    P (M1 + 2^(A - s1) * 3^(e + o1) * n) ↔
    P (M2 + 2^(A - s2) * 3^(e + 2 + o2) * n) := by
  let c := c0 + 2^A * 3^e * n
  have hconst : 2102928824402888884224 * 2^34 < 81 * K := by decide
  have hlt : W c < W B := by
    calc W c ≤ 2102928824402888884224 * c := w_cheap_le c hcheap
         _ ≤ 2102928824402888884224 * (2^34 * B) := Nat.mul_le_mul_left _ hbd
         _ = (2102928824402888884224 * 2^34) * B := by ring
         _ < (81 * K) * B := Nat.mul_lt_mul_of_pos_right hconst hB
         _ = 81 * K * B := by ring
         _ ≤ W B := hfl
  have hq : P c ↔ P (9 * c - 1) := below c (by dsimp [c]; omega) (cheap_mod9 c hcheap) hlt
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

private theorem bd_pos {B u rsh e c0 n : ℕ} (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B)
    (hc : c0 + 8 * 2^rsh * 3^e ≤ 2^34) :
    c0 + 2^(u + rsh) * 3^e * n ≤ 2^34 * B := by
  have h1 : 2^(u + rsh) * 3^e * n = (2^rsh * 3^e) * (2^u * n) := by rw [pow_add]; ring
  calc c0 + 2^(u + rsh) * 3^e * n
      = c0 + (2^rsh * 3^e) * (2^u * n) := by rw [h1]
    _ ≤ c0 * B + (2^rsh * 3^e) * (8 * B) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right c0 hB) (Nat.mul_le_mul_left _ hBn)
    _ = (c0 + 8 * 2^rsh * 3^e) * B := by ring
    _ ≤ 2^34 * B := Nat.mul_le_mul_right B hc

private theorem bd_neg {B u d e c0 n : ℕ} (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B)
    (hc : c0 + 8 * 3^e ≤ 2^34) :
    c0 + 2^(u - d) * 3^e * n ≤ 2^34 * B := by
  have hle : 2^(u - d) * n ≤ 8 * B :=
    (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) (Nat.sub_le u d))).trans hBn
  calc c0 + 2^(u - d) * 3^e * n
      = c0 + 3^e * (2^(u - d) * n) := by ring
    _ ≤ c0 * B + 3^e * (8 * B) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right c0 hB) (Nat.mul_le_mul_left _ hle)
    _ = (c0 + 8 * 3^e) * B := by ring
    _ ≤ 2^34 * B := Nat.mul_le_mul_right B hc

theorem g224_pos {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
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
  exact gate_apply hp hB hrun (by omega) (by omega) (by omega)
    (cheap_224_of_mod c0 (u + rsh) e n d hc.1 hmod hc.2.1 (by omega) hc.2.2.1)
    (bd_pos hB hBn hc.2.2.2.1) hfl below

theorem g224_neg {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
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
  exact gate_apply hp hB hrun (by omega) (by omega) (by omega)
    (cheap_224_of_mod c0 (u - rsh) e n d hc.1 hmod hc.2.1 (by omega) hc.2.2.1)
    (bd_neg hB hBn hc.2.2.2.1) hfl below

theorem g303_pos {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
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
  exact gate_apply hp hB hrun (by omega) (by omega) hc.1
    (cheap_303_of_mod c0 (u + rsh) e n d m hc.1 hmod hc.2.1 (by omega) hc.2.2.1 hc.2.2.2.1 (by omega) hc.2.2.2.2.1)
    (bd_pos hB hBn hc.2.2.2.2.2.1) hfl below

theorem g303_neg {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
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
  exact gate_apply hp hB hrun (by omega) (by omega) hc.1
    (cheap_303_of_mod c0 (u - rsh) e n d m hc.1 hmod hc.2.1 (by omega) hc.2.2.1 hc.2.2.2.1 (by omega) hc.2.2.2.2.1)
    (bd_neg hB hBn hc.2.2.2.2.2.1) hfl below

theorem g314_pos {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n r : ℕ} (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B) (hm : (2^u * n) % 9 = r)
    (hfl : 81 * K * B ≤ W B) (below : TriplingAgreementBelowWith W P B)
    (c0 rsh e d1 d2 d3 s1 o1 M1 s2 o2 M2 : ℕ)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hc : 92 < c0 ∧ d1 ≤ 10 ∧ ¬ 2^d1 ∣ 9 * c0 - 2 ∧ d2 ≤ 10 ∧ ¬ 2^d2 ∣ 3 * c0 - 22 ∧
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
  exact gate_apply hp hB hrun (by omega) (by omega) (by omega)
    (cheap_314_of_mod c0 (u + rsh) e n d1 d2 d3 hc.1 hmod hc.2.1 (by omega) hc.2.2.1 hc.2.2.2.1 (by omega) hc.2.2.2.2.1 hc.2.2.2.2.2.1 (by omega) hc.2.2.2.2.2.2.1)
    (bd_pos hB hBn hc.2.2.2.2.2.2.2.1) hfl below

theorem g314_neg {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n r : ℕ} (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B) (hm : (2^u * n) % 9 = r)
    (hfl : 81 * K * B ≤ W B) (below : TriplingAgreementBelowWith W P B)
    (c0 rsh e d1 d2 d3 s1 o1 M1 s2 o2 M2 : ℕ)
    (hrun : (shortcutStep^[s1] c0 = M1 ∧ oddc s1 c0 = o1) ∧
            (shortcutStep^[s2] (9 * c0 - 1) = M2 ∧ oddc s2 (9 * c0 - 1) = o2))
    (hc : 92 < c0 ∧ d1 ≤ 10 ∧ ¬ 2^d1 ∣ 9 * c0 - 2 ∧ d2 ≤ 10 ∧ ¬ 2^d2 ∣ 3 * c0 - 22 ∧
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
  exact gate_apply hp hB hrun (by omega) (by omega) (by omega)
    (cheap_314_of_mod c0 (u - rsh) e n d1 d2 d3 hc.1 hmod hc.2.1 (by omega) hc.2.2.1 hc.2.2.2.1 (by omega) hc.2.2.2.2.1 hc.2.2.2.2.2.1 (by omega) hc.2.2.2.2.2.2.1)
    (bd_neg hB hBn hc.2.2.2.2.2.2.2.1) hfl below

set_option maxHeartbeats 4000000 in
theorem shift_r1_from6 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n : ℕ} (hu : 6 ≤ u) (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B)
    (hm : (2^u * n) % 9 = 1) (hfl : 81 * K * B ≤ W B)
    (below : TriplingAgreementBelowWith W P B) :
    P (1 + 2^u * n) ↔ P (1 + 2^(u + 1) * n) := by
  have h0 : P (1 + 2^(u) * n) ↔ P (1 + 2^(u - 4) * 3^2 * n) := by
    have t := grade_transport hp 2 (u - 4) n
    rw [show u - 4 + 2 * 2 = u by omega] at t; exact t.symm
  have h1 : P (1 + 2^(u - 4) * 3^2 * n) ↔ P (182 + 2^(u - 6) * 3^8 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 1812 10 0 9 14 2 1 16 6 182 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 14 = u - 4 by omega, show (u + 10) - 16 = u - 6 by omega] at t
    exact t
  have h2 : P (182 + 2^(u - 6) * 3^8 * n) ↔ P (43649 + 2^(u - 6) * 3^13 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 43060 13 1 6 19 7 182 19 10 43649 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 13) - 19 = u - 6 by omega] at t
    exact t
  have h3 : P (43649 + 2^(u - 6) * 3^13 * n) ↔ P (1619 + 2^(u - 6) * 3^10 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 435988 10 5 9 16 5 1619 16 6 43649 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 16 = u - 6 by omega] at t
    exact t.symm
  have h4 : P (1619 + 2^(u - 6) * 3^10 * n) ↔ P (20 + 2^(u - 6) * 3^6 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 114996 16 0 6 22 6 20 22 8 1619 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 16) - 22 = u - 6 by omega] at t
    exact t.symm
  have h5 : P (20 + 2^(u - 6) * 3^6 * n) ↔ P (476 + 2^(u - 6) * 3^9 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 148 5 1 8 11 5 20 11 6 476 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 5) - 11 = u - 6 by omega] at t
    exact t
  have h6 : P (476 + 2^(u - 6) * 3^9 * n) ↔ P (4292 + 2^(u - 6) * 3^11 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 50708 15 0 10 21 11 4292 21 7 476 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 15) - 21 = u - 6 by omega] at t
    exact t.symm
  have h7 : P (4292 + 2^(u - 6) * 3^11 * n) ↔ P (38627 + 2^(u - 6) * 3^13 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 228619 14 2 6 10 20 11 38627 20 7 4292 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 14) - 20 = u - 6 by omega] at t
    exact t.symm
  have h8 : P (38627 + 2^(u - 6) * 3^13 * n) ↔ P (53 + 2^(u - 6) * 3^7 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 228628 14 2 9 20 5 53 20 9 38627 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 14) - 20 = u - 6 by omega] at t
    exact t.symm
  have h9 : P (53 + 2^(u - 6) * 3^7 * n) ↔ P (37543 + 2^(u - 6) * 3^13 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 395028 18 0 9 24 7 53 24 11 37543 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 18) - 24 = u - 6 by omega] at t
    exact t
  have h10 : P (37543 + 2^(u - 6) * 3^13 * n) ↔ P (155 + 2^(u - 6) * 3^8 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 790091 19 0 6 10 25 8 155 25 11 37543 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 19) - 25 = u - 6 by omega] at t
    exact t.symm
  have h11 : P (155 + 2^(u - 6) * 3^8 * n) ↔ P (1376 + 2^(u - 6) * 3^10 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 1524 10 0 6 16 8 155 16 8 1376 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 16 = u - 6 by omega] at t
    exact t
  have h12 : P (1376 + 2^(u - 6) * 3^10 * n) ↔ P (152 + 2^(u - 6) * 3^8 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 194324 17 0 9 23 10 1376 23 6 152 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 17) - 23 = u - 6 by omega] at t
    exact t
  have h13 : P (152 + 2^(u - 6) * 3^8 * n) ↔ P (17 + 2^(u - 6) * 3^6 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 139 5 1 6 10 11 7 152 11 3 17 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 5) - 11 = u - 6 by omega] at t
    exact t
  have h14 : P (17 + 2^(u - 6) * 3^6 * n) ↔ P (11447 + 2^(u - 6) * 3^12 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 135508 15 1 7 21 5 17 21 9 11447 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 15) - 21 = u - 6 by omega] at t
    exact t
  have h15 : P (11447 + 2^(u - 6) * 3^12 * n) ↔ P (424 + 2^(u - 6) * 3^9 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 152434 12 3 9 7 7 18 6 424 18 7 11447 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 12) - 18 = u - 6 by omega] at t
    exact t.symm
  have h16 : P (424 + 2^(u - 6) * 3^9 * n) ↔ P (425 + 2^(u - 6) * 3^9 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 5643 12 0 6 10 18 9 425 18 7 424 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 12) - 18 = u - 6 by omega] at t
    exact t.symm
  have h17 : P (425 + 2^(u - 6) * 3^9 * n) ↔ P (1264 + 2^(u - 6) * 3^10 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 2804 11 0 6 17 9 425 17 8 1264 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 11) - 17 = u - 6 by omega] at t
    exact t
  have h18 : P (1264 + 2^(u - 6) * 3^10 * n) ↔ P (422 + 2^(u - 6) * 3^9 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 12619 10 2 6 10 16 7 422 16 6 1264 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 16 = u - 6 by omega] at t
    exact t.symm
  have h19 : P (422 + 2^(u - 6) * 3^9 * n) ↔ P (34037 + 2^(u - 6) * 3^13 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 67156 14 1 7 20 8 422 20 10 34037 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 14) - 20 = u - 6 by omega] at t
    exact t
  have h20 : P (34037 + 2^(u - 6) * 3^13 * n) ↔ P (47 + 2^(u - 6) * 3^7 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 358155 18 0 6 10 24 13 34037 24 5 47 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 18) - 24 = u - 6 by omega] at t
    exact t
  have h21 : P (47 + 2^(u - 6) * 3^7 * n) ↔ P (11180 + 2^(u - 6) * 3^12 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 176468 17 0 7 23 7 47 23 10 11180 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 17) - 23 = u - 6 by omega] at t
    exact t
  have h22 : P (11180 + 2^(u - 6) * 3^12 * n) ↔ P (1243 + 2^(u - 6) * 3^10 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 1191124 15 3 7 21 7 1243 21 7 11180 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 15) - 21 = u - 6 by omega] at t
    exact t.symm
  have h23 : P (1243 + 2^(u - 6) * 3^10 * n) ↔ P (301781 + 2^(u - 6) * 3^15 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 88212 16 0 8 22 10 1243 22 13 301781 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 16) - 22 = u - 6 by omega] at t
    exact t
  have h24 : P (301781 + 2^(u - 6) * 3^15 * n) ↔ P (46 + 2^(u - 6) * 3^7 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 1339732 12 5 7 18 2 46 18 8 301781 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 12) - 18 = u - 6 by omega] at t
    exact t.symm
  have h25 : P (46 + 2^(u - 6) * 3^7 * n) ↔ P (1235 + 2^(u - 6) * 3^10 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 175316 17 0 7 23 7 46 23 8 1235 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 17) - 23 = u - 6 by omega] at t
    exact t
  have h26 : P (1235 + 2^(u - 6) * 3^10 * n) ↔ P (11087 + 2^(u - 6) * 3^12 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 87474 16 0 7 9 19 22 10 1235 22 10 11087 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 16) - 22 = u - 6 by omega] at t
    exact t
  have h27 : P (11087 + 2^(u - 6) * 3^12 * n) ↔ P (3695 + 2^(u - 6) * 3^11 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 87483 16 0 5 10 22 12 11087 22 9 3695 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 16) - 22 = u - 6 by omega] at t
    exact t
  have h28 : P (3695 + 2^(u - 6) * 3^11 * n) ↔ P (137 + 2^(u - 6) * 3^8 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 1049812 18 1 7 24 7 137 24 8 3695 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 18) - 24 = u - 6 by omega] at t
    exact t.symm
  have h29 : P (137 + 2^(u - 6) * 3^8 * n) ↔ P (3638 + 2^(u - 6) * 3^11 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 258388 16 1 7 22 7 137 22 8 3638 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 16) - 22 = u - 6 by omega] at t
    exact t
  have h30 : P (3638 + 2^(u - 6) * 3^11 * n) ↔ P (3640 + 2^(u - 6) * 3^11 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 516820 17 1 7 23 10 3640 23 8 3638 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 17) - 23 = u - 6 by omega] at t
    exact t.symm
  have h31 : P (3640 + 2^(u - 6) * 3^11 * n) ↔ P (404 + 2^(u - 6) * 3^9 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 344340 18 0 9 24 11 3640 24 7 404 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 18) - 24 = u - 6 by omega] at t
    exact t
  have h32 : P (404 + 2^(u - 6) * 3^9 * n) ↔ P (1208 + 2^(u - 6) * 3^10 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 343179 18 0 6 10 24 10 1208 24 7 404 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 18) - 24 = u - 6 by omega] at t
    exact t.symm
  have h33 : P (1208 + 2^(u - 6) * 3^10 * n) ↔ P (5 + 2^(u - 6) * 3^5 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 12052 10 2 9 16 3 5 16 6 1208 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 16 = u - 6 by omega] at t
    exact t.symm
  have h34 : P (5 + 2^(u - 6) * 3^5 * n) ↔ P (1075 + 2^(u - 6) * 3^10 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 596 9 0 7 15 5 5 15 8 1075 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 9) - 15 = u - 6 by omega] at t
    exact t
  have h35 : P (1075 + 2^(u - 6) * 3^10 * n) ↔ P (783361 + 2^(u - 6) * 3^16 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 193204 11 4 6 17 6 1075 17 10 783361 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 11) - 17 = u - 6 by omega] at t
    exact t
  have h36 : P (783361 + 2^(u - 6) * 3^16 * n) ↔ P (3224 + 2^(u - 6) * 3^11 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 1221234 20 0 10 7 7 26 16 783361 26 9 3224 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 20) - 26 = u - 6 by omega] at t
    exact t
  have h37 : P (3224 + 2^(u - 6) * 3^11 * n) ↔ P (87032 + 2^(u - 6) * 3^14 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 1221108 20 0 6 26 11 3224 26 12 87032 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 20) - 26 = u - 6 by omega] at t
    exact t
  have h38 : P (87032 + 2^(u - 6) * 3^14 * n) ↔ P (1079 + 2^(u - 6) * 3^10 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 24148 8 4 7 14 6 1079 14 8 87032 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 8) - 14 = u - 6 by omega] at t
    exact t.symm
  have h39 : P (1079 + 2^(u - 6) * 3^10 * n) ↔ P (87275 + 2^(u - 6) * 3^14 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 344395 15 2 6 10 21 8 1079 21 10 87275 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 15) - 21 = u - 6 by omega] at t
    exact t
  have h40 : P (87275 + 2^(u - 6) * 3^14 * n) ↔ P (9697 + 2^(u - 6) * 3^12 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 387442 12 4 9 7 7 18 10 87275 18 6 9697 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 12) - 18 = u - 6 by omega] at t
    exact t
  have h41 : P (9697 + 2^(u - 6) * 3^12 * n) ↔ P (121 + 2^(u - 6) * 3^8 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 229588 16 1 7 22 7 121 22 9 9697 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 16) - 22 = u - 6 by omega] at t
    exact t.symm
  have h42 : P (121 + 2^(u - 6) * 3^8 * n) ↔ P (3260 + 2^(u - 6) * 3^11 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 115762 15 1 7 8 8 21 7 121 21 8 3260 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 15) - 21 = u - 6 by omega] at t
    exact t
  have h43 : P (3260 + 2^(u - 6) * 3^11 * n) ↔ P (263987 + 2^(u - 6) * 3^15 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 1234635 20 0 6 10 26 15 263987 26 9 3260 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 20) - 26 = u - 6 by omega] at t
    exact t.symm
  have h44 : P (263987 + 2^(u - 6) * 3^15 * n) ↔ P (263992 + 2^(u - 6) * 3^15 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 1388980 17 2 6 23 13 263992 23 11 263987 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 17) - 23 = u - 6 by omega] at t
    exact t.symm
  have h45 : P (263992 + 2^(u - 6) * 3^15 * n) ↔ P (29332 + 2^(u - 6) * 3^13 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 781300 13 4 6 19 11 263992 19 7 29332 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 13) - 19 = u - 6 by omega] at t
    exact t
  have h46 : P (29332 + 2^(u - 6) * 3^13 * n) ↔ P (3266 + 2^(u - 6) * 3^11 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 925972 18 1 9 24 10 3266 24 10 29332 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 18) - 24 = u - 6 by omega] at t
    exact t.symm
  have h47 : P (3266 + 2^(u - 6) * 3^11 * n) ↔ P (364 + 2^(u - 6) * 3^9 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 48916 9 4 9 15 5 364 15 5 3266 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 9) - 15 = u - 6 by omega] at t
    exact t.symm
  have h48 : P (364 + 2^(u - 6) * 3^9 * n) ↔ P (362 + 2^(u - 6) * 3^9 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 19275 14 0 6 10 20 9 364 20 7 362 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 14) - 20 = u - 6 by omega] at t
    exact t
  have h49 : P (362 + 2^(u - 6) * 3^9 * n) ↔ P (1 + 2^(u - 5) * 3^3 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 19284 14 0 7 19 3 1 20 7 362 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 14) - 19 = u - 5 by omega, show (u + 14) - 20 = u - 6 by omega] at t
    exact t.symm
  have h50 : P (1 + 2^(u - 5) * 3^3 * n) ↔ P (1 + 2^(u + 1) * n) := by
    have t := grade_transport hp 3 (u - 5) n
    rw [show u - 5 + 2 * 3 = u + 1 by omega] at t; exact t
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24.trans (h25.trans (h26.trans (h27.trans (h28.trans (h29.trans (h30.trans (h31.trans (h32.trans (h33.trans (h34.trans (h35.trans (h36.trans (h37.trans (h38.trans (h39.trans (h40.trans (h41.trans (h42.trans (h43.trans (h44.trans (h45.trans (h46.trans (h47.trans (h48.trans (h49.trans (h50))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
theorem shift_r2_from7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n : ℕ} (hu : 7 ≤ u) (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B)
    (hm : (2^u * n) % 9 = 2) (hfl : 81 * K * B ≤ W B)
    (below : TriplingAgreementBelowWith W P B) :
    P (1 + 2^u * n) ↔ P (1 + 2^(u + 1) * n) := by
  have h0 : P (1 + 2^(u) * n) ↔ P (1 + 2^(u - 2) * 3^1 * n) := by
    have t := grade_transport hp 1 (u - 2) n
    rw [show u - 2 + 2 * 1 = u by omega] at t; exact t.symm
  have h1 : P (1 + 2^(u - 2) * 3^1 * n) ↔ P (5534 + 2^(u - 7) * 3^12 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 1364 10 0 7 12 1 1 17 10 5534 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 12 = u - 2 by omega, show (u + 10) - 17 = u - 7 by omega] at t
    exact t
  have h2 : P (5534 + 2^(u - 7) * 3^12 * n) ↔ P (16604 + 2^(u - 7) * 3^13 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 24562 11 2 8 7 7 18 11 16604 18 8 5534 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 11) - 18 = u - 7 by omega] at t
    exact t.symm
  have h3 : P (16604 + 2^(u - 7) * 3^13 * n) ↔ P (205 + 2^(u - 7) * 3^9 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 174699 17 0 7 10 24 9 205 24 11 16604 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 17) - 24 = u - 7 by omega] at t
    exact t.symm
  have h4 : P (205 + 2^(u - 7) * 3^9 * n) ↔ P (1844 + 2^(u - 7) * 3^11 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 73675 11 3 6 10 18 6 205 18 6 1844 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 11) - 18 = u - 7 by omega] at t
    exact t
  have h5 : P (1844 + 2^(u - 7) * 3^11 * n) ↔ P (49754 + 2^(u - 7) * 3^14 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 98164 13 2 6 20 9 1844 20 10 49754 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 13) - 20 = u - 7 by omega] at t
    exact t
  have h6 : P (49754 + 2^(u - 7) * 3^14 * n) ↔ P (206 + 2^(u - 7) * 3^9 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 36811 10 3 6 10 17 6 206 17 9 49754 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 17 = u - 7 by omega] at t
    exact t.symm
  have h7 : P (206 + 2^(u - 7) * 3^9 * n) ↔ P (23 + 2^(u - 7) * 3^7 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 350324 18 0 6 25 7 23 25 7 206 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 18) - 25 = u - 7 by omega] at t
    exact t.symm
  have h8 : P (23 + 2^(u - 7) * 3^7 * n) ↔ P (50027 + 2^(u - 7) * 3^14 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 263218 16 1 7 8 8 23 6 23 23 11 50027 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 16) - 23 = u - 7 by omega] at t
    exact t
  have h9 : P (50027 + 2^(u - 7) * 3^14 * n) ↔ P (16676 + 2^(u - 7) * 3^13 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 444178 12 4 6 6 6 19 10 50027 19 7 16676 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 12) - 19 = u - 7 by omega] at t
    exact t
  have h10 : P (16676 + 2^(u - 7) * 3^13 * n) ↔ P (71 + 2^(u - 7) * 3^8 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 43860 15 0 7 22 8 71 22 11 16676 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 15) - 22 = u - 7 by omega] at t
    exact t.symm
  have h11 : P (71 + 2^(u - 7) * 3^8 * n) ↔ P (1883 + 2^(u - 7) * 3^11 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 112852 10 4 7 17 4 71 17 5 1883 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 17 = u - 7 by omega] at t
    exact t
  have h12 : P (1883 + 2^(u - 7) * 3^11 * n) ↔ P (209 + 2^(u - 7) * 3^9 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 16690 12 1 7 8 8 19 10 1883 19 6 209 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 12) - 19 = u - 7 by omega] at t
    exact t
  have h13 : P (209 + 2^(u - 7) * 3^9 * n) ↔ P (1874 + 2^(u - 7) * 3^11 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 658 1 5 6 6 6 8 4 209 8 4 1874 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 1) - 8 = u - 7 by omega] at t
    exact t
  have h14 : P (1874 + 2^(u - 7) * 3^11 * n) ↔ P (26 + 2^(u - 7) * 3^7 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 2772 11 0 7 18 7 26 18 9 1874 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 11) - 18 = u - 7 by omega] at t
    exact t.symm
  have h15 : P (26 + 2^(u - 7) * 3^7 * n) ↔ P (17738 + 2^(u - 7) * 3^13 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 820 6 2 6 13 5 26 13 9 17738 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 6) - 13 = u - 7 by omega] at t
    exact t
  have h16 : P (17738 + 2^(u - 7) * 3^13 * n) ↔ P (1970 + 2^(u - 7) * 3^11 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 118036 10 4 9 17 9 17738 17 5 1970 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 17 = u - 7 by omega] at t
    exact t
  have h17 : P (1970 + 2^(u - 7) * 3^11 * n) ↔ P (5903 + 2^(u - 7) * 3^12 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 46578 15 0 8 7 7 22 11 1970 22 10 5903 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 15) - 22 = u - 7 by omega] at t
    exact t
  have h18 : P (5903 + 2^(u - 7) * 3^12 * n) ↔ P (1967 + 2^(u - 7) * 3^11 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 104779 13 2 6 10 20 10 5903 20 7 1967 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 13) - 20 = u - 7 by omega] at t
    exact t
  have h19 : P (1967 + 2^(u - 7) * 3^11 * n) ↔ P (74 + 2^(u - 7) * 3^8 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 104788 13 2 7 20 6 74 20 7 1967 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 13) - 20 = u - 7 by omega] at t
    exact t.symm
  have h20 : P (74 + 2^(u - 7) * 3^8 * n) ↔ P (17992 + 2^(u - 7) * 3^13 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 35476 13 1 8 20 12 17992 20 5 74 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 13) - 20 = u - 7 by omega] at t
    exact t.symm
  have h21 : P (17992 + 2^(u - 7) * 3^13 * n) ↔ P (5996 + 2^(u - 7) * 3^12 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 53236 12 2 6 19 11 17992 19 8 5996 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 12) - 19 = u - 7 by omega] at t
    exact t
  have h22 : P (5996 + 2^(u - 7) * 3^12 * n) ↔ P (2000 + 2^(u - 7) * 3^11 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 638740 14 3 9 21 8 2000 21 7 5996 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 14) - 21 = u - 7 by omega] at t
    exact t.symm
  have h23 : P (2000 + 2^(u - 7) * 3^11 * n) ↔ P (1 + 2^(u - 7) * 3^4 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 47316 15 0 7 22 4 1 22 9 2000 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 15) - 22 = u - 7 by omega] at t
    exact t.symm
  have h24 : P (1 + 2^(u - 7) * 3^4 * n) ↔ P (1 + 2^(u + 1) * n) := by
    have t := grade_transport hp 4 (u - 7) n
    rw [show u - 7 + 2 * 4 = u + 1 by omega] at t; exact t
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
theorem shift_r4_from8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n : ℕ} (hu : 8 ≤ u) (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B)
    (hm : (2^u * n) % 9 = 4) (hfl : 81 * K * B ≤ W B)
    (below : TriplingAgreementBelowWith W P B) :
    P (1 + 2^u * n) ↔ P (1 + 2^(u + 1) * n) := by
  have h0 : P (1 + 2^(u) * n) ↔ P (1 + 2^(u - 4) * 3^2 * n) := by
    have t := grade_transport hp 2 (u - 4) n
    rw [show u - 4 + 2 * 2 = u by omega] at t; exact t.symm
  have h1 : P (1 + 2^(u - 4) * 3^2 * n) ↔ P (409 + 2^(u - 8) * 3^10 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 340 6 1 7 10 1 1 14 7 409 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 6) - 10 = u - 4 by omega, show (u + 6) - 14 = u - 8 by omega] at t
    exact t
  have h2 : P (409 + 2^(u - 8) * 3^10 * n) ↔ P (99235 + 2^(u - 8) * 3^15 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 195796 12 3 7 20 7 409 20 10 99235 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 12) - 20 = u - 8 by omega] at t
    exact t
  have h3 : P (99235 + 2^(u - 8) * 3^15 * n) ↔ P (11026 + 2^(u - 8) * 3^13 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 195787 12 3 6 10 20 12 99235 20 8 11026 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 12) - 20 = u - 8 by omega] at t
    exact t
  have h4 : P (11026 + 2^(u - 8) * 3^13 * n) ↔ P (1225 + 2^(u - 8) * 3^11 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 8155 9 2 5 10 17 11 11026 17 7 1225 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 9) - 17 = u - 8 by omega] at t
    exact t
  have h5 : P (1225 + 2^(u - 8) * 3^11 * n) ↔ P (137 + 2^(u - 8) * 3^9 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 48916 10 3 9 18 6 137 18 6 1225 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 18 = u - 8 by omega] at t
    exact t.symm
  have h6 : P (137 + 2^(u - 8) * 3^9 * n) ↔ P (32737 + 2^(u - 8) * 3^14 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 43060 13 1 6 21 8 137 21 11 32737 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 13) - 21 = u - 8 by omega] at t
    exact t
  have h7 : P (32737 + 2^(u - 8) * 3^14 * n) ↔ P (3644 + 2^(u - 8) * 3^12 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 435988 10 5 9 18 7 3644 18 7 32737 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 18 = u - 8 by omega] at t
    exact t.symm
  have h8 : P (3644 + 2^(u - 8) * 3^12 * n) ↔ P (1208 + 2^(u - 8) * 3^11 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 16084 10 2 7 18 10 3644 18 7 1208 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 18 = u - 8 by omega] at t
    exact t
  have h9 : P (1208 + 2^(u - 8) * 3^11 * n) ↔ P (5 + 2^(u - 8) * 3^6 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 12052 8 3 9 16 3 5 16 6 1208 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 8) - 16 = u - 8 by omega] at t
    exact t.symm
  have h10 : P (5 + 2^(u - 8) * 3^6 * n) ↔ P (365 + 2^(u - 8) * 3^10 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 1620 10 0 7 18 6 5 18 8 365 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 18 = u - 8 by omega] at t
    exact t
  have h11 : P (365 + 2^(u - 8) * 3^10 * n) ↔ P (9845 + 2^(u - 8) * 3^13 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 103572 16 0 8 24 10 365 24 11 9845 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 16) - 24 = u - 8 by omega] at t
    exact t
  have h12 : P (9845 + 2^(u - 8) * 3^13 * n) ↔ P (3281 + 2^(u - 8) * 3^12 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 414267 18 0 5 10 26 13 9845 26 10 3281 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 18) - 26 = u - 8 by omega] at t
    exact t
  have h13 : P (3281 + 2^(u - 8) * 3^12 * n) ↔ P (1 + 2^(u - 7) * 3^4 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 103563 16 0 6 10 24 12 3281 23 2 1 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 16) - 24 = u - 8 by omega, show (u + 16) - 23 = u - 7 by omega] at t
    exact t
  have h14 : P (1 + 2^(u - 7) * 3^4 * n) ↔ P (1 + 2^(u + 1) * n) := by
    have t := grade_transport hp 4 (u - 7) n
    rw [show u - 7 + 2 * 4 = u + 1 by omega] at t; exact t
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14))))))))))))))

set_option maxHeartbeats 4000000 in
theorem shift_r8_from9 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {B u n : ℕ} (hu : 9 ≤ u) (hB : 0 < B) (hBn : 2^u * n ≤ 8 * B)
    (hm : (2^u * n) % 9 = 8) (hfl : 81 * K * B ≤ W B)
    (below : TriplingAgreementBelowWith W P B) :
    P (1 + 2^u * n) ↔ P (1 + 2^(u + 1) * n) := by
  have h0 : P (1 + 2^(u) * n) ↔ P (1 + 2^(u - 4) * 3^2 * n) := by
    have t := grade_transport hp 2 (u - 4) n
    rw [show u - 4 + 2 * 2 = u by omega] at t; exact t.symm
  have h1 : P (1 + 2^(u - 4) * 3^2 * n) ↔ P (16607 + 2^(u - 9) * 3^14 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 466004 18 0 7 22 2 1 27 12 16607 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 18) - 22 = u - 4 by omega, show (u + 18) - 27 = u - 9 by omega] at t
    exact t
  have h2 : P (16607 + 2^(u - 9) * 3^14 * n) ↔ P (49817 + 2^(u - 9) * 3^15 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 98290 11 3 8 7 7 20 11 16607 20 10 49817 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 11) - 20 = u - 9 by omega] at t
    exact t
  have h3 : P (49817 + 2^(u - 9) * 3^15 * n) ↔ P (5536 + 2^(u - 9) * 3^13 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 442315 10 5 6 10 19 8 5536 19 8 49817 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 19 = u - 9 by omega] at t
    exact t.symm
  have h4 : P (5536 + 2^(u - 9) * 3^13 * n) ↔ P (1844 + 2^(u - 9) * 3^12 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 16372 10 2 6 19 11 5536 19 8 1844 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 19 = u - 9 by omega] at t
    exact t
  have h5 : P (1844 + 2^(u - 9) * 3^12 * n) ↔ P (206 + 2^(u - 9) * 3^10 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 349042 16 1 9 7 7 25 11 1844 25 7 206 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 16) - 25 = u - 9 by omega] at t
    exact t
  have h6 : P (206 + 2^(u - 9) * 3^10 * n) ↔ P (67 + 2^(u - 9) * 3^9 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 5332 10 1 7 19 9 206 19 6 67 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 19 = u - 9 by omega] at t
    exact t
  have h7 : P (67 + 2^(u - 9) * 3^9 * n) ↔ P (8 + 2^(u - 9) * 3^7 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 219 7 0 5 10 16 9 67 16 5 8 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 7) - 16 = u - 9 by omega] at t
    exact t
  have h8 : P (8 + 2^(u - 9) * 3^7 * n) ↔ P (1937 + 2^(u - 9) * 3^12 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 488882 18 0 7 9 14 27 7 8 27 10 1937 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 18) - 27 = u - 9 by omega] at t
    exact t
  have h9 : P (1937 + 2^(u - 9) * 3^12 * n) ↔ P (647 + 2^(u - 9) * 3^11 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 91570 14 1 7 9 13 23 11 1937 23 8 647 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 14) - 23 = u - 9 by omega] at t
    exact t
  have h10 : P (647 + 2^(u - 9) * 3^11 * n) ↔ P (26 + 2^(u - 9) * 3^8 * n) := by
    have t := g314_pos hp hB hBn hm hfl below 178 5 1 7 10 9 14 7 26 14 8 647 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 5) - 14 = u - 9 by omega] at t
    exact t.symm
  have h11 : P (26 + 2^(u - 9) * 3^8 * n) ↔ P (668 + 2^(u - 9) * 3^11 * n) := by
    have t := g303_pos hp hB hBn hm hfl below 11851 11 1 6 10 20 7 26 20 8 668 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 11) - 20 = u - 9 by omega] at t
    exact t
  have h12 : P (668 + 2^(u - 9) * 3^11 * n) ↔ P (1 + 2^(u - 9) * 3^5 * n) := by
    have t := g224_pos hp hB hBn hm hfl below 5908 10 1 9 19 4 1 19 8 668 (by decide +kernel) (by decide) (by omega)
    rw [show (u + 10) - 19 = u - 9 by omega] at t
    exact t.symm
  have h13 : P (1 + 2^(u - 9) * 3^5 * n) ↔ P (1 + 2^(u + 1) * n) := by
    have t := grade_transport hp 5 (u - 9) n
    rw [show u - 9 + 2 * 5 = u + 1 by omega] at t; exact t
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13)))))))))))))

theorem q303_from7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (i a n : ℕ) (ha : 7 ≤ a) (heq : 272 + 432 * i = 2^a * n)
    (below : TriplingAgreementBelowWith W P (91 + 144 * i)) :
    P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1) := by
  let B := 91 + 144 * i
  have hB : 0 < B := by dsimp [B]; omega
  have h7 : 2^7 ∣ 272 + 432 * i :=
    (Nat.pow_dvd_pow 2 ha).trans (heq ▸ dvd_mul_right _ _)
  have hnc : ¬ Cheap B := by
    rintro (⟨bad, _⟩ | ⟨_, lo, _, _⟩ | ⟨bad, _, _, _⟩)
    · dsimp [B] at bad; omega
    · apply lo; simpa only [show 3 * B - 1 = 272 + 432 * i by dsimp [B]; omega] using h7
    · dsimp [B] at bad; omega
  have hfl : 81 * K * B ≤ W B := w_caller_floor B (Or.inr (Or.inl (by dsimp [B]; omega))) hnc
  have h2u : 2^(a - 1) * n = 136 + 216 * i := by
    have hpow : 2 * (2^(a - 1) * n) = 2^a * n := by
      have : 2 * 2^(a - 1) = 2^a := by
        rw [← pow_succ', show a - 1 + 1 = a by omega]
      calc 2 * (2^(a - 1) * n) = (2 * 2^(a - 1)) * n := by ring
        _ = 2^a * n := by rw [this]
    omega
  have hm1 : (2^(a - 1) * n) % 9 = 1 := by rw [h2u]; omega
  have hBn1 : 2^(a - 1) * n ≤ 8 * B := by rw [h2u]; dsimp [B]; omega
  have s01 : P (1 + 2^(a - 1) * n) ↔ P (1 + 2^a * n) := by
    have t := shift_r1_from6 hp (B := B) (u := a - 1) (n := n) (by omega) hB hBn1 hm1 hfl below
    rw [show a - 1 + 1 = a by omega] at t
    exact t
  have hm2 : (2^a * n) % 9 = 2 := by rw [← heq]; omega
  have hBn2 : 2^a * n ≤ 8 * B := by rw [← heq]; dsimp [B]; omega
  have s12 : P (1 + 2^a * n) ↔ P (1 + 2^(a + 1) * n) :=
    shift_r2_from7 hp (B := B) (u := a) (n := n) (by omega) hB hBn2 hm2 hfl below
  exact (src303 hp i a n (by omega) heq).mpr (s01.trans s12)

theorem q314_from6 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h a n : ℕ) (ha : 6 ≤ a) (heq : 46 + 162 * h = 2^a * n)
    (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  let B := 82 + 288 * h
  have hB : 0 < B := by dsimp [B]; omega
  have h6 : 2^6 ∣ 46 + 162 * h :=
    (Nat.pow_dvd_pow 2 ha).trans (heq ▸ dvd_mul_right _ _)
  have hnc : ¬ Cheap B := by
    rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, lo, _, _⟩)
    · dsimp [B] at bad; omega
    · dsimp [B] at bad; omega
    · apply lo; simpa only [show B / 288 = h by dsimp [B]; omega] using h6
  have hfl : 81 * K * B ≤ W B := w_caller_floor B (Or.inr (Or.inr (by dsimp [B]; omega))) hnc
  have hm0 : (2^a * n) % 9 = 1 := by rw [← heq]; omega
  have hBn0 : 2^a * n ≤ 8 * B := by rw [← heq]; dsimp [B]; omega
  have s01 := shift_r1_from6 hp (B := B) (u := a) (n := n) ha hB hBn0 hm0 hfl below
  have hpow1 : 2^(a + 1) * n = 2 * (2^a * n) := by rw [pow_succ]; ring
  have hm1 : (2^(a + 1) * n) % 9 = 2 := by rw [hpow1, ← heq]; omega
  have hBn1 : 2^(a + 1) * n ≤ 8 * B := by rw [hpow1, ← heq]; dsimp [B]; omega
  have s12 := shift_r2_from7 hp (B := B) (u := a + 1) (n := n) (by omega) hB hBn1 hm1 hfl below
  have hpow2 : 2^(a + 2) * n = 4 * (2^a * n) := by rw [pow_add]; ring
  have hm2 : (2^(a + 2) * n) % 9 = 4 := by rw [hpow2, ← heq]; omega
  have hBn2 : 2^(a + 2) * n ≤ 8 * B := by rw [hpow2, ← heq]; dsimp [B]; omega
  have s23 := shift_r4_from8 hp (B := B) (u := a + 2) (n := n) (by omega) hB hBn2 hm2 hfl below
  have hpow3 : 2^(a + 3) * n = 8 * (2^a * n) := by rw [pow_add]; ring
  have hm3 : (2^(a + 3) * n) % 9 = 8 := by rw [hpow3, ← heq]; omega
  have hBn3 : 2^(a + 3) * n ≤ 8 * B := by rw [hpow3, ← heq]; dsimp [B]; omega
  have s34 := shift_r8_from9 hp (B := B) (u := a + 3) (n := n) (by omega) hB hBn3 hm3 hfl below
  have s04 : P (1 + 2^a * n) ↔ P (1 + 2^(a + 4) * n) := by
    rw [show a + 3 + 1 = a + 4 by omega] at s34
    rw [show a + 2 + 1 = a + 3 by omega] at s23
    rw [show a + 1 + 1 = a + 2 by omega] at s12
    exact s01.trans (s12.trans (s23.trans s34))
  exact (src314 hp h a n heq).mpr s04

#print axioms W
#print axioms shift_r1_from6
#print axioms shift_r2_from7
#print axioms shift_r4_from8
#print axioms shift_r8_from9
#print axioms q303_from7
#print axioms q314_from6

end CollatzConjecture.ThreeDeepShiftRank

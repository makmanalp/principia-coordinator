import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.Row314CompSixRank
import Collatz.Community.Ledger.Row314CommonRank

/-! Crossed-donor (`Original54CrossedRank.Swapped`) callback reduction for both remaining row-314
callbacks (own height one `Shield` and companion five `Keep`), without duplicating
`Original54Crossed` or `Original54CrossedRank`.

1. `sparse_iff_not_swapped` and `two_callbacks_iff_not_swapped`: generic rank-preserving reductions
   attaching `¬ Swapped W (82 + 288 * h)` to the exact `Row314RebookedFootprints.Remaining`
   (`Row314TariffBottom.Sparse`) shape and to any split H1/H2 callback pair (such as
   `Row314CompSixCuts.open_steps_iff_two`).
2. `open_steps_iff_row_not_swapped`: immediate hosted open-step equivalence refining
   `Row314OwnThreeFourFive.open_steps_iff_row` by `¬ Swapped (Row314OwnThreeFourFive.weight L)`.
3. `swapped_compSixRank`: instantiates all 36 `Original54Crossed` cells (13 H1 + 23 H2) at
   `Row314CompSixRank.weight L` (the rank of `Row314CompSixCuts.open_steps_iff_two`).
4. `swapped_rebooked_h1` and `swapped_rebooked_h2`: instantiates the Rebooked-rank
   (`Row314FlexibleCriterion.Here Shield L`) fee conditions for any `ThreeRow314Price.weight`:
   - H1 cells (`v < 13`): `Swapped` holds whenever `B ∈ Shield` and `D ∈ Shield` (`price = 2^30`).
   - H2 cells (`13 ≤ v`): `Swapped` holds whenever `B ∈ Keep \ Floor` (`price ≥ 2^65`, covering both
     `Middle \ Floor` = `2^65` and `Keep \ (Floor ∪ Middle)` = `2^94`) and `D ∈ Shield` (`price = 2^30`),
     with a `> 2^35`-fold weight drop.
5. `rebooked_off_shield_obstruction` and `rebooked_h2_floor_obstruction`: exact fee obstructions
   showing `Swapped` fails at `Here Shield L` if `D ∉ Shield` (`price D ≥ 2^128`) with `price B ≤ 2^94`,
   or if H2 `B ∈ Floor` (`price B = 1`) with `price D ≥ 2^30`.
6. `all_cells_avoid_six_and_special`: every one of the 36 cells avoids all six `Row314CompSixCuts.Six`
   progressions and the special class `h % 32768 = 20871`. -/

namespace CollatzConjecture.Row314CrossedCallbackReduction

open ThreeLowPairRank (Q)
open Original54Crossed (B D cell)
open Original54CrossedRank (Swapped)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Exact shape of `Row314TariffBottom.Sparse` / `Row314RebookedFootprints.Remaining`. -/
def SparseCallback (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ h, ((h % 2 = 0 ∧ S (82 + 288 * h)) ∨ (h % 8 = 7 ∧ K (82 + 288 * h))) →
    h % 32768 ≠ 20871 → ¬ Six h → ¬ Row314CommonRank.Paid W h → ¬ Checked h →
    TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h)

/-- Same sparse callback with `¬ Swapped W (82 + 288 * h)` added to both surviving branches. -/
def SparseCallbackNotSwapped (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ h, ((h % 2 = 0 ∧ S (82 + 288 * h)) ∨ (h % 8 = 7 ∧ K (82 + 288 * h))) →
    h % 32768 ≠ 20871 → ¬ Six h → ¬ Row314CommonRank.Paid W h → ¬ Checked h →
    ¬ Swapped W (82 + 288 * h) →
    TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h)

/-- Rank-preserving crossed-donor reduction on the exact `Row314RebookedFootprints.Remaining` shape. -/
theorem sparse_iff_not_swapped {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop) :
    SparseCallback W S K Six Checked P ↔ SparseCallbackNotSwapped W S K Six Checked P := by
  constructor
  · intro orig h mask nspec nsix npaid nchk _ below
    exact orig h mask nspec nsix npaid nchk below
  · intro red h mask nspec nsix npaid nchk below
    by_cases hit : Swapped W (82 + 288 * h)
    · exact Original54CrossedRank.buy inv hit below
    · exact red h mask nspec nsix npaid nchk hit below

/-- Generic two-callback crossed-donor reduction (exact shape of split H1/H2 criteria such as
`Row314CompSixCuts.open_steps_iff_two`). -/
theorem two_callbacks_iff_not_swapped {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) (G1 G2 : ℕ → Prop) :
    ((∀ h, G1 h → TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h)) ∧
     (∀ h, G2 h → TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h))) ↔
    ((∀ h, G1 h → ¬ Swapped W (82 + 288 * h) →
        TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h)) ∧
     (∀ h, G2 h → ¬ Swapped W (82 + 288 * h) →
        TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h))) :=
  and_congr (Original54CrossedRank.guarded_iff inv W G1) (Original54CrossedRank.guarded_iff inv W G2)

/-- Hosted `Row314OwnThreeFourFive.Row314` refined by `¬ Swapped`. -/
def Row314NotSwapped (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬ (2 ^ 6 ∣ 46 + 162 * h ∨ 2 ^ 7 ∣ 56 + 216 * h ∨
    ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19) →
    h % 8 ≠ 5 → h % 16 ≠ 1 → h % 32 ≠ 9 → h % 32768 ≠ 20871 →
    ¬ Swapped (Row314OwnThreeFourFive.weight L) (82 + 288 * h) →
    TriplingAgreementBelowWith (Row314OwnThreeFourFive.weight L) P (82 + 288 * h) →
    Q P (82 + 288 * h)

theorem open_steps_iff_row_not_swapped {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Row314NotSwapped L ReachesOne := by
  rw [Row314OwnThreeFourFive.open_steps_iff_row big]
  constructor
  · intro orig h g h8 h16 h32 hsp _ below
    exact orig h g h8 h16 h32 hsp below
  · intro red h g h8 h16 h32 hsp below
    by_cases hit : Swapped (Row314OwnThreeFourFive.weight L) (82 + 288 * h)
    · exact Original54CrossedRank.buy invariant hit below
    · exact red h g h8 h16 h32 hsp hit below

private theorem only_one_or_compFive {h : ℕ}
    (guard : Row314CommonRank.Guard h)
    (h3 : h % 16 ≠ 3) (h5 : h % 8 ≠ 5) (h1 : h % 16 ≠ 1) (h9 : h % 32 ≠ 9) :
    h % 2 = 0 ∨ h % 8 = 7 := by
  by_contra bad
  have h25_or_11 : h % 32 = 25 ∨ h % 16 = 11 := by omega
  rcases h25_or_11 with h25 | h11
  · exact guard (Or.inl ⟨64 + 81 * (h / 32), by omega⟩)
  · exact guard (Or.inr (Or.inl ⟨19 + 27 * (h / 16), by omega⟩))

/-- Two-callback successor criterion directly on the hosted `Row314CompSixRank.weight L`:
both remaining callbacks (`h % 2 = 0` own height one, and `h % 8 = 7` companion five) carry both
`¬ Row314CommonRank.Paid` and `¬ Swapped`. -/
theorem open_steps_iff_two_not_swapped {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ((∀ h, h % 2 = 0 → Row314CommonRank.Guard h →
          ¬ Row314CommonRank.Paid (Row314CompSixRank.weight L) h →
          ¬ Swapped (Row314CompSixRank.weight L) (82 + 288 * h) →
          TriplingAgreementBelowWith (Row314CompSixRank.weight L) ReachesOne (82 + 288 * h) →
          Q ReachesOne (82 + 288 * h)) ∧
       (∀ h, h % 8 = 7 → Row314CommonRank.Guard h → h % 32768 ≠ 20871 →
          ¬ Row314CommonRank.Paid (Row314CompSixRank.weight L) h →
          ¬ Swapped (Row314CompSixRank.weight L) (82 + 288 * h) →
          TriplingAgreementBelowWith (Row314CompSixRank.weight L) ReachesOne (82 + 288 * h) →
          Q ReachesOne (82 + 288 * h))) := by
  rw [Row314CompSixRank.open_steps_iff_row big]
  constructor
  · intro row
    exact ⟨fun h he g _ _ below => row h g (by omega) (by omega) (by omega) (by omega) (by omega) below,
           fun h h7 g hsp _ _ below => row h g (by omega) (by omega) (by omega) (by omega) hsp below⟩
  · rintro ⟨c1, c2⟩ h g h3 h5 h1 h9 hsp below
    by_cases hp : Row314CommonRank.Paid (Row314CompSixRank.weight L) h
    · exact Row314CommonRank.pay invariant hp below
    by_cases hs : Swapped (Row314CompSixRank.weight L) (82 + 288 * h)
    · exact Original54CrossedRank.buy invariant hs below
    rcases only_one_or_compFive g h3 h5 h1 h9 with he | h7
    · exact c1 h he g hp hs below
    · exact c2 h h7 g hsp hp hs below

/-- All 36 `Original54Crossed` cells (13 H1 + 23 H2) are `Swapped` at `Row314CompSixRank.weight L`
(the exact rank of `Row314CompSixCuts.open_steps_iff_two`). -/
theorem swapped_compSixRank (L : ℕ) (v : Fin 36) (q : ℕ) :
    Swapped (Row314CompSixRank.weight L) (B v q) := by
  obtain ⟨row, don, mpos, _⟩ := Original54Crossed.rows v q
  have nsp := Original54Crossed.nonspecial v q
  have hB1 : Row314CompSixRank.price (B v q) = 1 := by
    unfold Row314CompSixRank.price Row314OwnThreeFourFive.Raised
    rcases row with ⟨h1, _⟩ | ⟨h2, _⟩
    · simp only [show ¬((B v q) % 2304 = 1522 ∨ (B v q) % 4608 = 370 ∨ (B v q) % 9216 = 2674 ∨
        (B v q) % 9437184 = 6010930) by omega,
        show ¬((B v q) % 4608 = 946) by omega, ↓reduceIte]
    · simp only [show ¬((B v q) % 2304 = 1522 ∨ (B v q) % 4608 = 370 ∨ (B v q) % 9216 = 2674 ∨
        (B v q) % 9437184 = 6010930) by omega,
        show ¬((B v q) % 4608 = 946) by omega, ↓reduceIte]
  have hD1 : Row314CompSixRank.price (D v q) = 1 := by
    unfold Row314CompSixRank.price Row314OwnThreeFourFive.Raised
    simp only [show ¬((D v q) % 2304 = 1522 ∨ (D v q) % 4608 = 370 ∨ (D v q) % 9216 = 2674 ∨
      (D v q) % 9437184 = 6010930) by omega,
      show ¬((D v q) % 4608 = 946) by omega, ↓reduceIte]
  exact Original54CrossedRank.weighted L Row314CompSixRank.ceiling Row314CompSixRank.price v q
    (by rw [hB1]; decide) (by rw [hB1, hD1]; omega)

/-- Rebooked-rank H1 (`Shield × Shield`) instantiation: for any `ThreeRow314Price.weight`,
if both `B v q` and `D v q` lie in `Shield` (fee `low = 2^30`), then `Swapped` holds. -/
theorem swapped_rebooked_h1 (L M : ℕ) (price : ℕ → ℕ) (v : Fin 36) (q : ℕ)
    (hB : price (B v q) = 2 ^ 30) (hD : price (D v q) = 2 ^ 30) :
    Swapped (ThreeRow314Price.weight L price M) (B v q) := by
  obtain ⟨_, _, mpos, _⟩ := Original54Crossed.rows v q
  exact Original54CrossedRank.weighted L M price v q (by rw [hB]; positivity)
    (by rw [hB, hD]; exact Nat.le_mul_of_pos_left _ mpos)

/-- Rebooked-rank H2 companion-five (`(Keep \ Floor) × Shield`) instantiation: for any
`ThreeRow314Price.weight`, whenever `B v q` has fee `≥ 2^65` (covering both `Middle \ Floor` = `2^65`
and `Keep \ (Floor ∪ Middle)` = `2^94`) and `D v q ∈ Shield` (fee `2^30`), `Swapped` holds. -/
theorem swapped_rebooked_h2 (L M : ℕ) (price : ℕ → ℕ) (v : Fin 36) (q : ℕ)
    (hB : 2 ^ 65 ≤ price (B v q)) (hD : price (D v q) = 2 ^ 30) :
    Swapped (ThreeRow314Price.weight L price M) (B v q) := by
  obtain ⟨_, _, mpos, _⟩ := Original54Crossed.rows v q
  have hpos : 0 < price (B v q) := lt_of_lt_of_le (by positivity) hB
  have hle : price (D v q) ≤ price (B v q) := by
    rw [hD]
    exact le_trans (by norm_num) hB
  exact Original54CrossedRank.weighted L M price v q hpos
    (le_trans hle (Nat.le_mul_of_pos_left _ mpos))

private theorem upper_ratio_check : ∀ v : Fin 36,
    let r := cell v
    r.b < 480 * r.d ∧ r.bs ≤ 480 * r.ds ∧
    (13 ≤ v.val → r.b < 285 * r.d ∧ r.bs ≤ 285 * r.ds) := by
  decide +kernel

theorem cell_upper_ratio (v : Fin 36) (q : ℕ) : B v q < 480 * D v q := by
  obtain ⟨hb, hbs, _⟩ := upper_ratio_check v
  have hq := Nat.mul_le_mul_right q hbs
  unfold B D
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

theorem cell_h2_upper_ratio (v : Fin 36) (hv : 13 ≤ v.val) (q : ℕ) : B v q < 285 * D v q := by
  obtain ⟨_, _, hh2⟩ := upper_ratio_check v
  obtain ⟨hb, hbs⟩ := hh2 hv
  have hq := Nat.mul_le_mul_right q hbs
  unfold B D
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- Exact Rebooked-rank off-`Shield` helper obstruction: since every `Row314OwnOneFullGradeTable`
grade is `≥ 1` (`factor 1 = 2^128`) and `B v q < 480 * D v q`, any off-`Shield` helper `D`
(`2^128 ≤ pD`) fails `pD * D v q < pB * B v q` against every `Shield` or `Keep` caller (`pB ≤ 2^94`). -/
theorem rebooked_off_shield_obstruction (v : Fin 36) (q : ℕ) {pB pD : ℕ}
    (hB : pB ≤ 2 ^ 94) (hD : 2 ^ 128 ≤ pD) :
    ¬ (pD * D v q < pB * B v q) := by
  have hlt : B v q < 480 * D v q := cell_upper_ratio v q
  have hmul : pB * B v q ≤ 2 ^ 94 * (480 * D v q) :=
    le_trans (Nat.mul_le_mul_right _ hB) (Nat.mul_le_mul_left _ hlt.le)
  have hcoef : 2 ^ 94 * 480 ≤ pD := le_trans (by norm_num) hD
  have hbound : 2 ^ 94 * (480 * D v q) ≤ pD * D v q := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hcoef
  omega

/-- Exact Rebooked-rank `Floor LowDonors` obstruction on H2 callers (`price B = 1`): since every
H1 helper has fee `≥ 2^30` and `B v q < 285 * D v q`, `pD * D v q < 1 * B v q` fails. -/
theorem rebooked_h2_floor_obstruction (v : Fin 36) (hv : 13 ≤ v.val) (q : ℕ) {pD : ℕ}
    (hD : 2 ^ 30 ≤ pD) :
    ¬ (pD * D v q < 1 * B v q) := by
  have hlt : B v q < 285 * D v q := cell_h2_upper_ratio v hv q
  have hcoef : 285 ≤ pD := le_trans (by norm_num) hD
  have hbound : 285 * D v q ≤ pD * D v q := Nat.mul_le_mul_right _ hcoef
  omega

private theorem ap_disjoint {a s r m : ℕ} (h : a % Nat.gcd s m ≠ r % Nat.gcd s m) (q t : ℕ) :
    a + s * q ≠ r + m * t := by
  intro eq
  set g := Nat.gcd s m with hg
  have hs : g ∣ s := hg ▸ Nat.gcd_dvd_left s m
  have hm : g ∣ m := hg ▸ Nat.gcd_dvd_right s m
  have h1 : (a + s * q) % g = a % g := by
    obtain ⟨k, hk⟩ := hs
    rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have h2 : (r + m * t) % g = r % g := by
    obtain ⟨k, hk⟩ := hm
    rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  exact h (by rw [← h1, eq, h2])

private theorem six_disjoint_check : ∀ v : Fin 36,
    let r := cell v
    let a := (r.b - 82) / 288
    let s := r.bs / 288
    82 + 288 * a = r.b ∧ 288 * s = r.bs ∧
    a % Nat.gcd s 512 ≠ 226 % Nat.gcd s 512 ∧
    a % Nat.gcd s 2048 ≠ 307 % Nat.gcd s 2048 ∧
    a % Nat.gcd s 8192 ≠ 4775 % Nat.gcd s 8192 ∧
    a % Nat.gcd s 9216 ≠ 6661 % Nat.gcd s 9216 ∧
    a % Nat.gcd s 20736 ≠ 3921 % Nat.gcd s 20736 ∧
    a % Nat.gcd s 73728 ≠ 937 % Nat.gcd s 73728 ∧
    a % Nat.gcd s 32768 ≠ 20871 % Nat.gcd s 32768 := by
  decide +kernel

/-- Every one of the 36 `Original54Crossed` cells avoids all six explicit `Row314CompSixCuts.Six`
progressions and the special class `h % 32768 = 20871`. -/
theorem all_cells_avoid_six_and_special (v : Fin 36) (q : ℕ) :
    let h := (B v q - 82) / 288
    B v q = 82 + 288 * h ∧
    h % 32768 ≠ 20871 ∧
    ¬ (∃ t, h = 226 + 512 * t ∨ h = 307 + 2048 * t ∨ h = 4775 + 8192 * t ∨
            h = 6661 + 9216 * t ∨ h = 3921 + 20736 * t ∨ h = 937 + 73728 * t) := by
  obtain ⟨hb, hbs, h1, h2, h3, h4, h5, h6, hsp⟩ := six_disjoint_check v
  have hB : B v q = 82 + 288 * (((cell v).b - 82) / 288 + (cell v).bs / 288 * q) := by
    unfold B
    calc (cell v).b + (cell v).bs * q
        = (82 + 288 * (((cell v).b - 82) / 288)) + (288 * ((cell v).bs / 288)) * q := by
          rw [hb, hbs]
      _ = 82 + 288 * (((cell v).b - 82) / 288 + (cell v).bs / 288 * q) := by ring
  have hform' : (B v q - 82) / 288 = ((cell v).b - 82) / 288 + (cell v).bs / 288 * q := by
    rw [hB, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨by rw [hform']; exact hB, ?_, ?_⟩
  · intro bad
    have hsp' := ap_disjoint hsp q (((B v q - 82) / 288) / 32768)
    rw [← hform'] at hsp'
    omega
  · rintro ⟨t, e | e | e | e | e | e⟩
    · exact ap_disjoint h1 q t (hform'.symm.trans e)
    · exact ap_disjoint h2 q t (hform'.symm.trans e)
    · exact ap_disjoint h3 q t (hform'.symm.trans e)
    · exact ap_disjoint h4 q t (hform'.symm.trans e)
    · exact ap_disjoint h5 q t (hform'.symm.trans e)
    · exact ap_disjoint h6 q t (hform'.symm.trans e)

#print axioms sparse_iff_not_swapped
#print axioms two_callbacks_iff_not_swapped
#print axioms open_steps_iff_row_not_swapped
#print axioms open_steps_iff_two_not_swapped
#print axioms swapped_compSixRank
#print axioms swapped_rebooked_h1
#print axioms swapped_rebooked_h2
#print axioms cell_upper_ratio
#print axioms cell_h2_upper_ratio
#print axioms rebooked_off_shield_obstruction
#print axioms rebooked_h2_floor_obstruction
#print axioms all_cells_avoid_six_and_special

end CollatzConjecture.Row314CrossedCallbackReduction

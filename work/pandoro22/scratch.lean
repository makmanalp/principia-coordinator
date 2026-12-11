import Collatz.Community.Ledger.Row314RebookedCrossedCells1533Fees

/-!
# Every crossed caller with a protected helper leaves the Rebooked callback

Generalizes `Row314RebookedCrossedCells1533` / `Row314RebookedCrossedCells1533Fees`
(@mali, checks 74b33d39 / b6e221fc; notes n-92a9622206, n-e47d1dfbd9) from three H2
progressions to every `Original54Crossed` cell, at the actual Rebooked rank
`Row314FlexibleCriterion.Here Row314RebookedFootprints.Shield L`.

Key observation: at the Rebooked price `fee`, the caller side is automatic.
* H1 cells (`v < 13`): `B v q ≡ 82 mod 576`, so `fee (B v q)` is `2^30` (in `Shield`) or a
  grade factor `2^(96+32k)`; either way `≥ 2^30`. No `Shield` membership of `B` is needed.
* H2 cells (`13 ≤ v`): `B v q ≡ 2098 mod 2304` and never `Raised`
  (`Original54Crossed.nonspecial`), so off `Floor LowDonors` the fee is `≥ 2^65`.
So the crossed comparison `Original54CrossedRank.weighted` buys the caller as soon as the helper
`D v q` is in `Shield` (fee `2^30`), plus `¬ Floor` for H2.

`Bought h` says exactly that; `open_steps_iff_bought` / `collatz_iff_bought` add `¬ Bought h` to the
Rebooked callback (all other guards kept: special class, Six, Paid, Checked), unconditionally and
at the same rank. `cut_bought` shows the three families of `Row314RebookedCrossedCells1533` are
contained in `Bought`. Explicit whole families inside `Bought` (helper a `LegacyH1` seed):
H1 cells 4, 5, 7, 8, 9, 10 (21 progressions, e.g. cell 9 at `q ≡ 6 mod 8`, `5, 14 mod 27`),
H2 cells 15, 16, 17, 21, 23, 30, 32 (one progression each), cell 25 at every `q`, and
cell 33 at every `q ≢ 22 mod 27`.
-/

namespace CollatzConjecture.Row314RebookedCrossedShield

open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open Original54Crossed (B D cell)
open Original54CrossedRank (Swapped)
open Row314CrossedCallbackReduction (SparseCallback)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors GradedDonors Checked)
open Row314RebookedCrossedCells1533Fees (fee avoid avoid' mod_affine sep not_low CallerOK
  caller_not_floor stratified_ge)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

/-- A row-314 caller index whose caller is a crossed `B v q` with protected helper `D v q`
(and, on the H2 cells, a caller off `Floor LowDonors`). -/
def Bought (h : ℕ) : Prop := ∃ (v : Fin 36) (q : ℕ), B v q = 82 + 288 * h ∧
  Row314RebookedFootprints.Shield (D v q) ∧
  (13 ≤ v.val → ¬ Row314StratifiedPrice.Floor LowDonors (B v q))

/-! ## Fees at the crossed pair -/

theorem fee_D (v : Fin 36) (q : ℕ) (hit : Row314RebookedFootprints.Shield (D v q)) :
    fee (D v q) = 2 ^ 30 :=
  (Row314FlexiblePrice.at_low grade (Original54Crossed.rows v q).2.1 hit).trans rfl

theorem fee_B_h1 (v : Fin 36) (q : ℕ) (hv : v.val < 13) : 2 ^ 30 ≤ fee (B v q) := by
  classical
  have one : B v q % 576 = 82 := by
    rcases (Original54Crossed.rows v q).1 with ⟨e, _⟩ | ⟨_, h⟩
    · exact e
    · omega
  show 2 ^ 30 ≤ Row314FlexiblePrice.price Row314RebookedFootprints.Shield LowDonors GradedDonors
    grade (B v q)
  by_cases hit : Row314RebookedFootprints.Shield (B v q)
  · rw [Row314FlexiblePrice.at_low grade one hit]; exact le_of_eq rfl
  · rw [Row314FlexiblePrice.at_grade grade one hit]
    show 2 ^ 30 ≤ 2 ^ (96 + 32 * min 15 (grade (Row314FootRank.idx (B v q))))
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem not_raised_h2 {b : ℕ} (five : b % 2304 = 2098) (ns : b % 9437184 ≠ 6010930) :
    ¬ Row314OwnThreeFourFive.Raised b := by
  unfold Row314OwnThreeFourFive.Raised
  omega

theorem fee_B_h2 (v : Fin 36) (q : ℕ) (hv : 13 ≤ v.val)
    (nf : ¬ Row314StratifiedPrice.Floor LowDonors (B v q)) : 2 ^ 65 ≤ fee (B v q) := by
  have five : B v q % 2304 = 2098 := by
    rcases (Original54Crossed.rows v q).1 with ⟨_, h⟩ | ⟨e, _⟩
    · omega
    · exact e
  show 2 ^ 65 ≤ Row314FlexiblePrice.price Row314RebookedFootprints.Shield LowDonors GradedDonors
    grade (B v q)
  rw [Row314FlexiblePrice.at_not_one grade (by omega)]
  exact stratified_ge grade five (not_raised_h2 five (Original54Crossed.nonspecial v q)) nf

/-- Every `Bought` caller is `Swapped` at any `ThreeRow314Price.weight L fee M`. -/
theorem swapped_of_bought (L M : ℕ) {h : ℕ} (hb : Bought h) :
    Swapped (ThreeRow314Price.weight L fee M) (82 + 288 * h) := by
  obtain ⟨v, q, e, sh, fl⟩ := hb
  rw [← e]
  have hD := fee_D v q sh
  have hB : 2 ^ 30 ≤ fee (B v q) := by
    by_cases hv : v.val < 13
    · exact fee_B_h1 v q hv
    · exact le_trans (by norm_num) (fee_B_h2 v q (by omega) (fl (by omega)))
  obtain ⟨_, _, mpos, _⟩ := Original54Crossed.rows v q
  exact Original54CrossedRank.weighted L M fee v q (lt_of_lt_of_le (by positivity) hB)
    (by rw [hD]; exact le_trans hB (Nat.le_mul_of_pos_left _ mpos))

/-! ## The callback with `Bought` removed -/

/-- The sparse (Rebooked `Remaining`) callback with every `Bought` caller removed. -/
def SparseCallbackBought (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ h, ((h % 2 = 0 ∧ S (82 + 288 * h)) ∨ (h % 8 = 7 ∧ K (82 + 288 * h))) →
    h % 32768 ≠ 20871 → ¬ Six h → ¬ Row314CommonRank.Paid W h → ¬ Checked h → ¬ Bought h →
    TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h)

theorem sparse_iff_bought {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop)
    (buy : ∀ h, Bought h → Swapped W (82 + 288 * h)) :
    SparseCallback W S K Six Checked P ↔ SparseCallbackBought W S K Six Checked P := by
  constructor
  · intro orig h mask nspec nsix npaid nchk _ below
    exact orig h mask nspec nsix npaid nchk below
  · intro red h mask nspec nsix npaid nchk below
    by_cases hit : Bought h
    · exact Original54CrossedRank.buy inv (buy h hit) below
    · exact red h mask nspec nsix npaid nchk hit below

/-- The Rebooked open-step equivalence with every `Bought` caller removed. -/
theorem open_steps_iff_bought {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      SparseCallbackBought (Row314FlexibleCriterion.Here Row314RebookedFootprints.Shield L)
        Row314RebookedFootprints.Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors)
        Row314CompSixCuts.Six Checked ReachesOne :=
  (Row314RebookedFootprints.open_steps_iff_remaining big).trans
    (sparse_iff_bought invariant
      (ThreeRow314Price.weight L fee (Row314TariffBottom.ceiling Row314FootRank.high))
      Row314RebookedFootprints.Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors)
      Row314CompSixCuts.Six Checked
      (fun _ hb => swapped_of_bought L (Row314TariffBottom.ceiling Row314FootRank.high) hb))

/-- Same, for `∀ n > 0, ReachesOne n`. -/
theorem collatz_iff_bought {L : ℕ} (big : 2 ^ 77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      SparseCallbackBought (Row314FlexibleCriterion.Here Row314RebookedFootprints.Shield L)
        Row314RebookedFootprints.Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors)
        Row314CompSixCuts.Six Checked ReachesOne :=
  (Row314RebookedFootprints.collatz_iff_remaining big).trans
    (sparse_iff_bought invariant
      (ThreeRow314Price.weight L fee (Row314TariffBottom.ceiling Row314FootRank.high))
      Row314RebookedFootprints.Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors)
      Row314CompSixCuts.Six Checked
      (fun _ hb => swapped_of_bought L (Row314TariffBottom.ceiling Row314FootRank.high) hb))

open Row314RebookedCrossedCells1533 Row314RebookedCrossedCells1533Fees in
/-- The three `Row314RebookedCrossedCells1533` families are inside `Bought`. -/
theorem cut_bought {h : ℕ} (hc : Row314RebookedCrossedCells1533.Cut h) : Bought h := by
  obtain ⟨t, e | e | e⟩ := hc <;> subst e
  · refine ⟨15, addr15 t, caller15 t, ?_, fun _ => ?_⟩
    · rw [helper15]; exact Row314RebookedFootprints.Shield.seed (Or.inl (legacy15 t))
    · rw [caller15']; exact caller_not_floor ok15 not_low15 t
  · refine ⟨33, addr33a t, caller33a t, ?_, fun _ => ?_⟩
    · rw [helper33a]
      exact Row314RebookedFootprints.Shield.seed (Or.inl (legacy33 _ t (by decide) (by decide)))
    · rw [caller33a']; exact caller_not_floor ok33a not_low33a t
  · refine ⟨33, addr33b t, caller33b t, ?_, fun _ => ?_⟩
    · rw [helper33b]
      exact Row314RebookedFootprints.Shield.seed (Or.inl (legacy33 _ t (by decide) (by decide)))
    · rw [caller33b']; exact caller_not_floor ok33b not_low33b t

/-! ## Explicit whole families inside `Bought` -/

theorem legacy_of {gs : List Gate} (known : Row314FootRank.CompanionBook gs)
    (other : Row314RebookCompSix.seeds gs ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28)
    (g : Gate) (mem : g ∈ gs) {c m : ℕ} (h576 : c % 576 = 82) (hm576 : m % 576 = 0)
    (hs : m % g.form.slope = 0) (hc : c % g.form.slope = g.form.constant % g.form.slope)
    (z : ℕ) : Row314RebookCompSix.LegacyH1 (c + m * z) :=
  ⟨mod_affine hm576 h576 z, gs, known, other, g, mem, mod_affine hs hc z⟩

theorem bought_h1 {v : Fin 36} {q h : ℕ} (e : B v q = 82 + 288 * h) (hv : v.val < 13)
    (leg : Row314RebookCompSix.LegacyH1 (D v q)) : Bought h :=
  ⟨v, q, e, Row314RebookedFootprints.Shield.seed (Or.inl leg), fun h' => absurd h' (by omega)⟩

/-- Caller progressions of the explicit H2 families (the last is all of cell 33). -/
def progs : List (ℕ × ℕ) := [
  (13578950962, 77309411328),
  (10504783931698, 39582418599936),
  (2553020492032306, 6086724572676096),
  (17034328735282, 19791209299968),
  (8298569223730, 9895604649984),
  (143436361358386, 1266637395197952),
  (9816740172015922, 10271347716390912),
  (47426030120081373490, 84142880492674351104),
  (152817770515762, 316659348799488)]

def sepH2 (g : Gate) : Bool := progs.all (fun p => sep p.1 p.2 g)

theorem sepH2_known : ∀ gs, Row314JointCheap.Known gs → ∀ g ∈ gs, sepH2 g = true := by
  intro gs k
  cases k <;> decide +kernel

theorem sepH2_path : ∀ rs, Row314JointInterior.PathData rs → ∀ r ∈ rs, sepH2 r.gate = true := by
  intro rs k
  cases k <;> decide +kernel

theorem low_of {b0 m : ℕ} (mem : (b0, m) ∈ progs) (z : ℕ) : ¬ LowDonors (b0 + m * z) :=
  not_low (fun gs k g hg => List.all_eq_true.mp (sepH2_known gs k g hg) (b0, m) mem)
    (fun rs k r hr => List.all_eq_true.mp (sepH2_path rs k r hr) (b0, m) mem) z

theorem caller_c9_0 (z : ℕ) : B 9 (6 + 8 * z) = 82 + 288 * (875110 + 1048576 * z) := by
  change 25539346 + 37748736 * (6 + 8 * z) = _
  ring

theorem helper_c9_0 (z : ℕ) : D 9 (6 + 8 * z) = 212651794 + 254803968 * z := by
  change 21548818 + 31850496 * (6 + 8 * z) = _
  ring

/-- Cell 9, `q = 6 + 8 * z` (helper via `b729_367[23]`). -/
theorem bought_c9_0 (z : ℕ) : Bought (875110 + 1048576 * z) := by
  refine bought_h1 (v := 9) (caller_c9_0 z) (by decide) ?_
  rw [helper_c9_0]
  exact legacy_of .of729_367 (by decide +kernel) (Row314FootRank.b729_367[23]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c15 (z : ℕ) : B 15 (359 + 2048 * z) = 82 + 288 * (47149135 + 268435456 * z) := by
  change 27154738 + 37748736 * (359 + 2048 * z) = _
  ring

theorem callerB_c15 (z : ℕ) : B 15 (359 + 2048 * z) = 13578950962 + 77309411328 * z := by
  change 27154738 + 37748736 * (359 + 2048 * z) = _
  ring

theorem helper_c15 (z : ℕ) : D 15 (359 + 2048 * z) = 134264530 + 764411904 * z := by
  change 268498 + 373248 * (359 + 2048 * z) = _
  ring

theorem ok_c15 : CallerOK 13578950962 77309411328 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cell 15, `q = 359 + 2048 * z` (helper via `b243_55[0]`). -/
theorem bought_c15 (z : ℕ) : Bought (47149135 + 268435456 * z) := by
  refine ⟨15, _, caller_c15 z, Row314RebookedFootprints.Shield.seed (Or.inl ?_), fun _ => ?_⟩
  · rw [helper_c15]
    exact legacy_of .of243_55 (by decide +kernel) (Row314FootRank.b243_55[0]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  · rw [callerB_c15]
    exact caller_not_floor ok_c15 (low_of (by decide +kernel)) z

/-! ## Cell 33 at every `q ≢ 22 mod 27` -/

theorem split27 (b bs q : ℕ) : b + bs * q = (b + bs * (q % 27)) + (bs * 27) * (q / 27) := by
  conv_lhs => rw [← Nat.mod_add_div q 27]
  ring

theorem image33 (q : ℕ) (hq : q % 27 ≠ 22) :
    (152817770515762 + 316659348799488 * q) % 497664 ≠ 290098 := by
  have table : ∀ r, r < 27 → r ≠ 22 →
      (152817770515762 + 316659348799488 * r) % 497664 ≠ 290098 := by decide +kernel
  rw [split27 152817770515762 316659348799488 q]
  have e := mod_affine (c := 152817770515762 + 316659348799488 * (q % 27))
    (m := 316659348799488 * 27) (s := 497664) (by decide +kernel) rfl (q / 27)
  rw [e]
  exact table _ (Nat.mod_lt _ (by decide)) hq

theorem caller33 (q : ℕ) : B 33 q = 82 + 288 * (530617258735 + 1099511627776 * q) := by
  change 152817770515762 + 316659348799488 * q = _
  ring

/-- Cell 33 at every `q ≢ 22 mod 27` (helper via `b729_491[12]` for every `q`). -/
theorem bought_c33 (q : ℕ) (hq : q % 27 ≠ 22) :
    Bought (530617258735 + 1099511627776 * q) := by
  refine ⟨33, q, caller33 q, Row314RebookedFootprints.Shield.seed (Or.inl ?_), fun _ => ?_⟩
  · rw [show D 33 q = 45897097428370 + 95105071448064 * q from rfl]
    exact legacy_of .of729_491 (by decide +kernel) (Row314FootRank.b729_491[12]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) q
  · change ¬ Row314StratifiedPrice.Floor LowDonors (152817770515762 + 316659348799488 * q)
    rintro (hit | ⟨u, e, _⟩ | ⟨u, e, _⟩)
    · exact low_of (by decide +kernel) q hit
    · apply avoid' (b0 := 152817770515762) (m := 316659348799488) (s := 82944) (k := 36658)
        (by decide +kernel) (by decide) q
      rw [e]
      show (82 + 288 * (127 + 288 * u)) % 82944 = 36658
      omega
    · apply image33 q hq
      rw [e]
      show (82 + 288 * (1007 + 1728 * u)) % 497664 = 290098
      omega


end CollatzConjecture.Row314RebookedCrossedShield

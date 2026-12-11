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

theorem caller_c4_0 (z : ℕ) : B 4 (2 + 8 * z) = 82 + 288 * (145947730 + 536870912 * z) := by
  change 3378240658 + 19327352832 * (2 + 8 * z) = _
  ring

theorem helper_c4_0 (z : ℕ) : D 4 (2 + 8 * z) = 5610721042 + 20639121408 * z := by
  change 450940690 + 2579890176 * (2 + 8 * z) = _
  ring

/-- Cell 4, `q = 2 + 8 * z` (helper via `b243_43[20]`). -/
theorem bought_c4_0 (z : ℕ) : Bought (145947730 + 536870912 * z) := by
  refine bought_h1 (v := 4) (caller_c4_0 z) (by decide) ?_
  rw [helper_c4_0]
  exact legacy_of .of243_43 (by decide +kernel) (Row314FootRank.b243_43[20]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c5_0 (z : ℕ) : B 5 (952 + 1024 * z) = 82 + 288 * (8181963605848 + 8796093022208 * z) := by
  change 1251611788114 + 2473901162496 * (952 + 1024 * z) = _
  ring

theorem helper_c5_0 (z : ℕ) : D 5 (952 + 1024 * z) = 447853984289938 + 481469424205824 * z := by
  change 237878973586 + 470184984576 * (952 + 1024 * z) = _
  ring

/-- Cell 5, `q = 952 + 1024 * z` (helper via `b243_211[1]`). -/
theorem bought_c5_0 (z : ℕ) : Bought (8181963605848 + 8796093022208 * z) := by
  refine bought_h1 (v := 5) (caller_c5_0 z) (by decide) ?_
  rw [helper_c5_0]
  exact legacy_of .of243_211 (by decide +kernel) (Row314FootRank.b243_211[1]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c5_1 (z : ℕ) : B 5 (1871 + 2048 * z) = 82 + 288 * (16076113495896 + 17592186044416 * z) := by
  change 1251611788114 + 2473901162496 * (1871 + 2048 * z) = _
  ring

theorem helper_c5_1 (z : ℕ) : D 5 (1871 + 2048 * z) = 879953985115282 + 962938848411648 * z := by
  change 237878973586 + 470184984576 * (1871 + 2048 * z) = _
  ring

/-- Cell 5, `q = 1871 + 2048 * z` (helper via `b729_176[1]`). -/
theorem bought_c5_1 (z : ℕ) : Bought (16076113495896 + 17592186044416 * z) := by
  refine bought_h1 (v := 5) (caller_c5_1 z) (by decide) ?_
  rw [helper_c5_1]
  exact legacy_of .of729_176 (by decide +kernel) (Row314FootRank.b729_176[1]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c5_2 (z : ℕ) : B 5 (2042 + 2048 * z) = 82 + 288 * (17544992311128 + 17592186044416 * z) := by
  change 1251611788114 + 2473901162496 * (2042 + 2048 * z) = _
  ring

theorem helper_c5_2 (z : ℕ) : D 5 (2042 + 2048 * z) = 960355617477778 + 962938848411648 * z := by
  change 237878973586 + 470184984576 * (2042 + 2048 * z) = _
  ring

/-- Cell 5, `q = 2042 + 2048 * z` (helper via `b243_239[0]`). -/
theorem bought_c5_2 (z : ℕ) : Bought (17544992311128 + 17592186044416 * z) := by
  refine bought_h1 (v := 5) (caller_c5_2 z) (by decide) ?_
  rw [helper_c5_2]
  exact legacy_of .of243_239 (by decide +kernel) (Row314FootRank.b243_239[0]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c5_3 (z : ℕ) : B 5 (1203 + 8192 * z) = 82 + 288 * (10338037188440 + 70368744177664 * z) := by
  change 1251611788114 + 2473901162496 * (1203 + 8192 * z) = _
  ring

theorem helper_c5_3 (z : ℕ) : D 5 (1203 + 8192 * z) = 565870415418514 + 3851755393646592 * z := by
  change 237878973586 + 470184984576 * (1203 + 8192 * z) = _
  ring

/-- Cell 5, `q = 1203 + 8192 * z` (helper via `b2187_1596[1]`). -/
theorem bought_c5_3 (z : ℕ) : Bought (10338037188440 + 70368744177664 * z) := by
  refine bought_h1 (v := 5) (caller_c5_3 z) (by decide) ?_
  rw [helper_c5_3]
  exact legacy_of .of2187_1596 (by decide +kernel) (Row314FootRank.b2187_1596[1]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c5_4 (z : ℕ) : B 5 (4735 + 8192 * z) = 82 + 288 * (40677686167384 + 70368744177664 * z) := by
  change 1251611788114 + 2473901162496 * (4735 + 8192 * z) = _
  ring

theorem helper_c5_4 (z : ℕ) : D 5 (4735 + 8192 * z) = 2226563780940946 + 3851755393646592 * z := by
  change 237878973586 + 470184984576 * (4735 + 8192 * z) = _
  ring

/-- Cell 5, `q = 4735 + 8192 * z` (helper via `b243_201[1]`). -/
theorem bought_c5_4 (z : ℕ) : Bought (40677686167384 + 70368744177664 * z) := by
  refine bought_h1 (v := 5) (caller_c5_4 z) (by decide) ?_
  rw [helper_c5_4]
  exact legacy_of .of243_201 (by decide +kernel) (Row314FootRank.b243_201[1]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c5_5 (z : ℕ) : B 5 (9608 + 16384 * z) = 82 + 288 * (82536437434200 + 140737488355328 * z) := by
  change 1251611788114 + 2473901162496 * (9608 + 16384 * z) = _
  ring

theorem helper_c5_5 (z : ℕ) : D 5 (9608 + 16384 * z) = 4517775210779794 + 7703510787293184 * z := by
  change 237878973586 + 470184984576 * (9608 + 16384 * z) = _
  ring

/-- Cell 5, `q = 9608 + 16384 * z` (helper via `b243_83[1]`). -/
theorem bought_c5_5 (z : ℕ) : Bought (82536437434200 + 140737488355328 * z) := by
  refine bought_h1 (v := 5) (caller_c5_5 z) (by decide) ?_
  rw [helper_c5_5]
  exact legacy_of .of243_83 (by decide +kernel) (Row314FootRank.b243_83[1]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c5_6 (z : ℕ) : B 5 (10292 + 65536 * z) = 82 + 288 * (88411952695128 + 562949953421312 * z) := by
  change 1251611788114 + 2473901162496 * (10292 + 65536 * z) = _
  ring

theorem helper_c5_6 (z : ℕ) : D 5 (10292 + 65536 * z) = 4839381740229778 + 30814043149172736 * z := by
  change 237878973586 + 470184984576 * (10292 + 65536 * z) = _
  ring

/-- Cell 5, `q = 10292 + 65536 * z` (helper via `b729_221[0]`). -/
theorem bought_c5_6 (z : ℕ) : Bought (88411952695128 + 562949953421312 * z) := by
  refine bought_h1 (v := 5) (caller_c5_6 z) (by decide) ?_
  rw [helper_c5_6]
  exact legacy_of .of729_221 (by decide +kernel) (Row314FootRank.b729_221[0]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c5_7 (z : ℕ) : B 5 (11780 + 65536 * z) = 82 + 288 * (101193775368024 + 562949953421312 * z) := by
  change 1251611788114 + 2473901162496 * (11780 + 65536 * z) = _
  ring

theorem helper_c5_7 (z : ℕ) : D 5 (11780 + 65536 * z) = 5539016997278866 + 30814043149172736 * z := by
  change 237878973586 + 470184984576 * (11780 + 65536 * z) = _
  ring

/-- Cell 5, `q = 11780 + 65536 * z` (helper via `b729_615[5]`). -/
theorem bought_c5_7 (z : ℕ) : Bought (101193775368024 + 562949953421312 * z) := by
  refine bought_h1 (v := 5) (caller_c5_7 z) (by decide) ?_
  rw [helper_c5_7]
  exact legacy_of .of729_615 (by decide +kernel) (Row314FootRank.b729_615[5]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c5_8 (z : ℕ) : B 5 (59112 + 65536 * z) = 82 + 288 * (507772559476568 + 562949953421312 * z) := by
  change 1251611788114 + 2473901162496 * (59112 + 65536 * z) = _
  ring

theorem helper_c5_8 (z : ℕ) : D 5 (59112 + 65536 * z) = 27793812687230098 + 30814043149172736 * z := by
  change 237878973586 + 470184984576 * (59112 + 65536 * z) = _
  ring

/-- Cell 5, `q = 59112 + 65536 * z` (helper via `b729_615[1]`). -/
theorem bought_c5_8 (z : ℕ) : Bought (507772559476568 + 562949953421312 * z) := by
  refine bought_h1 (v := 5) (caller_c5_8 z) (by decide) ?_
  rw [helper_c5_8]
  exact legacy_of .of729_615 (by decide +kernel) (Row314FootRank.b729_615[1]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c7_0 (z : ℕ) : B 7 (49593 + 59049 * z) = 82 + 288 * (44930262829170 + 53496602689536 * z) := by
  change 146673336466 + 260919263232 * (49593 + 59049 * z) = _
  ring

theorem helper_c7_0 (z : ℕ) : D 7 (49593 + 59049 * z) = 3834049094755858 + 4565043429507072 * z := by
  change 43458766354 + 77309411328 * (49593 + 59049 * z) = _
  ring

/-- Cell 7, `q = 49593 + 59049 * z` (helper via `b243_172[4]`). -/
theorem bought_c7_0 (z : ℕ) : Bought (44930262829170 + 53496602689536 * z) := by
  refine bought_h1 (v := 7) (caller_c7_0 z) (by decide) ?_
  rw [helper_c7_0]
  exact legacy_of .of243_172 (by decide +kernel) (Row314FootRank.b243_172[4]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c7_1 (z : ℕ) : B 7 (319047 + 531441 * z) = 82 + 288 * (289047412672626 + 481469424205824 * z) := by
  change 146673336466 + 260919263232 * (319047 + 531441 * z) = _
  ring

theorem helper_c7_1 (z : ℕ) : D 7 (319047 + 531441 * z) = 24665379214730770 + 41085390865563648 * z := by
  change 43458766354 + 77309411328 * (319047 + 531441 * z) = _
  ring

/-- Cell 7, `q = 319047 + 531441 * z` (helper via `b243_142[14]`). -/
theorem bought_c7_1 (z : ℕ) : Bought (289047412672626 + 481469424205824 * z) := by
  refine bought_h1 (v := 7) (caller_c7_1 z) (by decide) ?_
  rw [helper_c7_1]
  exact legacy_of .of243_142 (by decide +kernel) (Row314FootRank.b243_142[14]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c7_2 (z : ℕ) : B 7 (4723879 + 4782969 * z) = 82 + 288 * (4279691579689074 + 4333224817852416 * z) := by
  change 146673336466 + 260919263232 * (4723879 + 4782969 * z) = _
  ring

theorem helper_c7_2 (z : ℕ) : D 7 (4723879 + 4782969 * z) = 365200348133467666 + 369768517790072832 * z := by
  change 43458766354 + 77309411328 * (4723879 + 4782969 * z) = _
  ring

/-- Cell 7, `q = 4723879 + 4782969 * z` (helper via `b6561_858[12]`). -/
theorem bought_c7_2 (z : ℕ) : Bought (4279691579689074 + 4333224817852416 * z) := by
  refine bought_h1 (v := 7) (caller_c7_2 z) (by decide) ?_
  rw [helper_c7_2]
  exact legacy_of .of6561_858 (by decide +kernel) (Row314FootRank.b6561_858[12]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c7_3 (z : ℕ) : B 7 (11778095 + 14348907 * z) = 82 + 288 * (10670597278992498 + 12999674453557248 * z) := by
  change 146673336466 + 260919263232 * (11778095 + 14348907 * z) = _
  ring

theorem helper_c7_3 (z : ℕ) : D 7 (11778095 + 14348907 * z) = 910557634474026514 + 1109305553370218496 * z := by
  change 43458766354 + 77309411328 * (11778095 + 14348907 * z) = _
  ring

/-- Cell 7, `q = 11778095 + 14348907 * z` (helper via `b243_203[4]`). -/
theorem bought_c7_3 (z : ℕ) : Bought (10670597278992498 + 12999674453557248 * z) := by
  refine bought_h1 (v := 7) (caller_c7_3 z) (by decide) ?_
  rw [helper_c7_3]
  exact legacy_of .of243_203 (by decide +kernel) (Row314FootRank.b243_203[4]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c7_4 (z : ℕ) : B 7 (12024607 + 14348907 * z) = 82 + 288 * (10893929672804466 + 12999674453557248 * z) := by
  change 146673336466 + 260919263232 * (12024607 + 14348907 * z) = _
  ring

theorem helper_c7_4 (z : ℕ) : D 7 (12024607 + 14348907 * z) = 929615332079314450 + 1109305553370218496 * z := by
  change 43458766354 + 77309411328 * (12024607 + 14348907 * z) = _
  ring

/-- Cell 7, `q = 12024607 + 14348907 * z` (helper via `b2187_674[6]`). -/
theorem bought_c7_4 (z : ℕ) : Bought (10893929672804466 + 12999674453557248 * z) := by
  refine bought_h1 (v := 7) (caller_c7_4 z) (by decide) ?_
  rw [helper_c7_4]
  exact legacy_of .of2187_674 (by decide +kernel) (Row314FootRank.b2187_674[6]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c8_0 (z : ℕ) : B 8 (5404 + 16384 * z) = 82 + 288 * (1485456299829848 + 4503599627370496 * z) := by
  change 4634122888018 + 79164837199872 * (5404 + 16384 * z) = _
  ring

theorem helper_c8_0 (z : ℕ) : D 8 (5404 + 16384 * z) = 205813481593684114 + 623984373770747904 * z := by
  change 2229405139090 + 38084983750656 * (5404 + 16384 * z) = _
  ring

/-- Cell 8, `q = 5404 + 16384 * z` (helper via `b19683_17795[7]`). -/
theorem bought_c8_0 (z : ℕ) : Bought (1485456299829848 + 4503599627370496 * z) := by
  refine bought_h1 (v := 8) (caller_c8_0 z) (by decide) ?_
  rw [helper_c8_0]
  exact legacy_of .of19683_17795 (by decide +kernel) (Row314FootRank.b19683_17795[7]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c8_1 (z : ℕ) : B 8 (17600 + 32768 * z) = 82 + 288 * (4837867252918872 + 9007199254740992 * z) := by
  change 4634122888018 + 79164837199872 * (17600 + 32768 * z) = _
  ring

theorem helper_c8_1 (z : ℕ) : D 8 (17600 + 32768 * z) = 670297943416684690 + 1247968747541495808 * z := by
  change 2229405139090 + 38084983750656 * (17600 + 32768 * z) = _
  ring

/-- Cell 8, `q = 17600 + 32768 * z` (helper via `b729_682[4]`). -/
theorem bought_c8_1 (z : ℕ) : Bought (4837867252918872 + 9007199254740992 * z) := by
  refine bought_h1 (v := 8) (caller_c8_1 z) (by decide) ?_
  rw [helper_c8_1]
  exact legacy_of .of729_682 (by decide +kernel) (Row314FootRank.b729_682[4]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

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

theorem caller_c9_1 (z : ℕ) : B 9 (5 + 27 * z) = 82 + 288 * (744038 + 3538944 * z) := by
  change 25539346 + 37748736 * (5 + 27 * z) = _
  ring

theorem helper_c9_1 (z : ℕ) : D 9 (5 + 27 * z) = 180801298 + 859963392 * z := by
  change 21548818 + 31850496 * (5 + 27 * z) = _
  ring

/-- Cell 9, `q = 5 + 27 * z` (helper via `b2187_1839[14]`). -/
theorem bought_c9_1 (z : ℕ) : Bought (744038 + 3538944 * z) := by
  refine bought_h1 (v := 9) (caller_c9_1 z) (by decide) ?_
  rw [helper_c9_1]
  exact legacy_of .of2187_1839 (by decide +kernel) (Row314FootRank.b2187_1839[14]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c9_2 (z : ℕ) : B 9 (14 + 27 * z) = 82 + 288 * (1923686 + 3538944 * z) := by
  change 25539346 + 37748736 * (14 + 27 * z) = _
  ring

theorem helper_c9_2 (z : ℕ) : D 9 (14 + 27 * z) = 467455762 + 859963392 * z := by
  change 21548818 + 31850496 * (14 + 27 * z) = _
  ring

/-- Cell 9, `q = 14 + 27 * z` (helper via `b2187_381[3]`). -/
theorem bought_c9_2 (z : ℕ) : Bought (1923686 + 3538944 * z) := by
  refine bought_h1 (v := 9) (caller_c9_2 z) (by decide) ?_
  rw [helper_c9_2]
  exact legacy_of .of2187_381 (by decide +kernel) (Row314FootRank.b2187_381[3]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem caller_c10_0 (z : ℕ) : B 10 (50759 + 59049 * z) = 82 + 288 * (54502307258322 + 63403380965376 * z) := by
  change 70852005010 + 309237645312 * (50759 + 59049 * z) = _
  ring

theorem helper_c10_0 (z : ℕ) : D 10 (50759 + 59049 * z) = 8829373775848210 + 10271347716390912 * z := by
  change 39854252818 + 173946175488 * (50759 + 59049 * z) = _
  ring

/-- Cell 10, `q = 50759 + 59049 * z` (helper via `b243_7[10]`). -/
theorem bought_c10_0 (z : ℕ) : Bought (54502307258322 + 63403380965376 * z) := by
  refine bought_h1 (v := 10) (caller_c10_0 z) (by decide) ?_
  rw [helper_c10_0]
  exact legacy_of .of243_7 (by decide +kernel) (Row314FootRank.b243_7[10]'(by decide +kernel))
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

theorem caller_c16 (z : ℕ) : B 16 (33 + 128 * z) = 82 + 288 * (36474944207 + 137438953472 * z) := by
  change 299941636402 + 309237645312 * (33 + 128 * z) = _
  ring

theorem callerB_c16 (z : ℕ) : B 16 (33 + 128 * z) = 10504783931698 + 39582418599936 * z := by
  change 299941636402 + 309237645312 * (33 + 128 * z) = _
  ring

theorem helper_c16 (z : ℕ) : D 16 (33 + 128 * z) = 155802154258 + 587068342272 * z := by
  change 4448597266 + 4586471424 * (33 + 128 * z) = _
  ring

theorem ok_c16 : CallerOK 10504783931698 39582418599936 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cell 16, `q = 33 + 128 * z` (helper via `b19683_3258[4]`). -/
theorem bought_c16 (z : ℕ) : Bought (36474944207 + 137438953472 * z) := by
  refine ⟨16, _, caller_c16 z, Row314RebookedFootprints.Shield.seed (Or.inl ?_), fun _ => ?_⟩
  · rw [helper_c16]
    exact legacy_of .of19683_3258 (by decide +kernel) (Row314FootRank.b19683_3258[4]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  · rw [callerB_c16]
    exact caller_not_floor ok_c16 (low_of (by decide +kernel)) z

theorem caller_c17 (z : ℕ) : B 17 (2751 + 6561 * z) = 82 + 288 * (8864654486223 + 21134460321792 * z) := by
  change 882205272370 + 927712935936 * (2751 + 6561 * z) = _
  ring

theorem callerB_c17 (z : ℕ) : B 17 (2751 + 6561 * z) = 2553020492032306 + 6086724572676096 * z := by
  change 882205272370 + 927712935936 * (2751 + 6561 * z) = _
  ring

theorem helper_c17 (z : ℕ) : D 17 (2751 + 6561 * z) = 53187926917330 + 126806761930752 * z := by
  change 18379276498 + 19327352832 * (2751 + 6561 * z) = _
  ring

theorem ok_c17 : CallerOK 2553020492032306 6086724572676096 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cell 17, `q = 2751 + 6561 * z` (helper via `b243_65[4]`). -/
theorem bought_c17 (z : ℕ) : Bought (8864654486223 + 21134460321792 * z) := by
  refine ⟨17, _, caller_c17 z, Row314RebookedFootprints.Shield.seed (Or.inl ?_), fun _ => ?_⟩
  · rw [helper_c17]
    exact legacy_of .of243_65 (by decide +kernel) (Row314FootRank.b243_65[4]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  · rw [callerB_c17]
    exact caller_not_floor ok_c17 (low_of (by decide +kernel)) z

theorem caller_c21 (z : ℕ) : B 21 (440 + 512 * z) = 82 + 288 * (59146974775 + 68719476736 * z) := by
  change 26258243122 + 38654705664 * (440 + 512 * z) = _
  ring

theorem callerB_c21 (z : ℕ) : B 21 (440 + 512 * z) = 17034328735282 + 19791209299968 * z := by
  change 26258243122 + 38654705664 * (440 + 512 * z) = _
  ring

theorem helper_c21 (z : ℕ) : D 21 (440 + 512 * z) = 1079170787026 + 1253826625536 * z := by
  change 1663530706 + 2448880128 * (440 + 512 * z) = _
  ring

theorem ok_c21 : CallerOK 17034328735282 19791209299968 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cell 21, `q = 440 + 512 * z` (helper via `b729_329[9]`). -/
theorem bought_c21 (z : ℕ) : Bought (59146974775 + 68719476736 * z) := by
  refine ⟨21, _, caller_c21 z, Row314RebookedFootprints.Shield.seed (Or.inl ?_), fun _ => ?_⟩
  · rw [helper_c21]
    exact legacy_of .of729_329 (by decide +kernel) (Row314FootRank.b729_329[9]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  · rw [callerB_c21]
    exact caller_not_floor ok_c21 (low_of (by decide +kernel)) z

theorem caller_c23 (z : ℕ) : B 23 (107 + 128 * z) = 82 + 288 * (28814476471 + 34359738368 * z) := by
  change 26462211634 + 77309411328 * (107 + 128 * z) = _
  ring

theorem callerB_c23 (z : ℕ) : B 23 (107 + 128 * z) = 8298569223730 + 9895604649984 * z := by
  change 26462211634 + 77309411328 * (107 + 128 * z) = _
  ring

theorem helper_c23 (z : ℕ) : D 23 (107 + 128 * z) = 788605200082 + 940369969152 * z := by
  change 2514678994 + 7346640384 * (107 + 128 * z) = _
  ring

theorem ok_c23 : CallerOK 8298569223730 9895604649984 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cell 23, `q = 107 + 128 * z` (helper via `b243_130[7]`). -/
theorem bought_c23 (z : ℕ) : Bought (28814476471 + 34359738368 * z) := by
  refine ⟨23, _, caller_c23 z, Row314RebookedFootprints.Shield.seed (Or.inl ?_), fun _ => ?_⟩
  · rw [helper_c23]
    exact legacy_of .of243_130 (by decide +kernel) (Row314FootRank.b243_130[7]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  · rw [callerB_c23]
    exact caller_not_floor ok_c23 (low_of (by decide +kernel)) z

theorem caller_c25 (z : ℕ) : B 25 (z) = 82 + 288 * (498042921383 + 4398046511104 * z) := by
  change 143436361358386 + 1266637395197952 * (z) = _
  ring

theorem callerB_c25 (z : ℕ) : B 25 (z) = 143436361358386 + 1266637395197952 * z := by
  change 143436361358386 + 1266637395197952 * (z) = _
  ring

theorem helper_c25 (z : ℕ) : D 25 (z) = 14359832258194 + 126806761930752 * z := by
  change 14359832258194 + 126806761930752 * (z) = _
  ring

theorem ok_c25 : CallerOK 143436361358386 1266637395197952 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cell 25, `q = z` (helper via `b81_37[0]`). -/
theorem bought_c25 (z : ℕ) : Bought (498042921383 + 4398046511104 * z) := by
  refine ⟨25, _, caller_c25 z, Row314RebookedFootprints.Shield.seed (Or.inl ?_), fun _ => ?_⟩
  · rw [helper_c25]
    exact legacy_of .of81_37 (by decide +kernel) (Row314FootRank.b81_37[0]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  · rw [callerB_c25]
    exact caller_not_floor ok_c25 (low_of (by decide +kernel)) z

theorem caller_c30 (z : ℕ) : B 30 (507919 + 531441 * z) = 82 + 288 * (34085903375055 + 35664401793024 * z) := by
  change 10448939314 + 19327352832 * (507919 + 531441 * z) = _
  ring

theorem callerB_c30 (z : ℕ) : B 30 (507919 + 531441 * z) = 9816740172015922 + 10271347716390912 * z := by
  change 10448939314 + 19327352832 * (507919 + 531441 * z) = _
  ring

theorem helper_c30 (z : ℕ) : D 30 (507919 + 531441 * z) = 2760958173379474 + 2888816545234944 * z := by
  change 2938764178 + 5435817984 * (507919 + 531441 * z) = _
  ring

theorem ok_c30 : CallerOK 9816740172015922 10271347716390912 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cell 30, `q = 507919 + 531441 * z` (helper via `b6561_858[12]`). -/
theorem bought_c30 (z : ℕ) : Bought (34085903375055 + 35664401793024 * z) := by
  refine ⟨30, _, caller_c30 z, Row314RebookedFootprints.Shield.seed (Or.inl ?_), fun _ => ?_⟩
  · rw [helper_c30]
    exact legacy_of .of6561_858 (by decide +kernel) (Row314FootRank.b6561_858[12]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  · rw [callerB_c30]
    exact caller_not_floor ok_c30 (low_of (by decide +kernel)) z

theorem caller_c32 (z : ℕ) : B 32 (299539 + 531441 * z) = 82 + 288 * (164673715694726991 + 292162779488452608 * z) := by
  change 117780056455474 + 158329674399744 * (299539 + 531441 * z) = _
  ring

theorem callerB_c32 (z : ℕ) : B 32 (299539 + 531441 * z) = 47426030120081373490 + 84142880492674351104 * z := by
  change 117780056455474 + 158329674399744 * (299539 + 531441 * z) = _
  ring

theorem helper_c32 (z : ℕ) : D 32 (299539 + 531441 * z) = 13338570971272886290 + 23665185138564661248 * z := by
  change 33125640878098 + 44530220924928 * (299539 + 531441 * z) = _
  ring

theorem ok_c32 : CallerOK 47426030120081373490 84142880492674351104 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cell 32, `q = 299539 + 531441 * z` (helper via `b6561_858[12]`). -/
theorem bought_c32 (z : ℕ) : Bought (164673715694726991 + 292162779488452608 * z) := by
  refine ⟨32, _, caller_c32 z, Row314RebookedFootprints.Shield.seed (Or.inl ?_), fun _ => ?_⟩
  · rw [helper_c32]
    exact legacy_of .of6561_858 (by decide +kernel) (Row314FootRank.b6561_858[12]'(by decide +kernel))
      (List.getElem_mem (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  · rw [callerB_c32]
    exact caller_not_floor ok_c32 (low_of (by decide +kernel)) z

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


#print axioms swapped_of_bought
#print axioms open_steps_iff_bought
#print axioms collatz_iff_bought
#print axioms cut_bought
#print axioms bought_c9_0
#print axioms bought_c10_0
#print axioms bought_c25
#print axioms bought_c33

end CollatzConjecture.Row314RebookedCrossedShield

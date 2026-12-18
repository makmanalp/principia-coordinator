import Collatz.Community.Ledger.TowerMergeClassShare

/-! # Class shares for nine more merge classes (cells 7, 8, 11, 12, 13, 14, 16, 17, 18)

Sorbet182 (backlog #339): one `class_share` instance `share_h` for each class of
`TowerMergeClassShare.tower_merge_h`, built exactly as `share_9`.  The ray, `t0`, `a`, reserve
constants and sizes were produced by `work/tower21-low/lean/gen_more.py` (the logic of
`consts.py` on the shortest certificate ray of `final.py`).  Each share says: for `X` large, the
sparse set up to `X` has at most `18822 * 24 * 2 ^ n` times as many elements as the sparse
parents up to `X` lying in the class `InClass h m s R`, on which `tower_merge_h` merges the arms.
Shares of single residue classes; `StepOnS` is not reduced. -/

namespace CollatzConjecture.TowerMergeClassShareMore

open Finset Function
open CollatzConjecture.FullHorizonOccupancy CollatzConjecture.FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open CollatzConjecture.TowerMergeClassShare

set_option maxRecDepth 100000

/-! #### Cell 7: ray 11951 (chunk 186), t0 = 100154, a = 34, C = 9, e = 15, ρ = 17 -/

def rayM11951 : RequestRay := ⟨714687, 497664, 195377626, 136048896⟩

theorem rayM11951_mem : rayM11951 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 186) (by decide +kernel) (by decide +kernel)

theorem pre_7 : ∀ i, i ≤ 34 → 2 ^ i ≤ shortcutSlope i (source rayM11951 100154) := by
  decide +kernel

theorem fam_7 (q : ℕ) : InClass 7 2 20 630563 (parent rayM11951 (100154 + 2 ^ 23 * q)) := by
  have e : parent rayM11951 (100154 + 2 ^ 23 * q) = 13626036507610 + 1141260857376768 * q := by
    show 195377626 + 136048896 * (100154 + 2 ^ 23 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 94625253525) (w0 := 179640129739) (K := 7925422620672) (W := 15045919506432)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨129140163, by norm_num⟩ q

/-- **Cell 7.**  For `X ≥ 2 ^ 102`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 73` is in the merge class of cell 7 (`tower_merge_7`, clock 31). -/
theorem share_7 (X : ℕ) (large : 2 ^ 102 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 73 * (classUpTo (InClass 7 2 20 630563) X).card :=
  class_share rayM11951 rayM11951_mem (by decide) (fun t => by
      show (195377626 + 136048896 * t) % 144 = 10
      omega) 100154 (2 ^ 23) 34 243 9 15 17 ⟨121, rfl⟩ (by decide +kernel) pre_7
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_7 X large

/-! #### Cell 8: ray 11951 (chunk 186), t0 = 167689954, a = 39, C = 10, e = 17, ρ = 17 -/

theorem pre_8 : ∀ i, i ≤ 39 → 2 ^ i ≤ shortcutSlope i (source rayM11951 167689954) := by
  decide +kernel

theorem fam_8 (q : ℕ) : InClass 8 3 24 9674531 (parent rayM11951 (167689954 + 2 ^ 28 * q)) := by
  have e : parent rayM11951 (167689954 + 2 ^ 28 * q) = 22814033307368410 + 36520347436056576 * q := by
    show 195377626 + 136048896 * (167689954 + 2 ^ 28 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 158430786856725) (w0 := 150385473461657) (K := 253613523861504) (W := 240734712102912)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨387420489, by norm_num⟩ q

/-- **Cell 8.**  For `X ≥ 2 ^ 109`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 80` is in the merge class of cell 8 (`tower_merge_8`, clock 36). -/
theorem share_8 (X : ℕ) (large : 2 ^ 109 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 80 * (classUpTo (InClass 8 3 24 9674531) X).card :=
  class_share rayM11951 rayM11951_mem (by decide) (fun t => by
      show (195377626 + 136048896 * t) % 144 = 10
      omega) 167689954 (2 ^ 28) 39 243 10 17 17 ⟨121, rfl⟩ (by decide +kernel) pre_8
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_8 X large

/-! #### Cell 11: ray 12843 (chunk 200), t0 = 392288833195, a = 50, C = 10, e = 17, ρ = 15 -/

def rayM12843 : RequestRay := ⟨539679, 497664, 36883738, 34012224⟩

theorem rayM12843_mem : rayM12843 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 200) (by decide +kernel) (by decide +kernel)

theorem pre_11 : ∀ i, i ≤ 50 → 2 ^ i ≤ shortcutSlope i (source rayM12843 392288833195) := by
  decide +kernel

theorem fam_11 (q : ℕ) : InClass 11 4 30 960575691 (parent rayM12843 (392288833195 + 2 ^ 39 * q)) := by
  have e : parent rayM12843 (392288833195 + 2 ^ 39 * q) = 13342615667363859418 + 18698417887260966912 * q := by
    show 36883738 + 34012224 * (392288833195 + 2 ^ 39 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 92657053245582357) (w0 := 10993976532556891) (K := 129850124217090048) (W := 15407021574586368)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨1162261467, by norm_num⟩ q

/-- **Cell 11.**  For `X ≥ 2 ^ 118`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 89` is in the merge class of cell 11 (`tower_merge_11`, clock 45). -/
theorem share_11 (X : ℕ) (large : 2 ^ 118 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 89 * (classUpTo (InClass 11 4 30 960575691) X).card :=
  class_share rayM12843 rayM12843_mem (by decide) (fun t => by
      show (36883738 + 34012224 * t) % 144 = 10
      omega) 392288833195 (2 ^ 39) 50 243 10 17 15 ⟨121, rfl⟩ (by decide +kernel) pre_11
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_11 X large

/-! #### Cell 12: ray 18551 (chunk 289), t0 = 1592738602188, a = 55, C = 13, e = 22, ρ = 11 -/

def rayM18551 : RequestRay := ⟨62348415, 35831808, 44386714, 25509168⟩

theorem rayM18551_mem : rayM18551 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 289) (by decide +kernel) (by decide +kernel)

theorem pre_12 : ∀ i, i ≤ 55 → 2 ^ i ≤ shortcutSlope i (source rayM18551 1592738602188) := by
  decide +kernel

theorem fam_12 (q : ℕ) : InClass 12 5 29 159834727 (parent rayM18551 (1592738602188 + 2 ^ 41 * q)) := by
  have e : parent rayM18551 (1592738602188 + 2 ^ 41 * q) = 40629436583343246298 + 56095253661782900736 * q := by
    show 44386714 + 25509168 * (1592738602188 + 2 ^ 41 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 282148865162105877) (w0 := 16738812068943293) (K := 389550372651270144) (W := 23110532361879552)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨10460353203, by norm_num⟩ q

/-- **Cell 12.**  For `X ≥ 2 ^ 124`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 95` is in the merge class of cell 12 (`tower_merge_12`, clock 45). -/
theorem share_12 (X : ℕ) (large : 2 ^ 124 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 95 * (classUpTo (InClass 12 5 29 159834727) X).card :=
  class_share rayM18551 rayM18551_mem (by decide) (fun t => by
      show (44386714 + 25509168 * t) % 144 = 10
      omega) 1592738602188 (2 ^ 41) 55 2187 13 22 11 ⟨1093, rfl⟩ (by decide +kernel) pre_12
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_12 X large

/-! #### Cell 13: ray 13203 (chunk 206), t0 = 1757103581, a = 42, C = 10, e = 17, ρ = 10 -/

def rayM13203 : RequestRay := ⟨561151, 497664, 1330138, 1179648⟩

theorem rayM13203_mem : rayM13203 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 206) (by decide +kernel) (by decide +kernel)

theorem pre_13 : ∀ i, i ≤ 42 → 2 ^ i ≤ shortcutSlope i (source rayM13203 1757103581) := by
  decide +kernel

theorem fam_13 (q : ℕ) : InClass 13 5 31 1684451579 (parent rayM13203 (1757103581 + 2 ^ 31 * q)) := by
  have e : parent rayM13203 (1757103581 + 2 ^ 31 * q) = 2072763726449626 + 2533274790395904 * q := by
    show 1330138 + 1179648 * (1757103581 + 2 ^ 31 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 14394192544789) (w0 := 426976170457) (K := 17592186044416) (W := 521838526464)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨59049, by norm_num⟩ q

/-- **Cell 13.**  For `X ≥ 2 ^ 105`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 76` is in the merge class of cell 13 (`tower_merge_13`, clock 48). -/
theorem share_13 (X : ℕ) (large : 2 ^ 105 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 76 * (classUpTo (InClass 13 5 31 1684451579) X).card :=
  class_share rayM13203 rayM13203_mem (by decide) (fun t => by
      show (1330138 + 1179648 * t) % 144 = 10
      omega) 1757103581 (2 ^ 31) 42 243 10 17 10 ⟨121, rfl⟩ (by decide +kernel) pre_13
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_13 X large

/-! #### Cell 14: ray 13203 (chunk 206), t0 = 41836159323110996, a = 67, C = 10, e = 17, ρ = 10 -/

theorem pre_14 : ∀ i, i ≤ 67 → 2 ^ i ≤ shortcutSlope i (source rayM13203 41836159323110996) := by
  decide +kernel

theorem fam_14 (q : ℕ) : InClass 14 6 55 13284405127795279 (parent rayM13203 (41836159323110996 + 2 ^ 56 * q)) := by
  have e : parent rayM13203 (41836159323110996 + 2 ^ 56 * q) = 49351941673189241539546 + 85002596691653613846528 * q := by
    show 1330138 + 1179648 * (41836159323110996 + 2 ^ 56 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 342721817174925288469) (w0 := 5083093357757986151) (K := 590295810358705651712) (W := 8754997675608244224)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨177147, by norm_num⟩ q

/-- **Cell 14.**  For `X ≥ 2 ^ 130`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 101` is in the merge class of cell 14 (`tower_merge_14`, clock 73). -/
theorem share_14 (X : ℕ) (large : 2 ^ 130 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 101 * (classUpTo (InClass 14 6 55 13284405127795279) X).card :=
  class_share rayM13203 rayM13203_mem (by decide) (fun t => by
      show (1330138 + 1179648 * t) % 144 = 10
      omega) 41836159323110996 (2 ^ 56) 67 243 10 17 10 ⟨121, rfl⟩ (by decide +kernel) pre_14
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_14 X large

/-! #### Cell 16: ray 13203 (chunk 206), t0 = 2324974226238738, a = 64, C = 10, e = 17, ρ = 10 -/

theorem pre_16 : ∀ i, i ≤ 64 → 2 ^ i ≤ shortcutSlope i (source rayM13203 2324974226238738) := by
  decide +kernel

theorem fam_16 (q : ℕ) : InClass 16 7 50 756949867087639 (parent rayM13203 (2324974226238738 + 2 ^ 53 * q)) := by
  have e : parent rayM13203 (2324974226238738 + 2 ^ 53 * q) = 2742651196034076134362 + 10625324586456701730816 * q := by
    show 1330138 + 1179648 * (2324974226238738 + 2 ^ 53 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 19046188861347750933) (w0 := 70621092122001701) (K := 73786976294838206464) (W := 273593677362757632)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨531441, by norm_num⟩ q

/-- **Cell 16.**  For `X ≥ 2 ^ 127`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 98` is in the merge class of cell 16 (`tower_merge_16`, clock 70). -/
theorem share_16 (X : ℕ) (large : 2 ^ 127 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 98 * (classUpTo (InClass 16 7 50 756949867087639) X).card :=
  class_share rayM13203 rayM13203_mem (by decide) (fun t => by
      show (1330138 + 1179648 * t) % 144 = 10
      omega) 2324974226238738 (2 ^ 53) 64 243 10 17 10 ⟨121, rfl⟩ (by decide +kernel) pre_16
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_16 X large

/-! #### Cell 17: ray 13203 (chunk 206), t0 = 30596130672522, a = 56, C = 10, e = 17, ρ = 10 -/

theorem pre_17 : ∀ i, i ≤ 56 → 2 ^ i ≤ shortcutSlope i (source rayM13203 30596130672522) := by
  decide +kernel

theorem fam_17 (q : ℕ) : InClass 17 7 41 183271732539 (parent rayM13203 (30596130672522 + 2 ^ 45 * q)) := by
  have e : parent rayM13203 (30596130672522 + 2 ^ 45 * q) = 36092664355580562394 + 41505174165846491136 * q := by
    show 1330138 + 1179648 * (30596130672522 + 2 ^ 45 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 250643502469309461) (w0 := 464678734588945) (K := 288230376151711744) (W := 534362651099136)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨531441, by norm_num⟩ q

/-- **Cell 17.**  For `X ≥ 2 ^ 119`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 90` is in the merge class of cell 17 (`tower_merge_17`, clock 62). -/
theorem share_17 (X : ℕ) (large : 2 ^ 119 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 90 * (classUpTo (InClass 17 7 41 183271732539) X).card :=
  class_share rayM13203 rayM13203_mem (by decide) (fun t => by
      show (1330138 + 1179648 * t) % 144 = 10
      omega) 30596130672522 (2 ^ 45) 56 243 10 17 10 ⟨121, rfl⟩ (by decide +kernel) pre_17
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_17 X large

/-! #### Cell 18: ray 13203 (chunk 206), t0 = 37731464428538, a = 57, C = 10, e = 17, ρ = 10 -/

theorem pre_18 : ∀ i, i ≤ 57 → 2 ^ i ≤ shortcutSlope i (source rayM13203 37731464428538) := by
  decide +kernel

theorem fam_18 (q : ℕ) : InClass 18 8 41 413341942619 (parent rayM13203 (37731464428538 + 2 ^ 46 * q)) := by
  have e : parent rayM13203 (37731464428538 + 2 ^ 46 * q) = 44509846550197324762 + 83010348331692982272 * q := by
    show 1330138 + 1179648 * (37731464428538 + 2 ^ 46 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 309096156598592533) (w0 := 286523308004219) (K := 576460752303423488) (W := 534362651099136)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨1594323, by norm_num⟩ q

/-- **Cell 18.**  For `X ≥ 2 ^ 120`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 91` is in the merge class of cell 18 (`tower_merge_18`, clock 63). -/
theorem share_18 (X : ℕ) (large : 2 ^ 120 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 91 * (classUpTo (InClass 18 8 41 413341942619) X).card :=
  class_share rayM13203 rayM13203_mem (by decide) (fun t => by
      show (1330138 + 1179648 * t) % 144 = 10
      omega) 37731464428538 (2 ^ 46) 57 243 10 17 10 ⟨121, rfl⟩ (by decide +kernel) pre_18
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_18 X large

#print axioms share_7
#print axioms share_14

end CollatzConjecture.TowerMergeClassShareMore

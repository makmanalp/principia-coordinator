import Collatz.Community.Ledger.SameCofactorCashTwentyOne

/-! # Step at the explicit (2;1,4) family: the shallow cells 62 ≤ h ≤ 80, h ≠ 78

Pandoro152 (proposal prop-ccee4719d60d, backlog #313). Paper statement and replay by Dingus129
(note n-5d10c21d4f §4(a), `shallow.py`); the landed family is `SameCofactorCashTwentyOne`
(Pandoro148, paper by Dingus127, n-375b7a9257), whose `step` covers `h ≥ 81`.

Same class `3^(h-19)·w ≡ 491007206725627 (mod 2^50)`, same hypotheses, no new condition on `w`.
The upper arm is the landed one (`nine_two`, `climb`, `coalesce`, `cash_sibling`; valid for `h ≥ 20`).
For the lower arm the class fixes `w` mod `2^50`, so the cell fixes `k` mod `2^(h+50)`, and one affine
word of `h+4+s` letters on that class cashes `B = 10+144k`:
`196609·T^(h+4+s)(B) ≤ B`, with
`s = 14 5 6 8 8 9 9 4 27 2 4 1 5 1 3 0 0 2` at `h = 62 … 77, 79, 80`.
At `h = 78` no `s ≤ 50` works on the whole class; that cell is excluded explicitly. -/

namespace CollatzConjecture.SameCofactorCashTwentyOneShallow

open TriplingOneFamilySparseRequests

/-- Invert the odd factor of the class: `a·w ≡ R` and `inv·a ≡ 1` give `w ≡ inv·R (mod M)`. -/
theorem w_class (a w R inv wr M : ℕ) (cls : (a*w) % M = R) (h1 : (inv*a) % M = 1 % M)
    (h2 : (inv*R) % M = wr % M) (hlt : wr < M) : w % M = wr := by
  have e0 : a*w ≡ R [MOD M] := by
    show (a*w) % M = R % M
    rw [← cls, Nat.mod_mod]
  have e1 : inv*(a*w) ≡ inv*R [MOD M] := Nat.ModEq.mul_left inv e0
  have e2 : (inv*a)*w ≡ 1*w [MOD M] := Nat.ModEq.mul_right w h1
  rw [Nat.mul_assoc, Nat.one_mul] at e2
  have e3 : inv*R ≡ wr [MOD M] := h2
  have e4 : w ≡ wr [MOD M] := e2.symm.trans (e1.trans e3)
  unfold Nat.ModEq at e4
  rw [e4]
  exact Nat.mod_eq_of_lt hlt

/-- The cell `243k+17 = N·w` with `w` fixed mod `M` fixes `k` mod `N·M`. -/
theorem k_class_gen (k w wr c N M : ℕ) (cell : 243*k+17 = N*w) (hw : w % M = wr)
    (hc : (243*c+17) % (N*M) = (N*wr) % (N*M)) (hcop : Nat.Coprime (N*M) 243)
    (hlt : c < N*M) : k % (N*M) = c := by
  have e : N*w = N*wr + (N*M)*(w/M) := by
    conv_lhs => rw [← Nat.mod_add_div w M, hw]
    ring
  have h1 : 243*k+17 ≡ 243*c+17 [MOD N*M] := by
    unfold Nat.ModEq
    rw [cell, e, hc, Nat.add_mul_mod_self_left]
  have h3 : 243*k ≡ 243*c [MOD N*M] := Nat.ModEq.add_right_cancel' 17 h1
  have h4 : k ≡ c [MOD N*M] :=
    Nat.ModEq.cancel_left_of_coprime (by first | exact hcop | exact hcop.symm) h3
  unfold Nat.ModEq at h4
  rw [h4]
  exact Nat.mod_eq_of_lt hlt

/-- The landed argument with the lower arm supplied as an affine word on a class of `k`. -/
theorem step_of_lower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ)
    (hh : 20 ≤ h) (cell : 243*k + 17 = 2^h * w)
    (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k))
    (n M c x y : ℕ) (kc : k % M = c)
    (word : SameCofactorCashTwentyOne.run n (10+144*c) (144*M) = some (x,y))
    (bx : 196609*x ≤ 10+144*c) (bd : 196609*y ≤ 144*M) (px : 0 < x) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  have pw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at cell; omega
    · exact h0
  have floor := SameCofactorCashTwentyOne.floor_rank (10+144*k)
  have cashed : ∀ n, 0 < n → 196609*n ≤ 10+144*k → (P n ↔ P 1) := fun n pn c =>
    interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below pn (c.trans floor)
  -- lower arm
  have lowB : shortcutStep^[n] (10+144*k) = x + y*(k/M) := by
    rw [SameCofactorCashTwentyOne.parent_split k M c kc]
    exact SameCofactorCashTwentyOne.run_sound _ _ _ _ _ _ word
  have lowCash : 196609*(x + y*(k/M)) ≤ 10+144*k := by
    rw [SameCofactorCashTwentyOne.parent_split k M c kc]
    exact SameCofactorCashTwentyOne.cash_affine _ _ _ _ _ _ bx bd
  have lo : P (10+144*k) ↔ P 1 := by
    rw [OneFamilyChainEndToEnd.label_iterate hp n (10+144*k), lowB]
    exact cashed _ (Nat.lt_of_lt_of_le px (Nat.le_add_right _ _)) lowCash
  -- upper arm (as landed)
  have hsplit : 2^h = 2^19*2^(h-19) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega : 19 ≤ h)]
  have e4 : 2^(h+2)*w = 4*(2^h*w) := by ring
  have tower2 : 4*(243*k+17)-1 = 2^(h+2)*w-1 := by
    rw [cell, e4]
  have tower3 : 3^(h+2)*w = 3^21*(3^(h-19)*w) := by
    rw [← Nat.mul_assoc, ← pow_add, show 21+(h-19) = h+2 by omega]
  have up : shortcutStep^[50] (shortcutStep^[h+2] (shortcutStep^[2] (9*(10+144*k)-1))) =
      shortcutStep^[50] (shortcutStep^[h-19] (2^(h-19)*w-1)) := by
    rw [SameCofactorCashTwentyOne.nine_two, tower2, SameCofactorCashTwentyOne.climb (h+2) w pw,
      SameCofactorCashTwentyOne.climb (h-19) w pw, tower3,
      SameCofactorCashTwentyOne.coalesce _ cls, Nat.one_mul]
  have p2 : 2 ≤ 2^(h-19) :=
    calc 2 = 2^1 := rfl
      _ ≤ 2^(h-19) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have pX : 2 ≤ 2^(h-19)*w := by nlinarith
  have sibCash : 196609*(2^(h-19)*w-1) ≤ 10+144*k := by
    apply SameCofactorCashTwentyOne.cash_sibling k
    rw [cell, hsplit, Nat.mul_assoc, show (2:ℕ)^19 = 524288 by norm_num]
  have L := OneFamilyChainEndToEnd.label_iterate hp
  have e1 := L 2 (9*(10+144*k)-1)
  have e2 := L (h+2) (shortcutStep^[2] (9*(10+144*k)-1))
  have e3 := L 50 (shortcutStep^[h+2] (shortcutStep^[2] (9*(10+144*k)-1)))
  have e4 := L 50 (shortcutStep^[h-19] (2^(h-19)*w-1))
  have e5 := L (h-19) (2^(h-19)*w-1)
  have hi : P (9*(10+144*k)-1) ↔ P 1 :=
    e1.trans (e2.trans (e3.trans ((Iff.of_eq (congrArg P up)).trans (e4.symm.trans
      (e5.symm.trans (cashed _ (by omega) sibCash))))))
  exact lo.trans hi.symm

/-- Cell `h = 62`: `w ≡ 813594074639745 (mod 2^50)`, lower arm cashed after `80` letters. -/
theorem step_62 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^62 * w) (cls : (3^(62-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 62 w k (by norm_num) cell cls below 80 (2^62*2^50)
    4673550434482649809421813621154837 2255997981675969220213366220909 2506405226033200137719783620608
    (k_class_gen k w 813594074639745 4673550434482649809421813621154837 (2^62) (2^50) cell
      (w_class (3^(62-19)) w 491007206725627 365816576945075 813594074639745 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 63`: `w ≡ 271198024879915 (mod 2^50)`, lower arm cashed after `72` letters. -/
theorem step_63 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^63 * w) (cls : (3^(63-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 63 w k (by norm_num) cell cls below 72 (2^63*2^50)
    6548741559632859704157339712709653 3330299686355885326285998138578 5280985496827154199640037916672
    (k_class_gen k w 271198024879915 6548741559632859704157339712709653 (2^63) (2^50) cell
      (w_class (3^(63-19)) w 491007206725627 497238827929233 271198024879915 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 64`: `w ≡ 840999279521721 (mod 2^50)`, lower arm cashed after `74` letters. -/
theorem step_64 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^64 * w) (cls : (3^(64-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 64 w k (by norm_num) cell cls below 74 (2^64*2^50)
    4337337737376447881627359554266133 1654283617875829177135509279337 7921478245240731299460056875008
    (k_class_gen k w 840999279521721 4337337737376447881627359554266133 (2^64) (2^50) cell
      (w_class (3^(64-19)) w 491007206725627 165746275976411 840999279521721 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 65`: `w ≡ 280333093173907 (mod 2^50)`, lower arm cashed after `77` letters. -/
theorem step_65 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^65 * w) (cls : (3^(65-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 65 w k (by norm_num) cell cls below 77 (2^65*2^50)
    37478380912771024190144014976771093 16081259919768365397580812586447 17823326051791645423785127968768
    (k_class_gen k w 280333093173907 37478380912771024190144014976771093 (2^65) (2^50) cell
      (w_class (3^(65-19)) w 491007206725627 430548727606345 280333093173907 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 66`: `w ≡ 844044302286385 (mod 2^50)`, lower arm cashed after `78` letters. -/
theorem step_66 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^66 * w) (cls : (3^(66-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 66 w k (by norm_num) cell cls below 78 (2^66*2^50)
    73418534652460282071903108803027989 47253743755206428381567147511247 53469978155374936271355383906304
    (k_class_gen k w 844044302286385 73418534652460282071903108803027989 (2^66) (2^50) cell
      (w_class (3^(66-19)) w 491007206725627 894116180430531 844044302286385 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 67`: `w ≡ 1031948038657211 (mod 2^50)`, lower arm cashed after `80` letters. -/
theorem step_67 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^67 * w) (cls : (3^(67-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 67 w k (by norm_num) cell cls below 80 (2^67*2^50)
    69686387233400706640913190931358741 33638740215338027360934478972648 80204967233062404407033075859456
    (k_class_gen k w 1031948038657211 69686387233400706640913190931358741 (2^67) (2^50) cell
      (w_class (3^(67-19)) w 491007206725627 298038726810177 1031948038657211 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 68`: `w ≡ 719282648499945 (mod 2^50)`, lower arm cashed after `81` letters. -/
theorem step_68 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^68 * w) (cls : (3^(68-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 68 w k (by norm_num) cell cls below 81 (2^68*2^50)
    11813789129656161649261284838564885 8554059105409044912644298868456 240614901699187213221099227578368
    (k_class_gen k w 719282648499945 11813789129656161649261284838564885 (2^68) (2^50) cell
      (w_class (3^(68-19)) w 491007206725627 99346242270059 719282648499945 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 69`: `w ≡ 239760882833315 (mod 2^50)`, lower arm cashed after `77` letters. -/
theorem step_69 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^69 * w) (cls : (3^(69-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 69 w k (by norm_num) cell cls below 77 (2^69*2^50)
    194770056357979110472127857490093077 83572124104573939540269928411076 285173216828666326780562047500288
    (k_class_gen k w 239760882833315 194770056357979110472127857490093077 (2^69) (2^50) cell
      (w_class (3^(69-19)) w 491007206725627 408415383037561 239760882833315 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 70`: `w ≡ 455220263225313 (mod 2^50)`, lower arm cashed after `101` letters. -/
theorem step_70 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^70 * w) (cls : (3^(70-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 70 w k (by norm_num) cell cls below 101 (2^70*2^50)
    981354899069319012805942436064617493 360134120725390251732965376129770 487795349021597869039284494794752
    (k_class_gen k w 455220263225313 981354899069319012805942436064617493 (2^70) (2^50) cell
      (w_class (3^(70-19)) w 491007206725627 886738398907603 455220263225313 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 71`: `w ≡ 151740087741771 (mod 2^50)`, lower arm cashed after `77` letters. -/
theorem step_71 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^71 * w) (cls : (3^(71-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 71 w k (by norm_num) cell cls below 77 (2^71*2^50)
    1062668795615240323393883135020852245 455970954313361733357250876537033 1140692867314665307122248190001152
    (k_class_gen k w 151740087741771 1062668795615240323393883135020852245 (2^71) (2^50) cell
      (w_class (3^(71-19)) w 491007206725627 1046179404197617 151740087741771 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 72`: `w ≡ 50580029247257 (mod 2^50)`, lower arm cashed after `80` letters. -/
theorem step_72 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^72 * w) (cls : (3^(72-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 72 w k (by norm_num) cell cls below 80 (2^72*2^50)
    1116878059979187863785843600991675413 539135007616568390137832906291863 2566558951457996941025058427502592
    (k_class_gen k w 50580029247257 1116878059979187863785843600991675413 (2^72) (2^50) cell
      (w_class (3^(72-19)) w 491007206725627 1099326405960955 50580029247257 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 73`: `w ≡ 392159978696627 (mod 2^50)`, lower arm cashed after `78` letters. -/
theorem step_73 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^73 * w) (cls : (3^(73-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 73 w k (by norm_num) cell cls below 78 (2^73*2^50)
    8242233547074704212867454899800728597 5304878309648784806549148341893937 6844157203887991842733489140006912
    (k_class_gen k w 392159978696627 8242233547074704212867454899800728597 (2^73) (2^50) cell
      (w_class (3^(73-19)) w 491007206725627 1117042073215401 392159978696627 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 74`: `w ≡ 506019961846417 (mod 2^50)`, lower arm cashed after `83` letters. -/
theorem step_74 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^74 * w) (cls : (3^(74-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 74 w k (by norm_num) cell cls below 83 (2^74*2^50)
    20081686515991266434408833420501935125 10905472294418172753143952817323340 11549515281560986234612762923761664
    (k_class_gen k w 506019961846417 20081686515991266434408833420501935125 (2^74) (2^50) cell
      (w_class (3^(74-19)) w 491007206725627 372347357738467 506019961846417 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 75`: `w ≡ 919273258510555 (mod 2^50)`, lower arm cashed after `80` letters. -/
theorem step_75 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^75 * w) (cls : (3^(75-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 75 w k (by norm_num) cell cls below 80 (2^75*2^50)
    27974655161935641248769752434302739477 13503816096165493156938689262124646 20532471611663975528200467420020736
    (k_class_gen k w 919273258510555 27974655161935641248769752434302739477 (2^75) (2^50) cell
      (w_class (3^(75-19)) w 491007206725627 874715723807905 919273258510555 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 76`: `w ≡ 1057024357398601 (mod 2^50)`, lower arm cashed after `83` letters. -/
theorem step_76 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^76 * w) (cls : (3^(76-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 76 w k (by norm_num) cell cls below 83 (2^76*2^50)
    4879770349153685836395814490855924757 2649986608616869521013723256585933 46198061126243944938451051695046656
    (k_class_gen k w 1057024357398601 4879770349153685836395814490855924757 (2^76) (2^50) cell
      (w_class (3^(76-19)) w 491007206725627 1042171845831051 1057024357398601 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 77`: `w ≡ 1102941390361283 (mod 2^50)`, lower arm cashed after `81` letters. -/
theorem step_77 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^77 * w) (cls : (3^(77-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 77 w k (by norm_num) cell cls below 81 (2^77*2^50)
    46196908294122126138708957100519416853 33449986257422167946159408370330010 123194829669983853169202804520124416
    (k_class_gen k w 1102941390361283 46196908294122126138708957100519416853 (2^77) (2^50) cell
      (w_class (3^(77-19)) w 491007206725627 347390615277017 1102941390361283 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 79`: `w ≡ 998248970917739 (mod 2^50)`, lower arm cashed after `83` letters. -/
theorem step_79 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^79 * w) (cls : (3^(79-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 79 w k (by norm_num) cell cls below 83 (2^79*2^50)
    167723143104295607244251250540538455061 91082991899116528614471416696857396 369584489009951559507608413560373248
    (k_class_gen k w 998248970917739 167723143104295607244251250540538455061 (2^79) (2^50) cell
      (w_class (3^(79-19)) w 491007206725627 914298884797265 998248970917739 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 80`: `w ≡ 708049625920121 (mod 2^50)`, lower arm cashed after `86` letters. -/
theorem step_80 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^80 * w) (cls : (3^(80-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 80 w k (by norm_num) cell cls below 86 (2^80*2^50)
    608468979358801358361778724375998718997 371736546630038368155371581062949480 831565100272391008892118930510839808
    (k_class_gen k w 708049625920121 608468979358801358361778724375998718997 (2^80) (2^50) cell
      (w_class (3^(80-19)) w 491007206725627 680066263879963 708049625920121 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Step at the explicit family for every tower height `h ≥ 62` except `h = 78`.**
For `h ≥ 81` this is the landed `SameCofactorCashTwentyOne.step`; the new cells are
`h = 62 … 77, 79, 80`. -/
theorem step_shallow {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ)
    (hh : 62 ≤ h) (hne : h ≠ 78)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  rcases Nat.lt_or_ge h 81 with hlt | hge
  · interval_cases h
    all_goals first
      | exact absurd rfl hne
      | exact step_62 hp w k cell cls below
      | exact step_63 hp w k cell cls below
      | exact step_64 hp w k cell cls below
      | exact step_65 hp w k cell cls below
      | exact step_66 hp w k cell cls below
      | exact step_67 hp w k cell cls below
      | exact step_68 hp w k cell cls below
      | exact step_69 hp w k cell cls below
      | exact step_70 hp w k cell cls below
      | exact step_71 hp w k cell cls below
      | exact step_72 hp w k cell cls below
      | exact step_73 hp w k cell cls below
      | exact step_74 hp w k cell cls below
      | exact step_75 hp w k cell cls below
      | exact step_76 hp w k cell cls below
      | exact step_77 hp w k cell cls below
      | exact step_79 hp w k cell cls below
      | exact step_80 hp w k cell cls below
  · exact SameCofactorCashTwentyOne.step hp h w k hge cell cls below

#print axioms step_shallow

end CollatzConjecture.SameCofactorCashTwentyOneShallow

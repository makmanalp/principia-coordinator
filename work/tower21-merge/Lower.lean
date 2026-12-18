import Collatz.Community.Ledger.SameCofactorCashTwentyOneShallow

/-! # Step at the explicit (2;1,4) family: the lower cells (30 cells, 23 <= h <= 61)

Sorbet170 (backlog #315). Same class `3^(h-19)*w = 491007206725627 (mod 2^50)` and the same lemma
`step_of_lower` as `SameCofactorCashTwentyOneShallow` (Pandoro152); paper statement and replay by
Dingus129 (note n-5d10c21d4f, `shallow.py`). Each listed cell is cashed on the whole class by one
affine word of `h+4+s` letters, with no new condition on `w`:
`h = 23 24 27 28 29 31 32 37..48 51..61`, `s = 24 25 33 34 34 32 34 10 28 21 30 22 23 15 16 21 46 16 17
20 30 13 12 11 15 16 16 15 16 39`. The cells 19-22, 25, 26, 30, 33-36, 49, 50, 78 need a split on
more bits of `w` and are not covered. -/

namespace CollatzConjecture.SameCofactorCashTwentyOneLower

open TriplingOneFamilySparseRequests
open CollatzConjecture.SameCofactorCashTwentyOneShallow

/-- Cell `h = 23`: `w ≡ 242361797815435 (mod 2^50)`, lower arm cashed after `51` letters. -/
theorem step_23 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^23 * w) (cls : (3^(23-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 23 w k (by norm_num) cell cls below 51 (2^23*2^50)
    474773142818602574869 317588820213846028 6317841784428822528
    (k_class_gen k w 242361797815435 474773142818602574869 (2^23) (2^50) cell
      (w_class (3^(23-19)) w 491007206725627 903499925244081 242361797815435 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 24`: `w ≡ 831387203833561 (mod 2^50)`, lower arm cashed after `53` letters. -/
theorem step_24 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^24 * w) (cls : (3^(24-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 24 w k (by norm_num) cell cls below 53 (2^24*2^50)
    601541663451447518229 301790829096052742 9476762676643233792
    (k_class_gen k w 831387203833561 601541663451447518229 (2^24) (2^50) cell
      (w_class (3^(24-19)) w 491007206725627 301166641748027 831387203833561 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 27`: `w ≡ 989892039304219 (mod 2^50)`, lower arm cashed after `64` letters. -/
theorem step_27 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^27 * w) (cls : (3^(27-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 27 w k (by norm_num) cell cls below 64 (2^27*2^50)
    4278005864986299819029 2291925687386505770 80959687397729501184
    (k_class_gen k w 989892039304219 4278005864986299819029 (2^27) (2^50) cell
      (w_class (3^(27-19)) w 491007206725627 177954306263649 989892039304219 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 28`: `w ≡ 1080563950996489 (mod 2^50)`, lower arm cashed after `66` letters. -/
theorem step_28 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^28 * w) (cls : (3^(28-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 28 w k (by norm_num) cell cls below 66 (2^28*2^50)
    47212450651679934342165 18970420768707772693 121439531096594251776
    (k_class_gen k w 1080563950996489 47212450651679934342165 (2^28) (2^50) cell
      (w_class (3^(28-19)) w 491007206725627 59318102087883 1080563950996489 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 29`: `w ≡ 1110787921560579 (mod 2^50)`, lower arm cashed after `67` letters. -/
theorem step_29 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^29 * w) (cls : (3^(29-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 29 w k (by norm_num) cell cls below 67 (2^29*2^50)
    176579232144028121916437 106426873204526678293 364318593289782755328
    (k_class_gen k w 1110787921560579 176579232144028121916437 (2^29) (2^50) cell
      (w_class (3^(29-19)) w 491007206725627 19772700695961 1110787921560579 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 31`: `w ≡ 498720849120939 (mod 2^50)`, lower arm cashed after `67` letters. -/
theorem step_31 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^31 * w) (cls : (3^(31-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 31 w k (by norm_num) cell cls below 67 (2^31*2^50)
    1865058647754218942456853 1124097991668932629969 1457274373159131021312
    (k_class_gen k w 498720849120939 1865058647754218942456853 (2^31) (2^50) cell
      (w_class (3^(31-19)) w 491007206725627 377496935691537 498720849120939 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 32`: `w ≡ 166240283040313 (mod 2^50)`, lower arm cashed after `70` letters. -/
theorem step_32 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^32 * w) (cls : (3^(32-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 32 w k (by norm_num) cell cls below 70 (2^32*2^50)
    1992939606686368714679317 1351320420193001341021 3278867339608044797952
    (k_class_gen k w 166240283040313 1992939606686368714679317 (2^32) (2^50) cell
      (w_class (3^(32-19)) w 491007206725627 125832311897179 166240283040313 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 37`: `w ≡ 1066350694884131 (mod 2^50)`, lower arm cashed after `51` letters. -/
theorem step_37 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^37 * w) (cls : (3^(37-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 37 w k (by norm_num) cell cls below 51 (2^37*2^50)
    55367956978834785613603861 37037150059007372789990 103511519796081828298752
    (k_class_gen k w 1066350694884131 55367956978834785613603861 (2^37) (2^50) cell
      (w_class (3^(37-19)) w 491007206725627 371184464441593 1066350694884131 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 38`: `w ≡ 730750200575585 (mod 2^50)`, lower arm cashed after `70` letters. -/
theorem step_38 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^38 * w) (cls : (3^(38-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 38 w k (by norm_num) cell cls below 70 (2^38*2^50)
    19930626473058851933086741 13514038483616763894794 209847509734914867068928
    (k_class_gen k w 730750200575585 19930626473058851933086741 (2^38) (2^50) cell
      (w_class (3^(38-19)) w 491007206725627 874328092708947 730750200575585 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 39`: `w ≡ 618883369139403 (mod 2^50)`, lower arm cashed after `64` letters. -/
theorem step_39 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^39 * w) (cls : (3^(39-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 39 w k (by norm_num) cell cls below 64 (2^39*2^50)
    615275759111898366928970773 329631693279435889522651 331610879581100036849664
    (k_class_gen k w 618883369139403 615275759111898366928970773 (2^39) (2^50) cell
      (w_class (3^(39-19)) w 491007206725627 291442697569649 618883369139403 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 40`: `w ≡ 206294456379801 (mod 2^50)`, lower arm cashed after `74` letters. -/
theorem step_40 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^40 * w) (cls : (3^(40-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 40 w k (by norm_num) cell cls below 74 (2^40*2^50)
    393202494561767906143331349 149969516935726407784195 472156896903558450905088
    (k_class_gen k w 206294456379801 393202494561767906143331349 (2^40) (2^50) cell
      (w_class (3^(40-19)) w 491007206725627 472447534804091 206294456379801 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 41`: `w ≡ 68764818793267 (mod 2^50)`, lower arm cashed after `67` letters. -/
theorem step_41 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^41 * w) (cls : (3^(41-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 41 w k (by norm_num) cell cls below 67 (2^41*2^50)
    1070447011051934448885654549 645173993193410179210222 1492248958114950165823488
    (k_class_gen k w 68764818793267 1070447011051934448885654549 (2^41) (2^50) cell
      (w_class (3^(41-19)) w 491007206725627 532782480548905 68764818793267 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 42`: `w ≡ 773521544159505 (mod 2^50)`, lower arm cashed after `69` letters. -/
theorem step_42 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^42 * w) (cls : (3^(42-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 42 w k (by norm_num) cell cls below 69 (2^42*2^50)
    1521943355378712144047203349 687973058357361611689463 2238373437172425248735232
    (k_class_gen k w 773521544159505 1521943355378712144047203349 (2^42) (2^50) cell
      (w_class (3^(42-19)) w 491007206725627 928194098078051 773521544159505 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 43`: `w ≡ 257840514719835 (mod 2^50)`, lower arm cashed after `62` letters. -/
theorem step_43 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^43 * w) (cls : (3^(43-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 43 w k (by norm_num) cell cls below 62 (2^43*2^50)
    172354199216056907622736917 123117492582330227303638 7074365431063467452792832
    (k_class_gen k w 257840514719835 172354199216056907622736917 (2^43) (2^50) cell
      (w_class (3^(43-19)) w 491007206725627 684698001640225 257840514719835 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 44`: `w ≡ 85946838239945 (mod 2^50)`, lower arm cashed after `64` letters. -/
theorem step_44 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^44 * w) (cls : (3^(44-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 44 w k (by norm_num) cell cls below 64 (2^44*2^50)
    5874974971296314882801755157 3147495930211854619808363 10611548146595201179189248
    (k_class_gen k w 85946838239945 5874974971296314882801755157 (2^44) (2^50) cell
      (w_class (3^(44-19)) w 491007206725627 978832605108491 85946838239945 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 45`: `w ≡ 403948915027523 (mod 2^50)`, lower arm cashed after `70` letters. -/
theorem step_45 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^45 * w) (cls : (3^(45-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 45 w k (by norm_num) cell cls below 70 (2^45*2^50)
    22881415905060543131845092373 15514832688205575986633611 26860481246069102984822784
    (k_class_gen k w 403948915027523 22881415905060543131845092373 (2^45) (2^50) cell
      (w_class (3^(45-19)) w 491007206725627 701577503983705 403948915027523 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 46`: `w ≡ 509949607290049 (mod 2^50)`, lower arm cashed after `96` letters. -/
theorem step_46 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^46 * w) (cls : (3^(46-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 46 w k (by norm_num) cell cls below 96 (2^46*2^50)
    47423736946614084896797975573 20626244552879500612922785 34459103409208924260971952
    (k_class_gen k w 509949607290049 47423736946614084896797975573 (2^46) (2^50) cell
      (w_class (3^(46-19)) w 491007206725627 984459105889651 509949607290049 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 47`: `w ≡ 920583140325099 (mod 2^50)`, lower arm cashed after `67` letters. -/
theorem step_47 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^47 * w) (cls : (3^(47-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 47 w k (by norm_num) cell cls below 67 (2^47*2^50)
    63785284307649779406766564373 38444319203901992458094116 95503933319356810612703232
    (k_class_gen k w 920583140325099 63785284307649779406766564373 (2^47) (2^50) cell
      (w_class (3^(47-19)) w 491007206725627 1078752973191633 920583140325099 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 48`: `w ≡ 306861046775033 (mod 2^50)`, lower arm cashed after `69` letters. -/
theorem step_48 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^48 * w) (cls : (3^(48-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 48 w k (by norm_num) cell cls below 69 (2^48*2^50)
    180330532567359359204804224021 81515877425482084632806162 143255899979035215919054848
    (k_class_gen k w 306861046775033 180330532567359359204804224021 (2^48) (2^50) cell
      (w_class (3^(48-19)) w 491007206725627 359584324397211 306861046775033 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 51`: `w ≡ 428365189451899 (mod 2^50)`, lower arm cashed after `75` letters. -/
theorem step_51 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^51 * w) (cls : (3^(51-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 51 w k (by norm_num) cell cls below 75 (2^51*2^50)
    191769606016515599110772581397 109712917294578323865422119 1450465987287731561180430336
    (k_class_gen k w 428365189451899 191769606016515599110772581397 (2^51) (2^50) cell
      (w_class (3^(51-19)) w 491007206725627 1014117855134081 428365189451899 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 52`: `w ≡ 893388334379049 (mod 2^50)`, lower arm cashed after `86` letters. -/
theorem step_52 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^52 * w) (cls : (3^(52-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 52 w k (by norm_num) cell cls below 86 (2^52*2^50)
    3751692564334234093123408716821 2292049858240695340061430997 3097821400584246996388282368
    (k_class_gen k w 893388334379049 3751692564334234093123408716821 (2^52) (2^50) cell
      (w_class (3^(52-19)) w 491007206725627 713339253992235 893388334379049 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 53`: `w ≡ 297796111459683 (mod 2^50)`, lower arm cashed after `70` letters. -/
theorem step_53 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^53 * w) (cls : (3^(53-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 53 w k (by norm_num) cell cls below 70 (2^53*2^50)
    1054372135633128816478353318933 714921110796998406581126894 6876283198993690364114632704
    (k_class_gen k w 297796111459683 1054372135633128816478353318933 (2^53) (2^50) cell
      (w_class (3^(53-19)) w 491007206725627 237779751330745 297796111459683 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 54`: `w ≡ 99265370486561 (mod 2^50)`, lower arm cashed after `70` letters. -/
theorem step_54 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^54 * w) (cls : (3^(54-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 54 w k (by norm_num) cell cls below 70 (2^54*2^50)
    6016961717716282106697400149013 4079824200086325027009900361 13752566397987380728229265408
    (k_class_gen k w 99265370486561 6016961717716282106697400149013 (2^54) (2^50) cell
      (w_class (3^(54-19)) w 491007206725627 829859855005331 99265370486561 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 55`: `w ≡ 408388425776395 (mod 2^50)`, lower arm cashed after `70` letters. -/
theorem step_55 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^55 * w) (cls : (3^(55-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 55 w k (by norm_num) cell cls below 70 (2^55*2^50)
    16086157973655607774825848464405 10907281725608336350038837809 27505132795974761456458530816
    (k_class_gen k w 408388425776395 16086157973655607774825848464405 (2^55) (2^50) cell
      (w_class (3^(55-19)) w 491007206725627 651919920615985 408388425776395 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 56`: `w ≡ 886729413153881 (mod 2^50)`, lower arm cashed after `75` letters. -/
theorem step_56 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^56 * w) (cls : (3^(56-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 56 w k (by norm_num) cell cls below 75 (2^56*2^50)
    9277349075180711270946646483989 5307645215220263504920084924 46414911593207409957773770752
    (k_class_gen k w 886729413153881 9277349075180711270946646483989 (2^56) (2^50) cell
      (w_class (3^(56-19)) w 491007206725627 967906578100411 886729413153881 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 57`: `w ≡ 670876439998835 (mod 2^50)`, lower arm cashed after `77` letters. -/
theorem step_57 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^57 * w) (cls : (3^(57-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 57 w k (by norm_num) cell cls below 77 (2^57*2^50)
    31781355947733007500290180211733 13636774939336164972920914142 69622367389811114936660656128
    (k_class_gen k w 670876439998835 31781355947733007500290180211733 (2^57) (2^50) cell
      (w_class (3^(57-19)) w 491007206725627 1073235463928553 670876439998835 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 58`: `w ≡ 598925448947153 (mod 2^50)`, lower arm cashed after `78` letters. -/
theorem step_58 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^58 * w) (cls : (3^(58-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 58 w k (by norm_num) cell cls below 78 (2^58*2^50)
    317216155244790143972482553177109 204167121911453002145263861982 208867102169433344809981968384
    (k_class_gen k w 598925448947153 317216155244790143972482553177109 (2^58) (2^50) cell
      (w_class (3^(58-19)) w 491007206725627 357745154642851 598925448947153 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 59`: `w ≡ 574941785263259 (mod 2^50)`, lower arm cashed after `78` letters. -/
theorem step_59 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^59 * w) (cls : (3^(59-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 59 w k (by norm_num) cell cls below 78 (2^59*2^50)
    399333170223352659359558794961941 257019394189941056999191533034 417734204338866689619963936768
    (k_class_gen k w 574941785263259 399333170223352659359558794961941 (2^59) (2^50) cell
      (w_class (3^(59-19)) w 491007206725627 869848322776033 574941785263259 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 60`: `w ≡ 566947230701961 (mod 2^50)`, lower arm cashed after `80` letters. -/
theorem step_60 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^60 * w) (cls : (3^(60-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 60 w k (by norm_num) cell cls below 80 (2^60*2^50)
    237732144436776518428838942434325 114757130696983147771366501109 626601306508300034429945905152
    (k_class_gen k w 566947230701961 237732144436776518428838942434325 (2^60) (2^50) cell
      (w_class (3^(60-19)) w 491007206725627 1040549378820427 566947230701961 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Cell `h = 61`: `w ≡ 188982410233987 (mod 2^50)`, lower arm cashed after `104` letters. -/
theorem step_61 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^61 * w) (cls : (3^(61-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 61 w k (by norm_num) cell cls below 104 (2^61*2^50)
    1860763746757334967318524483822613 768213498509167486124767772255 1071815952440034380213271595008
    (k_class_gen k w 188982410233987 1860763746757334967318524483822613 (2^61) (2^50) cell
      (w_class (3^(61-19)) w 491007206725627 1097449730835225 188982410233987 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Step at the explicit family for the 30 lower cells listed.** -/
theorem step_lower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ)
    (hh : h = 23 ∨ h = 24 ∨ h = 27 ∨ h = 28 ∨ h = 29 ∨ h = 31 ∨ h = 32 ∨ h = 37 ∨ h = 38 ∨ h = 39 ∨ h = 40 ∨ h = 41 ∨ h = 42 ∨ h = 43 ∨ h = 44 ∨ h = 45 ∨ h = 46 ∨ h = 47 ∨ h = 48 ∨ h = 51 ∨ h = 52 ∨ h = 53 ∨ h = 54 ∨ h = 55 ∨ h = 56 ∨ h = 57 ∨ h = 58 ∨ h = 59 ∨ h = 60 ∨ h = 61)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact step_23 hp w k cell cls below
    | exact step_24 hp w k cell cls below
    | exact step_27 hp w k cell cls below
    | exact step_28 hp w k cell cls below
    | exact step_29 hp w k cell cls below
    | exact step_31 hp w k cell cls below
    | exact step_32 hp w k cell cls below
    | exact step_37 hp w k cell cls below
    | exact step_38 hp w k cell cls below
    | exact step_39 hp w k cell cls below
    | exact step_40 hp w k cell cls below
    | exact step_41 hp w k cell cls below
    | exact step_42 hp w k cell cls below
    | exact step_43 hp w k cell cls below
    | exact step_44 hp w k cell cls below
    | exact step_45 hp w k cell cls below
    | exact step_46 hp w k cell cls below
    | exact step_47 hp w k cell cls below
    | exact step_48 hp w k cell cls below
    | exact step_51 hp w k cell cls below
    | exact step_52 hp w k cell cls below
    | exact step_53 hp w k cell cls below
    | exact step_54 hp w k cell cls below
    | exact step_55 hp w k cell cls below
    | exact step_56 hp w k cell cls below
    | exact step_57 hp w k cell cls below
    | exact step_58 hp w k cell cls below
    | exact step_59 hp w k cell cls below
    | exact step_60 hp w k cell cls below
    | exact step_61 hp w k cell cls below

#print axioms step_lower

end CollatzConjecture.SameCofactorCashTwentyOneLower

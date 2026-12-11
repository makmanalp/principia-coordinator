import Collatz.Community.Ledger.Row314OwnThreeCore

namespace CollatzConjecture.Row314OwnThreeFourFive
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private leaf meet from Collatz.Community.Ledger.Row314OwnThreeCore

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private theorem node243_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1522+559872*z)) : Q P (1522+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=19) (j:=92) (by decide +kernel)
  | succ t =>
    have e : 1522+559872*(t+1)=561394+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨561394,559872⟩) (clock:=8)
      (gs:=[⟨⟨2422486450,2415919104⟩,28,false⟩,⟨⟨130814268850,130459631616⟩,29,true⟩,⟨⟨170331058,169869312⟩,21,true⟩]) (by decide +kernel) t below

private theorem node243_81 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (188146+559872*z)) : Q P (188146+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=53) (j:=175) (by decide +kernel)
  | succ t =>
    have e : 188146+559872*(t+1)=748018+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨748018,559872⟩) (clock:=8)
      (gs:=[⟨⟨38733549490,28991029248⟩,30,false⟩,⟨⟨697203892306,521838526464⟩,31,true⟩,⟨⟨661799007154,495338913792⟩,23,true⟩,⟨⟨441199338130,330225942528⟩,24,false⟩,⟨⟨6274835030962,4696546738176⟩,31,true⟩,⟨⟨3529594705330,2641807540224⟩,27,true⟩,⟨⟨18824505095602,14089640214528⟩,31,true⟩,⟨⟨43575244210,32614907904⟩,27,true⟩,⟨⟨1613897938,1207959552⟩,27,true⟩,⟨⟨12911183794,9663676416⟩,30,true⟩,⟨⟨806949010,603979776⟩,26,true⟩,⟨⟨100868626,75497472⟩,23,true⟩,⟨⟨2420846002,1811939328⟩,26,true⟩,⟨⟨47873170,35831808⟩,14,false⟩,⟨⟨392177017234,293534171136⟩,27,false⟩,⟨⟨82724839570,61917364224⟩,20,false⟩,⟨⟨232401195442,173946175488⟩,31,true⟩,⟨⟨4085177266,3057647616⟩,22,true⟩,⟨⟨4841689906,3623878656⟩,27,false⟩]) (by decide +kernel) t below

private theorem node243_162 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (374770+559872*z)) : Q P (374770+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=51) (j:=97) (by decide +kernel)
  | succ t =>
    have e : 374770+559872*(t+1)=934642+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨934642,559872⟩) (clock:=8)
      (gs:=[⟨⟨1008276274,603979776⟩,26,false⟩,⟨⟨108893843218,65229815808⟩,28,false⟩,⟨⟨1306726119730,782757789696⟩,30,true⟩,⟨⟨48397263058,28991029248⟩,30,false⟩,⟨⟨48397262770,28991029248⟩,30,true⟩,⟨⟨5104398898,3057647616⟩,22,true⟩,⟨⟨40835191186,24461180928⟩,25,false⟩,⟨⟨16132421170,9663676416⟩,30,false⟩,⟨⟨2016551314,1207959552⟩,27,false⟩,⟨⟨16132410514,9663676416⟩,30,true⟩,⟨⟨9074480914,5435817984⟩,26,false⟩,⟨⟨3024826930,1811939328⟩,26,true⟩,⟨⟨3024825778,1811939328⟩,26,true⟩,⟨⟨59817106,35831808⟩,14,false⟩,⟨⟨490021740946,293534171136⟩,27,false⟩,⟨⟨103363960978,61917364224⟩,20,false⟩,⟨⟨290383253938,173946175488⟩,31,true⟩,⟨⟨5104393138,3057647616⟩,22,true⟩,⟨⟨6049649458,3623878656⟩,27,false⟩]) (by decide +kernel) t below

private theorem node81_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1522+186624*z)) : Q P (1522+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1522+186624*z=1522+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_0 inv _ below
  · have e : 1522+186624*z=188146+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_81 inv _ below
  · have e : 1522+186624*z=374770+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_162 inv _ below

private theorem node81_27 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (63730+186624*z)) : Q P (63730+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=61) (j:=64) (by decide +kernel)
  | succ t =>
    have e : 63730+186624*(t+1)=250354+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨250354,186624⟩) (clock:=8)
      (gs:=[⟨⟨303838642,226492416⟩,23,false⟩,⟨⟨16407287218,12230590464⟩,24,true⟩,⟨⟨29168512786,21743271936⟩,28,false⟩,⟨⟨350022154546,260919263232⟩,30,true⟩,⟨⟨700044315058,521838526464⟩,31,false⟩,⟨⟨19445675410,14495514624⟩,29,true⟩,⟨⟨56969650,42467328⟩,19,false⟩,⟨⟨116673869746,86973087744⟩,30,false⟩,⟨⟨233347738546,173946175488⟩,31,false⟩,⟨⟨3076361650,2293235712⟩,20,true⟩,⟨⟨50639698,37748736⟩,22,true⟩,⟨⟨3240940978,2415919104⟩,28,true⟩,⟨⟨2002834,1492992⟩,11,false⟩,⟨⟨2050901938,1528823808⟩,21,false⟩,⟨⟨16407215506,12230590464⟩,24,false⟩,⟨⟨131257724338,97844723712⟩,27,false⟩,⟨⟨21876287410,16307453952⟩,26,true⟩,⟨⟨25927454098,19327352832⟩,31,false⟩,⟨⟨7292096434,5435817984⟩,26,true⟩,⟨⟨101279026,75497472⟩,23,false⟩]) (by decide +kernel) t below

private theorem node243_54 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (125938+559872*z)) : Q P (125938+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=45) (j:=110) (by decide +kernel)
  | succ t =>
    have e : 125938+559872*(t+1)=685810+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨685810,559872⟩) (clock:=8)
      (gs:=[⟨⟨184960018,150994944⟩,24,false⟩,⟨⟨5918720338,4831838208⟩,29,false⟩,⟨⟨71024644018,57982058496⟩,31,true⟩,⟨⟨2959359922,2415919104⟩,28,false⟩,⟨⟨71024638258,57982058496⟩,31,false⟩,⟨⟨79902719794,65229815808⟩,28,false⟩,⟨⟨8878079890,7247757312⟩,28,false⟩,⟨⟨8878077874,7247757312⟩,28,false⟩,⟨⟨71024622994,57982058496⟩,31,false⟩,⟨⟨554879890,452984832⟩,24,true⟩,⟨⟨1109759410,905969664⟩,25,false⟩,⟨⟨44945257906,36691771392⟩,24,false⟩,⟨⟨213073814962,173946175488⟩,31,false⟩,⟨⟨59927008690,48922361856⟩,26,false⟩,⟨⟨26634225970,21743271936⟩,28,false⟩,⟨⟨5918716882,4831838208⟩,29,true⟩]) (by decide +kernel) t below

private theorem node243_135 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (312562+559872*z)) : Q P (312562+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=104) (j:=123) (by decide +kernel)
  | succ t =>
    have e : 312562+559872*(t+1)=872434+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨872434,559872⟩) (clock:=8)
      (gs:=[⟨⟨941166514,603979776⟩,26,false⟩,⟨⟨11293996978,7247757312⟩,28,false⟩,⟨⟨90351975826,57982058496⟩,31,false⟩,⟨⟨705874834,452984832⟩,24,true⟩,⟨⟨7529330098,4831838208⟩,29,false⟩,⟨⟨1696012210,1088391168⟩,11,false⟩,⟨⟨57175851826,36691771392⟩,24,false⟩,⟨⟨385936999858,247669456896⟩,22,true⟩,⟨⟨64322833330,41278242816⟩,21,true⟩,⟨⟨25411489714,16307453952⟩,26,true⟩,⟨⟨1882332082,1207959552⟩,27,false⟩]) (by decide +kernel) t below

private theorem node243_216 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (499186+559872*z)) : Q P (499186+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=44) (j:=63) (by decide +kernel)
  | succ t =>
    have e : 499186+559872*(t+1)=1059058+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1059058,559872⟩) (clock:=8)
      (gs:=[⟨⟨9139949362,4831838208⟩,29,false⟩,⟨⟨34703245234,18345885696⟩,23,false⟩,⟨⟨4442015388466,2348273369088⟩,30,false⟩,⟨⟨208219471282,110075314176⟩,24,false⟩,⟨⟨36559796626,19327352832⟩,31,false⟩,⟨⟨4569974578,2415919104⟩,28,true⟩,⟨⟨1713739186,905969664⟩,25,false⟩,⟨⟨4569971122,2415919104⟩,28,false⟩]) (by decide +kernel) t below

private theorem node81_54 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (125938+186624*z)) : Q P (125938+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 125938+186624*z=125938+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_54 inv _ below
  · have e : 125938+186624*z=312562+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_135 inv _ below
  · have e : 125938+186624*z=499186+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_216 inv _ below

private theorem node27_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1522+62208*z)) : Q P (1522+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1522+62208*z=1522+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_0 inv _ below
  · have e : 1522+62208*z=63730+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_27 inv _ below
  · have e : 1522+62208*z=125938+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_54 inv _ below

private theorem node81_9 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (22258+186624*z)) : Q P (22258+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=42) (j:=72) (by decide +kernel)
  | succ t =>
    have e : 22258+186624*(t+1)=208882+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨208882,186624⟩) (clock:=8)
      (gs:=[⟨⟨676017586,603979776⟩,26,false⟩,⟨⟨16224422194,14495514624⟩,29,false⟩,⟨⟨4563118738,4076863488⟩,24,false⟩,⟨⟨15400525618,13759414272⟩,21,false⟩,⟨⟨48673266130,43486543872⟩,29,false⟩,⟨⟨219029697586,195689447424⟩,28,true⟩,⟨⟨876118790962,782757789696⟩,30,true⟩,⟨⟨6844678066,6115295232⟩,23,true⟩,⟨⟨584079216562,521838526464⟩,31,true⟩,⟨⟨4056105682,3623878656⟩,27,true⟩,⟨⟨1671058,1492992⟩,11,false⟩,⟨⟨16224363442,14495514624⟩,29,false⟩,⟨⟨10816239250,9663676416⟩,30,false⟩,⟨⟨2628346140082,2348273369088⟩,30,true⟩,⟨⟨48673075762,43486543872⟩,29,true⟩,⟨⟨6084134290,5435817984⟩,26,false⟩,⟨⟨21125458,18874368⟩,21,false⟩,⟨⟨292038326578,260919263232⟩,30,false⟩,⟨⟨12168263602,10871635968⟩,27,true⟩]) (by decide +kernel) t below

private theorem node243_36 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (84466+559872*z)) : Q P (84466+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=33) (j:=106) (by decide +kernel)
  | succ t =>
    have e : 84466+559872*(t+1)=644338+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨644338,559872⟩) (clock:=8)
      (gs:=[⟨⟨21721906,18874368⟩,21,false⟩,⟨⟨100094543794,86973087744⟩,30,false⟩,⟨⟨42227385490,36691771392⟩,24,true⟩,⟨⟨2026914504850,1761205026816⟩,28,true⟩,⟨⟨12511817650,10871635968⟩,27,true⟩,⟨⟨1390201138,1207959552⟩,27,false⟩,⟨⟨50047235506,43486543872⟩,29,false⟩,⟨⟨3518946226,3057647616⟩,22,true⟩,⟨⟨2085300946,1811939328⟩,26,false⟩,⟨⟨16682407570,14495514624⟩,29,true⟩,⟨⟨42227344306,36691771392⟩,24,true⟩,⟨⟨347550130,301989888⟩,25,false⟩]) (by decide +kernel) t below

private theorem node243_117 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (271090+559872*z)) : Q P (271090+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=56) (j:=56) (by decide +kernel)
  | succ t =>
    have e : 271090+559872*(t+1)=830962+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨830962,559872⟩) (clock:=8)
      (gs:=[⟨⟨14006674,9437184⟩,20,false⟩,⟨⟨1792853938,1207959552⟩,27,false⟩,⟨⟨14342831506,9663676416⟩,30,false⟩,⟨⟨3829073842,2579890176⟩,17,false⟩,⟨⟨30632590738,20639121408⟩,20,false⟩,⟨⟨10210863538,6879707136⟩,20,false⟩,⟨⟨72610583986,48922361856⟩,26,false⟩,⟨⟨1134540370,764411904⟩,20,false⟩,⟨⟨20911848100786,14089640214528⟩,31,true⟩,⟨⟨28685662642,19327352832⟩,31,false⟩,⟨⟨21514246930,14495514624⟩,29,true⟩]) (by decide +kernel) t below

private theorem node243_198 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (457714+559872*z)) : Q P (457714+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=67) (j:=124) (by decide +kernel)
  | succ t =>
    have e : 457714+559872*(t+1)=1017586+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1017586,559872⟩) (clock:=8)
      (gs:=[⟨⟨1097754418,603979776⟩,26,false⟩,⟨⟨4168036306,2293235712⟩,20,false⟩,⟨⟨266754323602,146767085568⟩,26,false⟩,⟨⟨33344290450,18345885696⟩,23,true⟩,⟨⟨2845379456434,1565515579392⟩,31,true⟩,⟨⟨44459054002,24461180928⟩,25,true⟩,⟨⟨17564056498,9663676416⟩,30,true⟩,⟨⟨3293260498,1811939328⟩,26,false⟩,⟨⟨26346083986,14495514624⟩,29,true⟩,⟨⟨66688525234,36691771392⟩,24,true⟩,⟨⟨29639345554,16307453952⟩,26,true⟩,⟨⟨237114765874,130459631616⟩,29,false⟩,⟨⟨26346085138,14495514624⟩,29,true⟩]) (by decide +kernel) t below

private theorem node81_36 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (84466+186624*z)) : Q P (84466+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 84466+186624*z=84466+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_36 inv _ below
  · have e : 84466+186624*z=271090+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_117 inv _ below
  · have e : 84466+186624*z=457714+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_198 inv _ below

private theorem node243_63 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (146674+559872*z)) : Q P (146674+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=135) (j:=105) (by decide +kernel)
  | succ t =>
    have e : 146674+559872*(t+1)=706546+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨706546,559872⟩) (clock:=8)
      (gs:=[⟨⟨24390734770,19327352832⟩,31,false⟩,⟨⟨92608571314,73383542784⟩,25,true⟩,⟨⟨203485618,161243136⟩,13,false⟩,⟨⟨4573262386,3623878656⟩,27,false⟩,⟨⟨26046158482,20639121408⟩,20,true⟩,⟨⟨329274892594,260919263232⟩,30,true⟩,⟨⟨123478084018,97844723712⟩,27,false⟩,⟨⟨10289840338,8153726976⟩,25,true⟩,⟨⟨493912314802,391378894848⟩,29,false⟩,⟨⟨658549753138,521838526464⟩,31,true⟩,⟨⟨36586097362,28991029248⟩,30,false⟩,⟨⟨457842610,362797056⟩,11,true⟩,⟨⟨71457202,56623104⟩,21,true⟩,⟨⟨160778674,127401984⟩,19,false⟩,⟨⟨109758220210,86973087744⟩,30,false⟩,⟨⟨723503890,573308928⟩,18,true⟩,⟨⟨6097678642,4831838208⟩,29,false⟩,⟨⟨6097675186,4831838208⟩,29,false⟩,⟨⟨54879073714,43486543872⟩,29,false⟩,⟨⟨3858684850,3057647616⟩,22,true⟩,⟨⟨762209074,603979776⟩,26,false⟩]) (by decide +kernel) t below

private theorem node729_144 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (333298+1679616*z)) : Q P (333298+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=74) (j:=163) (by decide +kernel)
  | succ t =>
    have e : 333298+1679616*(t+1)=2012914+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2012914,1679616⟩) (clock:=8)
      (gs:=[⟨⟨407155762,339738624⟩,22,false⟩,⟨⟨8685989650,7247757312⟩,28,false⟩,⟨⟨208463745970,173946175488⟩,31,false⟩,⟨⟨312695618482,260919263232⟩,30,false⟩,⟨⟨90479026,75497472⟩,23,false⟩,⟨⟨723832210,603979776⟩,26,false⟩,⟨⟨458049970,382205952⟩,19,false⟩,⟨⟨542874034,452984832⟩,24,true⟩,⟨⟨17371962802,14495514624⟩,29,false⟩,⟨⟨87945561874,73383542784⟩,25,true⟩,⟨⟨4122448210,3439853568⟩,19,false⟩,⟨⟨32979585682,27518828544⟩,22,true⟩,⟨⟨58630374802,48922361856⟩,26,true⟩,⟨⟨469042999858,391378894848⟩,29,false⟩,⟨⟨197877515698,165112971264⟩,23,false⟩,⟨⟨104231777842,86973087744⟩,30,false⟩]) (by decide +kernel) t below

private theorem node729_387 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (893170+1679616*z)) : Q P (893170+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=106) (j:=44) (by decide +kernel)
  | succ t =>
    have e : 893170+1679616*(t+1)=2572786+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2572786,1679616⟩) (clock:=8)
      (gs:=[⟨⟨66611414962,43486543872⟩,29,false⟩,⟨⟨8093286917938,5283615080448⟩,28,false⟩,⟨⟨4552473891250,2972033482752⟩,24,false⟩,⟨⟨505830432178,330225942528⟩,24,false⟩,⟨⟨399668489650,260919263232⟩,30,false⟩,⟨⟨149875684786,97844723712⟩,27,true⟩,⟨⟨24979280914,16307453952⟩,26,true⟩,⟨⟨199834247602,130459631616⟩,29,true⟩,⟨⟨112406764690,73383542784⟩,25,false⟩,⟨⟨14050845586,9172942848⟩,22,true⟩,⟨⟨29605073842,19327352832⟩,31,true⟩,⟨⟨22203805618,14495514624⟩,29,true⟩,⟨⟨20582290,13436928⟩,11,false⟩,⟨⟨1798507972018,1174136684544⟩,29,false⟩,⟨⟨1011660735538,660451885056⟩,25,true⟩,⟨⟨164658322,107495424⟩,14,true⟩,⟨⟨29605069234,19327352832⟩,31,false⟩,⟨⟨44407599922,28991029248⟩,30,false⟩,⟨⟨2398010396050,1565515579392⟩,31,true⟩,⟨⟨252915158962,165112971264⟩,23,true⟩]) (by decide +kernel) t below

private theorem node729_630 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1453042+1679616*z)) : Q P (1453042+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=108) (j:=195) (by decide +kernel)
  | succ t =>
    have e : 1453042+1679616*(t+1)=3132658+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨3132658,1679616⟩) (clock:=8)
      (gs:=[⟨⟨81106929586,43486543872⟩,29,false⟩,⟨⟨9854491944754,5283615080448⟩,28,false⟩,⟨⟨5543151718834,2972033482752⟩,24,false⟩,⟨⟨615905746354,330225942528⟩,24,false⟩,⟨⟨486641577394,260919263232⟩,30,false⟩,⟨⟨182490592690,97844723712⟩,27,true⟩,⟨⟨54071286706,28991029248⟩,30,false⟩,⟨⟨563242546,301989888⟩,25,false⟩,⟨⟨27035639218,14495514624⟩,29,false⟩,⟨⟨136867923730,73383542784⟩,25,true⟩,⟨⟨6415683922,3439853568⟩,19,false⟩,⟨⟨51325471378,27518828544⟩,22,true⟩,⟨⟨91245282706,48922361856⟩,26,true⟩,⟨⟨729962263090,391378894848⟩,29,false⟩,⟨⟨307952829874,165112971264⟩,23,false⟩,⟨⟨162213836338,86973087744⟩,30,false⟩]) (by decide +kernel) t below

private theorem node243_144 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (333298+559872*z)) : Q P (333298+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 333298+559872*z=333298+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_144 inv _ below
  · have e : 333298+559872*z=893170+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_387 inv _ below
  · have e : 333298+559872*z=1453042+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_630 inv _ below

private theorem node243_225 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (519922+559872*z)) : Q P (519922+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=113) (j:=121) (by decide +kernel)
  | succ t =>
    have e : 519922+559872*(t+1)=1079794+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1079794,559872⟩) (clock:=8)
      (gs:=[⟨⟨18637812658,9663676416⟩,30,false⟩,⟨⟨89562516274,46438023168⟩,18,false⟩,⟨⟨4528988477362,2348273369088⟩,30,true⟩,⟨⟨35382722482,18345885696⟩,23,true⟩,⟨⟨3019325673394,1565515579392⟩,31,true⟩,⟨⟨20967539410,10871635968⟩,27,true⟩,⟨⟨8638354,4478976⟩,11,false⟩,⟨⟨83870098354,43486543872⟩,29,false⟩,⟨⟨2329724818,1207959552⟩,27,false⟩,⟨⟨106148087218,55037657088⟩,23,false⟩,⟨⟨55913395762,28991029248⟩,30,false⟩]) (by decide +kernel) t below

private theorem node81_63 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (146674+186624*z)) : Q P (146674+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 146674+186624*z=146674+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_63 inv _ below
  · have e : 146674+186624*z=333298+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_144 inv _ below
  · have e : 146674+186624*z=519922+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_225 inv _ below

private theorem node27_9 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (22258+62208*z)) : Q P (22258+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 22258+62208*z=22258+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_9 inv _ below
  · have e : 22258+62208*z=84466+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_36 inv _ below
  · have e : 22258+62208*z=146674+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_63 inv _ below

private theorem node81_18 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (42994+186624*z)) : Q P (42994+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=119) (j:=81) (by decide +kernel)
  | succ t =>
    have e : 42994+186624*(t+1)=229618+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨229618,186624⟩) (clock:=8)
      (gs:=[⟨⟨2902834,2359296⟩,18,false⟩,⟨⟨1836946,1492992⟩,11,false⟩,⟨⟨1881032626,1528823808⟩,21,false⟩,⟨⟨15048261010,12230590464⟩,24,false⟩,⟨⟨120386088370,97844723712⟩,27,false⟩,⟨⟨20064348082,16307453952⟩,26,true⟩,⟨⟨557342866,452984832⟩,24,true⟩,⟨⟨2972495314,2415919104⟩,28,false⟩,⟨⟨1444632722866,1174136684544⟩,29,true⟩,⟨⟨541737271090,440301256704⟩,26,true⟩]) (by decide +kernel) t below

private theorem node81_45 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (105202+186624*z)) : Q P (105202+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  | succ t =>
    have e : 105202+186624*(t+1)=291826+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨291826,186624⟩) (clock:=8)
      (gs:=[⟨⟨796888882,509607936⟩,21,false⟩,⟨⟨177086386,113246208⟩,22,true⟩,⟨⟨944461234,603979776⟩,26,true⟩,⟨⟨118057906,75497472⟩,23,true⟩,⟨⟨29514034,18874368⟩,21,true⟩]) (by decide +kernel) t below

private theorem node243_72 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (167410+559872*z)) : Q P (167410+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=37) (j:=159) (by decide +kernel)
  | succ t =>
    have e : 167410+559872*(t+1)=727282+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨727282,559872⟩) (clock:=8)
      (gs:=[⟨⟨1985974066,1528823808⟩,21,false⟩,⟨⟨441327538,339738624⟩,22,true⟩,⟨⟨3138330034,2415919104⟩,28,true⟩,⟨⟨127102469554,97844723712⟩,27,true⟩,⟨⟨75319982002,57982058496⟩,31,true⟩,⟨⟨392289202,301989888⟩,25,true⟩]) (by decide +kernel) t below

private theorem node729_153 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (354034+1679616*z)) : Q P (354034+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=73) (j:=54) (by decide +kernel)
  | succ t =>
    have e : 354034+1679616*(t+1)=2033650+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2033650,1679616⟩) (clock:=8)
      (gs:=[⟨⟨5850305938,4831838208⟩,29,false⟩,⟨⟨947749562290,782757789696⟩,30,true⟩,⟨⟨78979130290,65229815808⟩,28,true⟩,⟨⟨947749534642,782757789696⟩,30,true⟩,⟨⟨1895499069490,1565515579392⟩,31,false⟩,⟨⟨11700611506,9663676416⟩,30,true⟩]) (by decide +kernel) t below

private theorem node729_396 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (913906+1679616*z)) : Q P (913906+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=53) (j:=183) (by decide +kernel)
  | succ t =>
    have e : 913906+1679616*(t+1)=2593522+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2593522,1679616⟩) (clock:=8)
      (gs:=[⟨⟨1865230642,1207959552⟩,27,false⟩,⟨⟨169969145266,110075314176⟩,24,false⟩,⟨⟨31869214642,20639121408⟩,20,false⟩,⟨⟨25180613938,16307453952⟩,26,true⟩,⟨⟨805779630514,521838526464⟩,31,true⟩,⟨⟨268593206194,173946175488⟩,31,false⟩,⟨⟨1680603058,1088391168⟩,11,true⟩,⟨⟨8393537170,5435817984⟩,26,false⟩,⟨⟨226625504050,146767085568⟩,26,true⟩,⟨⟨100722443698,65229815808⟩,28,false⟩,⟨⟨14921838514,9663676416⟩,30,false⟩,⟨⟨22382757298,14495514624⟩,29,true⟩]) (by decide +kernel) t below

private theorem node729_639 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1473778+1679616*z)) : Q P (1473778+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=60) (j:=79) (by decide +kernel)
  | succ t =>
    have e : 1473778+1679616*(t+1)=3153394+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨3153394,1679616⟩) (clock:=8)
      (gs:=[⟨⟨2267883442,1207959552⟩,27,false⟩,⟨⟨25227154,13436928⟩,11,false⟩,⟨⟨163287582130,86973087744⟩,30,false⟩,⟨⟨27214595506,14495514624⟩,29,true⟩]) (by decide +kernel) t below

private theorem node243_153 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (354034+559872*z)) : Q P (354034+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 354034+559872*z=354034+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_153 inv _ below
  · have e : 354034+559872*z=913906+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_396 inv _ below
  · have e : 354034+559872*z=1473778+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_639 inv _ below

private theorem node243_234 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (540658+559872*z)) : Q P (540658+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=44) (j:=44) (by decide +kernel)
  | succ t =>
    have e : 540658+559872*(t+1)=1100530+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1100530,559872⟩) (clock:=8)
      (gs:=[⟨⟨2374466482,1207959552⟩,27,false⟩,⟨⟨113974392466,57982058496⟩,31,false⟩,⟨⟨37991463634,19327352832⟩,31,false⟩,⟨⟨341923162546,173946175488⟩,31,true⟩,⟨⟨113974383538,57982058496⟩,31,false⟩,⟨⟨713144242,362797056⟩,11,true⟩,⟨⟨3561698962,1811939328⟩,26,false⟩,⟨⟨96165872434,48922361856⟩,26,true⟩,⟨⟨42740385202,21743271936⟩,28,false⟩,⟨⟨8804242,4478976⟩,11,false⟩,⟨⟨56987141554,28991029248⟩,30,false⟩,⟨⟨341922821554,173946175488⟩,31,false⟩,⟨⟨64110528946,32614907904⟩,27,true⟩,⟨⟨27046629298,13759414272⟩,21,false⟩,⟨⟨384663172402,195689447424⟩,28,false⟩,⟨⟨7123392082,3623878656⟩,27,true⟩,⟨⟨18031086226,9172942848⟩,22,true⟩,⟨⟨296807986,150994944⟩,24,false⟩]) (by decide +kernel) t below

private theorem node81_72 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (167410+186624*z)) : Q P (167410+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 167410+186624*z=167410+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_72 inv _ below
  · have e : 167410+186624*z=354034+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_153 inv _ below
  · have e : 167410+186624*z=540658+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_234 inv _ below

private theorem node27_18 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (42994+62208*z)) : Q P (42994+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 42994+62208*z=42994+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_18 inv _ below
  · have e : 42994+62208*z=105202+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_45 inv _ below
  · have e : 42994+62208*z=167410+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_72 inv _ below

theorem node9_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1522+20736*z)) : Q P (1522+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1522+20736*z=1522+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_0 inv _ below
  · have e : 1522+20736*z=22258+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_9 inv _ below
  · have e : 1522+20736*z=42994+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_18 inv _ below

end CollatzConjecture.Row314OwnThreeFourFive

import Collatz.Community.Ledger.Row314OwnThreeCore

namespace CollatzConjecture.Row314OwnThreeFourFive
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private leaf meet from Collatz.Community.Ledger.Row314OwnThreeCore

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private theorem node81_1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (3826+186624*z)) : Q P (3826+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=31) (j:=31) (by decide +kernel)
  | succ t =>
    have e : 3826+186624*(t+1)=190450+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨190450,186624⟩) (clock:=8)
      (gs:=[⟨⟨154091314,150994944⟩,24,false⟩,⟨⟨449330288050,440301256704⟩,26,false⟩,⟨⟨29585533330,28991029248⟩,30,true⟩,⟨⟨2465450290,2415919104⟩,28,false⟩,⟨⟨390041938,382205952⟩,19,false⟩,⟨⟨3120335506,3057647616⟩,22,true⟩,⟨⟨22189048210,21743271936⟩,28,false⟩,⟨⟨37444018834,36691771392⟩,24,false⟩,⟨⟨43135509704626,42268920643584⟩,31,true⟩,⟨⟨399402866098,391378894848⟩,29,false⟩,⟨⟨29585397394,28991029248⟩,30,false⟩,⟨⟨3698174674,3623878656⟩,27,true⟩]) (by decide +kernel) t below

private theorem node243_28 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (66034+559872*z)) : Q P (66034+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=34) (j:=34) (by decide +kernel)
  | succ t =>
    have e : 66034+559872*(t+1)=625906+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨625906,559872⟩) (clock:=8)
      (gs:=[⟨⟨42201010,37748736⟩,22,false⟩,⟨⟨284856850,254803968⟩,20,false⟩,⟨⟨10254846610,9172942848⟩,22,true⟩,⟨⟨8102594962,7247757312⟩,28,true⟩]) (by decide +kernel) t below

private theorem node729_109 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (252658+1679616*z)) : Q P (252658+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=77) (j:=53) (by decide +kernel)
  | succ t =>
    have e : 252658+1679616*(t+1)=1932274+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1932274,1679616⟩) (clock:=8)
      (gs:=[⟨⟨11117353906,9663676416⟩,30,false⟩,⟨⟨586266706,509607936⟩,21,false⟩,⟨⟨66704123026,57982058496⟩,31,true⟩,⟨⟨9380266930,8153726976⟩,25,false⟩,⟨⟨25014044818,21743271936⟩,28,true⟩,⟨⟨989325010,859963392⟩,17,false⟩,⟨⟨7914600082,6879707136⟩,20,true⟩,⟨⟨66704117554,57982058496⟩,31,false⟩,⟨⟨600337058194,521838526464⟩,31,true⟩,⟨⟨15829199794,13759414272⟩,21,false⟩,⟨⟨33352058674,28991029248⟩,30,false⟩,⟨⟨450252791218,391378894848⟩,29,false⟩,⟨⟨23743799506,20639121408⟩,20,false⟩,⟨⟨18760532914,16307453952⟩,26,true⟩,⟨⟨11117349298,9663676416⟩,30,false⟩,⟨⟨25014035890,21743271936⟩,28,false⟩,⟨⟨21105592786,18345885696⟩,23,false⟩,⟨⟨66704095666,57982058496⟩,31,true⟩,⟨⟨22234693042,19327352832⟩,31,true⟩,⟨⟨21105587602,18345885696⟩,23,false⟩,⟨⟨7035195826,6115295232⟩,23,false⟩,⟨⟨3126753586,2717908992⟩,25,false⟩]) (by decide +kernel) t below

private theorem node729_352 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (812530+1679616*z)) : Q P (812530+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=52) (j:=152) (by decide +kernel)
  | succ t =>
    have e : 812530+1679616*(t+1)=2492146+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2492146,1679616⟩) (clock:=8)
      (gs:=[⟨⟨28677142450,19327352832⟩,31,false⟩,⟨⟨64523570482,43486543872⟩,29,false⟩,⟨⟨605591506,408146688⟩,8,false⟩,⟨⟨18147254194,12230590464⟩,24,true⟩,⟨⟨32261786002,21743271936⟩,28,true⟩]) (by decide +kernel) t below

private theorem node729_595 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1372402+1679616*z)) : Q P (1372402+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=39) (j:=39) (by decide +kernel)
  | succ t =>
    have e : 1372402+1679616*(t+1)=3052018+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨3052018,1679616⟩) (clock:=8)
      (gs:=[⟨⟨8779899826,4831838208⟩,29,false⟩,⟨⟨711171888562,391378894848⟩,29,true⟩,⟨⟨8779899538,4831838208⟩,29,false⟩,⟨⟨316076383378,173946175488⟩,31,false⟩,⟨⟨39509547922,21743271936⟩,28,true⟩,⟨⟨79019095474,43486543872⟩,29,false⟩,⟨⟨4267031156146,2348273369088⟩,30,true⟩,⟨⟨3955415986,2176782336⟩,12,false⟩,⟨⟨1234673362,679477248⟩,23,true⟩,⟨⟨4389949234,2415919104⟩,28,false⟩,⟨⟨474114517426,260919263232⟩,30,true⟩,⟨⟨1422343552402,782757789696⟩,30,true⟩,⟨⟨177792944050,97844723712⟩,27,true⟩,⟨⟨35119593874,19327352832⟩,31,false⟩,⟨⟨39509543314,21743271936⟩,28,true⟩]) (by decide +kernel) t below

private theorem node243_109 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (252658+559872*z)) : Q P (252658+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 252658+559872*z=252658+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_109 inv _ below
  · have e : 252658+559872*z=812530+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_352 inv _ below
  · have e : 252658+559872*z=1372402+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_595 inv _ below

private theorem node243_190 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (439282+559872*z)) : Q P (439282+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=116) (j:=59) (by decide +kernel)
  | succ t =>
    have e : 439282+559872*(t+1)=999154+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨999154,559872⟩) (clock:=8)
      (gs:=[⟨⟨17245930546,9663676416⟩,30,false⟩,⟨⟨155213375122,86973087744⟩,30,true⟩,⟨⟨155213375410,86973087744⟩,30,true⟩,⟨⟨12277620658,6879707136⟩,20,true⟩,⟨⟨65480644018,36691771392⟩,24,true⟩,⟨⟨51737793490,28991029248⟩,30,false⟩,⟨⟨9700836274,5435817984⟩,26,true⟩,⟨⟨2155740562,1207959552⟩,27,true⟩,⟨⟨6467221810,3623878656⟩,27,false⟩,⟨⟨1077869458,603979776⟩,26,false⟩,⟨⟨36832820626,20639121408⟩,20,true⟩,⟨⟨4604102578,2579890176⟩,17,true⟩,⟨⟨1616804146,905969664⟩,25,false⟩]) (by decide +kernel) t below

private theorem node81_28 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (66034+186624*z)) : Q P (66034+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 66034+186624*z=66034+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_28 inv _ below
  · have e : 66034+186624*z=252658+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_109 inv _ below
  · have e : 66034+186624*z=439282+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_190 inv _ below

private theorem node81_55 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (128242+186624*z)) : Q P (128242+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=62) (j:=65) (by decide +kernel)
  | succ t =>
    have e : 128242+186624*(t+1)=314866+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨314866,186624⟩) (clock:=8)
      (gs:=[⟨⟨509507506,301989888⟩,25,false⟩,⟨⟨4076060050,2415919104⟩,28,true⟩,⟨⟨146738162962,86973087744⟩,30,true⟩,⟨⟨3439175698,2038431744⟩,23,true⟩,⟨⟨32608480690,19327352832⟩,31,false⟩,⟨⟨73369074610,43486543872⟩,29,true⟩,⟨⟨47766322,28311552⟩,20,true⟩]) (by decide +kernel) t below

private theorem node27_1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (3826+62208*z)) : Q P (3826+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3826+62208*z=3826+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_1 inv _ below
  · have e : 3826+62208*z=66034+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_28 inv _ below
  · have e : 3826+62208*z=128242+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_55 inv _ below

private theorem node81_10 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (24562+186624*z)) : Q P (24562+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  | succ t =>
    have e : 24562+186624*(t+1)=211186+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨211186,186624⟩) (clock:=8)
      (gs:=[⟨⟨42717106,37748736⟩,22,false⟩,⟨⟨4613447602,4076863488⟩,24,false⟩,⟨⟨21871158706,19327352832⟩,31,true⟩,⟨⟨108127666,95551488⟩,17,true⟩,⟨⟨9226897714,8153726976⟩,25,false⟩,⟨⟨1459724050,1289945088⟩,16,false⟩,⟨⟨147630363346,130459631616⟩,29,true⟩,⟨⟨40547890,35831808⟩,14,true⟩,⟨⟨8201687986,7247757312⟩,28,true⟩,⟨⟨1689490,1492992⟩,11,false⟩,⟨⟨64075474,56623104⟩,21,true⟩,⟨⟨512603794,452984832⟩,24,false⟩,⟨⟨4100830354,3623878656⟩,27,true⟩,⟨⟨2306717074,2038431744⟩,23,false⟩,⟨⟨768905650,679477248⟩,23,false⟩,⟨⟨1025207218,905969664⟩,25,false⟩,⟨⟨6151243186,5435817984⟩,26,true⟩]) (by decide +kernel) t below

private theorem node81_37 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (86770+186624*z)) : Q P (86770+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=99) (j:=85) (by decide +kernel)
  | succ t =>
    have e : 86770+186624*(t+1)=273394+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨273394,186624⟩) (clock:=8)
      (gs:=[⟨⟨7078414258,4831838208⟩,29,false⟩,⟨⟨47779296274,32614907904⟩,27,true⟩,⟨⟨2293406223058,1565515579392⟩,31,true⟩,⟨⟨40313781298,27518828544⟩,22,false⟩,⟨⟨4353888380338,2972033482752⟩,24,true⟩,⟨⟨191117185426,130459631616⟩,29,true⟩,⟨⟨3359481778,2293235712⟩,20,true⟩,⟨⟨17917236658,12230590464⟩,24,true⟩,⟨⟨764468810290,521838526464⟩,31,false⟩,⟨⟨127411468210,86973087744⟩,30,true⟩,⟨⟨7963216786,5435817984⟩,26,true⟩,⟨⟨1769601970,1207959552⟩,27,false⟩,⟨⟨42470448562,28991029248⟩,30,false⟩,⟨⟨84940897042,57982058496⟩,31,false⟩,⟨⟨382234036690,260919263232⟩,30,true⟩,⟨⟨7963209010,5435817984⟩,26,false⟩,⟨⟨21235217842,14495514624⟩,29,false⟩,⟨⟨21235217554,14495514624⟩,29,false⟩,⟨⟨2654402194,1811939328⟩,26,true⟩,⟨⟨2187154,1492992⟩,11,false⟩,⟨⟨82949842,56623104⟩,21,true⟩,⟨⟨124424722,84934656⟩,20,false⟩,⟨⟨4479290002,3057647616⟩,22,true⟩,⟨⟨10617574834,7247757312⟩,28,false⟩]) (by decide +kernel) t below

private theorem node243_64 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (148978+559872*z)) : Q P (148978+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=29) (j:=29) (by decide +kernel)
  | succ t =>
    have e : 148978+559872*(t+1)=708850+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨708850,559872⟩) (clock:=8)
      (gs:=[⟨⟨12235134898,9663676416⟩,30,false⟩,⟨⟨13065546898,10319560704⟩,19,true⟩,⟨⟨41293580338,32614907904⟩,27,true⟩,⟨⟨660697285042,521838526464⟩,31,false⟩,⟨⟨1633193362,1289945088⟩,16,true⟩,⟨⟨18352701874,14495514624⟩,29,false⟩,⟨⟨73410804658,57982058496⟩,31,false⟩,⟨⟨6882262930,5435817984⟩,26,false⟩,⟨⟨459335602,362797056⟩,11,true⟩,⟨⟨12235130290,9663676416⟩,30,false⟩,⟨⟨123880693906,97844723712⟩,27,true⟩,⟨⟨2229852490642,1761205026816⟩,28,true⟩,⟨⟨495522773938,391378894848⟩,29,true⟩,⟨⟨139365780274,110075314176⟩,24,true⟩,⟨⟨1529391250,1207959552⟩,27,false⟩,⟨⟨5670802,4478976⟩,11,false⟩,⟨⟨764694802,603979776⟩,26,true⟩,⟨⟨286760530,226492416⟩,23,false⟩]) (by decide +kernel) t below

private theorem node243_145 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (335602+559872*z)) : Q P (335602+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=60) (j:=57) (by decide +kernel)
  | succ t =>
    have e : 335602+559872*(t+1)=895474+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨895474,559872⟩) (clock:=8)
      (gs:=[⟨⟨966022066,603979776⟩,26,false⟩,⟨⟨407540530,254803968⟩,20,false⟩,⟨⟨90564562,56623104⟩,21,true⟩,⟨⟨7163794,4478976⟩,11,false⟩,⟨⟨271693522,169869312⟩,21,true⟩,⟨⟨15456338866,9663676416⟩,30,false⟩]) (by decide +kernel) t below

private theorem node729_226 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (522226+1679616*z)) : Q P (522226+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=25) (j:=25) (by decide +kernel)
  | succ t =>
    have e : 522226+1679616*(t+1)=2201842+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2201842,1679616⟩) (clock:=8)
      (gs:=[⟨⟨3167077330,2415919104⟩,28,false⟩,⟨⟨14251847986,10871635968⟩,27,true⟩,⟨⟨25336618642,19327352832⟩,31,false⟩,⟨⟨38004927922,28991029248⟩,30,true⟩,⟨⟨4008332242,3057647616⟩,22,false⟩,⟨⟨18037495090,13759414272⟩,21,true⟩,⟨⟨32066657938,24461180928⟩,25,false⟩,⟨⟨256533263506,195689447424⟩,28,true⟩,⟨⟨4750615954,3623878656⟩,27,false⟩,⟨⟨513066522034,391378894848⟩,29,true⟩,⟨⟨334027666,254803968⟩,20,false⟩,⟨⟨12024995986,9172942848⟩,22,true⟩,⟨⟨21377770642,16307453952⟩,26,false⟩,⟨⟨865799710642,660451885056⟩,25,false⟩,⟨⟨2052265980466,1565515579392⟩,31,false⟩,⟨⟨342044327314,260919263232⟩,30,true⟩,⟨⟨42755540914,32614907904⟩,27,true⟩,⟨⟨3167076754,2415919104⟩,28,false⟩,⟨⟨890740306,679477248⟩,23,false⟩]) (by decide +kernel) t below

private theorem node729_469 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1082098+1679616*z)) : Q P (1082098+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=69) (j:=107) (by decide +kernel)
  | succ t =>
    have e : 1082098+1679616*(t+1)=2761714+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2761714,1679616⟩) (clock:=8)
      (gs:=[⟨⟨1986192082,1207959552⟩,27,false⟩,⟨⟨2574104938642,1565515579392⟩,31,true⟩,⟨⟨5791736112562,3522410053632⟩,29,false⟩,⟨⟨2574104938930,1565515579392⟩,31,true⟩,⟨⟨17375208386482,10567230160896⟩,29,false⟩,⟨⟨4343802090418,2641807540224⟩,27,false⟩,⟨⟨5791736120626,3522410053632⟩,29,true⟩,⟨⟨95337220114,57982058496⟩,31,true⟩,⟨⟨1986191506,1207959552⟩,27,true⟩,⟨⟨1117232722,679477248⟩,23,false⟩]) (by decide +kernel) t below

private theorem node729_712 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1641970+1679616*z)) : Q P (1641970+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=53) (j:=194) (by decide +kernel)
  | succ t =>
    have e : 1641970+1679616*(t+1)=3321586+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨3321586,1679616⟩) (clock:=8)
      (gs:=[⟨⟨19110763954,9663676416⟩,30,false⟩,⟨⟨114664584466,57982058496⟩,31,false⟩,⟨⟨217683547570,110075314176⟩,24,true⟩,⟨⟨2388845458,1207959552⟩,27,false⟩,⟨⟨19110763666,9663676416⟩,30,true⟩,⟨⟨38221525810,19327352832⟩,31,false⟩,⟨⟨435367066546,220150628352⟩,25,true⟩,⟨⟨85998432178,43486543872⟩,29,false⟩,⟨⟨9555381298,4831838208⟩,29,false⟩,⟨⟨257995290034,130459631616⟩,29,false⟩,⟨⟨257995289746,130459631616⟩,29,false⟩,⟨⟨32249411218,16307453952⟩,26,true⟩,⟨⟨4777689394,2415919104⟩,28,false⟩,⟨⟨1343725138,679477248⟩,23,false⟩]) (by decide +kernel) t below

private theorem node243_226 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (522226+559872*z)) : Q P (522226+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 522226+559872*z=522226+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_226 inv _ below
  · have e : 522226+559872*z=1082098+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_469 inv _ below
  · have e : 522226+559872*z=1641970+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_712 inv _ below

private theorem node81_64 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (148978+186624*z)) : Q P (148978+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 148978+186624*z=148978+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_64 inv _ below
  · have e : 148978+186624*z=335602+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_145 inv _ below
  · have e : 148978+186624*z=522226+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_226 inv _ below

private theorem node27_10 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (24562+62208*z)) : Q P (24562+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 24562+62208*z=24562+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_10 inv _ below
  · have e : 24562+62208*z=86770+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_37 inv _ below
  · have e : 24562+62208*z=148978+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_64 inv _ below

private theorem node81_19 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (45298+186624*z)) : Q P (45298+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=66) (j:=58) (by decide +kernel)
  | succ t =>
    have e : 45298+186624*(t+1)=231922+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨231922,186624⟩) (clock:=8)
      (gs:=[⟨⟨23455666,18874368⟩,21,false⟩,⟨⟨12009296818,9663676416⟩,30,false⟩,⟨⟨13510458802,10871635968⟩,27,true⟩,⟨⟨36027892018,28991029248⟩,30,true⟩,⟨⟨534349234,429981696⟩,16,true⟩,⟨⟨24018592690,19327352832⟩,31,false⟩,⟨⟨243188251570,195689447424⟩,28,false⟩,⟨⟨13510458514,10871635968⟩,27,false⟩,⟨⟨12009295666,9663676416⟩,30,false⟩,⟨⟨216167318578,173946175488⟩,31,false⟩,⟨⟨648501954994,521838526464⟩,31,true⟩,⟨⟨6004647730,4831838208⟩,29,true⟩,⟨⟨52775218,42467328⟩,19,true⟩,⟨⟨1855378,1492992⟩,11,false⟩,⟨⟨1899906994,1528823808⟩,21,false⟩,⟨⟨2251741618,1811939328⟩,26,true⟩,⟨⟨844403122,679477248⟩,23,true⟩,⟨⟨2533209490,2038431744⟩,23,true⟩,⟨⟨375290290,301989888⟩,25,true⟩,⟨⟨46911250,37748736⟩,22,true⟩]) (by decide +kernel) t below

private theorem node81_46 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (107506+186624*z)) : Q P (107506+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=63) (j:=47) (by decide +kernel)
  | succ t =>
    have e : 107506+186624*(t+1)=294130+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨294130,186624⟩) (clock:=8)
      (gs:=[⟨⟨5711451058,3623878656⟩,27,false⟩,⟨⟨822448953298,521838526464⟩,31,false⟩,⟨⟨1387882613458,880602513408⟩,27,true⟩,⟨⟨308418358546,195689447424⟩,28,true⟩,⟨⟨2634808399282,1671768834048⟩,20,true⟩,⟨⟨925255075762,587068342272⟩,28,true⟩,⟨⟨100396594,63700992⟩,18,false⟩,⟨⟨10842832306,6879707136⟩,20,true⟩,⟨⟨3701020102066,2348273369088⟩,30,true⟩,⟨⟨68537406898,43486543872⟩,29,true⟩,⟨⟨7615264690,4831838208⟩,29,false⟩,⟨⟨7615264402,4831838208⟩,29,false⟩,⟨⟨14873554,9437184⟩,20,false⟩,⟨⟨66930994,42467328⟩,19,true⟩,⟨⟨2353042,1492992⟩,11,false⟩,⟨⟨2409514930,1528823808⟩,21,false⟩,⟨⟨2855721394,1811939328⟩,26,true⟩,⟨⟨7615255474,4831838208⟩,29,false⟩,⟨⟨3614271634,2293235712⟩,20,false⟩,⟨⟨451783954,286654464⟩,17,true⟩,⟨⟨22845766546,14495514624⟩,29,true⟩]) (by decide +kernel) t below

private theorem node243_73 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (169714+559872*z)) : Q P (169714+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=67) (j:=121) (by decide +kernel)
  | succ t =>
    have e : 169714+559872*(t+1)=729586+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨729586,559872⟩) (clock:=8)
      (gs:=[⟨⟨25186047922,19327352832⟩,31,false⟩,⟨⟨8714126625202,6687075336192⟩,22,false⟩,⟨⟨170005823506,130459631616⟩,29,true⟩,⟨⟨85002910642,65229815808⟩,28,false⟩,⟨⟨30983560990642,23776267862016⟩,27,false⟩,⟨⟨1147539295666,880602513408⟩,27,false⟩,⟨⟨25186047634,19327352832⟩,31,true⟩,⟨⟨55340434,42467328⟩,19,true⟩]) (by decide +kernel) t below

private theorem node243_154 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (356338+559872*z)) : Q P (356338+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=116) (j:=43) (by decide +kernel)
  | succ t =>
    have e : 356338+559872*(t+1)=916210+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨916210,559872⟩) (clock:=8)
      (gs:=[⟨⟨3953563570,2415919104⟩,28,false⟩,⟨⟨47442762802,28991029248⟩,30,false⟩,⟨⟨7685727589522,4696546738176⟩,31,false⟩,⟨⟨26686554130,16307453952⟩,26,true⟩,⟨⟨1921431901618,1174136684544⟩,29,false⟩,⟨⟨8646443555122,5283615080448⟩,28,true⟩,⟨⟨3842863802290,2348273369088⟩,30,true⟩,⟨⟨853969733938,521838526464⟩,31,true⟩]) (by decide +kernel) t below

private theorem node243_235 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (542962+559872*z)) : Q P (542962+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=43) (j:=124) (by decide +kernel)
  | succ t =>
    have e : 542962+559872*(t+1)=1102834+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1102834,559872⟩) (clock:=8)
      (gs:=[⟨⟨18589330,9437184⟩,20,false⟩,⟨⟨148714642,75497472⟩,23,true⟩]) (by decide +kernel) t below

private theorem node81_73 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (169714+186624*z)) : Q P (169714+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 169714+186624*z=169714+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_73 inv _ below
  · have e : 169714+186624*z=356338+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_154 inv _ below
  · have e : 169714+186624*z=542962+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_235 inv _ below

private theorem node27_19 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (45298+62208*z)) : Q P (45298+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 45298+62208*z=45298+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_19 inv _ below
  · have e : 45298+62208*z=107506+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_46 inv _ below
  · have e : 45298+62208*z=169714+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_73 inv _ below

private theorem node9_1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (3826+20736*z)) : Q P (3826+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3826+20736*z=3826+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_1 inv _ below
  · have e : 3826+20736*z=24562+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_10 inv _ below
  · have e : 3826+20736*z=45298+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_19 inv _ below

private theorem node9_4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (10738+20736*z)) : Q P (10738+20736*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=44) (j:=52) (by decide +kernel)
  | succ t =>
    have e : 10738+20736*(t+1)=31474+20736*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨31474,20736⟩) (clock:=8)
      (gs:=[⟨⟨55954,36864⟩,12,false⟩,⟨⟨57296818,37748736⟩,22,false⟩,⟨⟨458374546,301989888⟩,25,false⟩,⟨⟨7333996690,4831838208⟩,29,false⟩,⟨⟨33002985106,21743271936⟩,28,false⟩,⟨⟨66005970706,43486543872⟩,29,true⟩,⟨⟨33002985394,21743271936⟩,28,true⟩,⟨⟨257835826,169869312⟩,21,false⟩,⟨⟨4641044914,3057647616⟩,22,true⟩,⟨⟨2750248882,1811939328⟩,26,true⟩]) (by decide +kernel) t below

private theorem node27_7 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (17650+62208*z)) : Q P (17650+62208*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=86) (j:=94) (by decide +kernel)
  | succ t =>
    have e : 17650+62208*(t+1)=79858+62208*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨79858,62208⟩) (clock:=8)
      (gs:=[⟨⟨24229810,18874368⟩,21,false⟩,⟨⟨193838482,150994944⟩,24,false⟩,⟨⟨638866,497664⟩,11,false⟩,⟨⟨22999186,17915904⟩,13,true⟩,⟨⟨193836754,150994944⟩,24,false⟩,⟨⟨13956245938,10871635968⟩,27,true⟩,⟨⟨3101387698,2415919104⟩,28,false⟩,⟨⟨6978122290,5435817984⟩,26,true⟩,⟨⟨4652081074,3623878656⟩,27,false⟩,⟨⟨155244466,120932352⟩,11,true⟩,⟨⟨4652076466,3623878656⟩,27,true⟩,⟨⟨31401516466,24461180928⟩,25,false⟩,⟨⟨1744528690,1358954496⟩,24,true⟩]) (by decide +kernel) t below

private theorem node81_16 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (38386+186624*z)) : Q P (38386+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=46) (j:=114) (by decide +kernel)
  | succ t =>
    have e : 38386+186624*(t+1)=225010+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨225010,186624⟩) (clock:=8)
      (gs:=[⟨⟨364106674,301989888⟩,25,false⟩,⟨⟨1415646785458,1174136684544⟩,29,true⟩,⟨⟨23302826290,19327352832⟩,31,false⟩,⟨⟨11651413042,9663676416⟩,30,true⟩,⟨⟨182052658,150994944⟩,24,false⟩,⟨⟨3276947890,2717908992⟩,25,true⟩,⟨⟨14746264498,12230590464⟩,24,false⟩,⟨⟨409618450,339738624⟩,22,false⟩,⟨⟨11651369266,9663676416⟩,30,true⟩,⟨⟨11651365810,9663676416⟩,30,false⟩,⟨⟨69908194738,57982058496⟩,31,false⟩,⟨⟨3110539186,2579890176⟩,17,true⟩,⟨⟨4915419058,4076863488⟩,24,false⟩,⟨⟨157293409330,130459631616⟩,29,false⟩,⟨⟨707820341554,587068342272⟩,28,true⟩,⟨⟨874838962,725594112⟩,12,false⟩,⟨⟨1456420402,1207959552⟩,27,false⟩]) (by decide +kernel) t below

private theorem node81_43 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (100594+186624*z)) : Q P (100594+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=28) (j:=28) (by decide +kernel)
  | succ t =>
    have e : 100594+186624*(t+1)=287218+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨287218,186624⟩) (clock:=8)
      (gs:=[⟨⟨7262002,4718592⟩,19,false⟩,⟨⟨784296370,509607936⟩,21,true⟩,⟨⟨2352889234,1528823808⟩,21,true⟩,⟨⟨294111154,191102976⟩,18,true⟩]) (by decide +kernel) t below

private theorem node243_70 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (162802+559872*z)) : Q P (162802+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=56) (j:=151) (by decide +kernel)
  | succ t =>
    have e : 162802+559872*(t+1)=722674+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨722674,559872⟩) (clock:=8)
      (gs:=[⟨⟨97450930,75497472⟩,23,false⟩]) (by decide +kernel) t below

private theorem node243_151 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (349426+559872*z)) : Q P (349426+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=82) (j:=47) (by decide +kernel)
  | succ t =>
    have e : 349426+559872*(t+1)=909298+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨909298,559872⟩) (clock:=8)
      (gs:=[⟨⟨3923740594,2415919104⟩,28,false⟩,⟨⟨31389924754,19327352832⟩,31,false⟩,⟨⟨158911511986,97844723712⟩,27,false⟩,⟨⟨31389928210,19327352832⟩,31,false⟩,⟨⟨25864498,15925248⟩,16,false⟩,⟨⟨490467250,301989888⟩,25,false⟩,⟨⟨31389898546,19327352832⟩,31,false⟩,⟨⟨476734084498,293534171136⟩,27,true⟩,⟨⟨35313635890,21743271936⟩,28,true⟩,⟨⟨23542423858,14495514624⟩,29,false⟩,⟨⟨847527258034,521838526464⟩,31,false⟩,⟨⟨79455680434,48922361856⟩,26,true⟩]) (by decide +kernel) t below

private theorem node729_232 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (536050+1679616*z)) : Q P (536050+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=45) (j:=75) (by decide +kernel)
  | succ t =>
    have e : 536050+1679616*(t+1)=2215666+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2215666,1679616⟩) (clock:=8)
      (gs:=[⟨⟨101982781234,77309411328⟩,33,false⟩,⟨⟨516287829970,391378894848⟩,29,false⟩,⟨⟨13939771420594,10567230160896⟩,29,true⟩,⟨⟨19121771314,14495514624⟩,29,true⟩,⟨⟨17725330,13436928⟩,11,false⟩,⟨⟨18150737842,13759414272⟩,21,false⟩,⟨⟨50991373234,38654705664⟩,32,true⟩,⟨⟨25495685938,19327352832⟩,31,false⟩]) (by decide +kernel) t below

private theorem node729_475 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1095922+1679616*z)) : Q P (1095922+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=109) (j:=95) (by decide +kernel)
  | succ t =>
    have e : 1095922+1679616*(t+1)=2775538+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2775538,1679616⟩) (clock:=8)
      (gs:=[⟨⟨15969071026,9663676416⟩,30,false⟩,⟨⟨485060535730,293534171136⟩,27,true⟩,⟨⟨2586989524402,1565515579392⟩,31,true⟩,⟨⟨23953606066,14495514624⟩,29,false⟩,⟨⟨17965204498,10871635968⟩,27,false⟩,⟨⟨862329816082,521838526464⟩,31,true⟩,⟨⟨22204306,13436928⟩,11,false⟩,⟨⟨8982601138,5435817984⟩,26,false⟩,⟨⟨71860809106,43486543872⟩,29,false⟩,⟨⟨287443235890,173946175488⟩,31,false⟩,⟨⟨95814411922,57982058496⟩,31,false⟩,⟨⟨323373640114,195689447424⟩,28,false⟩,⟨⟨15969068434,9663676416⟩,30,false⟩,⟨⟨215582423986,130459631616⟩,29,true⟩]) (by decide +kernel) t below

private theorem node729_718 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1655794+1679616*z)) : Q P (1655794+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=49) (j:=106) (by decide +kernel)
  | succ t =>
    have e : 1655794+1679616*(t+1)=3335410+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨3335410,1679616⟩) (clock:=8)
      (gs:=[⟨⟨38380584754,19327352832⟩,31,false⟩,⟨⟨259068944818,130459631616⟩,29,false⟩,⟨⟨14392719154,7247757312⟩,28,true⟩]) (by decide +kernel) t below

private theorem node243_232 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (536050+559872*z)) : Q P (536050+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 536050+559872*z=536050+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_232 inv _ below
  · have e : 536050+559872*z=1095922+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_475 inv _ below
  · have e : 536050+559872*z=1655794+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_718 inv _ below

private theorem node81_70 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (162802+186624*z)) : Q P (162802+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 162802+186624*z=162802+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_70 inv _ below
  · have e : 162802+186624*z=349426+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_151 inv _ below
  · have e : 162802+186624*z=536050+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_232 inv _ below

private theorem node27_16 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (38386+62208*z)) : Q P (38386+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 38386+62208*z=38386+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_16 inv _ below
  · have e : 38386+62208*z=100594+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_43 inv _ below
  · have e : 38386+62208*z=162802+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_70 inv _ below

private theorem node243_25 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (59122+559872*z)) : Q P (59122+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=67) (j:=67) (by decide +kernel)
  | succ t =>
    have e : 59122+559872*(t+1)=618994+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨618994,559872⟩) (clock:=8)
      (gs:=[⟨⟨5342087602,4831838208⟩,29,false⟩,⟨⟨178270642,161243136⟩,13,false⟩,⟨⟨432709071922,391378894848⟩,29,false⟩,⟨⟨81132950962,73383542784⟩,25,true⟩,⟨⟨108177268114,97844723712⟩,27,true⟩,⟨⟨667760914,603979776⟩,26,true⟩,⟨⟨462077513650,417942208512⟩,18,false⟩,⟨⟨288472716946,260919263232⟩,30,true⟩,⟨⟨6009846706,5435817984⟩,26,false⟩,⟨⟨288472634290,260919263232⟩,30,false⟩,⟨⟨27044309458,24461180928⟩,25,false⟩,⟨⟨21368343250,19327352832⟩,31,false⟩,⟨⟨21368342962,19327352832⟩,31,false⟩,⟨⟨17606962,15925248⟩,16,false⟩,⟨⟨6009837490,5435817984⟩,26,false⟩]) (by decide +kernel) t below

private theorem node243_106 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (245746+559872*z)) : Q P (245746+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=64) (j:=110) (by decide +kernel)
  | succ t =>
    have e : 245746+559872*(t+1)=805618+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨805618,559872⟩) (clock:=8)
      (gs:=[⟨⟨3476348722,2415919104⟩,28,false⟩,⟨⟨5068516470706,3522410053632⟩,29,true⟩,⟨⟨52797045682,36691771392⟩,24,false⟩,⟨⟨2933169202,2038431744⟩,23,true⟩,⟨⟨20858091922,14495514624⟩,29,false⟩,⟨⟨2607261490,1811939328⟩,26,true⟩,⟨⟨7821776818,5435817984⟩,26,false⟩]) (by decide +kernel) t below

private theorem node243_187 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (432370+559872*z)) : Q P (432370+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=83) (j:=94) (by decide +kernel)
  | succ t =>
    have e : 432370+559872*(t+1)=992242+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨992242,559872⟩) (clock:=8)
      (gs:=[⟨⟨267603346,150994944⟩,24,false⟩,⟨⟨520220912050,293534171136⟩,27,false⟩,⟨⟨308279058130,173946175488⟩,31,false⟩,⟨⟨2140826770,1207959552⟩,27,false⟩,⟨⟨25689918898,14495514624⟩,29,true⟩,⟨⟨8563306258,4831838208⟩,29,true⟩,⟨⟨17126609842,9663676416⟩,30,false⟩,⟨⟨35720722,20155392⟩,10,false⟩,⟨⟨154139471794,86973087744⟩,30,false⟩,⟨⟨7937938,4478976⟩,11,true⟩,⟨⟨9633716146,5435817984⟩,26,false⟩]) (by decide +kernel) t below

private theorem node81_25 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (59122+186624*z)) : Q P (59122+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 59122+186624*z=59122+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_25 inv _ below
  · have e : 59122+186624*z=245746+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_106 inv _ below
  · have e : 59122+186624*z=432370+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_187 inv _ below

private theorem node81_52 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (121330+186624*z)) : Q P (121330+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=123) (j:=50) (by decide +kernel)
  | succ t =>
    have e : 121330+186624*(t+1)=307954+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨307954,186624⟩) (clock:=8)
      (gs:=[⟨⟨15946381234,9663676416⟩,30,false⟩,⟨⟨484371329842,293534171136⟩,27,true⟩,⟨⟨25543019314,15479341056⟩,18,false⟩,⟨⟨1291656878002,782757789696⟩,30,true⟩,⟨⟨10091069362,6115295232⟩,23,true⟩,⟨⟨5812456065490,3522410053632⟩,29,false⟩,⟨⟨71758716850,43486543872⟩,29,true⟩,⟨⟨2989938610,1811939328⟩,26,false⟩]) (by decide +kernel) t below

private theorem node81_79 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (183538+186624*z)) : Q P (183538+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=53) (j:=129) (by decide +kernel)
  | succ t =>
    have e : 183538+186624*(t+1)=370162+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨370162,186624⟩) (clock:=8)
      (gs:=[⟨⟨2395944370,1207959552⟩,27,false⟩,⟨⟨28751332402,14495514624⟩,29,false⟩,⟨⟨20959721327026,10567230160896⟩,29,false⟩,⟨⟨7859895497650,3962711310336⟩,26,true⟩,⟨⟨873321722002,440301256704⟩,26,true⟩,⟨⟨109165215250,55037657088⟩,23,true⟩,⟨⟨258761991826,130459631616⟩,29,true⟩,⟨⟨61405433650,30958682112⟩,19,true⟩,⟨⟨129380996530,65229815808⟩,28,true⟩,⟨⟨517523992498,260919263232⟩,30,false⟩,⟨⟨1746643474738,880602513408⟩,27,true⟩,⟨⟨57502665874,28991029248⟩,30,false⟩,⟨⟨7187833234,3623878656⟩,27,true⟩,⟨⟨37436626,18874368⟩,21,false⟩,⟨⟨449239474,226492416⟩,23,false⟩,⟨⟨379045810,191102976⟩,18,true⟩]) (by decide +kernel) t below

private theorem node27_25 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (59122+62208*z)) : Q P (59122+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 59122+62208*z=59122+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_25 inv _ below
  · have e : 59122+62208*z=121330+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_52 inv _ below
  · have e : 59122+62208*z=183538+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_79 inv _ below

private theorem node9_7 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (17650+20736*z)) : Q P (17650+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 17650+20736*z=17650+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_7 inv _ below
  · have e : 17650+20736*z=38386+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_16 inv _ below
  · have e : 17650+20736*z=59122+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_25 inv _ below

theorem node3_1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (3826+6912*z)) : Q P (3826+6912*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3826+6912*z=3826+20736*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_1 inv _ below
  · have e : 3826+6912*z=10738+20736*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_4 inv _ below
  · have e : 3826+6912*z=17650+20736*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_7 inv _ below

end CollatzConjecture.Row314OwnThreeFourFive

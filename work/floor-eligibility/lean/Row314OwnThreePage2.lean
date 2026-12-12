import Collatz.Community.Ledger.Row314OwnThreeCore

namespace CollatzConjecture.Row314OwnThreeFourFive
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private leaf meet from Collatz.Community.Ledger.Row314OwnThreeCore

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private theorem node729_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (6130+1679616*z)) : Q P (6130+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=94) (j:=56) (by decide +kernel)
  | succ t =>
    have e : 6130+1679616*(t+1)=1685746+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1685746,1679616⟩) (clock:=8)
      (gs:=[⟨⟨5455660978,5435817984⟩,26,false⟩,⟨⟨43645287826,43486543872⟩,29,false⟩,⟨⟨110477137330,110075314176⟩,24,false⟩,⟨⟨196403798962,195689447424⟩,28,false⟩,⟨⟨58193717554,57982058496⟩,31,false⟩,⟨⟨19397905714,19327352832⟩,31,false⟩,⟨⟨7274213938,7247757312⟩,28,false⟩,⟨⟨4849475986,4831838208⟩,29,true⟩,⟨⟨5455659826,5435817984⟩,26,false⟩,⟨⟨261871675858,260919263232⟩,30,false⟩,⟨⟨589211270578,587068342272⟩,28,false⟩,⟨⟨29096852914,28991029248⟩,30,true⟩,⟨⟨606184210,603979776⟩,26,false⟩,⟨⟨2727828946,2717908992⟩,25,true⟩,⟨⟨107887762,107495424⟩,14,false⟩,⟨⟨196403679154,195689447424⟩,28,true⟩,⟨⟨3637104562,3623878656⟩,27,false⟩,⟨⟨6554180530,6530347008⟩,12,false⟩,⟨⟨392807292850,391378894848⟩,29,false⟩,⟨⟨8183485234,8153726976⟩,25,true⟩]) (by decide +kernel) t below

private theorem node729_245 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (566002+1679616*z)) : Q P (566002+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=154) (j:=100) (by decide +kernel)
  | succ t =>
    have e : 566002+1679616*(t+1)=2245618+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2245618,1679616⟩) (clock:=8)
      (gs:=[⟨⟨6460085170,4831838208⟩,29,false⟩,⟨⟨18396102034,13759414272⟩,21,true⟩,⟨⟨2299512754,1719926784⟩,18,true⟩]) (by decide +kernel) t below

private theorem node729_488 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1125874+1679616*z)) : Q P (1125874+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=61) (j:=134) (by decide +kernel)
  | succ t =>
    have e : 1125874+1679616*(t+1)=2805490+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2805490,1679616⟩) (clock:=8)
      (gs:=[⟨⟨504419122,301989888⟩,25,true⟩,⟨⟨29925298,17915904⟩,13,false⟩,⟨⟨94578706,56623104⟩,21,false⟩,⟨⟨6053037202,3623878656⟩,27,true⟩,⟨⟨24212133298,14495514624⟩,29,false⟩,⟨⟨7844731241266,4696546738176⟩,31,false⟩,⟨⟨96848533810,57982058496⟩,31,false⟩,⟨⟨8070696370,4831838208⟩,29,true⟩,⟨⟨48424180114,28991029248⟩,30,true⟩,⟨⟨183860560306,110075314176⟩,24,false⟩,⟨⟨4035348370,2415919104⟩,28,true⟩,⟨⟨32282787250,19327352832⟩,31,true⟩,⟨⟨96848368786,57982058496⟩,31,false⟩,⟨⟨81715811122,48922361856⟩,26,false⟩,⟨⟨1702412722,1019215872⟩,22,true⟩,⟨⟨96848370226,57982058496⟩,31,true⟩,⟨⟨145272555442,86973087744⟩,30,true⟩,⟨⟨141867730,84934656⟩,20,true⟩]) (by decide +kernel) t below

private theorem node243_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (6130+559872*z)) : Q P (6130+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6130+559872*z=6130+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_2 inv _ below
  · have e : 6130+559872*z=566002+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_245 inv _ below
  · have e : 6130+559872*z=1125874+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_488 inv _ below

private theorem node243_83 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (192754+559872*z)) : Q P (192754+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=145) (j:=83) (by decide +kernel)
  | succ t =>
    have e : 192754+559872*(t+1)=752626+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨752626,559872⟩) (clock:=8)
      (gs:=[⟨⟨12990725938,9663676416⟩,30,false⟩,⟨⟨1775669876146,1320903770112⟩,26,false⟩,⟨⟨1052248815154,782757789696⟩,30,false⟩,⟨⟨87687401266,65229815808⟩,28,true⟩,⟨⟨6021010,4478976⟩,11,false⟩,⟨⟨12990713266,9663676416⟩,30,false⟩,⟨⟨202979890,150994944⟩,24,false⟩,⟨⟨6495355954,4831838208⟩,29,false⟩,⟨⟨9248270482,6879707136⟩,20,false⟩,⟨⟨1156033810,859963392⟩,17,true⟩,⟨⟨701498446642,521838526464⟩,31,true⟩]) (by decide +kernel) t below

private theorem node243_164 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (379378+559872*z)) : Q P (379378+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=70) (j:=62) (by decide +kernel)
  | succ t =>
    have e : 379378+559872*(t+1)=939250+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨939250,559872⟩) (clock:=8)
      (gs:=[⟨⟨506622898,301989888⟩,25,false⟩,⟨⟨4052983186,2415919104⟩,28,false⟩,⟨⟨379967122,226492416⟩,23,false⟩,⟨⟨109430531506,65229815808⟩,28,true⟩,⟨⟨47495890,28311552⟩,20,true⟩]) (by decide +kernel) t below

private theorem node81_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (6130+186624*z)) : Q P (6130+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6130+186624*z=6130+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_2 inv _ below
  · have e : 6130+186624*z=192754+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_83 inv _ below
  · have e : 6130+186624*z=379378+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_164 inv _ below

private theorem node243_29 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (68338+559872*z)) : Q P (68338+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=134) (j:=42) (by decide +kernel)
  | succ t =>
    have e : 68338+559872*(t+1)=628210+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨628210,559872⟩) (clock:=8)
      (gs:=[⟨⟨1016553394,905969664⟩,25,false⟩,⟨⟨8132427154,7247757312⟩,28,false⟩,⟨⟨2710809010,2415919104⟩,28,true⟩,⟨⟨54893885842,48922361856⟩,26,true⟩,⟨⟨292767391666,260919263232⟩,30,true⟩,⟨⟨21686473522,19327352832⟩,31,true⟩,⟨⟨1355404690,1207959552⟩,27,true⟩,⟨⟨23825458,21233664⟩,18,false⟩,⟨⟨32529693106,28991029248⟩,30,true⟩,⟨⟨40205458,35831808⟩,14,false⟩,⟨⟨73191804850,65229815808⟩,28,true⟩,⟨⟨21686455090,19327352832⟩,31,false⟩,⟨⟨41170379698,36691771392⟩,24,true⟩,⟨⟨8132420530,7247757312⟩,28,false⟩]) (by decide +kernel) t below

private theorem node243_110 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (254962+559872*z)) : Q P (254962+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=93) (j:=139) (by decide +kernel)
  | succ t =>
    have e : 254962+559872*(t+1)=814834+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨814834,559872⟩) (clock:=8)
      (gs:=[⟨⟨3516116914,2415919104⟩,28,false⟩,⟨⟨30903346,21233664⟩,18,false⟩,⟨⟨42193369522,28991029248⟩,30,true⟩,⟨⟨52149394,35831808⟩,14,false⟩,⟨⟨94935076786,65229815808⟩,28,true⟩,⟨⟨14064453010,9663676416⟩,30,false⟩,⟨⟨53400970162,36691771392⟩,24,true⟩,⟨⟨10548339634,7247757312⟩,28,false⟩]) (by decide +kernel) t below

private theorem node243_191 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (441586+559872*z)) : Q P (441586+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=44) (j:=109) (by decide +kernel)
  | succ t =>
    have e : 441586+559872*(t+1)=1001458+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1001458,559872⟩) (clock:=8)
      (gs:=[⟨⟨1620533170,905969664⟩,25,false⟩,⟨⟨10938598930,6115295232⟩,23,true⟩,⟨⟨103714123186,57982058496⟩,31,false⟩,⟨⟨17285687218,9663676416⟩,30,true⟩,⟨⟨87508793746,48922361856⟩,26,true⟩,⟨⟨466713567154,260919263232⟩,30,true⟩,⟨⟨38892797362,21743271936⟩,28,false⟩,⟨⟨311142381490,173946175488⟩,31,false⟩,⟨⟨3285285202,1836660096⟩,7,false⟩,⟨⟨700070358322,391378894848⟩,29,false⟩,⟨⟨29169598258,16307453952⟩,26,true⟩,⟨⟨34571377810,19327352832⟩,31,false⟩,⟨⟨1400140800946,782757789696⟩,30,false⟩,⟨⟨6482133298,3623878656⟩,27,true⟩,⟨⟨37981234,21233664⟩,18,false⟩,⟨⟨51857045938,28991029248⟩,30,true⟩,⟨⟨64093330,35831808⟩,14,false⟩,⟨⟨116678348722,65229815808⟩,28,true⟩,⟨⟨8642839474,4831838208⟩,29,false⟩,⟨⟨16407890578,9172942848⟩,22,true⟩,⟨⟨12964258738,7247757312⟩,28,false⟩]) (by decide +kernel) t below

private theorem node81_29 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (68338+186624*z)) : Q P (68338+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 68338+186624*z=68338+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_29 inv _ below
  · have e : 68338+186624*z=254962+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_110 inv _ below
  · have e : 68338+186624*z=441586+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_191 inv _ below

private theorem node81_56 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (130546+186624*z)) : Q P (130546+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=43) (j:=46) (by decide +kernel)
  | succ t =>
    have e : 130546+186624*(t+1)=317170+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨317170,186624⟩) (clock:=8)
      (gs:=[⟨⟨32077234,18874368⟩,21,false⟩]) (by decide +kernel) t below

private theorem node27_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (6130+62208*z)) : Q P (6130+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6130+62208*z=6130+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_2 inv _ below
  · have e : 6130+62208*z=68338+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_29 inv _ below
  · have e : 6130+62208*z=130546+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_56 inv _ below

private theorem node81_11 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (26866+186624*z)) : Q P (26866+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  | succ t =>
    have e : 26866+186624*(t+1)=213490+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨213490,186624⟩) (clock:=8)
      (gs:=[⟨⟨2763722674,2415919104⟩,28,false⟩,⟨⟨99494016562,86973087744⟩,30,false⟩,⟨⟨31480528690,27518828544⟩,22,true⟩,⟨⟨16582335922,14495514624⟩,29,false⟩,⟨⟨11054890450,9663676416⟩,30,true⟩,⟨⟨66329340850,57982058496⟩,31,true⟩,⟨⟨1381857202,1207959552⟩,27,false⟩,⟨⟨13663378,11943936⟩,14,false⟩,⟨⟨24873422770,21743271936⟩,28,true⟩,⟨⟨4145569714,3623878656⟩,27,false⟩,⟨⟨15740210098,13759414272⟩,21,false⟩,⟨⟨94441260466,82556485632⟩,22,false⟩,⟨⟨13991297842,12230590464⟩,24,true⟩,⟨⟨415025074,362797056⟩,11,true⟩,⟨⟨1381856050,1207959552⟩,27,false⟩,⟨⟨9327528370,8153726976⟩,25,true⟩]) (by decide +kernel) t below

private theorem node81_38 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (89074+186624*z)) : Q P (89074+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=44) (j:=47) (by decide +kernel)
  | succ t =>
    have e : 89074+186624*(t+1)=275698+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨275698,186624⟩) (clock:=8)
      (gs:=[⟨⟨892256050,603979776⟩,26,false⟩,⟨⟨7138048402,4831838208⟩,29,true⟩,⟨⟨16060608946,10871635968⟩,27,false⟩,⟨⟨256969738162,173946175488⟩,31,false⟩,⟨⟨42828289426,28991029248⟩,30,false⟩,⟨⟨3469091444146,2348273369088⟩,30,false⟩,⟨⟨85656578482,57982058496⟩,31,false⟩,⟨⟨32121216946,21743271936⟩,28,true⟩,⟨⟨446127922,301989888⟩,25,false⟩,⟨⟨18068180914,12230590464⟩,24,true⟩,⟨⟨433636347826,293534171136⟩,27,false⟩,⟨⟨6938181578674,4696546738176⟩,31,false⟩,⟨⟨1300909046194,880602513408⟩,27,true⟩,⟨⟨2601818092594,1761205026816⟩,28,true⟩,⟨⟨1734545396530,1174136684544⟩,29,false⟩,⟨⟨1951363571122,1320903770112⟩,26,true⟩,⟨⟨28552187602,19327352832⟩,31,true⟩,⟨⟨111531826,75497472⟩,23,false⟩,⟨⟨256969331506,173946175488⟩,31,true⟩]) (by decide +kernel) t below

private theorem node243_65 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (151282+559872*z)) : Q P (151282+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=75) (j:=75) (by decide +kernel)
  | succ t =>
    have e : 151282+559872*(t+1)=711154+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨711154,559872⟩) (clock:=8)
      (gs:=[⟨⟨191795122,150994944⟩,24,false⟩,⟨⟨73649337490,57982058496⟩,31,false⟩,⟨⟨9206167186,7247757312⟩,28,true⟩,⟨⟨921656242,725594112⟩,12,true⟩,⟨⟨662844049714,521838526464⟩,31,false⟩,⟨⟨3068722450,2415919104⟩,28,false⟩,⟨⟨24549779602,19327352832⟩,31,true⟩,⟨⟨1150770610,905969664⟩,25,false⟩,⟨⟨3068721586,2415919104⟩,28,false⟩,⟨⟨45513874,35831808⟩,14,false⟩,⟨⟨82855481266,65229815808⟩,28,true⟩,⟨⟨13809246130,10871635968⟩,27,false⟩,⟨⟨52431981490,41278242816⟩,21,false⟩,⟨⟨314591888818,247669456896⟩,22,false⟩,⟨⟨46606205746,36691771392⟩,24,true⟩,⟨⟨1382483890,1088391168⟩,11,true⟩,⟨⟨24549768082,19327352832⟩,31,false⟩,⟨⟨31070800306,24461180928⟩,25,true⟩]) (by decide +kernel) t below

private theorem node243_146 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (337906+559872*z)) : Q P (337906+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=55) (j:=144) (by decide +kernel)
  | succ t =>
    have e : 337906+559872*(t+1)=897778+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨897778,559872⟩) (clock:=8)
      (gs:=[⟨⟨5811048370,3623878656⟩,27,false⟩,⟨⟨3874032082,2415919104⟩,28,false⟩,⟨⟨209197731250,130459631616⟩,29,true⟩,⟨⟨1089571474,679477248⟩,23,false⟩,⟨⟨581760946,362797056⟩,11,true⟩,⟨⟨13074855346,8153726976⟩,25,false⟩,⟨⟨34866280882,21743271936⟩,28,false⟩,⟨⟨15496124050,9663676416⟩,30,false⟩,⟨⟨78449127346,48922361856⟩,26,false⟩,⟨⟨46488371122,28991029248⟩,30,false⟩,⟨⟨117673689394,73383542784⟩,25,false⟩,⟨⟨15496123186,9663676416⟩,30,false⟩,⟨⟨544785202,339738624⟩,22,false⟩,⟨⟨9806133682,6115295232⟩,23,true⟩,⟨⟨57457810,35831808⟩,14,false⟩,⟨⟨104598753202,65229815808⟩,28,true⟩,⟨⟨2905520050,1811939328⟩,26,false⟩,⟨⟨272392498,169869312⟩,21,true⟩,⟨⟨627592353202,391378894848⟩,29,false⟩,⟨⟨104598725554,65229815808⟩,28,true⟩,⟨⟨132382762930,82556485632⟩,22,true⟩,⟨⟨3874026898,2415919104⟩,28,true⟩,⟨⟨278929948978,173946175488⟩,31,true⟩,⟨⟨46488324754,28991029248⟩,30,false⟩]) (by decide +kernel) t below

private theorem node243_227 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (524530+559872*z)) : Q P (524530+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  | succ t =>
    have e : 524530+559872*(t+1)=1084402+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1084402,559872⟩) (clock:=8)
      (gs:=[⟨⟨73114642,37748736⟩,22,false⟩,⟨⟨189513152434,97844723712⟩,27,false⟩,⟨⟨1516105219474,782757789696⟩,30,false⟩,⟨⟨505368406450,260919263232⟩,30,false⟩,⟨⟨17766858034,9172942848⟩,22,false⟩,⟨⟨4996928818,2579890176⟩,17,false⟩,⟨⟨1137078913330,587068342272⟩,28,true⟩,⟨⟨208205362,107495424⟩,14,false⟩,⟨⟨46267858,23887872⟩,15,true⟩,⟨⟨1169833618,603979776⟩,26,false⟩,⟨⟨11844565426,6115295232⟩,23,true⟩,⟨⟨69401746,35831808⟩,14,false⟩,⟨⟨126342025138,65229815808⟩,28,true⟩,⟨⟨3509499826,1811939328⟩,26,false⟩,⟨⟨28075998610,14495514624⟩,29,false⟩,⟨⟨37434664882,19327352832⟩,31,true⟩]) (by decide +kernel) t below

private theorem node81_65 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (151282+186624*z)) : Q P (151282+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 151282+186624*z=151282+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_65 inv _ below
  · have e : 151282+186624*z=337906+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_146 inv _ below
  · have e : 151282+186624*z=524530+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_227 inv _ below

private theorem node27_11 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (26866+62208*z)) : Q P (26866+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 26866+62208*z=26866+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_11 inv _ below
  · have e : 26866+62208*z=89074+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_38 inv _ below
  · have e : 26866+62208*z=151282+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_65 inv _ below

private theorem node81_20 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (47602+186624*z)) : Q P (47602+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=49) (j:=65) (by decide +kernel)
  | succ t =>
    have e : 47602+186624*(t+1)=234226+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨234226,186624⟩) (clock:=8)
      (gs:=[⟨⟨189509554,150994944⟩,24,false⟩,⟨⟨27289378738,21743271936⟩,28,false⟩,⟨⟨163736272306,130459631616⟩,29,false⟩,⟨⟨1137057202,905969664⟩,25,false⟩,⟨⟨1873810,1492992⟩,11,false⟩,⟨⟨23688658,18874368⟩,21,true⟩,⟨⟨4441618,3538944⟩,17,false⟩,⟨⟨159898258,127401984⟩,19,true⟩,⟨⟨24257158066,19327352832⟩,31,false⟩,⟨⟨19987282,15925248⟩,16,true⟩,⟨⟨35532946,28311552⟩,20,false⟩]) (by decide +kernel) t below

private theorem node81_47 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (109810+186624*z)) : Q P (109810+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=72) (j:=53) (by decide +kernel)
  | succ t =>
    have e : 109810+186624*(t+1)=296434+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨296434,186624⟩) (clock:=8)
      (gs:=[⟨⟨7674937138,4831838208⟩,29,false⟩,⟨⟨276297736978,173946175488⟩,31,true⟩,⟨⟨12588815670706,7925422620672⟩,27,true⟩,⟨⟨138148868818,86973087744⟩,30,true⟩,⟨⟨11512406962,7247757312⟩,28,true⟩,⟨⟨3642597586,2293235712⟩,20,false⟩,⟨⟨1243339969330,782757789696⟩,30,false⟩,⟨⟨18440650162,11609505792⟩,16,true⟩,⟨⟨30699752338,19327352832⟩,31,true⟩,⟨⟨959365522,603979776⟩,26,false⟩,⟨⟨7674924178,4831838208⟩,29,true⟩,⟨⟨23024772658,14495514624⟩,29,true⟩,⟨⟨9713575954,6115295232⟩,23,false⟩,⟨⟨621668861074,391378894848⟩,29,true⟩,⟨⟨119920690,75497472⟩,23,true⟩,⟨⟨59960242,37748736⟩,22,false⟩,⟨⟨18971794,11943936⟩,14,false⟩,⟨⟨34537099186,21743271936⟩,28,true⟩,⟨⟨5621266,3538944⟩,17,false⟩,⟨⟨202365586,127401984⟩,19,true⟩,⟨⟨3837451186,2415919104⟩,28,true⟩,⟨⟨44970130,28311552⟩,20,false⟩]) (by decide +kernel) t below

private theorem node243_74 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (172018+559872*z)) : Q P (172018+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=121) (j:=64) (by decide +kernel)
  | succ t =>
    have e : 172018+559872*(t+1)=731890+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨731890,559872⟩) (clock:=8)
      (gs:=[⟨⟨3158204338,2415919104⟩,28,false⟩,⟨⟨18949225906,14495514624⟩,29,false⟩,⟨⟨170543025586,130459631616⟩,29,true⟩,⟨⟨191860900786,146767085568⟩,26,false⟩,⟨⟨18949224754,14495514624⟩,29,true⟩,⟨⟨12632816530,9663676416⟩,30,true⟩,⟨⟨12632810194,9663676416⟩,30,false⟩,⟨⟨85271468338,65229815808⟩,28,true⟩,⟨⟨71947801522,55037657088⟩,23,true⟩,⟨⟨25265620018,19327352832⟩,31,false⟩,⟨⟨42635733778,32614907904⟩,27,false⟩,⟨⟨374728114,286654464⟩,17,true⟩,⟨⟨1998550162,1528823808⟩,21,false⟩,⟨⟨249818770,191102976⟩,18,true⟩,⟨⟨140523058,107495424⟩,14,false⟩,⟨⟨31227346,23887872⟩,15,true⟩,⟨⟨888243634,679477248⟩,23,false⟩,⟨⟨25265595826,19327352832⟩,31,false⟩,⟨⟨31976769970,24461180928⟩,25,true⟩]) (by decide +kernel) t below

private theorem node243_155 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (358642+559872*z)) : Q P (358642+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=44) (j:=44) (by decide +kernel)
  | succ t =>
    have e : 358642+559872*(t+1)=918514+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨918514,559872⟩) (clock:=8)
      (gs:=[⟨⟨495438130,301989888⟩,25,false⟩,⟨⟨8917886386,5435817984⟩,26,false⟩,⟨⟨107014636594,65229815808⟩,28,true⟩,⟨⟨139341970,84934656⟩,20,false⟩]) (by decide +kernel) t below

private theorem node243_236 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (545266+559872*z)) : Q P (545266+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=24) (j:=24) (by decide +kernel)
  | succ t =>
    have e : 545266+559872*(t+1)=1105138+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1105138,559872⟩) (clock:=8)
      (gs:=[⟨⟨4657042,2359296⟩,18,false⟩]) (by decide +kernel) t below

private theorem node81_74 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (172018+186624*z)) : Q P (172018+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 172018+186624*z=172018+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_74 inv _ below
  · have e : 172018+186624*z=358642+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_155 inv _ below
  · have e : 172018+186624*z=545266+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_236 inv _ below

private theorem node27_20 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (47602+62208*z)) : Q P (47602+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 47602+62208*z=47602+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_20 inv _ below
  · have e : 47602+62208*z=109810+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_47 inv _ below
  · have e : 47602+62208*z=172018+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_74 inv _ below

private theorem node9_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (6130+20736*z)) : Q P (6130+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6130+20736*z=6130+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_2 inv _ below
  · have e : 6130+20736*z=26866+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_11 inv _ below
  · have e : 6130+20736*z=47602+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_20 inv _ below

private theorem node27_5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (13042+62208*z)) : Q P (13042+62208*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=111) (j:=49) (by decide +kernel)
  | succ t =>
    have e : 13042+62208*(t+1)=75250+62208*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨75250,62208⟩) (clock:=8)
      (gs:=[⟨⟨182652850,150994944⟩,24,false⟩,⟨⟨88769287090,73383542784⟩,25,false⟩,⟨⟨210416087602,173946175488⟩,31,true⟩,⟨⟨1461222802,1207959552⟩,27,false⟩,⟨⟨136989586,113246208⟩,22,false⟩,⟨⟨4931625106,4076863488⟩,24,true⟩,⟨⟨1095916690,905969664⟩,25,true⟩,⟨⟨5844889522,4831838208⟩,29,true⟩,⟨⟨2191832722,1811939328⟩,26,false⟩,⟨⟨273979090,226492416⟩,23,true⟩,⟨⟨1643874706,1358954496⟩,24,true⟩,⟨⟨11689768882,9663676416⟩,30,false⟩,⟨⟨88769183122,73383542784⟩,25,true⟩,⟨⟨11096147890,9172942848⟩,22,true⟩,⟨⟨1095915826,905969664⟩,25,false⟩,⟨⟨602002,497664⟩,11,false⟩,⟨⟨21672082,17915904⟩,13,true⟩,⟨⟨4383646642,3623878656⟩,27,false⟩,⟨⟨39452828050,32614907904⟩,27,false⟩,⟨⟨8322080914,6879707136⟩,20,false⟩,⟨⟨70138360882,57982058496⟩,31,true⟩,⟨⟨17534590354,14495514624⟩,29,true⟩,⟨⟨2191823794,1811939328⟩,26,true⟩,⟨⟨68494258,56623104⟩,21,false⟩]) (by decide +kernel) t below

private theorem node243_14 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (33778+559872*z)) : Q P (33778+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=39) (j:=212) (by decide +kernel)
  | succ t =>
    have e : 33778+559872*(t+1)=593650+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨593650,559872⟩) (clock:=8)
      (gs:=[⟨⟨5123358514,4831838208⟩,29,false⟩,⟨⟨138330679762,130459631616⟩,29,false⟩,⟨⟨196959112498,185752092672⟩,20,true⟩,⟨⟨69165339922,65229815808⟩,28,true⟩,⟨⟨233433022258,220150628352⟩,25,true⟩,⟨⟨3842518834,3623878656⟩,27,false⟩,⟨⟨303949234,286654464⟩,17,true⟩,⟨⟨1621062802,1528823808⟩,21,false⟩,⟨⟨202632850,191102976⟩,18,true⟩,⟨⟨113980978,107495424⟩,14,false⟩,⟨⟨25329106,23887872⟩,15,true⟩,⟨⟨160104754,150994944⟩,24,false⟩,⟨⟨540353458,509607936⟩,21,false⟩]) (by decide +kernel) t below

private theorem node243_95 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (220402+559872*z)) : Q P (220402+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=77) (j:=107) (by decide +kernel)
  | succ t =>
    have e : 220402+559872*(t+1)=780274+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨780274,559872⟩) (clock:=8)
      (gs:=[⟨⟨6733963666,4831838208⟩,29,false⟩,⟨⟨66583378,47775744⟩,16,false⟩,⟨⟨60605670322,43486543872⟩,29,true⟩]) (by decide +kernel) t below

private theorem node243_176 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (407026+559872*z)) : Q P (407026+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=108) (j:=73) (by decide +kernel)
  | succ t =>
    have e : 407026+559872*(t+1)=966898+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨966898,559872⟩) (clock:=8)
      (gs:=[⟨⟨2086143922,1207959552⟩,27,false⟩,⟨⟨2703642528178,1565515579392⟩,31,false⟩,⟨⟨760399465906,440301256704⟩,26,true⟩,⟨⟨126733244338,73383542784⟩,25,true⟩,⟨⟨990103474,573308928⟩,18,true⟩]) (by decide +kernel) t below

private theorem node81_14 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (33778+186624*z)) : Q P (33778+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 33778+186624*z=33778+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_14 inv _ below
  · have e : 33778+186624*z=220402+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_95 inv _ below
  · have e : 33778+186624*z=407026+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_176 inv _ below

private theorem node243_41 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (95986+559872*z)) : Q P (95986+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=60) (j:=63) (by decide +kernel)
  | succ t =>
    have e : 95986+559872*(t+1)=655858+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨655858,559872⟩) (clock:=8)
      (gs:=[⟨⟨353763730,301989888⟩,25,false⟩,⟨⟨203767909138,173946175488⟩,31,true⟩,⟨⟨101883954610,86973087744⟩,30,false⟩,⟨⟨44220466,37748736⟩,22,true⟩]) (by decide +kernel) t below

private theorem node243_122 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (282610+559872*z)) : Q P (282610+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=79) (j:=109) (by decide +kernel)
  | succ t =>
    have e : 282610+559872*(t+1)=842482+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨842482,559872⟩) (clock:=8)
      (gs:=[⟨⟨908855218,603979776⟩,26,false⟩,⟨⟨7270841746,4831838208⟩,29,false⟩,⟨⟨3635418034,2415919104⟩,28,false⟩,⟨⟨29083344274,19327352832⟩,31,false⟩,⟨⟨73617215410,48922361856⟩,26,true⟩,⟨⟨766845874,509607936⟩,21,false⟩]) (by decide +kernel) t below

private theorem node243_203 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (469234+559872*z)) : Q P (469234+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=23) (j:=23) (by decide +kernel)
  | succ t =>
    have e : 469234+559872*(t+1)=1029106+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1029106,559872⟩) (clock:=8)
      (gs:=[⟨⟨35525823922,19327352832⟩,31,true⟩,⟨⟨13322183986,7247757312⟩,28,true⟩,⟨⟨3330543538,1811939328⟩,26,false⟩,⟨⟨79933040434,43486543872⟩,29,false⟩,⟨⟨9711864413074,5283615080448⟩,28,true⟩,⟨⟨12949152552370,7044820107264⟩,30,true⟩,⟨⟨44962335154,24461180928⟩,25,true⟩]) (by decide +kernel) t below

private theorem node81_41 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (95986+186624*z)) : Q P (95986+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 95986+186624*z=95986+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_41 inv _ below
  · have e : 95986+186624*z=282610+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_122 inv _ below
  · have e : 95986+186624*z=469234+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_203 inv _ below

private theorem node243_68 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (158194+559872*z)) : Q P (158194+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=65) (j:=108) (by decide +kernel)
  | succ t =>
    have e : 158194+559872*(t+1)=718066+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨718066,559872⟩) (clock:=8)
      (gs:=[⟨⟨1549275058,1207959552⟩,27,false⟩,⟨⟨1960801426,1528823808⟩,21,false⟩,⟨⟨245100178,191102976⟩,18,true⟩,⟨⟨137868850,107495424⟩,14,false⟩,⟨⟨30637522,23887872⟩,15,true⟩,⟨⟨580977586,452984832⟩,24,false⟩,⟨⟨653599666,509607936⟩,21,false⟩]) (by decide +kernel) t below

private theorem node243_149 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (344818+559872*z)) : Q P (344818+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=75) (j:=94) (by decide +kernel)
  | succ t =>
    have e : 344818+559872*(t+1)=904690+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨904690,559872⟩) (clock:=8)
      (gs:=[⟨⟨3903852466,2415919104⟩,28,false⟩,⟨⟨8337622546,5159780352⟩,18,false⟩,⟨⟨300154411666,185752092672⟩,20,true⟩,⟨⟨5691816991666,3522410053632⟩,29,true⟩,⟨⟨66700980370,41278242816⟩,21,false⟩,⟨⟨59289760306,36691771392⟩,24,false⟩,⟨⟨35134672690,21743271936⟩,28,true⟩]) (by decide +kernel) t below

private theorem node729_230 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (531442+1679616*z)) : Q P (531442+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=32) (j:=32) (by decide +kernel)
  | succ t =>
    have e : 531442+1679616*(t+1)=2211058+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2211058,1679616⟩) (clock:=8)
      (gs:=[⟨⟨6360668722,4831838208⟩,29,false⟩,⟨⟨193205312434,146767085568⟩,26,false⟩,⟨⟨128803541554,97844723712⟩,27,true⟩,⟨⟨76328024626,57982058496⟩,31,true⟩,⟨⟨144903984562,110075314176⟩,24,true⟩,⟨⟨5366814130,4076863488⟩,24,false⟩,⟨⟨114492035890,86973087744⟩,30,false⟩,⟨⟨28623008818,21743271936⟩,28,false⟩,⟨⟨670851730,509607936⟩,21,false⟩,⟨⟨5366813842,4076863488⟩,24,true⟩,⟨⟨25442672050,19327352832⟩,31,true⟩,⟨⟨1192625074,905969664⟩,25,false⟩,⟨⟨1788937138,1358954496⟩,24,false⟩,⟨⟨2012554162,1528823808⟩,21,false⟩]) (by decide +kernel) t below

private theorem node729_473 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1091314+1679616*z)) : Q P (1091314+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=46) (j:=168) (by decide +kernel)
  | succ t =>
    have e : 1091314+1679616*(t+1)=2770930+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2770930,1679616⟩) (clock:=8)
      (gs:=[⟨⟨1992820114,1207959552⟩,27,false⟩,⟨⟨430449146290,260919263232⟩,30,true⟩,⟨⟨2241921970,1358954496⟩,24,false⟩,⟨⟨2522162098,1528823808⟩,21,false⟩]) (by decide +kernel) t below

private theorem node729_716 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1651186+1679616*z)) : Q P (1651186+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=38) (j:=38) (by decide +kernel)
  | succ t =>
    have e : 1651186+1679616*(t+1)=3330802+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨3330802,1679616⟩) (clock:=8)
      (gs:=[⟨⟨4790946610,2415919104⟩,28,false⟩,⟨⟨86237039026,43486543872⟩,29,false⟩,⟨⟨194033337778,97844723712⟩,27,false⟩,⟨⟨2694906802,1358954496⟩,24,false⟩,⟨⟨3031770034,1528823808⟩,21,false⟩]) (by decide +kernel) t below

private theorem node243_230 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (531442+559872*z)) : Q P (531442+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 531442+559872*z=531442+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_230 inv _ below
  · have e : 531442+559872*z=1091314+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_473 inv _ below
  · have e : 531442+559872*z=1651186+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_716 inv _ below

private theorem node81_68 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (158194+186624*z)) : Q P (158194+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 158194+186624*z=158194+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_68 inv _ below
  · have e : 158194+186624*z=344818+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_149 inv _ below
  · have e : 158194+186624*z=531442+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_230 inv _ below

private theorem node27_14 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (33778+62208*z)) : Q P (33778+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 33778+62208*z=33778+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_14 inv _ below
  · have e : 33778+62208*z=95986+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_41 inv _ below
  · have e : 33778+62208*z=158194+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_68 inv _ below

private theorem node243_23 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (54514+559872*z)) : Q P (54514+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=94) (j:=132) (by decide +kernel)
  | succ t =>
    have e : 54514+559872*(t+1)=614386+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨614386,559872⟩) (clock:=8)
      (gs:=[⟨⟨41424274,37748736⟩,22,false⟩,⟨⟨10604614546,9663676416⟩,30,true⟩]) (by decide +kernel) t below

private theorem node243_104 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (241138+559872*z)) : Q P (241138+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=51) (j:=70) (by decide +kernel)
  | succ t =>
    have e : 241138+559872*(t+1)=801010+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨801010,559872⟩) (clock:=8)
      (gs:=[⟨⟨864116146,603979776⟩,26,false⟩,⟨⟨69993409330,48922361856⟩,26,false⟩,⟨⟨23331136402,16307453952⟩,26,false⟩,⟨⟨6912929170,4831838208⟩,29,true⟩,⟨⟨6408082,4478976⟩,11,false⟩,⟨⟨248865224626,173946175488⟩,31,false⟩,⟨⟨23331114802,16307453952⟩,26,true⟩,⟨⟨729097138,509607936⟩,21,false⟩]) (by decide +kernel) t below

private theorem node243_185 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (427762+559872*z)) : Q P (427762+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=198) (j:=114) (by decide +kernel)
  | succ t =>
    have e : 427762+559872*(t+1)=987634+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨987634,559872⟩) (clock:=8)
      (gs:=[⟨⟨34094155186,19327352832⟩,31,false⟩,⟨⟨24854639151538,14089640214528⟩,31,false⟩,⟨⟨3106829894194,1761205026816⟩,28,true⟩,⟨⟨2761626572722,1565515579392⟩,31,true⟩,⟨⟨8090702866,4586471424⟩,21,false⟩,⟨⟨291265303186,165112971264⟩,23,true⟩,⟨⟨5119897906,2902376448⟩,14,true⟩,⟨⟨1797933970,1019215872⟩,22,true⟩,⟨⟨199770418,113246208⟩,22,false⟩,⟨⟨7901074,4478976⟩,11,false⟩,⟨⟨306847283122,173946175488⟩,31,false⟩,⟨⟨28766932786,16307453952⟩,26,true⟩,⟨⟨898966450,509607936⟩,21,false⟩]) (by decide +kernel) t below

private theorem node81_23 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (54514+186624*z)) : Q P (54514+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 54514+186624*z=54514+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_23 inv _ below
  · have e : 54514+186624*z=241138+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_104 inv _ below
  · have e : 54514+186624*z=427762+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_185 inv _ below

private theorem node81_50 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (116722+186624*z)) : Q P (116722+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=44) (j:=44) (by decide +kernel)
  | succ t =>
    have e : 116722+186624*(t+1)=303346+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨303346,186624⟩) (clock:=8)
      (gs:=[⟨⟨15707788210,9663676416⟩,30,false⟩,⟨⟨47123364754,28991029248⟩,30,true⟩,⟨⟨490868434,301989888⟩,25,true⟩,⟨⟨7669810,4718592⟩,19,false⟩,⟨⟨2426770,1492992⟩,11,false⟩,⟨⟨94246401970,57982058496⟩,31,false⟩,⟨⟨8835600178,5435817984⟩,26,true⟩,⟨⟨276112306,169869312⟩,21,false⟩]) (by decide +kernel) t below

private theorem node81_77 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (178930+186624*z)) : Q P (178930+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=75) (j:=148) (by decide +kernel)
  | succ t =>
    have e : 178930+186624*(t+1)=365554+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨365554,186624⟩) (clock:=8)
      (gs:=[⟨⟨4621330,2359296⟩,18,false⟩,⟨⟨255541078450,130459631616⟩,29,true⟩,⟨⟨20795986,10616832⟩,17,true⟩,⟨⟨36970642,18874368⟩,21,false⟩,⟨⟨2924434,1492992⟩,11,false⟩,⟨⟨113573754802,57982058496⟩,31,false⟩,⟨⟨10647539506,5435817984⟩,26,true⟩,⟨⟨332735410,169869312⟩,21,false⟩]) (by decide +kernel) t below

private theorem node27_23 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (54514+62208*z)) : Q P (54514+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 54514+62208*z=54514+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_23 inv _ below
  · have e : 54514+62208*z=116722+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_50 inv _ below
  · have e : 54514+62208*z=178930+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_77 inv _ below

private theorem node9_5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (13042+20736*z)) : Q P (13042+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13042+20736*z=13042+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_5 inv _ below
  · have e : 13042+20736*z=33778+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_14 inv _ below
  · have e : 13042+20736*z=54514+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_23 inv _ below

private theorem node27_8 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (19954+62208*z)) : Q P (19954+62208*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=26) (j:=102) (by decide +kernel)
  | succ t =>
    have e : 19954+62208*(t+1)=82162+62208*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨82162,62208⟩) (clock:=8)
      (gs:=[⟨⟨1595447218,1207959552⟩,27,false⟩,⟨⟨12763577746,9663676416⟩,30,false⟩,⟨⟨516924897202,391378894848⟩,29,false⟩,⟨⟨689233195954,521838526464⟩,31,false⟩,⟨⟨20935458326962,15850845241344⟩,28,false⟩,⟨⟨38290733074,28991029248⟩,30,false⟩,⟨⟨9572683186,7247757312⟩,28,false⟩,⟨⟨149573170,113246208⟩,22,false⟩,⟨⟨12763575730,9663676416⟩,30,false⟩,⟨⟨4786340914,3623878656⟩,27,true⟩,⟨⟨657298,497664⟩,11,false⟩,⟨⟨57435592114,43486543872⟩,29,false⟩,⟨⟨3190865842,2415919104⟩,28,false⟩,⟨⟨25526926738,19327352832⟩,31,false⟩,⟨⟨19145195218,14495514624⟩,29,true⟩,⟨⟨159723442,120932352⟩,11,true⟩,⟨⟨19145176498,14495514624⟩,29,false⟩,⟨⟨1033839531442,782757789696⟩,30,true⟩,⟨⟨3589720498,2717908992⟩,25,true⟩]) (by decide +kernel) t below

private theorem node81_17 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (40690+186624*z)) : Q P (40690+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=54) (j:=149) (by decide +kernel)
  | succ t =>
    have e : 40690+186624*(t+1)=227314+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨227314,186624⟩) (clock:=8)
      (gs:=[⟨⟨5747410,4718592⟩,19,false⟩,⟨⟨5885347762,4831838208⟩,29,false⟩,⟨⟨735668434,603979776⟩,26,false⟩,⟨⟨5885347474,4831838208⟩,29,true⟩,⟨⟨45979282,37748736⟩,22,false⟩,⟨⟨1818514,1492992⟩,11,false⟩,⟨⟨158904194482,130459631616⟩,29,false⟩,⟨⟨79452094258,65229815808⟩,28,false⟩,⟨⟨17656020946,14495514624⟩,29,true⟩,⟨⟨52968043954,43486543872⟩,29,false⟩,⟨⟨2860274374066,2348273369088⟩,30,true⟩,⟨⟨9931508146,8153726976⟩,25,true⟩]) (by decide +kernel) t below

private theorem node81_44 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (102898+186624*z)) : Q P (102898+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=72) (j:=45) (by decide +kernel)
  | succ t =>
    have e : 102898+186624*(t+1)=289522+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨289522,186624⟩) (clock:=8)
      (gs:=[⟨⟨14640562,9437184⟩,20,false⟩,⟨⟨1873991602,1207959552⟩,27,false⟩,⟨⟨256151228338,165112971264⟩,23,true⟩,⟨⟨11243949490,7247757312⟩,28,false⟩,⟨⟨22487910706,14495514624⟩,29,false⟩,⟨⟨12352978,7962624⟩,15,true⟩,⟨⟨2316178,1492992⟩,11,false⟩,⟨⟨83382418,53747712⟩,13,true⟩,⟨⟨1405491346,905969664⟩,25,false⟩,⟨⟨175686418,113246208⟩,22,true⟩,⟨⟨29281042,18874368⟩,21,false⟩]) (by decide +kernel) t below

private theorem node243_71 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (165106+559872*z)) : Q P (165106+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=113) (j:=75) (by decide +kernel)
  | succ t =>
    have e : 165106+559872*(t+1)=724978+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨724978,559872⟩) (clock:=8)
      (gs:=[⟨⟨1564186546,1207959552⟩,27,false⟩,⟨⟨12513492370,9663676416⟩,30,false⟩,⟨⟨240530343346,185752092672⟩,20,true⟩,⟨⟨1013592887218,782757789696⟩,30,true⟩]) (by decide +kernel) t below

private theorem node729_152 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (351730+1679616*z)) : Q P (351730+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=103) (j:=65) (by decide +kernel)
  | succ t =>
    have e : 351730+1679616*(t+1)=2031346+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2031346,1679616⟩) (clock:=8)
      (gs:=[⟨⟨1460920114,1207959552⟩,27,false⟩,⟨⟨17531035570,14495514624⟩,29,false⟩,⟨⟨28081329202,23219011584⟩,17,false⟩,⟨⟨6240295378,5159780352⟩,18,true⟩,⟨⟨78889660210,65229815808⟩,28,true⟩,⟨⟨70124141458,57982058496⟩,31,false⟩]) (by decide +kernel) t below

private theorem node729_395 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (911602+1679616*z)) : Q P (911602+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=94) (j:=113) (by decide +kernel)
  | succ t =>
    have e : 911602+1679616*(t+1)=2591218+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2591218,1679616⟩) (clock:=8)
      (gs:=[⟨⟨232946578,150994944⟩,24,false⟩]) (by decide +kernel) t below

private theorem node729_638 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1471474+1679616*z)) : Q P (1471474+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=80) (j:=118) (by decide +kernel)
  | succ t =>
    have e : 1471474+1679616*(t+1)=3151090+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨3151090,1679616⟩) (clock:=8)
      (gs:=[⟨⟨36259625746,19327352832⟩,31,false⟩,⟨⟨734257421362,391378894848⟩,29,false⟩,⟨⟨3136369102642,1671768834048⟩,20,false⟩,⟨⟨19824950376082,10567230160896⟩,29,false⟩,⟨⟨2478118797010,1320903770112⟩,26,true⟩,⟨⟨326336631634,173946175488⟩,31,true⟩,⟨⟨5099009842,2717908992⟩,25,false⟩,⟨⟨40792078738,21743271936⟩,28,true⟩,⟨⟨183564354610,97844723712⟩,27,true⟩,⟨⟨27194711986,14495514624⟩,29,false⟩,⟨⟨43560670258,23219011584⟩,17,false⟩,⟨⟨9680148946,5159780352⟩,18,true⟩,⟨⟨122376204082,65229815808⟩,28,true⟩,⟨⟨108778847122,57982058496⟩,31,false⟩]) (by decide +kernel) t below

private theorem node243_152 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (351730+559872*z)) : Q P (351730+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 351730+559872*z=351730+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_152 inv _ below
  · have e : 351730+559872*z=911602+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_395 inv _ below
  · have e : 351730+559872*z=1471474+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_638 inv _ below

private theorem node243_233 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (538354+559872*z)) : Q P (538354+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=96) (j:=77) (by decide +kernel)
  | succ t =>
    have e : 538354+559872*(t+1)=1098226+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1098226,559872⟩) (clock:=8)
      (gs:=[⟨⟨4738987954,2415919104⟩,28,false⟩,⟨⟨37911903634,19327352832⟩,31,false⟩,⟨⟨3554240914,1811939328⟩,26,false⟩,⟨⟨28433927314,14495514624⟩,29,true⟩,⟨⟨10121256370,5159780352⟩,18,true⟩,⟨⟨23991126418,12230590464⟩,24,true⟩,⟨⟨999630226,509607936⟩,21,false⟩,⟨⟨37911901906,19327352832⟩,31,true⟩,⟨⟨8785810,4478976⟩,11,false⟩,⟨⟨767715808690,391378894848⟩,29,false⟩,⟨⟨383857901362,195689447424⟩,28,false⟩,⟨⟨85301755858,43486543872⟩,29,true⟩,⟨⟨255905248690,130459631616⟩,29,false⟩,⟨⟨13818883429810,7044820107264⟩,30,true⟩,⟨⟨47982234034,24461180928⟩,25,true⟩]) (by decide +kernel) t below

private theorem node81_71 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (165106+186624*z)) : Q P (165106+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 165106+186624*z=165106+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_71 inv _ below
  · have e : 165106+186624*z=351730+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_152 inv _ below
  · have e : 165106+186624*z=538354+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_233 inv _ below

private theorem node27_17 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (40690+62208*z)) : Q P (40690+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 40690+62208*z=40690+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_17 inv _ below
  · have e : 40690+62208*z=102898+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_44 inv _ below
  · have e : 40690+62208*z=165106+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_71 inv _ below

private theorem node27_26 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (61426+62208*z)) : Q P (61426+62208*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=37) (j:=72) (by decide +kernel)
  | succ t =>
    have e : 61426+62208*(t+1)=123634+62208*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨123634,62208⟩) (clock:=8)
      (gs:=[⟨⟨150046642,75497472⟩,23,false⟩,⟨⟨9115333714,4586471424⟩,21,false⟩,⟨⟨4667050861714,2348273369088⟩,30,true⟩,⟨⟨1037122413490,521838526464⟩,31,true⟩,⟨⟨583381358002,293534171136⟩,27,true⟩,⟨⟨3111367243186,1565515579392⟩,31,true⟩,⟨⟨900279730,452984832⟩,24,true⟩,⟨⟨94951378,47775744⟩,16,false⟩,⟨⟨2700839314,1358954496⟩,24,true⟩,⟨⟨38411924914,19327352832⟩,31,false⟩,⟨⟨600186322,301989888⟩,25,false⟩,⟨⟨2700838450,1358954496⟩,24,true⟩,⟨⟨9602980786,4831838208⟩,29,false⟩,⟨⟨989074,497664⟩,11,false⟩,⟨⟨86426621362,43486543872⟩,29,false⟩,⟨⟨38411828146,19327352832⟩,31,false⟩,⟨⟨9115306930,4586471424⟩,21,false⟩,⟨⟨54691841458,27518828544⟩,22,false⟩,⟨⟨8102495026,4076863488⟩,24,true⟩,⟨⟨240345010,120932352⟩,11,true⟩,⟨⟨28808852914,14495514624⟩,29,false⟩,⟨⟨1555678057906,782757789696⟩,30,true⟩,⟨⟨5401659826,2717908992⟩,25,true⟩]) (by decide +kernel) t below

private theorem node9_8 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (19954+20736*z)) : Q P (19954+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19954+20736*z=19954+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_8 inv _ below
  · have e : 19954+20736*z=40690+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_17 inv _ below
  · have e : 19954+20736*z=61426+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_26 inv _ below

theorem node3_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (6130+6912*z)) : Q P (6130+6912*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6130+6912*z=6130+20736*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_2 inv _ below
  · have e : 6130+6912*z=13042+20736*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_5 inv _ below
  · have e : 6130+6912*z=19954+20736*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_8 inv _ below

end CollatzConjecture.Row314OwnThreeFourFive

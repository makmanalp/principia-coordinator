import Collatz.Community.Ledger.Row314OwnThreePage3

namespace CollatzConjecture.Row314OwnThreeFourFive
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private leaf meet from Collatz.Community.Ledger.Row314OwnThreeCore

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private theorem node243_3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (8434+559872*z)) : Q P (8434+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  | succ t =>
    have e : 8434+559872*(t+1)=568306+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨568306,559872⟩) (clock:=8)
      (gs:=[⟨⟨2452312882,2415919104⟩,28,false⟩,⟨⟨88283264050,86973087744⟩,30,true⟩,⟨⟨49659336082,48922361856⟩,26,true⟩,⟨⟨14713877458,14495514624⟩,29,false⟩,⟨⟨66212448562,65229815808⟩,28,true⟩,⟨⟨3678469426,3623878656⟩,27,false⟩,⟨⟨8276556178,8153726976⟩,25,false⟩,⟨⟨1034569522,1019215872⟩,22,true⟩]) (by decide +kernel) t below

private theorem node243_84 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (195058+559872*z)) : Q P (195058+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=58) (j:=123) (by decide +kernel)
  | succ t =>
    have e : 195058+559872*(t+1)=754930+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨754930,559872⟩) (clock:=8)
      (gs:=[⟨⟨13030494130,9663676416⟩,30,false⟩,⟨⟨6039442,4478976⟩,11,false⟩,⟨⟨5497234354,4076863488⟩,24,true⟩,⟨⟨2748616498,2038431744⟩,23,false⟩,⟨⟨29318576050,21743271936⟩,28,true⟩,⟨⟨78182872498,57982058496⟩,31,true⟩]) (by decide +kernel) t below

private theorem node243_165 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (381682+559872*z)) : Q P (381682+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=103) (j:=103) (by decide +kernel)
  | succ t =>
    have e : 381682+559872*(t+1)=941554+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨941554,559872⟩) (clock:=8)
      (gs:=[⟨⟨2031462802,1207959552⟩,27,false⟩,⟨⟨16251702418,9663676416⟩,30,true⟩,⟨⟨253932850,150994944⟩,24,true⟩,⟨⟨36566333362,21743271936⟩,28,true⟩,⟨⟨97510225330,57982058496⟩,31,true⟩]) (by decide +kernel) t below

private theorem node81_3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (8434+186624*z)) : Q P (8434+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8434+186624*z=8434+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_3 inv _ below
  · have e : 8434+186624*z=195058+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_84 inv _ below
  · have e : 8434+186624*z=381682+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_165 inv _ below

private theorem node243_30 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (70642+559872*z)) : Q P (70642+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=30) (j:=103) (by decide +kernel)
  | succ t =>
    have e : 70642+559872*(t+1)=630514+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨630514,559872⟩) (clock:=8)
      (gs:=[⟨⟨5441505202,4831838208⟩,29,false⟩,⟨⟨293841281170,260919263232⟩,30,false⟩,⟨⟨23243304466,20639121408⟩,20,false⟩,⟨⟨8716239154,7739670528⟩,17,false⟩,⟨⟨1763047673650,1565515579392⟩,31,false⟩,⟨⟨10883010322,9663676416⟩,30,false⟩,⟨⟨5044114,4478976⟩,11,false⟩,⟨⟨4591264690,4076863488⟩,24,true⟩,⟨⟨2295631666,2038431744⟩,23,false⟩,⟨⟨16324490674,14495514624⟩,29,false⟩,⟨⟨991712808370,880602513408⟩,27,true⟩,⟨⟨330570936082,293534171136⟩,27,true⟩,⟨⟨195893888050,173946175488⟩,31,true⟩]) (by decide +kernel) t below

private theorem node243_111 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (257266+559872*z)) : Q P (257266+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=63) (j:=120) (by decide +kernel)
  | succ t =>
    have e : 257266+559872*(t+1)=817138+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨817138,559872⟩) (clock:=8)
      (gs:=[⟨⟨220378546,150994944⟩,24,false⟩,⟨⟨1322271154,905969664⟩,25,false⟩,⟨⟨7933626802,5435817984⟩,26,false⟩,⟨⟨52296850,35831808⟩,14,false⟩,⟨⟨3966813010,2717908992⟩,25,true⟩,⟨⟨4462664626,3057647616⟩,22,true⟩,⟨⟨2975108914,2038431744⟩,23,false⟩,⟨⟨21156328882,14495514624⟩,29,false⟩,⟨⟨1285246979506,880602513408⟩,27,true⟩,⟨⟨428415659794,293534171136⟩,27,true⟩,⟨⟨253875946546,173946175488⟩,31,true⟩]) (by decide +kernel) t below

private theorem node243_192 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (443890+559872*z)) : Q P (443890+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=116) (j:=143) (by decide +kernel)
  | succ t =>
    have e : 443890+559872*(t+1)=1003762+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1003762,559872⟩) (clock:=8)
      (gs:=[⟨⟨6497045938,3623878656⟩,27,true⟩,⟨⟨51976368946,28991029248⟩,30,true⟩,⟨⟨17325456274,9663676416⟩,30,true⟩,⟨⟨17325456850,9663676416⟩,30,false⟩,⟨⟨24668472754,13759414272⟩,21,true⟩,⟨⟨3083559058,1719926784⟩,18,true⟩,⟨⟨263130373522,146767085568⟩,26,true⟩,⟨⟨116946832690,65229815808⟩,28,true⟩,⟨⟨175420249138,97844723712⟩,27,false⟩,⟨⟨51976370098,28991029248⟩,30,true⟩,⟨⟨8030098,4478976⟩,11,false⟩,⟨⟨7309173682,4076863488⟩,24,true⟩,⟨⟨3654586162,2038431744⟩,23,false⟩,⟨⟨2165680594,1207959552⟩,27,false⟩]) (by decide +kernel) t below

private theorem node81_30 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (70642+186624*z)) : Q P (70642+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 70642+186624*z=70642+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_30 inv _ below
  · have e : 70642+186624*z=257266+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_111 inv _ below
  · have e : 70642+186624*z=443890+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_192 inv _ below

private theorem node243_57 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (132850+559872*z)) : Q P (132850+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=62) (j:=92) (by decide +kernel)
  | succ t =>
    have e : 132850+559872*(t+1)=692722+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨692722,559872⟩) (clock:=8)
      (gs:=[⟨⟨2989189522,2415919104⟩,28,false⟩,⟨⟨23913516178,19327352832⟩,31,true⟩,⟨⟨40354058674,32614907904⟩,27,false⟩,⟨⟨199504306,161243136⟩,13,false⟩,⟨⟨71740542898,57982058496⟩,31,false⟩,⟨⟨80708110642,65229815808⟩,28,false⟩,⟨⟨280236466,226492416⟩,23,true⟩,⟨⟨11956756402,9663676416⟩,30,false⟩,⟨⟨448884658,362797056⟩,11,true⟩,⟨⟨59112370,47775744⟩,16,true⟩,⟨⟨11956751794,9663676416⟩,30,false⟩,⟨⟨17935128370,14495514624⟩,29,true⟩,⟨⟨4358236254130,3522410053632⟩,29,false⟩,⟨⟨968496942898,782757789696⟩,30,true⟩,⟨⟨1225753944850,990677827584⟩,24,false⟩,⟨⟨968496944050,782757789696⟩,30,true⟩,⟨⟨747296146,603979776⟩,26,false⟩]) (by decide +kernel) t below

private theorem node243_138 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (319474+559872*z)) : Q P (319474+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=34) (j:=99) (by decide +kernel)
  | succ t =>
    have e : 319474+559872*(t+1)=879346+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨879346,559872⟩) (clock:=8)
      (gs:=[⟨⟨474311602,301989888⟩,25,false⟩,⟨⟨19209620242,12230590464⟩,24,false⟩,⟨⟨691546329010,440301256704⟩,26,true⟩,⟨⟨30355943122,19327352832⟩,31,true⟩,⟨⟨25612827058,16307453952⟩,26,true⟩,⟨⟨44466706,28311552⟩,20,false⟩,⟨⟨30355938226,19327352832⟩,31,true⟩,⟨⟨355733650,226492416⟩,23,false⟩,⟨⟨273203422642,173946175488⟩,31,true⟩,⟨⟨57628847026,36691771392⟩,24,true⟩,⟨⟨8537606578,5435817984⟩,26,false⟩,⟨⟨56278162,35831808⟩,14,false⟩,⟨⟨153676902322,97844723712⟩,27,false⟩,⟨⟨450225298,286654464⟩,17,true⟩,⟨⟨51225634738,32614907904⟩,27,true⟩,⟨⟨3201601330,2038431744⟩,23,false⟩,⟨⟨34150414258,21743271936⟩,28,true⟩,⟨⟨474311314,301989888⟩,25,true⟩]) (by decide +kernel) t below

private theorem node243_219 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (506098+559872*z)) : Q P (506098+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=83) (j:=110) (by decide +kernel)
  | succ t =>
    have e : 506098+559872*(t+1)=1065970+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1065970,559872⟩) (clock:=8)
      (gs:=[⟨⟨9199604530,4831838208⟩,29,false⟩,⟨⟨306999730,161243136⟩,13,false⟩,⟨⟨110395248562,57982058496⟩,31,false⟩,⟨⟨124194654514,65229815808⟩,28,false⟩,⟨⟨1149950386,603979776⟩,26,false⟩,⟨⟨970270642,509607936⟩,21,true⟩,⟨⟨2299899826,1207959552⟩,27,false⟩,⟨⟨8527762,4478976⟩,11,false⟩,⟨⟨7762158514,4076863488⟩,24,true⟩,⟨⟨9199593874,4831838208⟩,29,false⟩,⟨⟨331185379474,173946175488⟩,31,false⟩,⟨⟨41398172434,21743271936⟩,28,true⟩]) (by decide +kernel) t below

private theorem node81_57 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (132850+186624*z)) : Q P (132850+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 132850+186624*z=132850+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_57 inv _ below
  · have e : 132850+186624*z=319474+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_138 inv _ below
  · have e : 132850+186624*z=506098+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_219 inv _ below

private theorem node27_3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (8434+62208*z)) : Q P (8434+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8434+62208*z=8434+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_3 inv _ below
  · have e : 8434+62208*z=70642+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_30 inv _ below
  · have e : 8434+62208*z=132850+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_57 inv _ below

private theorem node243_12 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (29170+559872*z)) : Q P (29170+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=57) (j:=49) (by decide +kernel)
  | succ t =>
    have e : 29170+559872*(t+1)=589042+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨589042,559872⟩) (clock:=8)
      (gs:=[⟨⟨79431058,75497472⟩,23,false⟩,⟨⟨34314219442,32614907904⟩,27,true⟩,⟨⟨5719035826,5435817984⟩,26,false⟩,⟨⟨15250762162,14495514624⟩,29,false⟩,⟨⟨119146546,113246208⟩,22,false⟩,⟨⟨158862034,150994944⟩,24,false⟩,⟨⟨7625374642,7247757312⟩,28,false⟩]) (by decide +kernel) t below

private theorem node243_93 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (215794+559872*z)) : Q P (215794+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=96) (j:=61) (by decide +kernel)
  | succ t =>
    have e : 215794+559872*(t+1)=775666+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨775666,559872⟩) (clock:=8)
      (gs:=[⟨⟨209193778,150994944⟩,24,false⟩,⟨⟨7530975154,5435817984⟩,26,false⟩,⟨⟨20082600370,14495514624⟩,29,false⟩,⟨⟨156895282,113246208⟩,22,false⟩,⟨⟨5020648498,3623878656⟩,27,false⟩,⟨⟨2510324146,1811939328⟩,26,true⟩,⟨⟨10041293746,7247757312⟩,28,false⟩]) (by decide +kernel) t below

private theorem node243_174 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (402418+559872*z)) : Q P (402418+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=70) (j:=73) (by decide +kernel)
  | succ t =>
    have e : 402418+559872*(t+1)=962290+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨962290,559872⟩) (clock:=8)
      (gs:=[⟨⟨259525522,150994944⟩,24,false⟩,⟨⟨9342918802,5435817984⟩,26,true⟩,⟨⟨2076204178,1207959552⟩,27,true⟩,⟨⟨7698322,4478976⟩,11,false⟩,⟨⟨3114303922,1811939328⟩,26,true⟩,⟨⟨33219238834,19327352832⟩,31,true⟩]) (by decide +kernel) t below

private theorem node81_12 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (29170+186624*z)) : Q P (29170+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 29170+186624*z=29170+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_12 inv _ below
  · have e : 29170+186624*z=215794+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_93 inv _ below
  · have e : 29170+186624*z=402418+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_174 inv _ below

private theorem node81_39 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (91378+186624*z)) : Q P (91378+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=28) (j:=139) (by decide +kernel)
  | succ t =>
    have e : 91378+186624*(t+1)=278002+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨278002,186624⟩) (clock:=8)
      (gs:=[⟨⟨112463794,75497472⟩,23,false⟩,⟨⟨1799420338,1207959552⟩,27,true⟩,⟨⟨674782642,452984832⟩,24,true⟩]) (by decide +kernel) t below

private theorem node243_66 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (153586+559872*z)) : Q P (153586+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=57) (j:=76) (by decide +kernel)
  | succ t =>
    have e : 153586+559872*(t+1)=713458+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨713458,559872⟩) (clock:=8)
      (gs:=[⟨⟨1539330994,1207959552⟩,27,false⟩,⟨⟨748114882354,587068342272⟩,28,true⟩,⟨⟨332495503282,260919263232⟩,30,true⟩,⟨⟨157805483410,123834728448⟩,21,false⟩,⟨⟨40398203753362,31701690482688⟩,29,true⟩,⟨⟨110831834674,86973087744⟩,30,false⟩,⟨⟨4617993106,3623878656⟩,27,true⟩,⟨⟨110831836978,86973087744⟩,30,false⟩,⟨⟨221663672722,173946175488⟩,31,false⟩,⟨⟨27707959090,21743271936⟩,28,true⟩]) (by decide +kernel) t below

private theorem node729_147 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (340210+1679616*z)) : Q P (340210+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=114) (j:=103) (by decide +kernel)
  | succ t =>
    have e : 340210+1679616*(t+1)=2019826+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2019826,1679616⟩) (clock:=8)
      (gs:=[⟨⟨23242190770,19327352832⟩,31,true⟩,⟨⟨26147465650,21743271936⟩,28,true⟩,⟨⟨11621095858,9663676416⟩,30,false⟩,⟨⟨9805299634,8153726976⟩,25,true⟩,⟨⟨8715822130,7247757312⟩,28,true⟩,⟨⟨235327270834,195689447424⟩,28,true⟩,⟨⟨3268434322,2717908992⟩,25,true⟩,⟨⟨408554290,339738624⟩,22,true⟩,⟨⟨612830098,509607936⟩,21,false⟩,⟨⟨22061883538,18345885696⟩,23,true⟩,⟨⟨4902640786,4076863488⟩,24,true⟩,⟨⟨1882614070162,1565515579392⟩,31,false⟩,⟨⟨264742603570,220150628352⟩,25,true⟩,⟨⟨13073708818,10871635968⟩,27,true⟩,⟨⟨23242149010,19327352832⟩,31,false⟩,⟨⟨2905268626,2415919104⟩,28,true⟩]) (by decide +kernel) t below

private theorem node729_390 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (900082+1679616*z)) : Q P (900082+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=33) (j:=117) (by decide +kernel)
  | succ t =>
    have e : 900082+1679616*(t+1)=2579698+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2579698,1679616⟩) (clock:=8)
      (gs:=[⟨⟨927644050,603979776⟩,26,false⟩,⟨⟨28177188274,18345885696⟩,23,true⟩,⟨⟨12523194802,8153726976⟩,25,true⟩,⟨⟨112708754578,73383542784⟩,25,false⟩,⟨⟨14088594322,9172942848⟩,22,true⟩,⟨⟨100185559858,65229815808⟩,28,true⟩,⟨⟨901670046130,587068342272⟩,28,true⟩,⟨⟨150278341042,97844723712⟩,27,true⟩,⟨⟨100185560722,65229815808⟩,28,false⟩,⟨⟨12523195090,8153726976⟩,25,true⟩,⟨⟨169063138738,110075314176⟩,24,true⟩,⟨⟨2404453530034,1565515579392⟩,31,false⟩,⟨⟨66790376146,43486543872⟩,29,true⟩,⟨⟨50092782130,32614907904⟩,27,true⟩,⟨⟨208955602,136048896⟩,8,false⟩,⟨⟨4174398514,2717908992⟩,25,true⟩,⟨⟨29684611378,19327352832⟩,31,false⟩,⟨⟨20637586,13436928⟩,11,false⟩,⟨⟨18784789426,12230590464⟩,24,true⟩,⟨⟨16697590066,10871635968⟩,27,true⟩]) (by decide +kernel) t below

private theorem node729_633 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1459954+1679616*z)) : Q P (1459954+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=67) (j:=124) (by decide +kernel)
  | succ t =>
    have e : 1459954+1679616*(t+1)=3139570+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨3139570,1679616⟩) (clock:=8)
      (gs:=[⟨⟨36127052722,19327352832⟩,31,false⟩,⟨⟨3386911186,1811939328⟩,26,false⟩,⟨⟨3214919602,1719926784⟩,18,true⟩]) (by decide +kernel) t below

private theorem node243_147 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (340210+559872*z)) : Q P (340210+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 340210+559872*z=340210+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_147 inv _ below
  · have e : 340210+559872*z=900082+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_390 inv _ below
  · have e : 340210+559872*z=1459954+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_633 inv _ below

private theorem node243_228 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (526834+559872*z)) : Q P (526834+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=71) (j:=144) (by decide +kernel)
  | succ t =>
    have e : 526834+559872*(t+1)=1086706+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1086706,559872⟩) (clock:=8)
      (gs:=[⟨⟨146539954,75497472⟩,23,false⟩,⟨⟨18757113778,9663676416⟩,30,false⟩,⟨⟨704186002,362797056⟩,11,true⟩,⟨⟨112542682546,57982058496⟩,31,false⟩,⟨⟨1172319634,603979776⟩,26,true⟩,⟨⟨8693650,4478976⟩,11,false⟩,⟨⟨7913153458,4076863488⟩,24,true⟩,⟨⟨7033913650,3623878656⟩,27,true⟩]) (by decide +kernel) t below

private theorem node81_66 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (153586+186624*z)) : Q P (153586+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 153586+186624*z=153586+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_66 inv _ below
  · have e : 153586+186624*z=340210+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_147 inv _ below
  · have e : 153586+186624*z=526834+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_228 inv _ below

private theorem node27_12 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (29170+62208*z)) : Q P (29170+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 29170+62208*z=29170+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_12 inv _ below
  · have e : 29170+62208*z=91378+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_39 inv _ below
  · have e : 29170+62208*z=153586+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_66 inv _ below

private theorem node243_21 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (49906+559872*z)) : Q P (49906+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=52) (j:=71) (by decide +kernel)
  | succ t =>
    have e : 49906+559872*(t+1)=609778+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨609778,559872⟩) (clock:=8)
      (gs:=[⟨⟨10525087666,9663676416⟩,30,false⟩,⟨⟨1705064202802,1565515579392⟩,31,true⟩,⟨⟨1665101746,1528823808⟩,21,true⟩,⟨⟨5262543154,4831838208⟩,29,false⟩,⟨⟨13320811954,12230590464⟩,24,false⟩,⟨⟨8429576338,7739670528⟩,17,true⟩,⟨⟨39962435986,36691771392⟩,24,true⟩,⟨⟨39025810,35831808⟩,14,false⟩,⟨⟨986726674,905969664⟩,25,true⟩,⟨⟨35522160562,32614907904⟩,27,true⟩,⟨⟨2220134194,2038431744⟩,23,false⟩,⟨⟨328908754,301989888⟩,25,false⟩]) (by decide +kernel) t below

private theorem node729_102 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (236530+1679616*z)) : Q P (236530+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=123) (j:=215) (by decide +kernel)
  | succ t =>
    have e : 236530+1679616*(t+1)=1916146+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1916146,1679616⟩) (clock:=8)
      (gs:=[⟨⟨2756137906,2415919104⟩,28,false⟩,⟨⟨55811792818,48922361856⟩,26,true⟩,⟨⟨12055347381682,10567230160896⟩,29,true⟩,⟨⟨1862493778,1632586752⟩,10,true⟩,⟨⟨8268413842,7247757312⟩,28,true⟩,⟨⟨11024552242,9663676416⟩,30,true⟩]) (by decide +kernel) t below

private theorem node729_345 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (796402+1679616*z)) : Q P (796402+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=166) (j:=212) (by decide +kernel)
  | succ t =>
    have e : 796402+1679616*(t+1)=2476018+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2476018,1679616⟩) (clock:=8)
      (gs:=[⟨⟨7122890674,4831838208⟩,29,false⟩,⟨⟨16026503986,10871635968⟩,27,false⟩,⟨⟨19808146,13436928⟩,11,false⟩,⟨⟨18029814706,12230590464⟩,24,true⟩,⟨⟨9014906674,6115295232⟩,23,false⟩,⟨⟨16026500530,10871635968⟩,27,true⟩]) (by decide +kernel) t below

private theorem node729_588 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1356274+1679616*z)) : Q P (1356274+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=86) (j:=116) (by decide +kernel)
  | succ t =>
    have e : 1356274+1679616*(t+1)=3035890+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨3035890,1679616⟩) (clock:=8)
      (gs:=[⟨⟨17467007122,9663676416⟩,30,true⟩,⟨⟨314406128530,173946175488⟩,31,true⟩,⟨⟨176853446578,97844723712⟩,27,false⟩,⟨⟨34934013586,19327352832⟩,31,false⟩,⟨⟨24287122,13436928⟩,11,false⟩,⟨⟨22106678194,12230590464⟩,24,true⟩,⟨⟨11053338418,6115295232⟩,23,false⟩,⟨⟨19650379186,10871635968⟩,27,true⟩]) (by decide +kernel) t below

private theorem node243_102 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (236530+559872*z)) : Q P (236530+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 236530+559872*z=236530+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_102 inv _ below
  · have e : 236530+559872*z=796402+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_345 inv _ below
  · have e : 236530+559872*z=1356274+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_588 inv _ below

private theorem node243_183 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (423154+559872*z)) : Q P (423154+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=108) (j:=51) (by decide +kernel)
  | succ t =>
    have e : 423154+559872*(t+1)=983026+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨983026,559872⟩) (clock:=8)
      (gs:=[⟨⟨265117618,150994944⟩,24,false⟩,⟨⟨16967527858,9663676416⟩,30,false⟩,⟨⟨76353878962,43486543872⟩,29,false⟩,⟨⟨894772018,509607936⟩,21,true⟩,⟨⟨8052948370,4586471424⟩,21,true⟩,⟨⟨1006618546,573308928⟩,18,true⟩]) (by decide +kernel) t below

private theorem node81_21 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (49906+186624*z)) : Q P (49906+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 49906+186624*z=49906+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_21 inv _ below
  · have e : 49906+186624*z=236530+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_102 inv _ below
  · have e : 49906+186624*z=423154+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_183 inv _ below

private theorem node243_48 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (112114+559872*z)) : Q P (112114+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=38) (j:=114) (by decide +kernel)
  | succ t =>
    have e : 112114+559872*(t+1)=671986+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨671986,559872⟩) (clock:=8)
      (gs:=[⟨⟨362463634,301989888⟩,25,false⟩,⟨⟨2899709074,2415919104⟩,28,true⟩,⟨⟨45307954,37748736⟩,22,true⟩,⟨⟨5375890,4478976⟩,11,false⟩,⟨⟨4893254578,4076863488⟩,24,true⟩,⟨⟨11598824242,9663676416⟩,30,true⟩]) (by decide +kernel) t below

private theorem node243_129 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (298738+559872*z)) : Q P (298738+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=71) (j:=98) (by decide +kernel)
  | succ t =>
    have e : 298738+559872*(t+1)=858610+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨858610,559872⟩) (clock:=8)
      (gs:=[⟨⟨3705017266,2415919104⟩,28,false⟩,⟨⟨29640138130,19327352832⟩,31,false⟩,⟨⟨200070932914,130459631616⟩,29,false⟩,⟨⟨75026599858,48922361856⟩,26,true⟩,⟨⟨56269952434,36691771392⟩,24,false⟩,⟨⟨10550615986,6879707136⟩,20,false⟩,⟨⟨7410034738,4831838208⟩,29,false⟩,⟨⟨7410033586,4831838208⟩,29,true⟩,⟨⟨7410030994,4831838208⟩,29,false⟩,⟨⟨84404884402,55037657088⟩,23,true⟩,⟨⟨97690834,63700992⟩,18,false⟩,⟨⟨14820061330,9663676416⟩,30,true⟩,⟨⟨439608754,286654464⟩,17,true⟩,⟨⟨1389380626,905969664⟩,25,false⟩,⟨⟨253214619058,165112971264⟩,23,false⟩,⟨⟨800283240370,521838526464⟩,31,true⟩,⟨⟨879217426,573308928⟩,18,true⟩,⟨⟨463126834,301989888⟩,25,true⟩,⟨⟨6868882,4478976⟩,11,false⟩,⟨⟨6252209074,4076863488⟩,24,true⟩,⟨⟨3126103858,2038431744⟩,23,false⟩,⟨⟨88920282034,57982058496⟩,31,false⟩,⟨⟨12504414610,8153726976⟩,25,false⟩,⟨⟨1563051826,1019215872⟩,22,true⟩]) (by decide +kernel) t below

private theorem node243_210 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (485362+559872*z)) : Q P (485362+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=80) (j:=53) (by decide +kernel)
  | succ t =>
    have e : 485362+559872*(t+1)=1045234+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1045234,559872⟩) (clock:=8)
      (gs:=[⟨⟨281895058,150994944⟩,24,true⟩,⟨⟨1096008054706,587068342272⟩,28,false⟩,⟨⟨822006040978,440301256704⟩,26,false⟩,⟨⟨6576048327826,3522410053632⟩,29,true⟩,⟨⟨81185781682,43486543872⟩,29,true⟩,⟨⟨5074111378,2717908992⟩,25,true⟩,⟨⟨8361874,4478976⟩,11,false⟩,⟨⟨7611163570,4076863488⟩,24,true⟩,⟨⟨3805581106,2038431744⟩,23,false⟩,⟨⟨108247634866,57982058496⟩,31,false⟩,⟨⟨15222323602,8153726976⟩,25,false⟩,⟨⟨1902790450,1019215872⟩,22,true⟩]) (by decide +kernel) t below

private theorem node81_48 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (112114+186624*z)) : Q P (112114+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 112114+186624*z=112114+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_48 inv _ below
  · have e : 112114+186624*z=298738+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_129 inv _ below
  · have e : 112114+186624*z=485362+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_210 inv _ below

private theorem node81_75 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (174322+186624*z)) : Q P (174322+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=102) (j:=83) (by decide +kernel)
  | succ t =>
    have e : 174322+186624*(t+1)=360946+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨360946,186624⟩) (clock:=8)
      (gs:=[⟨⟨584073010,301989888⟩,25,false⟩,⟨⟨37380671794,19327352832⟩,31,false⟩,⟨⟨10513313938,5435817984⟩,26,false⟩,⟨⟨1314164242,679477248⟩,23,true⟩,⟨⟨84106512082,43486543872⟩,29,true⟩,⟨⟨63079884082,32614907904⟩,27,true⟩,⟨⟨492811570,254803968⟩,20,false⟩,⟨⟨28035502642,14495514624⟩,29,false⟩,⟨⟨31539940498,16307453952⟩,26,false⟩,⟨⟨3942492562,2038431744⟩,23,true⟩]) (by decide +kernel) t below

private theorem node27_21 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (49906+62208*z)) : Q P (49906+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 49906+62208*z=49906+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_21 inv _ below
  · have e : 49906+62208*z=112114+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_48 inv _ below
  · have e : 49906+62208*z=174322+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_75 inv _ below

private theorem node9_3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (8434+20736*z)) : Q P (8434+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8434+20736*z=8434+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_3 inv _ below
  · have e : 8434+20736*z=29170+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_12 inv _ below
  · have e : 8434+20736*z=49906+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_21 inv _ below

private theorem node81_6 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (15346+186624*z)) : Q P (15346+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=35) (j:=43) (by decide +kernel)
  | succ t =>
    have e : 15346+186624*(t+1)=201970+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨201970,186624⟩) (clock:=8)
      (gs:=[⟨⟨5106610,4718592⟩,19,false⟩,⟨⟨1615762,1492992⟩,11,false⟩,⟨⟨7843746610,7247757312⟩,28,false⟩,⟨⟨3921873202,3623878656⟩,27,false⟩,⟨⟨1103026834,1019215872⟩,22,false⟩,⟨⟨930678706,859963392⟩,17,false⟩,⟨⟨7445429650,6879707136⟩,20,false⟩,⟨⟨2481809842,2293235712⟩,20,false⟩,⟨⟨17648424370,16307453952⟩,26,false⟩,⟨⟨62749952434,57982058496⟩,31,false⟩,⟨⟨62749952722,57982058496⟩,31,false⟩,⟨⟨79417908658,73383542784⟩,25,false⟩,⟨⟨23531232178,21743271936⟩,28,true⟩]) (by decide +kernel) t below

private theorem node81_33 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (77554+186624*z)) : Q P (77554+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=52) (j:=109) (by decide +kernel)
  | succ t =>
    have e : 77554+186624*(t+1)=264178+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨264178,186624⟩) (clock:=8)
      (gs:=[⟨⟨1709946802,1207959552⟩,27,false⟩,⟨⟨2885535154,2038431744⟩,23,false⟩,⟨⟨6839784370,4831838208⟩,29,false⟩,⟨⟨7479304213906,5283615080448⟩,28,true⟩,⟨⟨46168544530,32614907904⟩,27,true⟩,⟨⟨641229778,452984832⟩,24,false⟩,⟨⟨23084272018,16307453952⟩,26,false⟩,⟨⟨15389514514,10871635968⟩,27,false⟩,⟨⟨34626406834,24461180928⟩,25,true⟩,⟨⟨246232227250,173946175488⟩,31,false⟩,⟨⟨10259676082,7247757312⟩,28,false⟩,⟨⟨2113426,1492992⟩,11,false⟩,⟨⟨2164148146,1528823808⟩,21,false⟩,⟨⟨17313185170,12230590464⟩,24,false⟩,⟨⟨1709944210,1207959552⟩,27,true⟩,⟨⟨6839775154,4831838208⟩,29,false⟩,⟨⟨246231911314,173946175488⟩,31,true⟩]) (by decide +kernel) t below

private theorem node243_60 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (139762+559872*z)) : Q P (139762+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=68) (j:=33) (by decide +kernel)
  | succ t =>
    have e : 139762+559872*(t+1)=699634+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨699634,559872⟩) (clock:=8)
      (gs:=[⟨⟨377376562,301989888⟩,25,false⟩,⟨⟨40756668850,32614907904⟩,27,true⟩,⟨⟨122270006674,97844723712⟩,27,true⟩,⟨⟨15283750834,12230590464⟩,24,true⟩,⟨⟨24152099122,19327352832⟩,31,false⟩,⟨⟨6792777874,5435817984⟩,26,false⟩,⟨⟨45851250610,36691771392⟩,24,false⟩,⟨⟨849097234,679477248⟩,23,true⟩,⟨⟨188688178,150994944⟩,24,false⟩,⟨⟨61134968242,48922361856⟩,26,false⟩,⟨⟨24152086162,19327352832⟩,31,true⟩]) (by decide +kernel) t below

private theorem node243_141 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (326386+559872*z)) : Q P (326386+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=133) (j:=95) (by decide +kernel)
  | succ t =>
    have e : 326386+559872*(t+1)=886258+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨886258,559872⟩) (clock:=8)
      (gs:=[⟨⟨7469362,4718592⟩,19,false⟩,⟨⟨15297261490,9663676416⟩,30,true⟩,⟨⟨50418226,31850496⟩,17,true⟩]) (by decide +kernel) t below

private theorem node243_222 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (513010+559872*z)) : Q P (513010+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=198) (j:=60) (by decide +kernel)
  | succ t =>
    have e : 513010+559872*(t+1)=1072882+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1072882,559872⟩) (clock:=8)
      (gs:=[⟨⟨37037003698,19327352832⟩,31,false⟩,⟨⟨533935066546,278628139008⟩,19,true⟩,⟨⟨121499890703794,63403380965376⟩,30,false⟩,⟨⟨5062495445938,2641807540224⟩,27,true⟩,⟨⟨2531247723442,1320903770112⟩,26,true⟩,⟨⟨11718739378,6115295232⟩,23,false⟩,⟨⟨18518501170,9663676416⟩,30,false⟩,⟨⟨749999297458,391378894848⟩,29,true⟩,⟨⟨249999766066,130459631616⟩,29,false⟩,⟨⟨13888875826,7247757312⟩,28,false⟩,⟨⟨4629625138,2415919104⟩,28,false⟩,⟨⟨8583058,4478976⟩,11,false⟩,⟨⟨8789051314,4586471424⟩,21,false⟩,⟨⟨37036989874,19327352832⟩,31,true⟩,⟨⟨55555481746,28991029248⟩,30,true⟩,⟨⟨999998671762,521838526464⟩,31,true⟩]) (by decide +kernel) t below

private theorem node81_60 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (139762+186624*z)) : Q P (139762+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 139762+186624*z=139762+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_60 inv _ below
  · have e : 139762+186624*z=326386+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_141 inv _ below
  · have e : 139762+186624*z=513010+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_222 inv _ below

private theorem node27_6 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (15346+62208*z)) : Q P (15346+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 15346+62208*z=15346+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_6 inv _ below
  · have e : 15346+62208*z=77554+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_33 inv _ below
  · have e : 15346+62208*z=139762+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_60 inv _ below

private theorem node81_15 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (36082+186624*z)) : Q P (36082+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=33) (j:=79) (by decide +kernel)
  | succ t =>
    have e : 36082+186624*(t+1)=222706+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨222706,186624⟩) (clock:=8)
      (gs:=[⟨⟨1441515826,1207959552⟩,27,false⟩,⟨⟨11532126610,9663676416⟩,30,false⟩,⟨⟨21893021650,18345885696⟩,23,false⟩,⟨⟨788148779410,660451885056⟩,25,false⟩,⟨⟨175144173202,146767085568⟩,26,true⟩,⟨⟨405426322,339738624⟩,22,false⟩,⟨⟨2736627634,2293235712⟩,20,false⟩,⟨⟨17298188722,14495514624⟩,29,true⟩,⟨⟨4324544434,3623878656⟩,27,false⟩,⟨⟨3243408274,2717908992⟩,25,true⟩,⟨⟨19004338,15925248⟩,16,true⟩,⟨⟨16892722,14155776⟩,19,false⟩,⟨⟨1441512370,1207959552⟩,27,true⟩,⟨⟨769675186,644972544⟩,15,false⟩,⟨⟨4324539826,3623878656⟩,27,true⟩,⟨⟨5766053266,4831838208⟩,29,true⟩,⟨⟨720756658,603979776⟩,26,true⟩,⟨⟨1781650,1492992⟩,11,false⟩,⟨⟨1824409522,1528823808⟩,21,false⟩,⟨⟨14595276178,12230590464⟩,24,false⟩,⟨⟨116762209714,97844723712⟩,27,false⟩,⟨⟨19460368306,16307453952⟩,26,true⟩,⟨⟨34596201394,28991029248⟩,30,false⟩,⟨⟨116762177458,97844723712⟩,27,false⟩,⟨⟨2736613522,2293235712⟩,20,false⟩,⟨⟨342076690,286654464⟩,17,true⟩,⟨⟨207577205650,173946175488⟩,31,true⟩]) (by decide +kernel) t below

private theorem node81_42 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (98290+186624*z)) : Q P (98290+186624*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=98) (j:=117) (by decide +kernel)
  | succ t =>
    have e : 98290+186624*(t+1)=284914+186624*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨284914,186624⟩) (clock:=8)
      (gs:=[⟨⟨922080178,603979776⟩,26,false⟩,⟨⟨7376641426,4831838208⟩,29,false⟩,⟨⟨224065483570,146767085568⟩,26,true⟩,⟨⟨265559091634,173946175488⟩,31,true⟩,⟨⟨10503070642,6879707136⟩,20,false⟩,⟨⟨3585048108850,2348273369088⟩,30,false⟩,⟨⟨298754008498,195689447424⟩,28,false⟩,⟨⟨29506568626,19327352832⟩,31,true⟩,⟨⟨2390032065970,1565515579392⟩,31,true⟩,⟨⟨298754008210,195689447424⟩,28,false⟩,⟨⟨4668031378,3057647616⟩,22,true⟩]) (by decide +kernel) t below

private theorem node243_69 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (160498+559872*z)) : Q P (160498+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=102) (j:=102) (by decide +kernel)
  | succ t =>
    have e : 160498+559872*(t+1)=720370+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨720370,559872⟩) (clock:=8)
      (gs:=[⟨⟨6216976306,4831838208⟩,29,false⟩,⟨⟨41964590098,32614907904⟩,27,true⟩,⟨⟨167858360722,130459631616⟩,29,false⟩,⟨⟨35407622962,27518828544⟩,22,true⟩,⟨⟨5901270418,4586471424⟩,21,true⟩,⟨⟨737658802,573308928⟩,18,true⟩]) (by decide +kernel) t below

private theorem node729_150 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (347122+1679616*z)) : Q P (347122+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=30) (j:=206) (by decide +kernel)
  | succ t =>
    have e : 347122+1679616*(t+1)=2026738+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2026738,1679616⟩) (clock:=8)
      (gs:=[⟨⟨273301426,226492416⟩,23,true⟩,⟨⟨3279629746,2717908992⟩,25,true⟩,⟨⟨91100818,75497472⟩,23,true⟩,⟨⟨11660904082,9663676416⟩,30,false⟩,⟨⟨1457613010,1207959552⟩,27,true⟩,⟨⟨364401586,301989888⟩,25,false⟩,⟨⟨2915212690,2415919104⟩,28,false⟩,⟨⟨9838842418,8153726976⟩,25,false⟩,⟨⟨69965098930,57982058496⟩,31,false⟩,⟨⟨17491267378,14495514624⟩,29,false⟩,⟨⟨5830422418,4831838208⟩,29,true⟩,⟨⟨13118450482,10871635968⟩,27,true⟩,⟨⟨34982533522,28991029248⟩,30,false⟩,⟨⟨52473800242,43486543872⟩,29,true⟩,⟨⟨2833585238962,2348273369088⟩,30,false⟩,⟨⟨209895202738,173946175488⟩,31,true⟩]) (by decide +kernel) t below

private theorem node729_393 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (906994+1679616*z)) : Q P (906994+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=65) (j:=111) (by decide +kernel)
  | succ t =>
    have e : 906994+1679616*(t+1)=2586610+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2586610,1679616⟩) (clock:=8)
      (gs:=[⟨⟨5580777394,3623878656⟩,27,false⟩,⟨⟨7441036210,4831838208⟩,29,false⟩,⟨⟨16742331442,10871635968⟩,27,false⟩,⟨⟨1046395666,679477248⟩,23,false⟩,⟨⟨89292427570,57982058496⟩,31,false⟩,⟨⟨301361942962,195689447424⟩,28,false⟩,⟨⟨44646209938,28991029248⟩,30,false⟩,⟨⟨66969314866,43486543872⟩,29,true⟩,⟨⟨3616343028658,2348273369088⟩,30,false⟩,⟨⟨267877261234,173946175488⟩,31,true⟩]) (by decide +kernel) t below

private theorem node729_636 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1466866+1679616*z)) : Q P (1466866+1679616*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=117) (j:=90) (by decide +kernel)
  | succ t =>
    have e : 1466866+1679616*(t+1)=3146482+1679616*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨3146482,1679616⟩) (clock:=8)
      (gs:=[⟨⟨6788736946,3623878656⟩,27,false⟩,⟨⟨36206596018,19327352832⟩,31,false⟩,⟨⟨274943838610,146767085568⟩,26,false⟩,⟨⟨183295892242,97844723712⟩,27,false⟩,⟨⟨20366210098,10871635968⟩,27,false⟩,⟨⟨1272888082,679477248⟩,23,false⟩,⟨⟨9051648562,4831838208⟩,29,true⟩,⟨⟨25171858,13436928⟩,11,false⟩,⟨⟨27154944658,14495514624⟩,29,false⟩,⟨⟨3394368082,1811939328⟩,26,true⟩,⟨⟨54309886354,28991029248⟩,30,false⟩,⟨⟨81464829490,43486543872⟩,29,true⟩,⟨⟨122197244338,65229815808⟩,28,false⟩,⟨⟨6788735794,3623878656⟩,27,true⟩]) (by decide +kernel) t below

private theorem node243_150 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (347122+559872*z)) : Q P (347122+559872*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 347122+559872*z=347122+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_150 inv _ below
  · have e : 347122+559872*z=906994+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_393 inv _ below
  · have e : 347122+559872*z=1466866+1679616*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_636 inv _ below

private theorem node243_231 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (533746+559872*z)) : Q P (533746+559872*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=48) (j:=94) (by decide +kernel)
  | succ t =>
    have e : 533746+559872*(t+1)=1093618+559872*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1093618,559872⟩) (clock:=8)
      (gs:=[⟨⟨221207986,113246208⟩,22,false⟩,⟨⟨11945231794,6115295232⟩,23,true⟩,⟨⟨13760907251122,7044820107264⟩,30,false⟩,⟨⟨40315157938,20639121408⟩,20,false⟩,⟨⟨9438207922,4831838208⟩,29,true⟩,⟨⟨47780928658,24461180928⟩,25,false⟩,⟨⟨1019326478770,521838526464⟩,31,true⟩,⟨⟨339775497010,173946175488⟩,31,false⟩,⟨⟨382247434162,195689447424⟩,28,true⟩,⟨⟨9438208210,4831838208⟩,29,true⟩,⟨⟨995436082,509607936⟩,21,true⟩,⟨⟨4719104434,2415919104⟩,28,true⟩,⟨⟨8748946,4478976⟩,11,false⟩,⟨⟨8958920626,4586471424⟩,21,false⟩,⟨⟨71671365010,36691771392⟩,24,false⟩,⟨⟨573370920370,293534171136⟩,27,false⟩,⟨⟨95561820082,48922361856⟩,26,true⟩,⟨⟨113258446642,57982058496⟩,31,false⟩,⟨⟨84943834930,43486543872⟩,29,true⟩]) (by decide +kernel) t below

private theorem node81_69 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (160498+186624*z)) : Q P (160498+186624*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 160498+186624*z=160498+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_69 inv _ below
  · have e : 160498+186624*z=347122+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_150 inv _ below
  · have e : 160498+186624*z=533746+559872*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_231 inv _ below

private theorem node27_15 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (36082+62208*z)) : Q P (36082+62208*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 36082+62208*z=36082+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_15 inv _ below
  · have e : 36082+62208*z=98290+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_42 inv _ below
  · have e : 36082+62208*z=160498+186624*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_69 inv _ below

private theorem node27_24 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (56818+62208*z)) : Q P (56818+62208*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=56) (j:=121) (by decide +kernel)
  | succ t =>
    have e : 56818+62208*(t+1)=119026+62208*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨119026,62208⟩) (clock:=8)
      (gs:=[⟨⟨72226738,37748736⟩,22,false⟩,⟨⟨9245022130,4831838208⟩,29,false⟩,⟨⟨4493080757170,2348273369088⟩,30,false⟩,⟨⟨1155627730,603979776⟩,26,false⟩,⟨⟨2193887026,1146617856⟩,19,true⟩,⟨⟨162510130,84934656⟩,20,false⟩,⟨⟨4622510386,2415919104⟩,28,true⟩]) (by decide +kernel) t below

private theorem node9_6 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (15346+20736*z)) : Q P (15346+20736*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 15346+20736*z=15346+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_6 inv _ below
  · have e : 15346+20736*z=36082+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_15 inv _ below
  · have e : 15346+20736*z=56818+62208*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_24 inv _ below

theorem node3_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1522+6912*z)) : Q P (1522+6912*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1522+6912*z=1522+20736*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_0 inv _ below
  · have e : 1522+6912*z=8434+20736*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_3 inv _ below
  · have e : 1522+6912*z=15346+20736*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_6 inv _ below

end CollatzConjecture.Row314OwnThreeFourFive

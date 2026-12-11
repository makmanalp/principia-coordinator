import Collatz.Community.Ledger.Row314CarrySixWideCore
namespace CollatzConjecture.Row314CarrySixWide
open Row314WideSix
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314FlexiblePrice (weight price)
open private LowForm low_at replay from Collatz.Community.Ledger.Row314FootCore
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option exponentiation.threshold 2048
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000
theorem child12 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (4608946+30233088*z))
    (below : TriplingAgreementBelowWith W P (4608946+30233088*z)) : Q P (4608946+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=100) (j:=165) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=141) (j:=141) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=96) (j:=134) (by decide +kernel)
  have eq : 4608946+30233088*z=95308210+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨95308210,30233088⟩) (clock:=9) (gs:=book12) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book12,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨95308210,30233088⟩) (g:=(⟨37652626,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w12,_,member,t,rfl,rfl⟩ live) (by change (95308210+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨37652626,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (37652626+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨37652626,11943936⟩ : Form) t%576=82 := by change (37652626+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book12,.b12,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨95308210,30233088⟩) (g:=(⟨21179602,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w12,_,member,t,rfl,rfl⟩ live) (by change (95308210+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21179602,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21179602+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21179602,6718464⟩ : Form) t%576=82 := by change (21179602+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book12,.b12,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨95308210,30233088⟩) (g:=(⟨260254951570,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w12,_,member,t,rfl,rfl⟩ live) (by change (95308210+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨260254951570,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (260254951570+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨260254951570,82556485632⟩ : Form) t%576=82 := by change (260254951570+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book12,.b12,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨95308210,30233088⟩) (g:=(⟨32531868946,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w12,_,member,t,rfl,rfl⟩ live) (by change (95308210+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨32531868946,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (32531868946+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨32531868946,10319560704⟩ : Form) t%576=82 := by change (32531868946+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book12,.b12,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨95308210,30233088⟩) (g:=(⟨308450313010,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w12,_,member,t,rfl,rfl⟩ live) (by change (95308210+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨308450313010,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (308450313010+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (308450313010+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (308450313010+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨308450313010,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨95308210,30233088⟩) (g:=(⟨780764855698,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w12,_,member,t,rfl,rfl⟩ live) (by change (95308210+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨780764855698,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (780764855698+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨780764855698,247669456896⟩ : Form) t%576=82 := by change (780764855698+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book12,.b12,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨95308210,30233088⟩) (g:=(⟨1388026410130,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w12,_,member,t,rfl,rfl⟩ live) (by change (95308210+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1388026410130,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1388026410130+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1388026410130,440301256704⟩ : Form) t%576=82 := by change (1388026410130+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book12,.b12,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨95308210,30233088⟩) (g:=(⟨173503301266,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w12,_,member,t,rfl,rfl⟩ live) (by change (95308210+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨173503301266,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (173503301266+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨173503301266,55037657088⟩ : Form) t%576=82 := by change (173503301266+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book12,.b12,_,member,t,rfl⟩)]
    decide

theorem child13 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (4982194+30233088*z))
    (below : TriplingAgreementBelowWith W P (4982194+30233088*z)) : Q P (4982194+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=78) (j:=89) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=133) (j:=103) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=134) (j:=134) (by decide +kernel)
  have eq : 4982194+30233088*z=95681458+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨95681458,30233088⟩) (clock:=9) (gs:=book13) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book13,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨978673065778,309237645312⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨978673065778,309237645312⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[15]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (978673065778+309237645312*t)%309237645312=669435420466%309237645312
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (978673065778+309237645312*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (978673065778+309237645312*t)%2304=2098; omega) (low_at (f:=(⟨978673065778,309237645312⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨535089498831154,169075682574336⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨535089498831154,169075682574336⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[14]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (535089498831154+169075682574336*t)%169075682574336=366013816256818%169075682574336
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (535089498831154+169075682574336*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (535089498831154+169075682574336*t)%2304=2098; omega) (low_at (f:=(⟨535089498831154,169075682574336⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨1468009598770,463856467968⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨1468009598770,463856467968⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[13]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1468009598770+463856467968*t)%463856467968=1004153130802%463856467968
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (1468009598770+463856467968*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (1468009598770+463856467968*t)%2304=2098; omega) (low_at (f:=(⟨1468009598770,463856467968⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨13212086390578,4174708211712⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨13212086390578,4174708211712⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[12]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (13212086390578+4174708211712*t)%4174708211712=9037378178866%4174708211712
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (13212086390578+4174708211712*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (13212086390578+4174708211712*t)%2304=2098; omega) (low_at (f:=(⟨13212086390578,4174708211712⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨825755399218,260919263232⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨825755399218,260919263232⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[11]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (825755399218+260919263232*t)%260919263232=564836135986%260919263232
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (825755399218+260919263232*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (825755399218+260919263232*t)%2304=2098; omega) (low_at (f:=(⟨825755399218,260919263232⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨978673061170,309237645312⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨978673061170,309237645312⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[10]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (978673061170+309237645312*t)%309237645312=669435415858%309237645312
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (978673061170+309237645312*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (978673061170+309237645312*t)%2304=2098; omega) (low_at (f:=(⟨978673061170,309237645312⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨6606043162930,2087354105856⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨6606043162930,2087354105856⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[9]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (6606043162930+2087354105856*t)%2087354105856=4518689057074%2087354105856
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (6606043162930+2087354105856*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (6606043162930+2087354105856*t)%2304=2098; omega) (low_at (f:=(⟨6606043162930,2087354105856⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨9631610931778354,3043362286338048⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨9631610931778354,3043362286338048⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[8]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (9631610931778354+3043362286338048*t)%3043362286338048=6588248645440306%3043362286338048
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (9631610931778354+3043362286338048*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (9631610931778354+3043362286338048*t)%2304=2098; omega) (low_at (f:=(⟨9631610931778354,3043362286338048⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨26424172652338,8349416423424⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨26424172652338,8349416423424⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (26424172652338+8349416423424*t)%8349416423424=18074756228914%8349416423424
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (26424172652338+8349416423424*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (26424172652338+8349416423424*t)%2304=2098; omega) (low_at (f:=(⟨26424172652338,8349416423424⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨59454388468018,18786186952704⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨59454388468018,18786186952704⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (59454388468018+18786186952704*t)%18786186952704=40668201515314%18786186952704
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (59454388468018+18786186952704*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (59454388468018+18786186952704*t)%2304=2098; omega) (low_at (f:=(⟨59454388468018,18786186952704⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨118908776936242,37572373905408⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨118908776936242,37572373905408⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (118908776936242+37572373905408*t)%37572373905408=81336403030834%37572373905408
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (118908776936242+37572373905408*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (118908776936242+37572373905408*t)%2304=2098; omega) (low_at (f:=(⟨118908776936242,37572373905408⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨95681458,30233088⟩) (g:=(⟨489336530482,154618822656⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w13,_,member,t,rfl,rfl⟩ live) (by change (95681458+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨489336530482,154618822656⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (489336530482+154618822656*t)%154618822656=334717707826%154618822656
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (489336530482+154618822656*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (489336530482+154618822656*t)%2304=2098; omega) (low_at (f:=(⟨489336530482,154618822656⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le

theorem child14 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (5355442+30233088*z))
    (below : TriplingAgreementBelowWith W P (5355442+30233088*z)) : Q P (5355442+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=105) (j:=113) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=84) (j:=84) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=61) (j:=153) (by decide +kernel)
  have eq : 5355442+30233088*z=96054706+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨96054706,30233088⟩) (clock:=9) (gs:=book14) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book14,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨96054706,30233088⟩) (g:=(⟨37947538,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w14,_,member,t,rfl,rfl⟩ live) (by change (96054706+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨37947538,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (37947538+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨37947538,11943936⟩ : Form) t%576=82 := by change (37947538+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book14,.b14,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96054706,30233088⟩) (g:=(⟨21345490,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w14,_,member,t,rfl,rfl⟩ live) (by change (96054706+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21345490,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21345490+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21345490,6718464⟩ : Form) t%576=82 := by change (21345490+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book14,.b14,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96054706,30233088⟩) (g:=(⟨262293383314,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w14,_,member,t,rfl,rfl⟩ live) (by change (96054706+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨262293383314,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (262293383314+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨262293383314,82556485632⟩ : Form) t%576=82 := by change (262293383314+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book14,.b14,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96054706,30233088⟩) (g:=(⟨32786672914,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w14,_,member,t,rfl,rfl⟩ live) (by change (96054706+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨32786672914,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (32786672914+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨32786672914,10319560704⟩ : Form) t%576=82 := by change (32786672914+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book14,.b14,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96054706,30233088⟩) (g:=(⟨310866232114,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w14,_,member,t,rfl,rfl⟩ live) (by change (96054706+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨310866232114,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (310866232114+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (310866232114+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (310866232114+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨310866232114,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨96054706,30233088⟩) (g:=(⟨786880150930,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w14,_,member,t,rfl,rfl⟩ live) (by change (96054706+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨786880150930,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (786880150930+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨786880150930,247669456896⟩ : Form) t%576=82 := by change (786880150930+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book14,.b14,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96054706,30233088⟩) (g:=(⟨1398898046098,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w14,_,member,t,rfl,rfl⟩ live) (by change (96054706+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1398898046098,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1398898046098+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1398898046098,440301256704⟩ : Form) t%576=82 := by change (1398898046098+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book14,.b14,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96054706,30233088⟩) (g:=(⟨174862255762,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w14,_,member,t,rfl,rfl⟩ live) (by change (96054706+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨174862255762,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (174862255762+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨174862255762,55037657088⟩ : Form) t%576=82 := by change (174862255762+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book14,.b14,_,member,t,rfl⟩)]
    decide

theorem child15 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (5728690+30233088*z))
    (below : TriplingAgreementBelowWith W P (5728690+30233088*z)) : Q P (5728690+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=56) (j:=56) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=141) (j:=57) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=134) (j:=134) (by decide +kernel)
  have eq : 5728690+30233088*z=96427954+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨96427954,30233088⟩) (clock:=9) (gs:=book15) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book15,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨96427954,30233088⟩) (g:=(⟨38094994,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w15,_,member,t,rfl,rfl⟩ live) (by change (96427954+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38094994,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38094994+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨38094994,11943936⟩ : Form) t%576=82 := by change (38094994+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book15,.b15,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96427954,30233088⟩) (g:=(⟨21428434,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w15,_,member,t,rfl,rfl⟩ live) (by change (96427954+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21428434,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21428434+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21428434,6718464⟩ : Form) t%576=82 := by change (21428434+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book15,.b15,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96427954,30233088⟩) (g:=(⟨263312599186,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w15,_,member,t,rfl,rfl⟩ live) (by change (96427954+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨263312599186,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (263312599186+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨263312599186,82556485632⟩ : Form) t%576=82 := by change (263312599186+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book15,.b15,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96427954,30233088⟩) (g:=(⟨32914074898,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w15,_,member,t,rfl,rfl⟩ live) (by change (96427954+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨32914074898,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (32914074898+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨32914074898,10319560704⟩ : Form) t%576=82 := by change (32914074898+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book15,.b15,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96427954,30233088⟩) (g:=(⟨312074191666,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w15,_,member,t,rfl,rfl⟩ live) (by change (96427954+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨312074191666,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (312074191666+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (312074191666+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (312074191666+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨312074191666,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨96427954,30233088⟩) (g:=(⟨789937798546,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w15,_,member,t,rfl,rfl⟩ live) (by change (96427954+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨789937798546,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (789937798546+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨789937798546,247669456896⟩ : Form) t%576=82 := by change (789937798546+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book15,.b15,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96427954,30233088⟩) (g:=(⟨1404333864082,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w15,_,member,t,rfl,rfl⟩ live) (by change (96427954+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1404333864082,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1404333864082+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1404333864082,440301256704⟩ : Form) t%576=82 := by change (1404333864082+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book15,.b15,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96427954,30233088⟩) (g:=(⟨175541733010,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w15,_,member,t,rfl,rfl⟩ live) (by change (96427954+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨175541733010,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (175541733010+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨175541733010,55037657088⟩ : Form) t%576=82 := by change (175541733010+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book15,.b15,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

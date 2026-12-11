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
theorem child72 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (27003826+30233088*z))
    (below : TriplingAgreementBelowWith W P (27003826+30233088*z)) : Q P (27003826+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=82) (j:=93) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=72) (j:=99) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=147) (j:=136) (by decide +kernel)
  have eq : 27003826+30233088*z=117703090+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨117703090,30233088⟩) (clock:=9) (gs:=book72) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book72,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨117703090,30233088⟩) (g:=(⟨1175703346,301989888⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w72,_,member,t,rfl,rfl⟩ live) (by change (117703090+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨1175703346,301989888⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_37042,.b41472_37042Path,Row314JointInterior.b41472_37042[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1175703346+301989888*t)%301989888=571723570%301989888
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (1175703346+301989888*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (1175703346+301989888*t)%2304=2098; omega) (low_at (f:=(⟨1175703346,301989888⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨117703090,30233088⟩) (g:=(⟨26156242,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w72,_,member,t,rfl,rfl⟩ live) (by change (117703090+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨26156242,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (26156242+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨26156242,6718464⟩ : Form) t%576=82 := by change (26156242+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book72,.b72,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117703090,30233088⟩) (g:=(⟨321407903890,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w72,_,member,t,rfl,rfl⟩ live) (by change (117703090+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨321407903890,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (321407903890+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨321407903890,82556485632⟩ : Form) t%576=82 := by change (321407903890+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book72,.b72,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117703090,30233088⟩) (g:=(⟨40175987986,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w72,_,member,t,rfl,rfl⟩ live) (by change (117703090+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40175987986,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40175987986+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨40175987986,10319560704⟩ : Form) t%576=82 := by change (40175987986+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book72,.b72,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117703090,30233088⟩) (g:=(⟨380927886130,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w72,_,member,t,rfl,rfl⟩ live) (by change (117703090+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨380927886130,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (380927886130+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (380927886130+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (380927886130+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨380927886130,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨117703090,30233088⟩) (g:=(⟨964223712658,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w72,_,member,t,rfl,rfl⟩ live) (by change (117703090+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨964223712658,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (964223712658+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨964223712658,247669456896⟩ : Form) t%576=82 := by change (964223712658+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book72,.b72,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117703090,30233088⟩) (g:=(⟨1714175489170,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w72,_,member,t,rfl,rfl⟩ live) (by change (117703090+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1714175489170,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1714175489170+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1714175489170,440301256704⟩ : Form) t%576=82 := by change (1714175489170+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book72,.b72,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117703090,30233088⟩) (g:=(⟨214271936146,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w72,_,member,t,rfl,rfl⟩ live) (by change (117703090+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨214271936146,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (214271936146+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨214271936146,55037657088⟩ : Form) t%576=82 := by change (214271936146+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book72,.b72,_,member,t,rfl⟩)]
    decide

theorem child73 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (27377074+30233088*z))
    (below : TriplingAgreementBelowWith W P (27377074+30233088*z)) : Q P (27377074+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=63) (j:=58) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=67) (j:=118) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=155) (j:=117) (by decide +kernel)
  have eq : 27377074+30233088*z=118076338+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨118076338,30233088⟩) (clock:=9) (gs:=book73) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book73,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨118076338,30233088⟩) (g:=(⟨46647442,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w73,_,member,t,rfl,rfl⟩ live) (by change (118076338+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨46647442,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (46647442+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨46647442,11943936⟩ : Form) t%576=82 := by change (46647442+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book73,.b73,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118076338,30233088⟩) (g:=(⟨26239186,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w73,_,member,t,rfl,rfl⟩ live) (by change (118076338+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨26239186,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (26239186+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨26239186,6718464⟩ : Form) t%576=82 := by change (26239186+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book73,.b73,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118076338,30233088⟩) (g:=(⟨322427119762,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w73,_,member,t,rfl,rfl⟩ live) (by change (118076338+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨322427119762,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (322427119762+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨322427119762,82556485632⟩ : Form) t%576=82 := by change (322427119762+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book73,.b73,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118076338,30233088⟩) (g:=(⟨40303389970,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w73,_,member,t,rfl,rfl⟩ live) (by change (118076338+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40303389970,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40303389970+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨40303389970,10319560704⟩ : Form) t%576=82 := by change (40303389970+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book73,.b73,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118076338,30233088⟩) (g:=(⟨382135845682,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w73,_,member,t,rfl,rfl⟩ live) (by change (118076338+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨382135845682,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (382135845682+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (382135845682+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (382135845682+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨382135845682,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨118076338,30233088⟩) (g:=(⟨967281360274,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w73,_,member,t,rfl,rfl⟩ live) (by change (118076338+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨967281360274,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (967281360274+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨967281360274,247669456896⟩ : Form) t%576=82 := by change (967281360274+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book73,.b73,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118076338,30233088⟩) (g:=(⟨1719611307154,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w73,_,member,t,rfl,rfl⟩ live) (by change (118076338+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1719611307154,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1719611307154+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1719611307154,440301256704⟩ : Form) t%576=82 := by change (1719611307154+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book73,.b73,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118076338,30233088⟩) (g:=(⟨214951413394,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w73,_,member,t,rfl,rfl⟩ live) (by change (118076338+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨214951413394,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (214951413394+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨214951413394,55037657088⟩ : Form) t%576=82 := by change (214951413394+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book73,.b73,_,member,t,rfl⟩)]
    decide

theorem child74 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (27750322+30233088*z))
    (below : TriplingAgreementBelowWith W P (27750322+30233088*z)) : Q P (27750322+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=139) (j:=166) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=137) (j:=110) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=117) (j:=136) (by decide +kernel)
  have eq : 27750322+30233088*z=118449586+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨118449586,30233088⟩) (clock:=9) (gs:=book74) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book74,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨118449586,30233088⟩) (g:=(⟨46794898,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w74,_,member,t,rfl,rfl⟩ live) (by change (118449586+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨46794898,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (46794898+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨46794898,11943936⟩ : Form) t%576=82 := by change (46794898+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book74,.b74,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118449586,30233088⟩) (g:=(⟨26322130,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w74,_,member,t,rfl,rfl⟩ live) (by change (118449586+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨26322130,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (26322130+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨26322130,6718464⟩ : Form) t%576=82 := by change (26322130+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book74,.b74,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118449586,30233088⟩) (g:=(⟨323446335634,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w74,_,member,t,rfl,rfl⟩ live) (by change (118449586+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨323446335634,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (323446335634+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨323446335634,82556485632⟩ : Form) t%576=82 := by change (323446335634+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book74,.b74,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118449586,30233088⟩) (g:=(⟨40430791954,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w74,_,member,t,rfl,rfl⟩ live) (by change (118449586+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40430791954,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40430791954+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨40430791954,10319560704⟩ : Form) t%576=82 := by change (40430791954+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book74,.b74,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118449586,30233088⟩) (g:=(⟨383343805234,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w74,_,member,t,rfl,rfl⟩ live) (by change (118449586+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨383343805234,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (383343805234+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (383343805234+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (383343805234+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨383343805234,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨118449586,30233088⟩) (g:=(⟨970339007890,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w74,_,member,t,rfl,rfl⟩ live) (by change (118449586+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨970339007890,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (970339007890+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨970339007890,247669456896⟩ : Form) t%576=82 := by change (970339007890+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book74,.b74,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118449586,30233088⟩) (g:=(⟨1725047125138,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w74,_,member,t,rfl,rfl⟩ live) (by change (118449586+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1725047125138,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1725047125138+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1725047125138,440301256704⟩ : Form) t%576=82 := by change (1725047125138+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book74,.b74,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118449586,30233088⟩) (g:=(⟨215630890642,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w74,_,member,t,rfl,rfl⟩ live) (by change (118449586+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨215630890642,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (215630890642+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨215630890642,55037657088⟩ : Form) t%576=82 := by change (215630890642+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book74,.b74,_,member,t,rfl⟩)]
    decide

theorem child75 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (28123570+30233088*z))
    (below : TriplingAgreementBelowWith W P (28123570+30233088*z)) : Q P (28123570+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=120) (j:=174) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=80) (j:=129) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=155) (j:=155) (by decide +kernel)
  have eq : 28123570+30233088*z=118822834+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨118822834,30233088⟩) (clock:=9) (gs:=book75) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book75,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨118822834,30233088⟩) (g:=(⟨46942354,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w75,_,member,t,rfl,rfl⟩ live) (by change (118822834+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨46942354,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (46942354+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨46942354,11943936⟩ : Form) t%576=82 := by change (46942354+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book75,.b75,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118822834,30233088⟩) (g:=(⟨26405074,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w75,_,member,t,rfl,rfl⟩ live) (by change (118822834+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨26405074,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (26405074+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨26405074,6718464⟩ : Form) t%576=82 := by change (26405074+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book75,.b75,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118822834,30233088⟩) (g:=(⟨324465551506,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w75,_,member,t,rfl,rfl⟩ live) (by change (118822834+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨324465551506,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (324465551506+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨324465551506,82556485632⟩ : Form) t%576=82 := by change (324465551506+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book75,.b75,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118822834,30233088⟩) (g:=(⟨40558193938,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w75,_,member,t,rfl,rfl⟩ live) (by change (118822834+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40558193938,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40558193938+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨40558193938,10319560704⟩ : Form) t%576=82 := by change (40558193938+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book75,.b75,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118822834,30233088⟩) (g:=(⟨384551764786,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w75,_,member,t,rfl,rfl⟩ live) (by change (118822834+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨384551764786,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (384551764786+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (384551764786+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (384551764786+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨384551764786,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨118822834,30233088⟩) (g:=(⟨973396655506,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w75,_,member,t,rfl,rfl⟩ live) (by change (118822834+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨973396655506,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (973396655506+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨973396655506,247669456896⟩ : Form) t%576=82 := by change (973396655506+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book75,.b75,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118822834,30233088⟩) (g:=(⟨1730482943122,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w75,_,member,t,rfl,rfl⟩ live) (by change (118822834+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1730482943122,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1730482943122+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1730482943122,440301256704⟩ : Form) t%576=82 := by change (1730482943122+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book75,.b75,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨118822834,30233088⟩) (g:=(⟨216310367890,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w75,_,member,t,rfl,rfl⟩ live) (by change (118822834+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨216310367890,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (216310367890+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨216310367890,55037657088⟩ : Form) t%576=82 := by change (216310367890+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book75,.b75,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

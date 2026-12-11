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
theorem child76 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (28496818+30233088*z))
    (below : TriplingAgreementBelowWith W P (28496818+30233088*z)) : Q P (28496818+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=109) (j:=193) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=80) (j:=175) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=117) (j:=136) (by decide +kernel)
  have eq : 28496818+30233088*z=119196082+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨119196082,30233088⟩) (clock:=9) (gs:=book76) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book76,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨119196082,30233088⟩) (g:=(⟨47089810,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w76,_,member,t,rfl,rfl⟩ live) (by change (119196082+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨47089810,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (47089810+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨47089810,11943936⟩ : Form) t%576=82 := by change (47089810+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book76,.b76,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119196082,30233088⟩) (g:=(⟨26488018,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w76,_,member,t,rfl,rfl⟩ live) (by change (119196082+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨26488018,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (26488018+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨26488018,6718464⟩ : Form) t%576=82 := by change (26488018+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book76,.b76,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119196082,30233088⟩) (g:=(⟨325484767378,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w76,_,member,t,rfl,rfl⟩ live) (by change (119196082+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨325484767378,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (325484767378+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨325484767378,82556485632⟩ : Form) t%576=82 := by change (325484767378+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book76,.b76,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119196082,30233088⟩) (g:=(⟨40685595922,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w76,_,member,t,rfl,rfl⟩ live) (by change (119196082+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40685595922,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40685595922+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨40685595922,10319560704⟩ : Form) t%576=82 := by change (40685595922+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book76,.b76,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119196082,30233088⟩) (g:=(⟨385759724338,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w76,_,member,t,rfl,rfl⟩ live) (by change (119196082+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨385759724338,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (385759724338+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (385759724338+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (385759724338+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨385759724338,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨119196082,30233088⟩) (g:=(⟨976454303122,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w76,_,member,t,rfl,rfl⟩ live) (by change (119196082+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨976454303122,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (976454303122+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨976454303122,247669456896⟩ : Form) t%576=82 := by change (976454303122+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book76,.b76,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119196082,30233088⟩) (g:=(⟨1735918761106,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w76,_,member,t,rfl,rfl⟩ live) (by change (119196082+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1735918761106,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1735918761106+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1735918761106,440301256704⟩ : Form) t%576=82 := by change (1735918761106+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book76,.b76,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119196082,30233088⟩) (g:=(⟨216989845138,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w76,_,member,t,rfl,rfl⟩ live) (by change (119196082+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨216989845138,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (216989845138+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨216989845138,55037657088⟩ : Form) t%576=82 := by change (216989845138+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book76,.b76,_,member,t,rfl⟩)]
    decide

theorem child77 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (28870066+30233088*z))
    (below : TriplingAgreementBelowWith W P (28870066+30233088*z)) : Q P (28870066+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=55) (j:=155) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=118) (j:=129) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=63) (j:=136) (by decide +kernel)
  have eq : 28870066+30233088*z=119569330+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨119569330,30233088⟩) (clock:=9) (gs:=book77) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book77,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨119569330,30233088⟩) (g:=(⟨47237266,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w77,_,member,t,rfl,rfl⟩ live) (by change (119569330+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨47237266,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (47237266+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨47237266,11943936⟩ : Form) t%576=82 := by change (47237266+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book77,.b77,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119569330,30233088⟩) (g:=(⟨26570962,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w77,_,member,t,rfl,rfl⟩ live) (by change (119569330+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨26570962,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (26570962+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨26570962,6718464⟩ : Form) t%576=82 := by change (26570962+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book77,.b77,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119569330,30233088⟩) (g:=(⟨326503983250,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w77,_,member,t,rfl,rfl⟩ live) (by change (119569330+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨326503983250,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (326503983250+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨326503983250,82556485632⟩ : Form) t%576=82 := by change (326503983250+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book77,.b77,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119569330,30233088⟩) (g:=(⟨40812997906,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w77,_,member,t,rfl,rfl⟩ live) (by change (119569330+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40812997906,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40812997906+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨40812997906,10319560704⟩ : Form) t%576=82 := by change (40812997906+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book77,.b77,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119569330,30233088⟩) (g:=(⟨386967683890,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w77,_,member,t,rfl,rfl⟩ live) (by change (119569330+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨386967683890,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (386967683890+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (386967683890+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (386967683890+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨386967683890,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨119569330,30233088⟩) (g:=(⟨979511950738,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w77,_,member,t,rfl,rfl⟩ live) (by change (119569330+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨979511950738,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (979511950738+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨979511950738,247669456896⟩ : Form) t%576=82 := by change (979511950738+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book77,.b77,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119569330,30233088⟩) (g:=(⟨1741354579090,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w77,_,member,t,rfl,rfl⟩ live) (by change (119569330+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1741354579090,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1741354579090+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1741354579090,440301256704⟩ : Form) t%576=82 := by change (1741354579090+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book77,.b77,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119569330,30233088⟩) (g:=(⟨217669322386,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w77,_,member,t,rfl,rfl⟩ live) (by change (119569330+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨217669322386,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (217669322386+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨217669322386,55037657088⟩ : Form) t%576=82 := by change (217669322386+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book77,.b77,_,member,t,rfl⟩)]
    decide

theorem child78 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (29243314+30233088*z))
    (below : TriplingAgreementBelowWith W P (29243314+30233088*z)) : Q P (29243314+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=201) (j:=163) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=110) (j:=126) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=117) (j:=79) (by decide +kernel)
  have eq : 29243314+30233088*z=119942578+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨119942578,30233088⟩) (clock:=9) (gs:=book78) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book78,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨119942578,30233088⟩) (g:=(⟨47384722,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w78,_,member,t,rfl,rfl⟩ live) (by change (119942578+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨47384722,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (47384722+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨47384722,11943936⟩ : Form) t%576=82 := by change (47384722+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book78,.b78,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119942578,30233088⟩) (g:=(⟨26653906,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w78,_,member,t,rfl,rfl⟩ live) (by change (119942578+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨26653906,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (26653906+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨26653906,6718464⟩ : Form) t%576=82 := by change (26653906+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book78,.b78,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119942578,30233088⟩) (g:=(⟨327523199122,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w78,_,member,t,rfl,rfl⟩ live) (by change (119942578+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨327523199122,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (327523199122+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨327523199122,82556485632⟩ : Form) t%576=82 := by change (327523199122+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book78,.b78,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119942578,30233088⟩) (g:=(⟨40940399890,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w78,_,member,t,rfl,rfl⟩ live) (by change (119942578+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40940399890,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40940399890+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨40940399890,10319560704⟩ : Form) t%576=82 := by change (40940399890+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book78,.b78,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119942578,30233088⟩) (g:=(⟨388175643442,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w78,_,member,t,rfl,rfl⟩ live) (by change (119942578+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨388175643442,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (388175643442+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (388175643442+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (388175643442+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨388175643442,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨119942578,30233088⟩) (g:=(⟨982569598354,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w78,_,member,t,rfl,rfl⟩ live) (by change (119942578+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨982569598354,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (982569598354+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨982569598354,247669456896⟩ : Form) t%576=82 := by change (982569598354+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book78,.b78,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119942578,30233088⟩) (g:=(⟨1746790397074,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w78,_,member,t,rfl,rfl⟩ live) (by change (119942578+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1746790397074,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1746790397074+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1746790397074,440301256704⟩ : Form) t%576=82 := by change (1746790397074+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book78,.b78,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨119942578,30233088⟩) (g:=(⟨218348799634,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w78,_,member,t,rfl,rfl⟩ live) (by change (119942578+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨218348799634,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (218348799634+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨218348799634,55037657088⟩ : Form) t%576=82 := by change (218348799634+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book78,.b78,_,member,t,rfl⟩)]
    decide

theorem child79 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (29616562+30233088*z))
    (below : TriplingAgreementBelowWith W P (29616562+30233088*z)) : Q P (29616562+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=98) (j:=98) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=72) (j:=137) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=125) (j:=117) (by decide +kernel)
  have eq : 29616562+30233088*z=120315826+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨120315826,30233088⟩) (clock:=9) (gs:=book79) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book79,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · apply buy (f:=⟨120315826,30233088⟩) (g:=(⟨3691933419826,927712935936⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w79,_,member,t,rfl,rfl⟩ live) (by change (120315826+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨3691933419826,927712935936⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,Row314JointInterior.b13824_12978[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (3691933419826+927712935936*t)%309237645312=908794612018%309237645312
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (3691933419826+927712935936*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (3691933419826+927712935936*t)%2304=2098; omega) (low_at (f:=(⟨3691933419826,927712935936⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨120315826,30233088⟩) (g:=(⟨99682202455858,25048249270272⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w79,_,member,t,rfl,rfl⟩ live) (by change (120315826+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨99682202455858,25048249270272⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,Row314JointInterior.b13824_12978[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (99682202455858+25048249270272*t)%8349416423424=24537454645042%8349416423424
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (99682202455858+25048249270272*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (99682202455858+25048249270272*t)%2304=2098; omega) (low_at (f:=(⟨99682202455858,25048249270272⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le

end CollatzConjecture.Row314CarrySixWide

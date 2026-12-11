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
theorem child80 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (29989810+30233088*z))
    (below : TriplingAgreementBelowWith W P (29989810+30233088*z)) : Q P (29989810+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=109) (j:=90) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=137) (j:=183) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=79) (j:=136) (by decide +kernel)
  have eq : 29989810+30233088*z=120689074+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨120689074,30233088⟩) (clock:=9) (gs:=book80) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book80,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨120689074,30233088⟩) (g:=(⟨47679634,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w80,_,member,t,rfl,rfl⟩ live) (by change (120689074+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨47679634,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (47679634+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨47679634,11943936⟩ : Form) t%576=82 := by change (47679634+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book80,.b80,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨120689074,30233088⟩) (g:=(⟨26819794,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w80,_,member,t,rfl,rfl⟩ live) (by change (120689074+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨26819794,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (26819794+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨26819794,6718464⟩ : Form) t%576=82 := by change (26819794+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book80,.b80,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨120689074,30233088⟩) (g:=(⟨329561630866,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w80,_,member,t,rfl,rfl⟩ live) (by change (120689074+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨329561630866,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (329561630866+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨329561630866,82556485632⟩ : Form) t%576=82 := by change (329561630866+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book80,.b80,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨120689074,30233088⟩) (g:=(⟨41195203858,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w80,_,member,t,rfl,rfl⟩ live) (by change (120689074+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨41195203858,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (41195203858+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨41195203858,10319560704⟩ : Form) t%576=82 := by change (41195203858+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book80,.b80,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨120689074,30233088⟩) (g:=(⟨390591562546,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w80,_,member,t,rfl,rfl⟩ live) (by change (120689074+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨390591562546,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (390591562546+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (390591562546+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (390591562546+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨390591562546,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨120689074,30233088⟩) (g:=(⟨988684893586,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w80,_,member,t,rfl,rfl⟩ live) (by change (120689074+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨988684893586,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (988684893586+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨988684893586,247669456896⟩ : Form) t%576=82 := by change (988684893586+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book80,.b80,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨120689074,30233088⟩) (g:=(⟨1757662033042,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w80,_,member,t,rfl,rfl⟩ live) (by change (120689074+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1757662033042,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1757662033042+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1757662033042,440301256704⟩ : Form) t%576=82 := by change (1757662033042+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book80,.b80,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨120689074,30233088⟩) (g:=(⟨219707754130,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w80,_,member,t,rfl,rfl⟩ live) (by change (120689074+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨219707754130,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (219707754130+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨219707754130,55037657088⟩ : Form) t%576=82 := by change (219707754130+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book80,.b80,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

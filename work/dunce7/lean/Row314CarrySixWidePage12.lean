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
theorem child48 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (18045874+30233088*z))
    (below : TriplingAgreementBelowWith W P (18045874+30233088*z)) : Q P (18045874+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=78) (j:=78) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=94) (j:=94) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=177) (j:=120) (by decide +kernel)
  have eq : 18045874+30233088*z=108745138+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨108745138,30233088⟩) (clock:=9) (gs:=book48) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book48,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨108745138,30233088⟩) (g:=(⟨42961042,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w48,_,member,t,rfl,rfl⟩ live) (by change (108745138+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨42961042,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (42961042+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨42961042,11943936⟩ : Form) t%576=82 := by change (42961042+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book48,.b48,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108745138,30233088⟩) (g:=(⟨24165586,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w48,_,member,t,rfl,rfl⟩ live) (by change (108745138+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨24165586,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (24165586+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨24165586,6718464⟩ : Form) t%576=82 := by change (24165586+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book48,.b48,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108745138,30233088⟩) (g:=(⟨296946722962,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w48,_,member,t,rfl,rfl⟩ live) (by change (108745138+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨296946722962,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (296946722962+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨296946722962,82556485632⟩ : Form) t%576=82 := by change (296946722962+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book48,.b48,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108745138,30233088⟩) (g:=(⟨37118340370,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w48,_,member,t,rfl,rfl⟩ live) (by change (108745138+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨37118340370,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (37118340370+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨37118340370,10319560704⟩ : Form) t%576=82 := by change (37118340370+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book48,.b48,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108745138,30233088⟩) (g:=(⟨351936856882,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w48,_,member,t,rfl,rfl⟩ live) (by change (108745138+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨351936856882,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (351936856882+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (351936856882+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (351936856882+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨351936856882,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨108745138,30233088⟩) (g:=(⟨890840169874,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w48,_,member,t,rfl,rfl⟩ live) (by change (108745138+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨890840169874,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (890840169874+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨890840169874,247669456896⟩ : Form) t%576=82 := by change (890840169874+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book48,.b48,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108745138,30233088⟩) (g:=(⟨1583715857554,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w48,_,member,t,rfl,rfl⟩ live) (by change (108745138+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1583715857554,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1583715857554+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1583715857554,440301256704⟩ : Form) t%576=82 := by change (1583715857554+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book48,.b48,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108745138,30233088⟩) (g:=(⟨197964482194,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w48,_,member,t,rfl,rfl⟩ live) (by change (108745138+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨197964482194,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (197964482194+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨197964482194,55037657088⟩ : Form) t%576=82 := by change (197964482194+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book48,.b48,_,member,t,rfl⟩)]
    decide

theorem child49 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (18419122+30233088*z))
    (below : TriplingAgreementBelowWith W P (18419122+30233088*z)) : Q P (18419122+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=75) (j:=129) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=151) (j:=151) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=104) (j:=104) (by decide +kernel)
  have eq : 18419122+30233088*z=109118386+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨109118386,30233088⟩) (clock:=9) (gs:=book49) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book49,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨109118386,30233088⟩) (g:=(⟨43108498,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w49,_,member,t,rfl,rfl⟩ live) (by change (109118386+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨43108498,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (43108498+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨43108498,11943936⟩ : Form) t%576=82 := by change (43108498+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book49,.b49,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109118386,30233088⟩) (g:=(⟨24248530,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w49,_,member,t,rfl,rfl⟩ live) (by change (109118386+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨24248530,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (24248530+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨24248530,6718464⟩ : Form) t%576=82 := by change (24248530+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book49,.b49,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109118386,30233088⟩) (g:=(⟨297965938834,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w49,_,member,t,rfl,rfl⟩ live) (by change (109118386+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨297965938834,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (297965938834+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨297965938834,82556485632⟩ : Form) t%576=82 := by change (297965938834+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book49,.b49,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109118386,30233088⟩) (g:=(⟨37245742354,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w49,_,member,t,rfl,rfl⟩ live) (by change (109118386+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨37245742354,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (37245742354+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨37245742354,10319560704⟩ : Form) t%576=82 := by change (37245742354+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book49,.b49,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109118386,30233088⟩) (g:=(⟨353144816434,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w49,_,member,t,rfl,rfl⟩ live) (by change (109118386+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨353144816434,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (353144816434+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (353144816434+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (353144816434+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨353144816434,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨109118386,30233088⟩) (g:=(⟨893897817490,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w49,_,member,t,rfl,rfl⟩ live) (by change (109118386+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨893897817490,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (893897817490+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨893897817490,247669456896⟩ : Form) t%576=82 := by change (893897817490+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book49,.b49,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109118386,30233088⟩) (g:=(⟨1589151675538,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w49,_,member,t,rfl,rfl⟩ live) (by change (109118386+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1589151675538,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1589151675538+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1589151675538,440301256704⟩ : Form) t%576=82 := by change (1589151675538+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book49,.b49,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109118386,30233088⟩) (g:=(⟨198643959442,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w49,_,member,t,rfl,rfl⟩ live) (by change (109118386+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨198643959442,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (198643959442+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨198643959442,55037657088⟩ : Form) t%576=82 := by change (198643959442+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book49,.b49,_,member,t,rfl⟩)]
    decide

theorem child50 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (18792370+30233088*z))
    (below : TriplingAgreementBelowWith W P (18792370+30233088*z)) : Q P (18792370+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=148) (j:=118) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=162) (j:=113) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=158) (j:=158) (by decide +kernel)
  have eq : 18792370+30233088*z=109491634+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨109491634,30233088⟩) (clock:=9) (gs:=book50) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book50,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨109491634,30233088⟩) (g:=(⟨43255954,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w50,_,member,t,rfl,rfl⟩ live) (by change (109491634+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨43255954,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (43255954+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨43255954,11943936⟩ : Form) t%576=82 := by change (43255954+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book50,.b50,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109491634,30233088⟩) (g:=(⟨24331474,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w50,_,member,t,rfl,rfl⟩ live) (by change (109491634+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨24331474,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (24331474+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨24331474,6718464⟩ : Form) t%576=82 := by change (24331474+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book50,.b50,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109491634,30233088⟩) (g:=(⟨298985154706,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w50,_,member,t,rfl,rfl⟩ live) (by change (109491634+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨298985154706,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (298985154706+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨298985154706,82556485632⟩ : Form) t%576=82 := by change (298985154706+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book50,.b50,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109491634,30233088⟩) (g:=(⟨37373144338,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w50,_,member,t,rfl,rfl⟩ live) (by change (109491634+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨37373144338,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (37373144338+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨37373144338,10319560704⟩ : Form) t%576=82 := by change (37373144338+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book50,.b50,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109491634,30233088⟩) (g:=(⟨354352775986,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w50,_,member,t,rfl,rfl⟩ live) (by change (109491634+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨354352775986,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (354352775986+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (354352775986+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (354352775986+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨354352775986,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨109491634,30233088⟩) (g:=(⟨896955465106,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w50,_,member,t,rfl,rfl⟩ live) (by change (109491634+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨896955465106,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (896955465106+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨896955465106,247669456896⟩ : Form) t%576=82 := by change (896955465106+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book50,.b50,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109491634,30233088⟩) (g:=(⟨1594587493522,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w50,_,member,t,rfl,rfl⟩ live) (by change (109491634+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1594587493522,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1594587493522+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1594587493522,440301256704⟩ : Form) t%576=82 := by change (1594587493522+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book50,.b50,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109491634,30233088⟩) (g:=(⟨199323436690,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w50,_,member,t,rfl,rfl⟩ live) (by change (109491634+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨199323436690,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (199323436690+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨199323436690,55037657088⟩ : Form) t%576=82 := by change (199323436690+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book50,.b50,_,member,t,rfl⟩)]
    decide

theorem child51 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (19165618+30233088*z))
    (below : TriplingAgreementBelowWith W P (19165618+30233088*z)) : Q P (19165618+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=151) (j:=151) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=94) (j:=94) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=166) (j:=128) (by decide +kernel)
  have eq : 19165618+30233088*z=109864882+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨109864882,30233088⟩) (clock:=9) (gs:=book51) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book51,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨109864882,30233088⟩) (g:=(⟨43403410,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w51,_,member,t,rfl,rfl⟩ live) (by change (109864882+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨43403410,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (43403410+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨43403410,11943936⟩ : Form) t%576=82 := by change (43403410+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book51,.b51,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109864882,30233088⟩) (g:=(⟨24414418,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w51,_,member,t,rfl,rfl⟩ live) (by change (109864882+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨24414418,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (24414418+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨24414418,6718464⟩ : Form) t%576=82 := by change (24414418+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book51,.b51,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109864882,30233088⟩) (g:=(⟨300004370578,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w51,_,member,t,rfl,rfl⟩ live) (by change (109864882+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨300004370578,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (300004370578+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨300004370578,82556485632⟩ : Form) t%576=82 := by change (300004370578+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book51,.b51,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109864882,30233088⟩) (g:=(⟨37500546322,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w51,_,member,t,rfl,rfl⟩ live) (by change (109864882+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨37500546322,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (37500546322+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨37500546322,10319560704⟩ : Form) t%576=82 := by change (37500546322+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book51,.b51,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109864882,30233088⟩) (g:=(⟨355560735538,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w51,_,member,t,rfl,rfl⟩ live) (by change (109864882+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨355560735538,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (355560735538+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (355560735538+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (355560735538+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨355560735538,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨109864882,30233088⟩) (g:=(⟨900013112722,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w51,_,member,t,rfl,rfl⟩ live) (by change (109864882+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨900013112722,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (900013112722+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨900013112722,247669456896⟩ : Form) t%576=82 := by change (900013112722+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book51,.b51,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109864882,30233088⟩) (g:=(⟨1600023311506,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w51,_,member,t,rfl,rfl⟩ live) (by change (109864882+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1600023311506,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1600023311506+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1600023311506,440301256704⟩ : Form) t%576=82 := by change (1600023311506+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book51,.b51,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨109864882,30233088⟩) (g:=(⟨200002913938,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w51,_,member,t,rfl,rfl⟩ live) (by change (109864882+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨200002913938,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (200002913938+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨200002913938,55037657088⟩ : Form) t%576=82 := by change (200002913938+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book51,.b51,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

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
theorem child64 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (24017842+30233088*z))
    (below : TriplingAgreementBelowWith W P (24017842+30233088*z)) : Q P (24017842+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=69) (j:=169) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=167) (j:=167) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=193) (j:=185) (by decide +kernel)
  have eq : 24017842+30233088*z=114717106+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨114717106,30233088⟩) (clock:=9) (gs:=book64) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book64,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨114717106,30233088⟩) (g:=(⟨45320338,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w64,_,member,t,rfl,rfl⟩ live) (by change (114717106+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨45320338,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (45320338+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨45320338,11943936⟩ : Form) t%576=82 := by change (45320338+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book64,.b64,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114717106,30233088⟩) (g:=(⟨25492690,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w64,_,member,t,rfl,rfl⟩ live) (by change (114717106+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25492690,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25492690+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25492690,6718464⟩ : Form) t%576=82 := by change (25492690+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book64,.b64,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114717106,30233088⟩) (g:=(⟨313254176914,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w64,_,member,t,rfl,rfl⟩ live) (by change (114717106+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨313254176914,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (313254176914+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨313254176914,82556485632⟩ : Form) t%576=82 := by change (313254176914+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book64,.b64,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114717106,30233088⟩) (g:=(⟨39156772114,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w64,_,member,t,rfl,rfl⟩ live) (by change (114717106+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39156772114,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39156772114+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨39156772114,10319560704⟩ : Form) t%576=82 := by change (39156772114+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book64,.b64,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114717106,30233088⟩) (g:=(⟨371264209714,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w64,_,member,t,rfl,rfl⟩ live) (by change (114717106+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨371264209714,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (371264209714+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (371264209714+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (371264209714+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨371264209714,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨114717106,30233088⟩) (g:=(⟨939762531730,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w64,_,member,t,rfl,rfl⟩ live) (by change (114717106+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨939762531730,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (939762531730+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨939762531730,247669456896⟩ : Form) t%576=82 := by change (939762531730+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book64,.b64,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114717106,30233088⟩) (g:=(⟨1670688945298,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w64,_,member,t,rfl,rfl⟩ live) (by change (114717106+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1670688945298,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1670688945298+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1670688945298,440301256704⟩ : Form) t%576=82 := by change (1670688945298+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book64,.b64,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114717106,30233088⟩) (g:=(⟨208836118162,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w64,_,member,t,rfl,rfl⟩ live) (by change (114717106+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨208836118162,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (208836118162+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨208836118162,55037657088⟩ : Form) t%576=82 := by change (208836118162+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book64,.b64,_,member,t,rfl⟩)]
    decide

theorem child65 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (24391090+30233088*z))
    (below : TriplingAgreementBelowWith W P (24391090+30233088*z)) : Q P (24391090+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=61) (j:=61) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=59) (j:=167) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=55) (j:=117) (by decide +kernel)
  have eq : 24391090+30233088*z=115090354+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨115090354,30233088⟩) (clock:=9) (gs:=book65) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book65,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨115090354,30233088⟩) (g:=(⟨45467794,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w65,_,member,t,rfl,rfl⟩ live) (by change (115090354+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨45467794,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (45467794+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨45467794,11943936⟩ : Form) t%576=82 := by change (45467794+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book65,.b65,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115090354,30233088⟩) (g:=(⟨25575634,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w65,_,member,t,rfl,rfl⟩ live) (by change (115090354+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25575634,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25575634+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25575634,6718464⟩ : Form) t%576=82 := by change (25575634+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book65,.b65,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115090354,30233088⟩) (g:=(⟨314273392786,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w65,_,member,t,rfl,rfl⟩ live) (by change (115090354+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨314273392786,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (314273392786+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨314273392786,82556485632⟩ : Form) t%576=82 := by change (314273392786+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book65,.b65,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115090354,30233088⟩) (g:=(⟨39284174098,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w65,_,member,t,rfl,rfl⟩ live) (by change (115090354+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39284174098,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39284174098+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨39284174098,10319560704⟩ : Form) t%576=82 := by change (39284174098+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book65,.b65,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115090354,30233088⟩) (g:=(⟨372472169266,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w65,_,member,t,rfl,rfl⟩ live) (by change (115090354+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨372472169266,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (372472169266+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (372472169266+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (372472169266+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨372472169266,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨115090354,30233088⟩) (g:=(⟨942820179346,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w65,_,member,t,rfl,rfl⟩ live) (by change (115090354+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨942820179346,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (942820179346+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨942820179346,247669456896⟩ : Form) t%576=82 := by change (942820179346+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book65,.b65,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115090354,30233088⟩) (g:=(⟨1676124763282,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w65,_,member,t,rfl,rfl⟩ live) (by change (115090354+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1676124763282,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1676124763282+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1676124763282,440301256704⟩ : Form) t%576=82 := by change (1676124763282+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book65,.b65,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115090354,30233088⟩) (g:=(⟨209515595410,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w65,_,member,t,rfl,rfl⟩ live) (by change (115090354+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨209515595410,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (209515595410+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨209515595410,55037657088⟩ : Form) t%576=82 := by change (209515595410+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book65,.b65,_,member,t,rfl⟩)]
    decide

theorem child66 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (24764338+30233088*z))
    (below : TriplingAgreementBelowWith W P (24764338+30233088*z)) : Q P (24764338+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=131) (j:=169) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=140) (j:=140) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=147) (j:=147) (by decide +kernel)
  have eq : 24764338+30233088*z=115463602+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨115463602,30233088⟩) (clock:=9) (gs:=book66) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book66,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨115463602,30233088⟩) (g:=(⟨45615250,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w66,_,member,t,rfl,rfl⟩ live) (by change (115463602+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨45615250,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (45615250+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨45615250,11943936⟩ : Form) t%576=82 := by change (45615250+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book66,.b66,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115463602,30233088⟩) (g:=(⟨25658578,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w66,_,member,t,rfl,rfl⟩ live) (by change (115463602+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25658578,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25658578+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25658578,6718464⟩ : Form) t%576=82 := by change (25658578+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book66,.b66,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115463602,30233088⟩) (g:=(⟨315292608658,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w66,_,member,t,rfl,rfl⟩ live) (by change (115463602+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨315292608658,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (315292608658+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨315292608658,82556485632⟩ : Form) t%576=82 := by change (315292608658+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book66,.b66,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115463602,30233088⟩) (g:=(⟨39411576082,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w66,_,member,t,rfl,rfl⟩ live) (by change (115463602+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39411576082,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39411576082+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨39411576082,10319560704⟩ : Form) t%576=82 := by change (39411576082+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book66,.b66,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115463602,30233088⟩) (g:=(⟨373680128818,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w66,_,member,t,rfl,rfl⟩ live) (by change (115463602+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨373680128818,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (373680128818+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (373680128818+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (373680128818+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨373680128818,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨115463602,30233088⟩) (g:=(⟨945877826962,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w66,_,member,t,rfl,rfl⟩ live) (by change (115463602+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨945877826962,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (945877826962+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨945877826962,247669456896⟩ : Form) t%576=82 := by change (945877826962+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book66,.b66,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115463602,30233088⟩) (g:=(⟨1681560581266,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w66,_,member,t,rfl,rfl⟩ live) (by change (115463602+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1681560581266,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1681560581266+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1681560581266,440301256704⟩ : Form) t%576=82 := by change (1681560581266+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book66,.b66,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115463602,30233088⟩) (g:=(⟨210195072658,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w66,_,member,t,rfl,rfl⟩ live) (by change (115463602+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨210195072658,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (210195072658+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨210195072658,55037657088⟩ : Form) t%576=82 := by change (210195072658+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book66,.b66,_,member,t,rfl⟩)]
    decide

theorem child67 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (25137586+30233088*z))
    (below : TriplingAgreementBelowWith W P (25137586+30233088*z)) : Q P (25137586+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=120) (j:=196) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=72) (j:=140) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=55) (j:=212) (by decide +kernel)
  have eq : 25137586+30233088*z=115836850+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨115836850,30233088⟩) (clock:=9) (gs:=book67) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book67,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨115836850,30233088⟩) (g:=(⟨45762706,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w67,_,member,t,rfl,rfl⟩ live) (by change (115836850+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨45762706,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (45762706+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨45762706,11943936⟩ : Form) t%576=82 := by change (45762706+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book67,.b67,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115836850,30233088⟩) (g:=(⟨25741522,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w67,_,member,t,rfl,rfl⟩ live) (by change (115836850+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25741522,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25741522+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25741522,6718464⟩ : Form) t%576=82 := by change (25741522+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book67,.b67,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115836850,30233088⟩) (g:=(⟨316311824530,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w67,_,member,t,rfl,rfl⟩ live) (by change (115836850+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨316311824530,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (316311824530+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨316311824530,82556485632⟩ : Form) t%576=82 := by change (316311824530+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book67,.b67,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115836850,30233088⟩) (g:=(⟨39538978066,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w67,_,member,t,rfl,rfl⟩ live) (by change (115836850+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39538978066,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39538978066+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨39538978066,10319560704⟩ : Form) t%576=82 := by change (39538978066+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book67,.b67,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115836850,30233088⟩) (g:=(⟨374888088370,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w67,_,member,t,rfl,rfl⟩ live) (by change (115836850+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨374888088370,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (374888088370+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (374888088370+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (374888088370+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨374888088370,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨115836850,30233088⟩) (g:=(⟨948935474578,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w67,_,member,t,rfl,rfl⟩ live) (by change (115836850+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨948935474578,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (948935474578+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨948935474578,247669456896⟩ : Form) t%576=82 := by change (948935474578+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book67,.b67,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115836850,30233088⟩) (g:=(⟨1686996399250,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w67,_,member,t,rfl,rfl⟩ live) (by change (115836850+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1686996399250,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1686996399250+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1686996399250,440301256704⟩ : Form) t%576=82 := by change (1686996399250+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book67,.b67,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨115836850,30233088⟩) (g:=(⟨210874549906,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w67,_,member,t,rfl,rfl⟩ live) (by change (115836850+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨210874549906,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (210874549906+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨210874549906,55037657088⟩ : Form) t%576=82 := by change (210874549906+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book67,.b67,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

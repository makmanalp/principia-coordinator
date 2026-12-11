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
theorem child56 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (21031858+30233088*z))
    (below : TriplingAgreementBelowWith W P (21031858+30233088*z)) : Q P (21031858+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=164) (j:=145) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=159) (j:=105) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=101) (j:=112) (by decide +kernel)
  have eq : 21031858+30233088*z=111731122+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨111731122,30233088⟩) (clock:=9) (gs:=book56) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book56,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨111731122,30233088⟩) (g:=(⟨44140690,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w56,_,member,t,rfl,rfl⟩ live) (by change (111731122+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨44140690,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (44140690+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨44140690,11943936⟩ : Form) t%576=82 := by change (44140690+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book56,.b56,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨111731122,30233088⟩) (g:=(⟨24829138,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w56,_,member,t,rfl,rfl⟩ live) (by change (111731122+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨24829138,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (24829138+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨24829138,6718464⟩ : Form) t%576=82 := by change (24829138+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book56,.b56,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨111731122,30233088⟩) (g:=(⟨305100449938,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w56,_,member,t,rfl,rfl⟩ live) (by change (111731122+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨305100449938,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (305100449938+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨305100449938,82556485632⟩ : Form) t%576=82 := by change (305100449938+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book56,.b56,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨111731122,30233088⟩) (g:=(⟨38137556242,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w56,_,member,t,rfl,rfl⟩ live) (by change (111731122+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38137556242,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38137556242+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨38137556242,10319560704⟩ : Form) t%576=82 := by change (38137556242+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book56,.b56,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨111731122,30233088⟩) (g:=(⟨361600533298,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w56,_,member,t,rfl,rfl⟩ live) (by change (111731122+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨361600533298,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (361600533298+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (361600533298+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (361600533298+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨361600533298,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨111731122,30233088⟩) (g:=(⟨915301350802,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w56,_,member,t,rfl,rfl⟩ live) (by change (111731122+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨915301350802,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (915301350802+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨915301350802,247669456896⟩ : Form) t%576=82 := by change (915301350802+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book56,.b56,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨111731122,30233088⟩) (g:=(⟨1627202401426,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w56,_,member,t,rfl,rfl⟩ live) (by change (111731122+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1627202401426,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1627202401426+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1627202401426,440301256704⟩ : Form) t%576=82 := by change (1627202401426+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book56,.b56,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨111731122,30233088⟩) (g:=(⟨203400300178,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w56,_,member,t,rfl,rfl⟩ live) (by change (111731122+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨203400300178,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (203400300178+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨203400300178,55037657088⟩ : Form) t%576=82 := by change (203400300178+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book56,.b56,_,member,t,rfl⟩)]
    decide

theorem child57 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (21405106+30233088*z))
    (below : TriplingAgreementBelowWith W P (21405106+30233088*z)) : Q P (21405106+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=115) (j:=115) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=56) (j:=94) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=82) (j:=82) (by decide +kernel)
  have eq : 21405106+30233088*z=112104370+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨112104370,30233088⟩) (clock:=9) (gs:=book57) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book57,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨112104370,30233088⟩) (g:=(⟨44288146,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w57,_,member,t,rfl,rfl⟩ live) (by change (112104370+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨44288146,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (44288146+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨44288146,11943936⟩ : Form) t%576=82 := by change (44288146+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book57,.b57,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112104370,30233088⟩) (g:=(⟨24912082,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w57,_,member,t,rfl,rfl⟩ live) (by change (112104370+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨24912082,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (24912082+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨24912082,6718464⟩ : Form) t%576=82 := by change (24912082+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book57,.b57,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112104370,30233088⟩) (g:=(⟨306119665810,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w57,_,member,t,rfl,rfl⟩ live) (by change (112104370+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨306119665810,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (306119665810+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨306119665810,82556485632⟩ : Form) t%576=82 := by change (306119665810+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book57,.b57,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112104370,30233088⟩) (g:=(⟨38264958226,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w57,_,member,t,rfl,rfl⟩ live) (by change (112104370+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38264958226,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38264958226+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨38264958226,10319560704⟩ : Form) t%576=82 := by change (38264958226+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book57,.b57,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112104370,30233088⟩) (g:=(⟨362808492850,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w57,_,member,t,rfl,rfl⟩ live) (by change (112104370+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨362808492850,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (362808492850+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (362808492850+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (362808492850+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨362808492850,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨112104370,30233088⟩) (g:=(⟨918358998418,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w57,_,member,t,rfl,rfl⟩ live) (by change (112104370+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨918358998418,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (918358998418+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨918358998418,247669456896⟩ : Form) t%576=82 := by change (918358998418+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book57,.b57,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112104370,30233088⟩) (g:=(⟨1632638219410,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w57,_,member,t,rfl,rfl⟩ live) (by change (112104370+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1632638219410,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1632638219410+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1632638219410,440301256704⟩ : Form) t%576=82 := by change (1632638219410+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book57,.b57,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112104370,30233088⟩) (g:=(⟨204079777426,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w57,_,member,t,rfl,rfl⟩ live) (by change (112104370+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨204079777426,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (204079777426+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨204079777426,55037657088⟩ : Form) t%576=82 := by change (204079777426+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book57,.b57,_,member,t,rfl⟩)]
    decide

theorem child58 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (21778354+30233088*z))
    (below : TriplingAgreementBelowWith W P (21778354+30233088*z)) : Q P (21778354+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=107) (j:=115) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=178) (j:=67) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=58) (j:=109) (by decide +kernel)
  have eq : 21778354+30233088*z=112477618+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨112477618,30233088⟩) (clock:=9) (gs:=book58) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book58,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨112477618,30233088⟩) (g:=(⟨44435602,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w58,_,member,t,rfl,rfl⟩ live) (by change (112477618+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨44435602,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (44435602+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨44435602,11943936⟩ : Form) t%576=82 := by change (44435602+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book58,.b58,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112477618,30233088⟩) (g:=(⟨24995026,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w58,_,member,t,rfl,rfl⟩ live) (by change (112477618+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨24995026,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (24995026+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨24995026,6718464⟩ : Form) t%576=82 := by change (24995026+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book58,.b58,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112477618,30233088⟩) (g:=(⟨307138881682,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w58,_,member,t,rfl,rfl⟩ live) (by change (112477618+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨307138881682,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (307138881682+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨307138881682,82556485632⟩ : Form) t%576=82 := by change (307138881682+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book58,.b58,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112477618,30233088⟩) (g:=(⟨38392360210,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w58,_,member,t,rfl,rfl⟩ live) (by change (112477618+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38392360210,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38392360210+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨38392360210,10319560704⟩ : Form) t%576=82 := by change (38392360210+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book58,.b58,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112477618,30233088⟩) (g:=(⟨364016452402,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w58,_,member,t,rfl,rfl⟩ live) (by change (112477618+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨364016452402,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (364016452402+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (364016452402+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (364016452402+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨364016452402,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨112477618,30233088⟩) (g:=(⟨921416646034,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w58,_,member,t,rfl,rfl⟩ live) (by change (112477618+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨921416646034,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (921416646034+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨921416646034,247669456896⟩ : Form) t%576=82 := by change (921416646034+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book58,.b58,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112477618,30233088⟩) (g:=(⟨1638074037394,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w58,_,member,t,rfl,rfl⟩ live) (by change (112477618+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1638074037394,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1638074037394+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1638074037394,440301256704⟩ : Form) t%576=82 := by change (1638074037394+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book58,.b58,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112477618,30233088⟩) (g:=(⟨204759254674,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w58,_,member,t,rfl,rfl⟩ live) (by change (112477618+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨204759254674,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (204759254674+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨204759254674,55037657088⟩ : Form) t%576=82 := by change (204759254674+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book58,.b58,_,member,t,rfl⟩)]
    decide

theorem child59 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (22151602+30233088*z))
    (below : TriplingAgreementBelowWith W P (22151602+30233088*z)) : Q P (22151602+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=115) (j:=210) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=102) (j:=178) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=74) (j:=93) (by decide +kernel)
  have eq : 22151602+30233088*z=112850866+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨112850866,30233088⟩) (clock:=9) (gs:=book59) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book59,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨112850866,30233088⟩) (g:=(⟨44583058,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w59,_,member,t,rfl,rfl⟩ live) (by change (112850866+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨44583058,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (44583058+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨44583058,11943936⟩ : Form) t%576=82 := by change (44583058+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book59,.b59,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112850866,30233088⟩) (g:=(⟨25077970,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w59,_,member,t,rfl,rfl⟩ live) (by change (112850866+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25077970,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25077970+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25077970,6718464⟩ : Form) t%576=82 := by change (25077970+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book59,.b59,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112850866,30233088⟩) (g:=(⟨308158097554,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w59,_,member,t,rfl,rfl⟩ live) (by change (112850866+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨308158097554,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (308158097554+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨308158097554,82556485632⟩ : Form) t%576=82 := by change (308158097554+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book59,.b59,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112850866,30233088⟩) (g:=(⟨38519762194,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w59,_,member,t,rfl,rfl⟩ live) (by change (112850866+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38519762194,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38519762194+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨38519762194,10319560704⟩ : Form) t%576=82 := by change (38519762194+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book59,.b59,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112850866,30233088⟩) (g:=(⟨365224411954,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w59,_,member,t,rfl,rfl⟩ live) (by change (112850866+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨365224411954,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (365224411954+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (365224411954+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (365224411954+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨365224411954,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨112850866,30233088⟩) (g:=(⟨924474293650,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w59,_,member,t,rfl,rfl⟩ live) (by change (112850866+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨924474293650,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (924474293650+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨924474293650,247669456896⟩ : Form) t%576=82 := by change (924474293650+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book59,.b59,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112850866,30233088⟩) (g:=(⟨1643509855378,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w59,_,member,t,rfl,rfl⟩ live) (by change (112850866+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1643509855378,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1643509855378+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1643509855378,440301256704⟩ : Form) t%576=82 := by change (1643509855378+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book59,.b59,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨112850866,30233088⟩) (g:=(⟨205438731922,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w59,_,member,t,rfl,rfl⟩ live) (by change (112850866+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨205438731922,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (205438731922+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨205438731922,55037657088⟩ : Form) t%576=82 := by change (205438731922+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book59,.b59,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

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
theorem child32 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (12073906+30233088*z))
    (below : TriplingAgreementBelowWith W P (12073906+30233088*z)) : Q P (12073906+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=168) (j:=168) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=192) (j:=89) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=47) (j:=96) (by decide +kernel)
  have eq : 12073906+30233088*z=102773170+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨102773170,30233088⟩) (clock:=9) (gs:=book32) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book32,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨102773170,30233088⟩) (g:=(⟨40601746,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w32,_,member,t,rfl,rfl⟩ live) (by change (102773170+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40601746,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40601746+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨40601746,11943936⟩ : Form) t%576=82 := by change (40601746+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book32,.b32,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102773170,30233088⟩) (g:=(⟨22838482,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w32,_,member,t,rfl,rfl⟩ live) (by change (102773170+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨22838482,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (22838482+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨22838482,6718464⟩ : Form) t%576=82 := by change (22838482+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book32,.b32,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102773170,30233088⟩) (g:=(⟨280639269010,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w32,_,member,t,rfl,rfl⟩ live) (by change (102773170+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨280639269010,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (280639269010+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨280639269010,82556485632⟩ : Form) t%576=82 := by change (280639269010+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book32,.b32,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102773170,30233088⟩) (g:=(⟨35079908626,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w32,_,member,t,rfl,rfl⟩ live) (by change (102773170+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨35079908626,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (35079908626+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨35079908626,10319560704⟩ : Form) t%576=82 := by change (35079908626+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book32,.b32,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102773170,30233088⟩) (g:=(⟨332609504050,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w32,_,member,t,rfl,rfl⟩ live) (by change (102773170+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨332609504050,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (332609504050+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (332609504050+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (332609504050+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨332609504050,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨102773170,30233088⟩) (g:=(⟨841917808018,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w32,_,member,t,rfl,rfl⟩ live) (by change (102773170+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨841917808018,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (841917808018+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨841917808018,247669456896⟩ : Form) t%576=82 := by change (841917808018+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book32,.b32,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102773170,30233088⟩) (g:=(⟨1496742769810,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w32,_,member,t,rfl,rfl⟩ live) (by change (102773170+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1496742769810,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1496742769810+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1496742769810,440301256704⟩ : Form) t%576=82 := by change (1496742769810+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book32,.b32,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102773170,30233088⟩) (g:=(⟨187092846226,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w32,_,member,t,rfl,rfl⟩ live) (by change (102773170+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨187092846226,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (187092846226+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨187092846226,55037657088⟩ : Form) t%576=82 := by change (187092846226+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book32,.b32,_,member,t,rfl⟩)]
    decide

theorem child33 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (12447154+30233088*z))
    (below : TriplingAgreementBelowWith W P (12447154+30233088*z)) : Q P (12447154+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=168) (j:=57) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=100) (j:=268) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=150) (j:=112) (by decide +kernel)
  have eq : 12447154+30233088*z=103146418+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨103146418,30233088⟩) (clock:=9) (gs:=book33) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book33,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨103146418,30233088⟩) (g:=(⟨40749202,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w33,_,member,t,rfl,rfl⟩ live) (by change (103146418+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40749202,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40749202+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨40749202,11943936⟩ : Form) t%576=82 := by change (40749202+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book33,.b33,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103146418,30233088⟩) (g:=(⟨22921426,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w33,_,member,t,rfl,rfl⟩ live) (by change (103146418+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨22921426,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (22921426+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨22921426,6718464⟩ : Form) t%576=82 := by change (22921426+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book33,.b33,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103146418,30233088⟩) (g:=(⟨281658484882,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w33,_,member,t,rfl,rfl⟩ live) (by change (103146418+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨281658484882,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (281658484882+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨281658484882,82556485632⟩ : Form) t%576=82 := by change (281658484882+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book33,.b33,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103146418,30233088⟩) (g:=(⟨35207310610,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w33,_,member,t,rfl,rfl⟩ live) (by change (103146418+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨35207310610,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (35207310610+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨35207310610,10319560704⟩ : Form) t%576=82 := by change (35207310610+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book33,.b33,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103146418,30233088⟩) (g:=(⟨333817463602,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w33,_,member,t,rfl,rfl⟩ live) (by change (103146418+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨333817463602,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (333817463602+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (333817463602+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (333817463602+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨333817463602,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨103146418,30233088⟩) (g:=(⟨844975455634,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w33,_,member,t,rfl,rfl⟩ live) (by change (103146418+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨844975455634,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (844975455634+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨844975455634,247669456896⟩ : Form) t%576=82 := by change (844975455634+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book33,.b33,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103146418,30233088⟩) (g:=(⟨1502178587794,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w33,_,member,t,rfl,rfl⟩ live) (by change (103146418+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1502178587794,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1502178587794+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1502178587794,440301256704⟩ : Form) t%576=82 := by change (1502178587794+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book33,.b33,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103146418,30233088⟩) (g:=(⟨187772323474,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w33,_,member,t,rfl,rfl⟩ live) (by change (103146418+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨187772323474,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (187772323474+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨187772323474,55037657088⟩ : Form) t%576=82 := by change (187772323474+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book33,.b33,_,member,t,rfl⟩)]
    decide

theorem child34 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (12820402+30233088*z))
    (below : TriplingAgreementBelowWith W P (12820402+30233088*z)) : Q P (12820402+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=68) (j:=84) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=127) (j:=100) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=150) (j:=85) (by decide +kernel)
  have eq : 12820402+30233088*z=103519666+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨103519666,30233088⟩) (clock:=9) (gs:=book34) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book34,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨103519666,30233088⟩) (g:=(⟨40896658,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w34,_,member,t,rfl,rfl⟩ live) (by change (103519666+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40896658,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40896658+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨40896658,11943936⟩ : Form) t%576=82 := by change (40896658+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book34,.b34,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103519666,30233088⟩) (g:=(⟨23004370,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w34,_,member,t,rfl,rfl⟩ live) (by change (103519666+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23004370,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23004370+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23004370,6718464⟩ : Form) t%576=82 := by change (23004370+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book34,.b34,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103519666,30233088⟩) (g:=(⟨282677700754,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w34,_,member,t,rfl,rfl⟩ live) (by change (103519666+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨282677700754,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (282677700754+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨282677700754,82556485632⟩ : Form) t%576=82 := by change (282677700754+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book34,.b34,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103519666,30233088⟩) (g:=(⟨35334712594,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w34,_,member,t,rfl,rfl⟩ live) (by change (103519666+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨35334712594,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (35334712594+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨35334712594,10319560704⟩ : Form) t%576=82 := by change (35334712594+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book34,.b34,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103519666,30233088⟩) (g:=(⟨335025423154,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w34,_,member,t,rfl,rfl⟩ live) (by change (103519666+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨335025423154,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (335025423154+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (335025423154+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (335025423154+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨335025423154,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨103519666,30233088⟩) (g:=(⟨848033103250,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w34,_,member,t,rfl,rfl⟩ live) (by change (103519666+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨848033103250,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (848033103250+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨848033103250,247669456896⟩ : Form) t%576=82 := by change (848033103250+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book34,.b34,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103519666,30233088⟩) (g:=(⟨1507614405778,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w34,_,member,t,rfl,rfl⟩ live) (by change (103519666+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1507614405778,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1507614405778+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1507614405778,440301256704⟩ : Form) t%576=82 := by change (1507614405778+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book34,.b34,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103519666,30233088⟩) (g:=(⟨188451800722,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w34,_,member,t,rfl,rfl⟩ live) (by change (103519666+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨188451800722,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (188451800722+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨188451800722,55037657088⟩ : Form) t%576=82 := by change (188451800722+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book34,.b34,_,member,t,rfl⟩)]
    decide

theorem child35 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (13193650+30233088*z))
    (below : TriplingAgreementBelowWith W P (13193650+30233088*z)) : Q P (13193650+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=138) (j:=138) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=97) (j:=154) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=104) (j:=150) (by decide +kernel)
  have eq : 13193650+30233088*z=103892914+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨103892914,30233088⟩) (clock:=9) (gs:=book35) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book35,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨103892914,30233088⟩) (g:=(⟨41044114,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w35,_,member,t,rfl,rfl⟩ live) (by change (103892914+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨41044114,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (41044114+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨41044114,11943936⟩ : Form) t%576=82 := by change (41044114+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book35,.b35,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103892914,30233088⟩) (g:=(⟨23087314,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w35,_,member,t,rfl,rfl⟩ live) (by change (103892914+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23087314,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23087314+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23087314,6718464⟩ : Form) t%576=82 := by change (23087314+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book35,.b35,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103892914,30233088⟩) (g:=(⟨283696916626,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w35,_,member,t,rfl,rfl⟩ live) (by change (103892914+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨283696916626,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (283696916626+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨283696916626,82556485632⟩ : Form) t%576=82 := by change (283696916626+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book35,.b35,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103892914,30233088⟩) (g:=(⟨35462114578,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w35,_,member,t,rfl,rfl⟩ live) (by change (103892914+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨35462114578,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (35462114578+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨35462114578,10319560704⟩ : Form) t%576=82 := by change (35462114578+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book35,.b35,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103892914,30233088⟩) (g:=(⟨336233382706,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w35,_,member,t,rfl,rfl⟩ live) (by change (103892914+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨336233382706,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (336233382706+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (336233382706+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (336233382706+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨336233382706,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨103892914,30233088⟩) (g:=(⟨851090750866,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w35,_,member,t,rfl,rfl⟩ live) (by change (103892914+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨851090750866,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (851090750866+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨851090750866,247669456896⟩ : Form) t%576=82 := by change (851090750866+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book35,.b35,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103892914,30233088⟩) (g:=(⟨1513050223762,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w35,_,member,t,rfl,rfl⟩ live) (by change (103892914+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1513050223762,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1513050223762+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1513050223762,440301256704⟩ : Form) t%576=82 := by change (1513050223762+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book35,.b35,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨103892914,30233088⟩) (g:=(⟨189131277970,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w35,_,member,t,rfl,rfl⟩ live) (by change (103892914+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨189131277970,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (189131277970+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨189131277970,55037657088⟩ : Form) t%576=82 := by change (189131277970+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book35,.b35,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

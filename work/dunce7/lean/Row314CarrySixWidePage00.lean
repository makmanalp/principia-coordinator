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
theorem child0 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (129970+30233088*z))
    (below : TriplingAgreementBelowWith W P (129970+30233088*z)) : Q P (129970+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=33) (j:=49) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=163) (j:=163) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=202) (j:=175) (by decide +kernel)
  have eq : 129970+30233088*z=90829234+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨90829234,30233088⟩) (clock:=9) (gs:=book0) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book0,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨90829234,30233088⟩) (g:=(⟨35883154,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w0,_,member,t,rfl,rfl⟩ live) (by change (90829234+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨35883154,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (35883154+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨35883154,11943936⟩ : Form) t%576=82 := by change (35883154+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book0,.b0,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨90829234,30233088⟩) (g:=(⟨20184274,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w0,_,member,t,rfl,rfl⟩ live) (by change (90829234+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨20184274,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (20184274+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨20184274,6718464⟩ : Form) t%576=82 := by change (20184274+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book0,.b0,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨90829234,30233088⟩) (g:=(⟨248024361106,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w0,_,member,t,rfl,rfl⟩ live) (by change (90829234+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨248024361106,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (248024361106+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨248024361106,82556485632⟩ : Form) t%576=82 := by change (248024361106+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book0,.b0,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨90829234,30233088⟩) (g:=(⟨31003045138,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w0,_,member,t,rfl,rfl⟩ live) (by change (90829234+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨31003045138,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (31003045138+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨31003045138,10319560704⟩ : Form) t%576=82 := by change (31003045138+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book0,.b0,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨90829234,30233088⟩) (g:=(⟨293954798386,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w0,_,member,t,rfl,rfl⟩ live) (by change (90829234+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨293954798386,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (293954798386+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (293954798386+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (293954798386+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨293954798386,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨90829234,30233088⟩) (g:=(⟨744073084306,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w0,_,member,t,rfl,rfl⟩ live) (by change (90829234+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨744073084306,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (744073084306+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨744073084306,247669456896⟩ : Form) t%576=82 := by change (744073084306+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book0,.b0,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨90829234,30233088⟩) (g:=(⟨1322796594322,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w0,_,member,t,rfl,rfl⟩ live) (by change (90829234+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1322796594322,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1322796594322+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1322796594322,440301256704⟩ : Form) t%576=82 := by change (1322796594322+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book0,.b0,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨90829234,30233088⟩) (g:=(⟨165349574290,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w0,_,member,t,rfl,rfl⟩ live) (by change (90829234+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨165349574290,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (165349574290+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨165349574290,55037657088⟩ : Form) t%576=82 := by change (165349574290+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book0,.b0,_,member,t,rfl⟩)]
    decide

theorem child1 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (503218+30233088*z))
    (below : TriplingAgreementBelowWith W P (503218+30233088*z)) : Q P (503218+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=108) (j:=62) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=87) (j:=87) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=164) (j:=126) (by decide +kernel)
  have eq : 503218+30233088*z=91202482+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨91202482,30233088⟩) (clock:=9) (gs:=book1) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book1,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨91202482,30233088⟩) (g:=(⟨36030610,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w1,_,member,t,rfl,rfl⟩ live) (by change (91202482+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36030610,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36030610+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨36030610,11943936⟩ : Form) t%576=82 := by change (36030610+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book1,.b1,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91202482,30233088⟩) (g:=(⟨20267218,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w1,_,member,t,rfl,rfl⟩ live) (by change (91202482+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨20267218,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (20267218+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨20267218,6718464⟩ : Form) t%576=82 := by change (20267218+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book1,.b1,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91202482,30233088⟩) (g:=(⟨249043576978,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w1,_,member,t,rfl,rfl⟩ live) (by change (91202482+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨249043576978,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (249043576978+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨249043576978,82556485632⟩ : Form) t%576=82 := by change (249043576978+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book1,.b1,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91202482,30233088⟩) (g:=(⟨31130447122,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w1,_,member,t,rfl,rfl⟩ live) (by change (91202482+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨31130447122,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (31130447122+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨31130447122,10319560704⟩ : Form) t%576=82 := by change (31130447122+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book1,.b1,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91202482,30233088⟩) (g:=(⟨295162757938,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w1,_,member,t,rfl,rfl⟩ live) (by change (91202482+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨295162757938,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (295162757938+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (295162757938+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (295162757938+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨295162757938,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨91202482,30233088⟩) (g:=(⟨747130731922,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w1,_,member,t,rfl,rfl⟩ live) (by change (91202482+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨747130731922,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (747130731922+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨747130731922,247669456896⟩ : Form) t%576=82 := by change (747130731922+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book1,.b1,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91202482,30233088⟩) (g:=(⟨1328232412306,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w1,_,member,t,rfl,rfl⟩ live) (by change (91202482+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1328232412306,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1328232412306+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1328232412306,440301256704⟩ : Form) t%576=82 := by change (1328232412306+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book1,.b1,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91202482,30233088⟩) (g:=(⟨166029051538,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w1,_,member,t,rfl,rfl⟩ live) (by change (91202482+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨166029051538,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (166029051538+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨166029051538,55037657088⟩ : Form) t%576=82 := by change (166029051538+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book1,.b1,_,member,t,rfl⟩)]
    decide

theorem child2 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (876466+30233088*z))
    (below : TriplingAgreementBelowWith W P (876466+30233088*z)) : Q P (876466+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=104) (j:=123) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=120) (j:=98) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=145) (j:=126) (by decide +kernel)
  have eq : 876466+30233088*z=91575730+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨91575730,30233088⟩) (clock:=9) (gs:=book2) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book2,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨91575730,30233088⟩) (g:=(⟨36178066,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w2,_,member,t,rfl,rfl⟩ live) (by change (91575730+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36178066,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36178066+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨36178066,11943936⟩ : Form) t%576=82 := by change (36178066+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book2,.b2,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91575730,30233088⟩) (g:=(⟨20350162,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w2,_,member,t,rfl,rfl⟩ live) (by change (91575730+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨20350162,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (20350162+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨20350162,6718464⟩ : Form) t%576=82 := by change (20350162+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book2,.b2,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91575730,30233088⟩) (g:=(⟨250062792850,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w2,_,member,t,rfl,rfl⟩ live) (by change (91575730+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨250062792850,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (250062792850+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨250062792850,82556485632⟩ : Form) t%576=82 := by change (250062792850+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book2,.b2,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91575730,30233088⟩) (g:=(⟨31257849106,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w2,_,member,t,rfl,rfl⟩ live) (by change (91575730+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨31257849106,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (31257849106+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨31257849106,10319560704⟩ : Form) t%576=82 := by change (31257849106+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book2,.b2,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91575730,30233088⟩) (g:=(⟨296370717490,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w2,_,member,t,rfl,rfl⟩ live) (by change (91575730+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨296370717490,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (296370717490+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (296370717490+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (296370717490+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨296370717490,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨91575730,30233088⟩) (g:=(⟨750188379538,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w2,_,member,t,rfl,rfl⟩ live) (by change (91575730+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨750188379538,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (750188379538+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨750188379538,247669456896⟩ : Form) t%576=82 := by change (750188379538+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book2,.b2,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91575730,30233088⟩) (g:=(⟨1333668230290,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w2,_,member,t,rfl,rfl⟩ live) (by change (91575730+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1333668230290,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1333668230290+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1333668230290,440301256704⟩ : Form) t%576=82 := by change (1333668230290+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book2,.b2,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨91575730,30233088⟩) (g:=(⟨166708528786,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w2,_,member,t,rfl,rfl⟩ live) (by change (91575730+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨166708528786,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (166708528786+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨166708528786,55037657088⟩ : Form) t%576=82 := by change (166708528786+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book2,.b2,_,member,t,rfl⟩)]
    decide

theorem child3 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (1249714+30233088*z))
    (below : TriplingAgreementBelowWith W P (1249714+30233088*z)) : Q P (1249714+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=49) (j:=179) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=68) (j:=101) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=126) (j:=145) (by decide +kernel)
  have eq : 1249714+30233088*z=91948978+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨91948978,30233088⟩) (clock:=9) (gs:=book3) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book3,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨91948978,30233088⟩) (g:=(⟨470247786802,154618822656⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w3,_,member,t,rfl,rfl⟩ live) (by change (91948978+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨470247786802,154618822656⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_1714,.b41472_1714Path,Row314JointInterior.b41472_1714[14]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (470247786802+154618822656*t)%154618822656=315628964146%154618822656
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (470247786802+154618822656*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (470247786802+154618822656*t)%2304=2098; omega) (low_at (f:=(⟨470247786802,154618822656⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨91948978,30233088⟩) (g:=(⟨342810636594994,112717121716224⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w3,_,member,t,rfl,rfl⟩ live) (by change (91948978+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨342810636594994,112717121716224⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_1714,.b41472_1714Path,Row314JointInterior.b41472_1714[13]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (342810636594994+112717121716224*t)%112717121716224=230093514878770%112717121716224
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (342810636594994+112717121716224*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (342810636594994+112717121716224*t)%2304=2098; omega) (low_at (f:=(⟨342810636594994,112717121716224⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨91948978,30233088⟩) (g:=(⟨514215954892594,169075682574336⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w3,_,member,t,rfl,rfl⟩ live) (by change (91948978+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨514215954892594,169075682574336⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_1714,.b41472_1714Path,Row314JointInterior.b41472_1714[12]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (514215954892594+169075682574336*t)%169075682574336=345140272318258%169075682574336
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (514215954892594+169075682574336*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (514215954892594+169075682574336*t)%2304=2098; omega) (low_at (f:=(⟨514215954892594,169075682574336⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨91948978,30233088⟩) (g:=(⟨1028431909785394,338151365148672⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w3,_,member,t,rfl,rfl⟩ live) (by change (91948978+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨1028431909785394,338151365148672⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_1714,.b41472_1714Path,Row314JointInterior.b41472_1714[11]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1028431909785394+338151365148672*t)%338151365148672=690280544636722%338151365148672
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (1028431909785394+338151365148672*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (1028431909785394+338151365148672*t)%2304=2098; omega) (low_at (f:=(⟨1028431909785394,338151365148672⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨91948978,30233088⟩) (g:=(⟨8464460165938,2783138807808⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w3,_,member,t,rfl,rfl⟩ live) (by change (91948978+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨8464460165938,2783138807808⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_1714,.b41472_1714Path,Row314JointInterior.b41472_1714[10]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (8464460165938+2783138807808*t)%2783138807808=5681321358130%2783138807808
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (8464460165938+2783138807808*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (8464460165938+2783138807808*t)%2304=2098; omega) (low_at (f:=(⟨8464460165938,2783138807808⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le

end CollatzConjecture.Row314CarrySixWide

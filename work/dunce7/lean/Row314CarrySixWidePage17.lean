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
theorem child68 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (25510834+30233088*z))
    (below : TriplingAgreementBelowWith W P (25510834+30233088*z)) : Q P (25510834+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=93) (j:=150) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=102) (j:=113) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=98) (j:=109) (by decide +kernel)
  have eq : 25510834+30233088*z=116210098+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨116210098,30233088⟩) (clock:=9) (gs:=book68) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book68,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨116210098,30233088⟩) (g:=(⟨45910162,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w68,_,member,t,rfl,rfl⟩ live) (by change (116210098+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨45910162,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (45910162+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨45910162,11943936⟩ : Form) t%576=82 := by change (45910162+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book68,.b68,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116210098,30233088⟩) (g:=(⟨25824466,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w68,_,member,t,rfl,rfl⟩ live) (by change (116210098+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25824466,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25824466+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25824466,6718464⟩ : Form) t%576=82 := by change (25824466+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book68,.b68,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116210098,30233088⟩) (g:=(⟨317331040402,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w68,_,member,t,rfl,rfl⟩ live) (by change (116210098+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨317331040402,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (317331040402+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨317331040402,82556485632⟩ : Form) t%576=82 := by change (317331040402+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book68,.b68,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116210098,30233088⟩) (g:=(⟨39666380050,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w68,_,member,t,rfl,rfl⟩ live) (by change (116210098+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39666380050,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39666380050+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨39666380050,10319560704⟩ : Form) t%576=82 := by change (39666380050+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book68,.b68,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116210098,30233088⟩) (g:=(⟨376096047922,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w68,_,member,t,rfl,rfl⟩ live) (by change (116210098+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨376096047922,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (376096047922+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (376096047922+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (376096047922+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨376096047922,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨116210098,30233088⟩) (g:=(⟨951993122194,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w68,_,member,t,rfl,rfl⟩ live) (by change (116210098+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨951993122194,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (951993122194+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨951993122194,247669456896⟩ : Form) t%576=82 := by change (951993122194+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book68,.b68,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116210098,30233088⟩) (g:=(⟨1692432217234,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w68,_,member,t,rfl,rfl⟩ live) (by change (116210098+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1692432217234,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1692432217234+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1692432217234,440301256704⟩ : Form) t%576=82 := by change (1692432217234+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book68,.b68,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116210098,30233088⟩) (g:=(⟨211554027154,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w68,_,member,t,rfl,rfl⟩ live) (by change (116210098+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨211554027154,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (211554027154+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨211554027154,55037657088⟩ : Form) t%576=82 := by change (211554027154+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book68,.b68,_,member,t,rfl⟩)]
    decide

theorem child69 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (25884082+30233088*z))
    (below : TriplingAgreementBelowWith W P (25884082+30233088*z)) : Q P (25884082+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=82) (j:=82) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=56) (j:=105) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=66) (j:=82) (by decide +kernel)
  have eq : 25884082+30233088*z=116583346+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨116583346,30233088⟩) (clock:=9) (gs:=book69) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book69,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨116583346,30233088⟩) (g:=(⟨46057618,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w69,_,member,t,rfl,rfl⟩ live) (by change (116583346+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨46057618,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (46057618+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨46057618,11943936⟩ : Form) t%576=82 := by change (46057618+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book69,.b69,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116583346,30233088⟩) (g:=(⟨25907410,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w69,_,member,t,rfl,rfl⟩ live) (by change (116583346+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25907410,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25907410+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25907410,6718464⟩ : Form) t%576=82 := by change (25907410+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book69,.b69,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116583346,30233088⟩) (g:=(⟨318350256274,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w69,_,member,t,rfl,rfl⟩ live) (by change (116583346+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨318350256274,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (318350256274+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨318350256274,82556485632⟩ : Form) t%576=82 := by change (318350256274+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book69,.b69,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116583346,30233088⟩) (g:=(⟨39793782034,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w69,_,member,t,rfl,rfl⟩ live) (by change (116583346+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39793782034,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39793782034+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨39793782034,10319560704⟩ : Form) t%576=82 := by change (39793782034+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book69,.b69,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116583346,30233088⟩) (g:=(⟨377304007474,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w69,_,member,t,rfl,rfl⟩ live) (by change (116583346+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨377304007474,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (377304007474+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (377304007474+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (377304007474+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨377304007474,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨116583346,30233088⟩) (g:=(⟨955050769810,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w69,_,member,t,rfl,rfl⟩ live) (by change (116583346+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨955050769810,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (955050769810+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨955050769810,247669456896⟩ : Form) t%576=82 := by change (955050769810+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book69,.b69,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116583346,30233088⟩) (g:=(⟨1697868035218,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w69,_,member,t,rfl,rfl⟩ live) (by change (116583346+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1697868035218,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1697868035218+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1697868035218,440301256704⟩ : Form) t%576=82 := by change (1697868035218+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book69,.b69,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116583346,30233088⟩) (g:=(⟨212233504402,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w69,_,member,t,rfl,rfl⟩ live) (by change (116583346+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨212233504402,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (212233504402+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨212233504402,55037657088⟩ : Form) t%576=82 := by change (212233504402+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book69,.b69,_,member,t,rfl⟩)]
    decide

theorem child70 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (26257330+30233088*z))
    (below : TriplingAgreementBelowWith W P (26257330+30233088*z)) : Q P (26257330+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=115) (j:=158) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=110) (j:=91) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=182) (j:=193) (by decide +kernel)
  have eq : 26257330+30233088*z=116956594+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨116956594,30233088⟩) (clock:=9) (gs:=book70) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book70,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨116956594,30233088⟩) (g:=(⟨46205074,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w70,_,member,t,rfl,rfl⟩ live) (by change (116956594+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨46205074,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (46205074+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨46205074,11943936⟩ : Form) t%576=82 := by change (46205074+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book70,.b70,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116956594,30233088⟩) (g:=(⟨25990354,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w70,_,member,t,rfl,rfl⟩ live) (by change (116956594+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25990354,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25990354+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25990354,6718464⟩ : Form) t%576=82 := by change (25990354+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book70,.b70,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116956594,30233088⟩) (g:=(⟨319369472146,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w70,_,member,t,rfl,rfl⟩ live) (by change (116956594+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨319369472146,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (319369472146+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨319369472146,82556485632⟩ : Form) t%576=82 := by change (319369472146+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book70,.b70,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116956594,30233088⟩) (g:=(⟨39921184018,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w70,_,member,t,rfl,rfl⟩ live) (by change (116956594+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39921184018,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39921184018+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨39921184018,10319560704⟩ : Form) t%576=82 := by change (39921184018+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book70,.b70,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116956594,30233088⟩) (g:=(⟨378511967026,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w70,_,member,t,rfl,rfl⟩ live) (by change (116956594+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨378511967026,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (378511967026+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (378511967026+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (378511967026+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨378511967026,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨116956594,30233088⟩) (g:=(⟨958108417426,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w70,_,member,t,rfl,rfl⟩ live) (by change (116956594+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨958108417426,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (958108417426+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨958108417426,247669456896⟩ : Form) t%576=82 := by change (958108417426+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book70,.b70,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116956594,30233088⟩) (g:=(⟨1703303853202,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w70,_,member,t,rfl,rfl⟩ live) (by change (116956594+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1703303853202,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1703303853202+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1703303853202,440301256704⟩ : Form) t%576=82 := by change (1703303853202+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book70,.b70,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨116956594,30233088⟩) (g:=(⟨212912981650,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w70,_,member,t,rfl,rfl⟩ live) (by change (116956594+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨212912981650,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (212912981650+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨212912981650,55037657088⟩ : Form) t%576=82 := by change (212912981650+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book70,.b70,_,member,t,rfl⟩)]
    decide

theorem child71 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (26630578+30233088*z))
    (below : TriplingAgreementBelowWith W P (26630578+30233088*z)) : Q P (26630578+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=120) (j:=112) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=102) (j:=194) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=128) (j:=128) (by decide +kernel)
  have eq : 26630578+30233088*z=117329842+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨117329842,30233088⟩) (clock:=9) (gs:=book71) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book71,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨117329842,30233088⟩) (g:=(⟨46352530,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w71,_,member,t,rfl,rfl⟩ live) (by change (117329842+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨46352530,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (46352530+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨46352530,11943936⟩ : Form) t%576=82 := by change (46352530+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book71,.b71,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117329842,30233088⟩) (g:=(⟨26073298,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w71,_,member,t,rfl,rfl⟩ live) (by change (117329842+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨26073298,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (26073298+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨26073298,6718464⟩ : Form) t%576=82 := by change (26073298+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book71,.b71,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117329842,30233088⟩) (g:=(⟨320388688018,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w71,_,member,t,rfl,rfl⟩ live) (by change (117329842+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨320388688018,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (320388688018+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨320388688018,82556485632⟩ : Form) t%576=82 := by change (320388688018+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book71,.b71,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117329842,30233088⟩) (g:=(⟨40048586002,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w71,_,member,t,rfl,rfl⟩ live) (by change (117329842+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40048586002,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40048586002+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨40048586002,10319560704⟩ : Form) t%576=82 := by change (40048586002+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book71,.b71,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117329842,30233088⟩) (g:=(⟨379719926578,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w71,_,member,t,rfl,rfl⟩ live) (by change (117329842+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨379719926578,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (379719926578+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (379719926578+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (379719926578+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨379719926578,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨117329842,30233088⟩) (g:=(⟨961166065042,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w71,_,member,t,rfl,rfl⟩ live) (by change (117329842+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨961166065042,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (961166065042+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨961166065042,247669456896⟩ : Form) t%576=82 := by change (961166065042+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book71,.b71,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117329842,30233088⟩) (g:=(⟨1708739671186,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w71,_,member,t,rfl,rfl⟩ live) (by change (117329842+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1708739671186,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1708739671186+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1708739671186,440301256704⟩ : Form) t%576=82 := by change (1708739671186+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book71,.b71,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨117329842,30233088⟩) (g:=(⟨213592458898,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w71,_,member,t,rfl,rfl⟩ live) (by change (117329842+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨213592458898,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (213592458898+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨213592458898,55037657088⟩ : Form) t%576=82 := by change (213592458898+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book71,.b71,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

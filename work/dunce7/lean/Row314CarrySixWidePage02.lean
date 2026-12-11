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
theorem child8 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (3115954+30233088*z))
    (below : TriplingAgreementBelowWith W P (3115954+30233088*z)) : Q P (3115954+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=147) (j:=101) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=141) (j:=95) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=69) (j:=69) (by decide +kernel)
  have eq : 3115954+30233088*z=93815218+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨93815218,30233088⟩) (clock:=9) (gs:=book8) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book8,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨93815218,30233088⟩) (g:=(⟨37062802,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w8,_,member,t,rfl,rfl⟩ live) (by change (93815218+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨37062802,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (37062802+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨37062802,11943936⟩ : Form) t%576=82 := by change (37062802+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book8,.b8,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93815218,30233088⟩) (g:=(⟨20847826,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w8,_,member,t,rfl,rfl⟩ live) (by change (93815218+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨20847826,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (20847826+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨20847826,6718464⟩ : Form) t%576=82 := by change (20847826+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book8,.b8,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93815218,30233088⟩) (g:=(⟨256178088082,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w8,_,member,t,rfl,rfl⟩ live) (by change (93815218+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨256178088082,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (256178088082+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨256178088082,82556485632⟩ : Form) t%576=82 := by change (256178088082+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book8,.b8,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93815218,30233088⟩) (g:=(⟨32022261010,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w8,_,member,t,rfl,rfl⟩ live) (by change (93815218+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨32022261010,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (32022261010+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨32022261010,10319560704⟩ : Form) t%576=82 := by change (32022261010+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book8,.b8,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93815218,30233088⟩) (g:=(⟨303618474802,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w8,_,member,t,rfl,rfl⟩ live) (by change (93815218+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨303618474802,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (303618474802+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (303618474802+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (303618474802+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨303618474802,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨93815218,30233088⟩) (g:=(⟨768534265234,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w8,_,member,t,rfl,rfl⟩ live) (by change (93815218+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨768534265234,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (768534265234+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨768534265234,247669456896⟩ : Form) t%576=82 := by change (768534265234+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book8,.b8,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93815218,30233088⟩) (g:=(⟨1366283138194,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w8,_,member,t,rfl,rfl⟩ live) (by change (93815218+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1366283138194,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1366283138194+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1366283138194,440301256704⟩ : Form) t%576=82 := by change (1366283138194+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book8,.b8,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93815218,30233088⟩) (g:=(⟨170785392274,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w8,_,member,t,rfl,rfl⟩ live) (by change (93815218+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨170785392274,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (170785392274+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨170785392274,55037657088⟩ : Form) t%576=82 := by change (170785392274+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book8,.b8,_,member,t,rfl⟩)]
    decide

theorem child9 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (3489202+30233088*z))
    (below : TriplingAgreementBelowWith W P (3489202+30233088*z)) : Q P (3489202+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=106) (j:=68) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=106) (j:=95) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=83) (j:=83) (by decide +kernel)
  have eq : 3489202+30233088*z=94188466+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨94188466,30233088⟩) (clock:=9) (gs:=book9) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book9,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨94188466,30233088⟩) (g:=(⟨37210258,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w9,_,member,t,rfl,rfl⟩ live) (by change (94188466+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨37210258,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (37210258+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨37210258,11943936⟩ : Form) t%576=82 := by change (37210258+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book9,.b9,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94188466,30233088⟩) (g:=(⟨20930770,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w9,_,member,t,rfl,rfl⟩ live) (by change (94188466+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨20930770,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (20930770+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨20930770,6718464⟩ : Form) t%576=82 := by change (20930770+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book9,.b9,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94188466,30233088⟩) (g:=(⟨257197303954,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w9,_,member,t,rfl,rfl⟩ live) (by change (94188466+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨257197303954,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (257197303954+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨257197303954,82556485632⟩ : Form) t%576=82 := by change (257197303954+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book9,.b9,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94188466,30233088⟩) (g:=(⟨32149662994,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w9,_,member,t,rfl,rfl⟩ live) (by change (94188466+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨32149662994,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (32149662994+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨32149662994,10319560704⟩ : Form) t%576=82 := by change (32149662994+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book9,.b9,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94188466,30233088⟩) (g:=(⟨304826434354,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w9,_,member,t,rfl,rfl⟩ live) (by change (94188466+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨304826434354,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (304826434354+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (304826434354+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (304826434354+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨304826434354,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨94188466,30233088⟩) (g:=(⟨771591912850,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w9,_,member,t,rfl,rfl⟩ live) (by change (94188466+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨771591912850,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (771591912850+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨771591912850,247669456896⟩ : Form) t%576=82 := by change (771591912850+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book9,.b9,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94188466,30233088⟩) (g:=(⟨1371718956178,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w9,_,member,t,rfl,rfl⟩ live) (by change (94188466+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1371718956178,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1371718956178+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1371718956178,440301256704⟩ : Form) t%576=82 := by change (1371718956178+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book9,.b9,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94188466,30233088⟩) (g:=(⟨171464869522,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w9,_,member,t,rfl,rfl⟩ live) (by change (94188466+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨171464869522,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (171464869522+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨171464869522,55037657088⟩ : Form) t%576=82 := by change (171464869522+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book9,.b9,_,member,t,rfl⟩)]
    decide

theorem child10 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (3862450+30233088*z))
    (below : TriplingAgreementBelowWith W P (3862450+30233088*z)) : Q P (3862450+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=141) (j:=52) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=133) (j:=103) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=172) (j:=126) (by decide +kernel)
  have eq : 3862450+30233088*z=94561714+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨94561714,30233088⟩) (clock:=9) (gs:=book10) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book10,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨94561714,30233088⟩) (g:=(⟨37357714,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w10,_,member,t,rfl,rfl⟩ live) (by change (94561714+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨37357714,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (37357714+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨37357714,11943936⟩ : Form) t%576=82 := by change (37357714+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book10,.b10,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94561714,30233088⟩) (g:=(⟨21013714,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w10,_,member,t,rfl,rfl⟩ live) (by change (94561714+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21013714,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21013714+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21013714,6718464⟩ : Form) t%576=82 := by change (21013714+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book10,.b10,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94561714,30233088⟩) (g:=(⟨258216519826,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w10,_,member,t,rfl,rfl⟩ live) (by change (94561714+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨258216519826,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (258216519826+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨258216519826,82556485632⟩ : Form) t%576=82 := by change (258216519826+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book10,.b10,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94561714,30233088⟩) (g:=(⟨32277064978,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w10,_,member,t,rfl,rfl⟩ live) (by change (94561714+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨32277064978,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (32277064978+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨32277064978,10319560704⟩ : Form) t%576=82 := by change (32277064978+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book10,.b10,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94561714,30233088⟩) (g:=(⟨306034393906,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w10,_,member,t,rfl,rfl⟩ live) (by change (94561714+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨306034393906,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (306034393906+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (306034393906+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (306034393906+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨306034393906,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨94561714,30233088⟩) (g:=(⟨774649560466,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w10,_,member,t,rfl,rfl⟩ live) (by change (94561714+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨774649560466,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (774649560466+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨774649560466,247669456896⟩ : Form) t%576=82 := by change (774649560466+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book10,.b10,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94561714,30233088⟩) (g:=(⟨1377154774162,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w10,_,member,t,rfl,rfl⟩ live) (by change (94561714+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1377154774162,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1377154774162+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1377154774162,440301256704⟩ : Form) t%576=82 := by change (1377154774162+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book10,.b10,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94561714,30233088⟩) (g:=(⟨172144346770,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w10,_,member,t,rfl,rfl⟩ live) (by change (94561714+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨172144346770,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (172144346770+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨172144346770,55037657088⟩ : Form) t%576=82 := by change (172144346770+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book10,.b10,_,member,t,rfl⟩)]
    decide

theorem child11 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (4235698+30233088*z))
    (below : TriplingAgreementBelowWith W P (4235698+30233088*z)) : Q P (4235698+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=73) (j:=138) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=84) (j:=84) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=69) (j:=172) (by decide +kernel)
  have eq : 4235698+30233088*z=94934962+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨94934962,30233088⟩) (clock:=9) (gs:=book11) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book11,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨94934962,30233088⟩) (g:=(⟨37505170,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w11,_,member,t,rfl,rfl⟩ live) (by change (94934962+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨37505170,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (37505170+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨37505170,11943936⟩ : Form) t%576=82 := by change (37505170+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book11,.b11,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94934962,30233088⟩) (g:=(⟨21096658,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w11,_,member,t,rfl,rfl⟩ live) (by change (94934962+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21096658,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21096658+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21096658,6718464⟩ : Form) t%576=82 := by change (21096658+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book11,.b11,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94934962,30233088⟩) (g:=(⟨259235735698,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w11,_,member,t,rfl,rfl⟩ live) (by change (94934962+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨259235735698,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (259235735698+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨259235735698,82556485632⟩ : Form) t%576=82 := by change (259235735698+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book11,.b11,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94934962,30233088⟩) (g:=(⟨32404466962,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w11,_,member,t,rfl,rfl⟩ live) (by change (94934962+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨32404466962,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (32404466962+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨32404466962,10319560704⟩ : Form) t%576=82 := by change (32404466962+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book11,.b11,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94934962,30233088⟩) (g:=(⟨307242353458,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w11,_,member,t,rfl,rfl⟩ live) (by change (94934962+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨307242353458,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (307242353458+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (307242353458+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (307242353458+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨307242353458,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨94934962,30233088⟩) (g:=(⟨777707208082,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w11,_,member,t,rfl,rfl⟩ live) (by change (94934962+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨777707208082,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (777707208082+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨777707208082,247669456896⟩ : Form) t%576=82 := by change (777707208082+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book11,.b11,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94934962,30233088⟩) (g:=(⟨1382590592146,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w11,_,member,t,rfl,rfl⟩ live) (by change (94934962+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1382590592146,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1382590592146+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1382590592146,440301256704⟩ : Form) t%576=82 := by change (1382590592146+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book11,.b11,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨94934962,30233088⟩) (g:=(⟨172823824018,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w11,_,member,t,rfl,rfl⟩ live) (by change (94934962+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨172823824018,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (172823824018+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨172823824018,55037657088⟩ : Form) t%576=82 := by change (172823824018+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book11,.b11,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

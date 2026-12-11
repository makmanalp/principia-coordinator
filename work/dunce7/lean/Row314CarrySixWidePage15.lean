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
theorem child60 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (22524850+30233088*z))
    (below : TriplingAgreementBelowWith W P (22524850+30233088*z)) : Q P (22524850+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=161) (j:=161) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=83) (j:=83) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=101) (j:=109) (by decide +kernel)
  have eq : 22524850+30233088*z=113224114+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨113224114,30233088⟩) (clock:=9) (gs:=book60) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book60,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨113224114,30233088⟩) (g:=(⟨44730514,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w60,_,member,t,rfl,rfl⟩ live) (by change (113224114+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨44730514,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (44730514+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨44730514,11943936⟩ : Form) t%576=82 := by change (44730514+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book60,.b60,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113224114,30233088⟩) (g:=(⟨25160914,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w60,_,member,t,rfl,rfl⟩ live) (by change (113224114+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25160914,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25160914+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25160914,6718464⟩ : Form) t%576=82 := by change (25160914+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book60,.b60,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113224114,30233088⟩) (g:=(⟨309177313426,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w60,_,member,t,rfl,rfl⟩ live) (by change (113224114+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨309177313426,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (309177313426+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨309177313426,82556485632⟩ : Form) t%576=82 := by change (309177313426+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book60,.b60,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113224114,30233088⟩) (g:=(⟨38647164178,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w60,_,member,t,rfl,rfl⟩ live) (by change (113224114+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38647164178,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38647164178+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨38647164178,10319560704⟩ : Form) t%576=82 := by change (38647164178+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book60,.b60,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113224114,30233088⟩) (g:=(⟨366432371506,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w60,_,member,t,rfl,rfl⟩ live) (by change (113224114+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨366432371506,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (366432371506+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (366432371506+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (366432371506+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨366432371506,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨113224114,30233088⟩) (g:=(⟨927531941266,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w60,_,member,t,rfl,rfl⟩ live) (by change (113224114+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨927531941266,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (927531941266+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨927531941266,247669456896⟩ : Form) t%576=82 := by change (927531941266+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book60,.b60,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113224114,30233088⟩) (g:=(⟨1648945673362,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w60,_,member,t,rfl,rfl⟩ live) (by change (113224114+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1648945673362,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1648945673362+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1648945673362,440301256704⟩ : Form) t%576=82 := by change (1648945673362+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book60,.b60,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113224114,30233088⟩) (g:=(⟨206118209170,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w60,_,member,t,rfl,rfl⟩ live) (by change (113224114+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨206118209170,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (206118209170+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨206118209170,55037657088⟩ : Form) t%576=82 := by change (206118209170+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book60,.b60,_,member,t,rfl⟩)]
    decide

theorem child61 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (22898098+30233088*z))
    (below : TriplingAgreementBelowWith W P (22898098+30233088*z)) : Q P (22898098+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=115) (j:=115) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=94) (j:=205) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=128) (j:=109) (by decide +kernel)
  have eq : 22898098+30233088*z=113597362+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨113597362,30233088⟩) (clock:=9) (gs:=book61) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book61,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨113597362,30233088⟩) (g:=(⟨44877970,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w61,_,member,t,rfl,rfl⟩ live) (by change (113597362+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨44877970,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (44877970+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨44877970,11943936⟩ : Form) t%576=82 := by change (44877970+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book61,.b61,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113597362,30233088⟩) (g:=(⟨25243858,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w61,_,member,t,rfl,rfl⟩ live) (by change (113597362+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25243858,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25243858+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25243858,6718464⟩ : Form) t%576=82 := by change (25243858+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book61,.b61,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113597362,30233088⟩) (g:=(⟨310196529298,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w61,_,member,t,rfl,rfl⟩ live) (by change (113597362+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨310196529298,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (310196529298+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨310196529298,82556485632⟩ : Form) t%576=82 := by change (310196529298+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book61,.b61,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113597362,30233088⟩) (g:=(⟨38774566162,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w61,_,member,t,rfl,rfl⟩ live) (by change (113597362+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38774566162,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38774566162+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨38774566162,10319560704⟩ : Form) t%576=82 := by change (38774566162+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book61,.b61,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113597362,30233088⟩) (g:=(⟨367640331058,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w61,_,member,t,rfl,rfl⟩ live) (by change (113597362+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨367640331058,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (367640331058+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (367640331058+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (367640331058+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨367640331058,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨113597362,30233088⟩) (g:=(⟨930589588882,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w61,_,member,t,rfl,rfl⟩ live) (by change (113597362+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨930589588882,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (930589588882+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨930589588882,247669456896⟩ : Form) t%576=82 := by change (930589588882+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book61,.b61,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113597362,30233088⟩) (g:=(⟨1654381491346,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w61,_,member,t,rfl,rfl⟩ live) (by change (113597362+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1654381491346,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1654381491346+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1654381491346,440301256704⟩ : Form) t%576=82 := by change (1654381491346+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book61,.b61,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113597362,30233088⟩) (g:=(⟨206797686418,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w61,_,member,t,rfl,rfl⟩ live) (by change (113597362+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨206797686418,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (206797686418+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨206797686418,55037657088⟩ : Form) t%576=82 := by change (206797686418+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book61,.b61,_,member,t,rfl⟩)]
    decide

theorem child62 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (23271346+30233088*z))
    (below : TriplingAgreementBelowWith W P (23271346+30233088*z)) : Q P (23271346+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=142) (j:=207) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=140) (j:=140) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=74) (j:=109) (by decide +kernel)
  have eq : 23271346+30233088*z=113970610+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨113970610,30233088⟩) (clock:=9) (gs:=book62) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book62,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨113970610,30233088⟩) (g:=(⟨45025426,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w62,_,member,t,rfl,rfl⟩ live) (by change (113970610+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨45025426,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (45025426+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨45025426,11943936⟩ : Form) t%576=82 := by change (45025426+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book62,.b62,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113970610,30233088⟩) (g:=(⟨25326802,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w62,_,member,t,rfl,rfl⟩ live) (by change (113970610+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25326802,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25326802+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25326802,6718464⟩ : Form) t%576=82 := by change (25326802+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book62,.b62,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113970610,30233088⟩) (g:=(⟨311215745170,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w62,_,member,t,rfl,rfl⟩ live) (by change (113970610+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨311215745170,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (311215745170+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨311215745170,82556485632⟩ : Form) t%576=82 := by change (311215745170+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book62,.b62,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113970610,30233088⟩) (g:=(⟨38901968146,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w62,_,member,t,rfl,rfl⟩ live) (by change (113970610+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38901968146,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38901968146+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨38901968146,10319560704⟩ : Form) t%576=82 := by change (38901968146+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book62,.b62,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113970610,30233088⟩) (g:=(⟨368848290610,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w62,_,member,t,rfl,rfl⟩ live) (by change (113970610+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨368848290610,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (368848290610+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (368848290610+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (368848290610+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨368848290610,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨113970610,30233088⟩) (g:=(⟨933647236498,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w62,_,member,t,rfl,rfl⟩ live) (by change (113970610+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨933647236498,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (933647236498+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨933647236498,247669456896⟩ : Form) t%576=82 := by change (933647236498+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book62,.b62,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113970610,30233088⟩) (g:=(⟨1659817309330,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w62,_,member,t,rfl,rfl⟩ live) (by change (113970610+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1659817309330,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1659817309330+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1659817309330,440301256704⟩ : Form) t%576=82 := by change (1659817309330+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book62,.b62,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨113970610,30233088⟩) (g:=(⟨207477163666,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w62,_,member,t,rfl,rfl⟩ live) (by change (113970610+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨207477163666,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (207477163666+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨207477163666,55037657088⟩ : Form) t%576=82 := by change (207477163666+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book62,.b62,_,member,t,rfl⟩)]
    decide

theorem child63 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (23644594+30233088*z))
    (below : TriplingAgreementBelowWith W P (23644594+30233088*z)) : Q P (23644594+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=131) (j:=142) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=148) (j:=94) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=104) (j:=104) (by decide +kernel)
  have eq : 23644594+30233088*z=114343858+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨114343858,30233088⟩) (clock:=9) (gs:=book63) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book63,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨114343858,30233088⟩) (g:=(⟨45172882,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w63,_,member,t,rfl,rfl⟩ live) (by change (114343858+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨45172882,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (45172882+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨45172882,11943936⟩ : Form) t%576=82 := by change (45172882+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book63,.b63,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114343858,30233088⟩) (g:=(⟨25409746,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w63,_,member,t,rfl,rfl⟩ live) (by change (114343858+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨25409746,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (25409746+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨25409746,6718464⟩ : Form) t%576=82 := by change (25409746+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book63,.b63,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114343858,30233088⟩) (g:=(⟨312234961042,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w63,_,member,t,rfl,rfl⟩ live) (by change (114343858+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨312234961042,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (312234961042+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨312234961042,82556485632⟩ : Form) t%576=82 := by change (312234961042+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book63,.b63,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114343858,30233088⟩) (g:=(⟨39029370130,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w63,_,member,t,rfl,rfl⟩ live) (by change (114343858+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39029370130,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39029370130+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨39029370130,10319560704⟩ : Form) t%576=82 := by change (39029370130+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book63,.b63,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114343858,30233088⟩) (g:=(⟨370056250162,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w63,_,member,t,rfl,rfl⟩ live) (by change (114343858+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨370056250162,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (370056250162+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (370056250162+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (370056250162+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨370056250162,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨114343858,30233088⟩) (g:=(⟨936704884114,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w63,_,member,t,rfl,rfl⟩ live) (by change (114343858+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨936704884114,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (936704884114+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨936704884114,247669456896⟩ : Form) t%576=82 := by change (936704884114+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book63,.b63,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114343858,30233088⟩) (g:=(⟨1665253127314,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w63,_,member,t,rfl,rfl⟩ live) (by change (114343858+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1665253127314,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1665253127314+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1665253127314,440301256704⟩ : Form) t%576=82 := by change (1665253127314+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book63,.b63,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨114343858,30233088⟩) (g:=(⟨208156640914,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w63,_,member,t,rfl,rfl⟩ live) (by change (114343858+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨208156640914,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (208156640914+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨208156640914,55037657088⟩ : Form) t%576=82 := by change (208156640914+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book63,.b63,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

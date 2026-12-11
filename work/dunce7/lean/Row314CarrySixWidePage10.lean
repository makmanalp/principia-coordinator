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
theorem child40 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (15059890+30233088*z))
    (below : TriplingAgreementBelowWith W P (15059890+30233088*z)) : Q P (15059890+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=162) (j:=78) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=97) (j:=108) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=196) (j:=196) (by decide +kernel)
  have eq : 15059890+30233088*z=105759154+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨105759154,30233088⟩) (clock:=9) (gs:=book40) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book40,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨105759154,30233088⟩) (g:=(⟨41781394,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w40,_,member,t,rfl,rfl⟩ live) (by change (105759154+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨41781394,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (41781394+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨41781394,11943936⟩ : Form) t%576=82 := by change (41781394+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book40,.b40,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105759154,30233088⟩) (g:=(⟨23502034,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w40,_,member,t,rfl,rfl⟩ live) (by change (105759154+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23502034,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23502034+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23502034,6718464⟩ : Form) t%576=82 := by change (23502034+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book40,.b40,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105759154,30233088⟩) (g:=(⟨288792995986,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w40,_,member,t,rfl,rfl⟩ live) (by change (105759154+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨288792995986,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (288792995986+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨288792995986,82556485632⟩ : Form) t%576=82 := by change (288792995986+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book40,.b40,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105759154,30233088⟩) (g:=(⟨36099124498,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w40,_,member,t,rfl,rfl⟩ live) (by change (105759154+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36099124498,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36099124498+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨36099124498,10319560704⟩ : Form) t%576=82 := by change (36099124498+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book40,.b40,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105759154,30233088⟩) (g:=(⟨342273180466,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w40,_,member,t,rfl,rfl⟩ live) (by change (105759154+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨342273180466,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (342273180466+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (342273180466+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (342273180466+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨342273180466,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨105759154,30233088⟩) (g:=(⟨866378988946,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w40,_,member,t,rfl,rfl⟩ live) (by change (105759154+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨866378988946,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (866378988946+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨866378988946,247669456896⟩ : Form) t%576=82 := by change (866378988946+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book40,.b40,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105759154,30233088⟩) (g:=(⟨1540229313682,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w40,_,member,t,rfl,rfl⟩ live) (by change (105759154+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1540229313682,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1540229313682+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1540229313682,440301256704⟩ : Form) t%576=82 := by change (1540229313682+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book40,.b40,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105759154,30233088⟩) (g:=(⟨192528664210,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w40,_,member,t,rfl,rfl⟩ live) (by change (105759154+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨192528664210,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (192528664210+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨192528664210,55037657088⟩ : Form) t%576=82 := by change (192528664210+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book40,.b40,_,member,t,rfl⟩)]
    decide

theorem child41 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (15433138+30233088*z))
    (below : TriplingAgreementBelowWith W P (15433138+30233088*z)) : Q P (15433138+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=86) (j:=86) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=105) (j:=105) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=104) (j:=120) (by decide +kernel)
  have eq : 15433138+30233088*z=106132402+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨106132402,30233088⟩) (clock:=9) (gs:=book41) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book41,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨106132402,30233088⟩) (g:=(⟨41928850,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w41,_,member,t,rfl,rfl⟩ live) (by change (106132402+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨41928850,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (41928850+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨41928850,11943936⟩ : Form) t%576=82 := by change (41928850+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book41,.b41,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106132402,30233088⟩) (g:=(⟨23584978,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w41,_,member,t,rfl,rfl⟩ live) (by change (106132402+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23584978,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23584978+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23584978,6718464⟩ : Form) t%576=82 := by change (23584978+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book41,.b41,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106132402,30233088⟩) (g:=(⟨289812211858,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w41,_,member,t,rfl,rfl⟩ live) (by change (106132402+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨289812211858,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (289812211858+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨289812211858,82556485632⟩ : Form) t%576=82 := by change (289812211858+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book41,.b41,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106132402,30233088⟩) (g:=(⟨36226526482,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w41,_,member,t,rfl,rfl⟩ live) (by change (106132402+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36226526482,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36226526482+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨36226526482,10319560704⟩ : Form) t%576=82 := by change (36226526482+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book41,.b41,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106132402,30233088⟩) (g:=(⟨343481140018,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w41,_,member,t,rfl,rfl⟩ live) (by change (106132402+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨343481140018,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (343481140018+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (343481140018+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (343481140018+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨343481140018,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨106132402,30233088⟩) (g:=(⟨869436636562,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w41,_,member,t,rfl,rfl⟩ live) (by change (106132402+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨869436636562,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (869436636562+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨869436636562,247669456896⟩ : Form) t%576=82 := by change (869436636562+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book41,.b41,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106132402,30233088⟩) (g:=(⟨1545665131666,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w41,_,member,t,rfl,rfl⟩ live) (by change (106132402+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1545665131666,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1545665131666+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1545665131666,440301256704⟩ : Form) t%576=82 := by change (1545665131666+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book41,.b41,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106132402,30233088⟩) (g:=(⟨193208141458,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w41,_,member,t,rfl,rfl⟩ live) (by change (106132402+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨193208141458,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (193208141458+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨193208141458,55037657088⟩ : Form) t%576=82 := by change (193208141458+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book41,.b41,_,member,t,rfl⟩)]
    decide

theorem child42 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (15806386+30233088*z))
    (below : TriplingAgreementBelowWith W P (15806386+30233088*z)) : Q P (15806386+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=86) (j:=86) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=78) (j:=89) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=88) (j:=101) (by decide +kernel)
  have eq : 15806386+30233088*z=106505650+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨106505650,30233088⟩) (clock:=9) (gs:=book42) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book42,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨106505650,30233088⟩) (g:=(⟨42076306,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w42,_,member,t,rfl,rfl⟩ live) (by change (106505650+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨42076306,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (42076306+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨42076306,11943936⟩ : Form) t%576=82 := by change (42076306+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book42,.b42,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106505650,30233088⟩) (g:=(⟨23667922,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w42,_,member,t,rfl,rfl⟩ live) (by change (106505650+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23667922,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23667922+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23667922,6718464⟩ : Form) t%576=82 := by change (23667922+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book42,.b42,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106505650,30233088⟩) (g:=(⟨290831427730,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w42,_,member,t,rfl,rfl⟩ live) (by change (106505650+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨290831427730,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (290831427730+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨290831427730,82556485632⟩ : Form) t%576=82 := by change (290831427730+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book42,.b42,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106505650,30233088⟩) (g:=(⟨36353928466,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w42,_,member,t,rfl,rfl⟩ live) (by change (106505650+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36353928466,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36353928466+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨36353928466,10319560704⟩ : Form) t%576=82 := by change (36353928466+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book42,.b42,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106505650,30233088⟩) (g:=(⟨344689099570,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w42,_,member,t,rfl,rfl⟩ live) (by change (106505650+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨344689099570,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (344689099570+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (344689099570+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (344689099570+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨344689099570,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨106505650,30233088⟩) (g:=(⟨872494284178,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w42,_,member,t,rfl,rfl⟩ live) (by change (106505650+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨872494284178,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (872494284178+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨872494284178,247669456896⟩ : Form) t%576=82 := by change (872494284178+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book42,.b42,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106505650,30233088⟩) (g:=(⟨1551100949650,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w42,_,member,t,rfl,rfl⟩ live) (by change (106505650+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1551100949650,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1551100949650+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1551100949650,440301256704⟩ : Form) t%576=82 := by change (1551100949650+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book42,.b42,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106505650,30233088⟩) (g:=(⟨193887618706,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w42,_,member,t,rfl,rfl⟩ live) (by change (106505650+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨193887618706,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (193887618706+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨193887618706,55037657088⟩ : Form) t%576=82 := by change (193887618706+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book42,.b42,_,member,t,rfl⟩)]
    decide

theorem child43 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (16179634+30233088*z))
    (below : TriplingAgreementBelowWith W P (16179634+30233088*z)) : Q P (16179634+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=94) (j:=94) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=70) (j:=78) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=131) (j:=153) (by decide +kernel)
  have eq : 16179634+30233088*z=106878898+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨106878898,30233088⟩) (clock:=9) (gs:=book43) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book43,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨106878898,30233088⟩) (g:=(⟨1067583538,301989888⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w43,_,member,t,rfl,rfl⟩ live) (by change (106878898+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨1067583538,301989888⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_22194,.b41472_22194Path,Row314JointInterior.b41472_22194[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1067583538+301989888*t)%301989888=463603762%301989888
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (1067583538+301989888*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (1067583538+301989888*t)%2304=2098; omega) (low_at (f:=(⟨1067583538,301989888⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨106878898,30233088⟩) (g:=(⟨23750866,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w43,_,member,t,rfl,rfl⟩ live) (by change (106878898+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23750866,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23750866+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23750866,6718464⟩ : Form) t%576=82 := by change (23750866+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book43,.b43,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106878898,30233088⟩) (g:=(⟨291850643602,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w43,_,member,t,rfl,rfl⟩ live) (by change (106878898+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨291850643602,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (291850643602+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨291850643602,82556485632⟩ : Form) t%576=82 := by change (291850643602+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book43,.b43,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106878898,30233088⟩) (g:=(⟨36481330450,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w43,_,member,t,rfl,rfl⟩ live) (by change (106878898+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36481330450,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36481330450+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨36481330450,10319560704⟩ : Form) t%576=82 := by change (36481330450+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book43,.b43,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106878898,30233088⟩) (g:=(⟨345897059122,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w43,_,member,t,rfl,rfl⟩ live) (by change (106878898+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨345897059122,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (345897059122+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (345897059122+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (345897059122+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨345897059122,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨106878898,30233088⟩) (g:=(⟨875551931794,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w43,_,member,t,rfl,rfl⟩ live) (by change (106878898+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨875551931794,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (875551931794+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨875551931794,247669456896⟩ : Form) t%576=82 := by change (875551931794+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book43,.b43,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106878898,30233088⟩) (g:=(⟨1556536767634,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w43,_,member,t,rfl,rfl⟩ live) (by change (106878898+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1556536767634,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1556536767634+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1556536767634,440301256704⟩ : Form) t%576=82 := by change (1556536767634+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book43,.b43,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨106878898,30233088⟩) (g:=(⟨194567095954,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w43,_,member,t,rfl,rfl⟩ live) (by change (106878898+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨194567095954,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (194567095954+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨194567095954,55037657088⟩ : Form) t%576=82 := by change (194567095954+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book43,.b43,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

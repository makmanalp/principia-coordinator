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
theorem child28 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (10580914+30233088*z))
    (below : TriplingAgreementBelowWith W P (10580914+30233088*z)) : Q P (10580914+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=106) (j:=87) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=89) (j:=89) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=96) (j:=104) (by decide +kernel)
  have eq : 10580914+30233088*z=101280178+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨101280178,30233088⟩) (clock:=9) (gs:=book28) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book28,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨101280178,30233088⟩) (g:=(⟨40011922,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w28,_,member,t,rfl,rfl⟩ live) (by change (101280178+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40011922,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40011922+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨40011922,11943936⟩ : Form) t%576=82 := by change (40011922+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book28,.b28,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101280178,30233088⟩) (g:=(⟨22506706,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w28,_,member,t,rfl,rfl⟩ live) (by change (101280178+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨22506706,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (22506706+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨22506706,6718464⟩ : Form) t%576=82 := by change (22506706+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book28,.b28,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101280178,30233088⟩) (g:=(⟨276562405522,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w28,_,member,t,rfl,rfl⟩ live) (by change (101280178+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨276562405522,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (276562405522+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨276562405522,82556485632⟩ : Form) t%576=82 := by change (276562405522+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book28,.b28,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101280178,30233088⟩) (g:=(⟨34570300690,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w28,_,member,t,rfl,rfl⟩ live) (by change (101280178+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨34570300690,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (34570300690+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨34570300690,10319560704⟩ : Form) t%576=82 := by change (34570300690+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book28,.b28,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101280178,30233088⟩) (g:=(⟨327777665842,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w28,_,member,t,rfl,rfl⟩ live) (by change (101280178+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨327777665842,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (327777665842+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (327777665842+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (327777665842+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨327777665842,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨101280178,30233088⟩) (g:=(⟨829687217554,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w28,_,member,t,rfl,rfl⟩ live) (by change (101280178+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨829687217554,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (829687217554+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨829687217554,247669456896⟩ : Form) t%576=82 := by change (829687217554+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book28,.b28,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101280178,30233088⟩) (g:=(⟨1474999497874,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w28,_,member,t,rfl,rfl⟩ live) (by change (101280178+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1474999497874,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1474999497874+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1474999497874,440301256704⟩ : Form) t%576=82 := by change (1474999497874+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book28,.b28,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101280178,30233088⟩) (g:=(⟨184374937234,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w28,_,member,t,rfl,rfl⟩ live) (by change (101280178+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨184374937234,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (184374937234+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨184374937234,55037657088⟩ : Form) t%576=82 := by change (184374937234+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book28,.b28,_,member,t,rfl⟩)]
    decide

theorem child29 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (10954162+30233088*z))
    (below : TriplingAgreementBelowWith W P (10954162+30233088*z)) : Q P (10954162+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=152) (j:=152) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=73) (j:=165) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=85) (j:=115) (by decide +kernel)
  have eq : 10954162+30233088*z=101653426+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨101653426,30233088⟩) (clock:=9) (gs:=book29) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book29,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨101653426,30233088⟩) (g:=(⟨40159378,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w29,_,member,t,rfl,rfl⟩ live) (by change (101653426+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40159378,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40159378+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨40159378,11943936⟩ : Form) t%576=82 := by change (40159378+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book29,.b29,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101653426,30233088⟩) (g:=(⟨22589650,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w29,_,member,t,rfl,rfl⟩ live) (by change (101653426+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨22589650,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (22589650+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨22589650,6718464⟩ : Form) t%576=82 := by change (22589650+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book29,.b29,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101653426,30233088⟩) (g:=(⟨277581621394,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w29,_,member,t,rfl,rfl⟩ live) (by change (101653426+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨277581621394,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (277581621394+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨277581621394,82556485632⟩ : Form) t%576=82 := by change (277581621394+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book29,.b29,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101653426,30233088⟩) (g:=(⟨34697702674,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w29,_,member,t,rfl,rfl⟩ live) (by change (101653426+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨34697702674,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (34697702674+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨34697702674,10319560704⟩ : Form) t%576=82 := by change (34697702674+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book29,.b29,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101653426,30233088⟩) (g:=(⟨328985625394,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w29,_,member,t,rfl,rfl⟩ live) (by change (101653426+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨328985625394,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (328985625394+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (328985625394+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (328985625394+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨328985625394,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨101653426,30233088⟩) (g:=(⟨832744865170,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w29,_,member,t,rfl,rfl⟩ live) (by change (101653426+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨832744865170,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (832744865170+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨832744865170,247669456896⟩ : Form) t%576=82 := by change (832744865170+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book29,.b29,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101653426,30233088⟩) (g:=(⟨1480435315858,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w29,_,member,t,rfl,rfl⟩ live) (by change (101653426+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1480435315858,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1480435315858+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1480435315858,440301256704⟩ : Form) t%576=82 := by change (1480435315858+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book29,.b29,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨101653426,30233088⟩) (g:=(⟨185054414482,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w29,_,member,t,rfl,rfl⟩ live) (by change (101653426+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨185054414482,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (185054414482+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨185054414482,55037657088⟩ : Form) t%576=82 := by change (185054414482+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book29,.b29,_,member,t,rfl⟩)]
    decide

theorem child30 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (11327410+30233088*z))
    (below : TriplingAgreementBelowWith W P (11327410+30233088*z)) : Q P (11327410+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=114) (j:=179) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=127) (j:=127) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=58) (j:=85) (by decide +kernel)
  have eq : 11327410+30233088*z=102026674+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨102026674,30233088⟩) (clock:=9) (gs:=book30) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book30,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨102026674,30233088⟩) (g:=(⟨40306834,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w30,_,member,t,rfl,rfl⟩ live) (by change (102026674+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨40306834,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (40306834+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨40306834,11943936⟩ : Form) t%576=82 := by change (40306834+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book30,.b30,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102026674,30233088⟩) (g:=(⟨22672594,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w30,_,member,t,rfl,rfl⟩ live) (by change (102026674+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨22672594,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (22672594+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨22672594,6718464⟩ : Form) t%576=82 := by change (22672594+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book30,.b30,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102026674,30233088⟩) (g:=(⟨278600837266,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w30,_,member,t,rfl,rfl⟩ live) (by change (102026674+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨278600837266,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (278600837266+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨278600837266,82556485632⟩ : Form) t%576=82 := by change (278600837266+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book30,.b30,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102026674,30233088⟩) (g:=(⟨34825104658,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w30,_,member,t,rfl,rfl⟩ live) (by change (102026674+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨34825104658,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (34825104658+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨34825104658,10319560704⟩ : Form) t%576=82 := by change (34825104658+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book30,.b30,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102026674,30233088⟩) (g:=(⟨330193584946,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w30,_,member,t,rfl,rfl⟩ live) (by change (102026674+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨330193584946,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (330193584946+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (330193584946+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (330193584946+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨330193584946,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨102026674,30233088⟩) (g:=(⟨835802512786,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w30,_,member,t,rfl,rfl⟩ live) (by change (102026674+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨835802512786,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (835802512786+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨835802512786,247669456896⟩ : Form) t%576=82 := by change (835802512786+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book30,.b30,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102026674,30233088⟩) (g:=(⟨1485871133842,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w30,_,member,t,rfl,rfl⟩ live) (by change (102026674+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1485871133842,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1485871133842+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1485871133842,440301256704⟩ : Form) t%576=82 := by change (1485871133842+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book30,.b30,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102026674,30233088⟩) (g:=(⟨185733891730,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w30,_,member,t,rfl,rfl⟩ live) (by change (102026674+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨185733891730,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (185733891730+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨185733891730,55037657088⟩ : Form) t%576=82 := by change (185733891730+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book30,.b30,_,member,t,rfl⟩)]
    decide

theorem child31 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (11700658+30233088*z))
    (below : TriplingAgreementBelowWith W P (11700658+30233088*z)) : Q P (11700658+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=95) (j:=103) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=89) (j:=89) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=96) (j:=169) (by decide +kernel)
  have eq : 11700658+30233088*z=102399922+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨102399922,30233088⟩) (clock:=9) (gs:=book31) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book31,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨102399922,30233088⟩) (g:=(⟨1571088793906,463856467968⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w31,_,member,t,rfl,rfl⟩ live) (by change (102399922+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨1571088793906,463856467968⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_16050,.b41472_16050Path,Row314JointInterior.b41472_16050[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1571088793906+463856467968*t)%463856467968=1107232325938%463856467968
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (1571088793906+463856467968*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (1571088793906+463856467968*t)%2304=2098; omega) (low_at (f:=(⟨1571088793906,463856467968⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨102399922,30233088⟩) (g:=(⟨1047392529202,309237645312⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w31,_,member,t,rfl,rfl⟩ live) (by change (102399922+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨1047392529202,309237645312⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_16050,.b41472_16050Path,Row314JointInterior.b41472_16050[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1047392529202+309237645312*t)%309237645312=738154883890%309237645312
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (1047392529202+309237645312*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (1047392529202+309237645312*t)%2304=2098; omega) (low_at (f:=(⟨1047392529202,309237645312⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨102399922,30233088⟩) (g:=(⟨279620053138,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w31,_,member,t,rfl,rfl⟩ live) (by change (102399922+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨279620053138,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (279620053138+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨279620053138,82556485632⟩ : Form) t%576=82 := by change (279620053138+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book31,.b31,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102399922,30233088⟩) (g:=(⟨34952506642,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w31,_,member,t,rfl,rfl⟩ live) (by change (102399922+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨34952506642,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (34952506642+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨34952506642,10319560704⟩ : Form) t%576=82 := by change (34952506642+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book31,.b31,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102399922,30233088⟩) (g:=(⟨331401544498,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w31,_,member,t,rfl,rfl⟩ live) (by change (102399922+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨331401544498,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (331401544498+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (331401544498+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (331401544498+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨331401544498,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨102399922,30233088⟩) (g:=(⟨838860160402,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w31,_,member,t,rfl,rfl⟩ live) (by change (102399922+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨838860160402,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (838860160402+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨838860160402,247669456896⟩ : Form) t%576=82 := by change (838860160402+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book31,.b31,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102399922,30233088⟩) (g:=(⟨1491306951826,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w31,_,member,t,rfl,rfl⟩ live) (by change (102399922+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1491306951826,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1491306951826+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1491306951826,440301256704⟩ : Form) t%576=82 := by change (1491306951826+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book31,.b31,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨102399922,30233088⟩) (g:=(⟨186413368978,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w31,_,member,t,rfl,rfl⟩ live) (by change (102399922+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨186413368978,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (186413368978+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨186413368978,55037657088⟩ : Form) t%576=82 := by change (186413368978+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book31,.b31,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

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
theorem child36 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (13566898+30233088*z))
    (below : TriplingAgreementBelowWith W P (13566898+30233088*z)) : Q P (13566898+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=89) (j:=111) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=108) (j:=81) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=131) (j:=96) (by decide +kernel)
  have eq : 13566898+30233088*z=104266162+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨104266162,30233088⟩) (clock:=9) (gs:=book36) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book36,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨104266162,30233088⟩) (g:=(⟨41191570,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w36,_,member,t,rfl,rfl⟩ live) (by change (104266162+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨41191570,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (41191570+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨41191570,11943936⟩ : Form) t%576=82 := by change (41191570+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book36,.b36,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104266162,30233088⟩) (g:=(⟨23170258,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w36,_,member,t,rfl,rfl⟩ live) (by change (104266162+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23170258,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23170258+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23170258,6718464⟩ : Form) t%576=82 := by change (23170258+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book36,.b36,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104266162,30233088⟩) (g:=(⟨284716132498,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w36,_,member,t,rfl,rfl⟩ live) (by change (104266162+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨284716132498,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (284716132498+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨284716132498,82556485632⟩ : Form) t%576=82 := by change (284716132498+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book36,.b36,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104266162,30233088⟩) (g:=(⟨35589516562,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w36,_,member,t,rfl,rfl⟩ live) (by change (104266162+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨35589516562,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (35589516562+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨35589516562,10319560704⟩ : Form) t%576=82 := by change (35589516562+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book36,.b36,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104266162,30233088⟩) (g:=(⟨337441342258,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w36,_,member,t,rfl,rfl⟩ live) (by change (104266162+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨337441342258,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (337441342258+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (337441342258+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (337441342258+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨337441342258,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨104266162,30233088⟩) (g:=(⟨854148398482,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w36,_,member,t,rfl,rfl⟩ live) (by change (104266162+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨854148398482,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (854148398482+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨854148398482,247669456896⟩ : Form) t%576=82 := by change (854148398482+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book36,.b36,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104266162,30233088⟩) (g:=(⟨1518486041746,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w36,_,member,t,rfl,rfl⟩ live) (by change (104266162+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1518486041746,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1518486041746+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1518486041746,440301256704⟩ : Form) t%576=82 := by change (1518486041746+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book36,.b36,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104266162,30233088⟩) (g:=(⟨189810755218,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w36,_,member,t,rfl,rfl⟩ live) (by change (104266162+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨189810755218,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (189810755218+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨189810755218,55037657088⟩ : Form) t%576=82 := by change (189810755218+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book36,.b36,_,member,t,rfl⟩)]
    decide

theorem child37 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (13940146+30233088*z))
    (below : TriplingAgreementBelowWith W P (13940146+30233088*z)) : Q P (13940146+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=119) (j:=108) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=127) (j:=97) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=150) (j:=139) (by decide +kernel)
  have eq : 13940146+30233088*z=104639410+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨104639410,30233088⟩) (clock:=9) (gs:=book37) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book37,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨104639410,30233088⟩) (g:=(⟨41339026,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w37,_,member,t,rfl,rfl⟩ live) (by change (104639410+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨41339026,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (41339026+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨41339026,11943936⟩ : Form) t%576=82 := by change (41339026+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book37,.b37,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104639410,30233088⟩) (g:=(⟨23253202,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w37,_,member,t,rfl,rfl⟩ live) (by change (104639410+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23253202,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23253202+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23253202,6718464⟩ : Form) t%576=82 := by change (23253202+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book37,.b37,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104639410,30233088⟩) (g:=(⟨285735348370,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w37,_,member,t,rfl,rfl⟩ live) (by change (104639410+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨285735348370,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (285735348370+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨285735348370,82556485632⟩ : Form) t%576=82 := by change (285735348370+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book37,.b37,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104639410,30233088⟩) (g:=(⟨35716918546,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w37,_,member,t,rfl,rfl⟩ live) (by change (104639410+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨35716918546,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (35716918546+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨35716918546,10319560704⟩ : Form) t%576=82 := by change (35716918546+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book37,.b37,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104639410,30233088⟩) (g:=(⟨338649301810,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w37,_,member,t,rfl,rfl⟩ live) (by change (104639410+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨338649301810,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (338649301810+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (338649301810+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (338649301810+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨338649301810,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨104639410,30233088⟩) (g:=(⟨857206046098,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w37,_,member,t,rfl,rfl⟩ live) (by change (104639410+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨857206046098,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (857206046098+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨857206046098,247669456896⟩ : Form) t%576=82 := by change (857206046098+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book37,.b37,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104639410,30233088⟩) (g:=(⟨1523921859730,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w37,_,member,t,rfl,rfl⟩ live) (by change (104639410+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1523921859730,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1523921859730+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1523921859730,440301256704⟩ : Form) t%576=82 := by change (1523921859730+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book37,.b37,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨104639410,30233088⟩) (g:=(⟨190490232466,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w37,_,member,t,rfl,rfl⟩ live) (by change (104639410+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨190490232466,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (190490232466+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨190490232466,55037657088⟩ : Form) t%576=82 := by change (190490232466+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book37,.b37,_,member,t,rfl⟩)]
    decide

theorem child38 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (14313394+30233088*z))
    (below : TriplingAgreementBelowWith W P (14313394+30233088*z)) : Q P (14313394+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=70) (j:=97) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=97) (j:=97) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=150) (j:=150) (by decide +kernel)
  have eq : 14313394+30233088*z=105012658+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨105012658,30233088⟩) (clock:=9) (gs:=book38) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book38,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨105012658,30233088⟩) (g:=(⟨41486482,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w38,_,member,t,rfl,rfl⟩ live) (by change (105012658+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨41486482,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (41486482+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨41486482,11943936⟩ : Form) t%576=82 := by change (41486482+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book38,.b38,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105012658,30233088⟩) (g:=(⟨23336146,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w38,_,member,t,rfl,rfl⟩ live) (by change (105012658+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23336146,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23336146+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23336146,6718464⟩ : Form) t%576=82 := by change (23336146+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book38,.b38,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105012658,30233088⟩) (g:=(⟨286754564242,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w38,_,member,t,rfl,rfl⟩ live) (by change (105012658+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨286754564242,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (286754564242+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨286754564242,82556485632⟩ : Form) t%576=82 := by change (286754564242+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book38,.b38,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105012658,30233088⟩) (g:=(⟨35844320530,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w38,_,member,t,rfl,rfl⟩ live) (by change (105012658+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨35844320530,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (35844320530+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨35844320530,10319560704⟩ : Form) t%576=82 := by change (35844320530+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book38,.b38,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105012658,30233088⟩) (g:=(⟨339857261362,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w38,_,member,t,rfl,rfl⟩ live) (by change (105012658+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨339857261362,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (339857261362+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (339857261362+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (339857261362+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨339857261362,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨105012658,30233088⟩) (g:=(⟨860263693714,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w38,_,member,t,rfl,rfl⟩ live) (by change (105012658+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨860263693714,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (860263693714+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨860263693714,247669456896⟩ : Form) t%576=82 := by change (860263693714+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book38,.b38,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105012658,30233088⟩) (g:=(⟨1529357677714,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w38,_,member,t,rfl,rfl⟩ live) (by change (105012658+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1529357677714,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1529357677714+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1529357677714,440301256704⟩ : Form) t%576=82 := by change (1529357677714+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book38,.b38,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105012658,30233088⟩) (g:=(⟨191169709714,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w38,_,member,t,rfl,rfl⟩ live) (by change (105012658+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨191169709714,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (191169709714+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨191169709714,55037657088⟩ : Form) t%576=82 := by change (191169709714+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book38,.b38,_,member,t,rfl⟩)]
    decide

theorem child39 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (14686642+30233088*z))
    (below : TriplingAgreementBelowWith W P (14686642+30233088*z)) : Q P (14686642+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=135) (j:=135) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=135) (j:=154) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=120) (j:=120) (by decide +kernel)
  have eq : 14686642+30233088*z=105385906+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨105385906,30233088⟩) (clock:=9) (gs:=book39) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book39,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨105385906,30233088⟩) (g:=(⟨41633938,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w39,_,member,t,rfl,rfl⟩ live) (by change (105385906+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨41633938,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (41633938+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨41633938,11943936⟩ : Form) t%576=82 := by change (41633938+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book39,.b39,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105385906,30233088⟩) (g:=(⟨23419090,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w39,_,member,t,rfl,rfl⟩ live) (by change (105385906+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23419090,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23419090+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23419090,6718464⟩ : Form) t%576=82 := by change (23419090+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book39,.b39,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105385906,30233088⟩) (g:=(⟨287773780114,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w39,_,member,t,rfl,rfl⟩ live) (by change (105385906+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨287773780114,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (287773780114+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨287773780114,82556485632⟩ : Form) t%576=82 := by change (287773780114+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book39,.b39,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105385906,30233088⟩) (g:=(⟨35971722514,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w39,_,member,t,rfl,rfl⟩ live) (by change (105385906+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨35971722514,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (35971722514+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨35971722514,10319560704⟩ : Form) t%576=82 := by change (35971722514+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book39,.b39,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105385906,30233088⟩) (g:=(⟨341065220914,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w39,_,member,t,rfl,rfl⟩ live) (by change (105385906+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨341065220914,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (341065220914+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (341065220914+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (341065220914+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨341065220914,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨105385906,30233088⟩) (g:=(⟨863321341330,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w39,_,member,t,rfl,rfl⟩ live) (by change (105385906+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨863321341330,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (863321341330+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨863321341330,247669456896⟩ : Form) t%576=82 := by change (863321341330+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book39,.b39,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105385906,30233088⟩) (g:=(⟨1534793495698,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w39,_,member,t,rfl,rfl⟩ live) (by change (105385906+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1534793495698,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1534793495698+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1534793495698,440301256704⟩ : Form) t%576=82 := by change (1534793495698+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book39,.b39,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨105385906,30233088⟩) (g:=(⟨191849186962,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w39,_,member,t,rfl,rfl⟩ live) (by change (105385906+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨191849186962,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (191849186962+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨191849186962,55037657088⟩ : Form) t%576=82 := by change (191849186962+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book39,.b39,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

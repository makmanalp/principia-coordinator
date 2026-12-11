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
theorem child16 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (6101938+30233088*z))
    (below : TriplingAgreementBelowWith W P (6101938+30233088*z)) : Q P (6101938+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=59) (j:=91) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=65) (j:=65) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=199) (j:=99) (by decide +kernel)
  have eq : 6101938+30233088*z=96801202+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨96801202,30233088⟩) (clock:=9) (gs:=book16) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book16,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨96801202,30233088⟩) (g:=(⟨38242450,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w16,_,member,t,rfl,rfl⟩ live) (by change (96801202+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38242450,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38242450+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨38242450,11943936⟩ : Form) t%576=82 := by change (38242450+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book16,.b16,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96801202,30233088⟩) (g:=(⟨21511378,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w16,_,member,t,rfl,rfl⟩ live) (by change (96801202+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21511378,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21511378+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21511378,6718464⟩ : Form) t%576=82 := by change (21511378+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book16,.b16,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96801202,30233088⟩) (g:=(⟨264331815058,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w16,_,member,t,rfl,rfl⟩ live) (by change (96801202+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨264331815058,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (264331815058+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨264331815058,82556485632⟩ : Form) t%576=82 := by change (264331815058+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book16,.b16,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96801202,30233088⟩) (g:=(⟨33041476882,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w16,_,member,t,rfl,rfl⟩ live) (by change (96801202+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨33041476882,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (33041476882+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨33041476882,10319560704⟩ : Form) t%576=82 := by change (33041476882+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book16,.b16,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96801202,30233088⟩) (g:=(⟨313282151218,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w16,_,member,t,rfl,rfl⟩ live) (by change (96801202+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨313282151218,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (313282151218+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (313282151218+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (313282151218+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨313282151218,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨96801202,30233088⟩) (g:=(⟨792995446162,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w16,_,member,t,rfl,rfl⟩ live) (by change (96801202+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨792995446162,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (792995446162+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨792995446162,247669456896⟩ : Form) t%576=82 := by change (792995446162+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book16,.b16,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96801202,30233088⟩) (g:=(⟨1409769682066,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w16,_,member,t,rfl,rfl⟩ live) (by change (96801202+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1409769682066,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1409769682066+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1409769682066,440301256704⟩ : Form) t%576=82 := by change (1409769682066+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book16,.b16,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨96801202,30233088⟩) (g:=(⟨176221210258,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w16,_,member,t,rfl,rfl⟩ live) (by change (96801202+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨176221210258,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (176221210258+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨176221210258,55037657088⟩ : Form) t%576=82 := by change (176221210258+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book16,.b16,_,member,t,rfl⟩)]
    decide

theorem child17 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (6475186+30233088*z))
    (below : TriplingAgreementBelowWith W P (6475186+30233088*z)) : Q P (6475186+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=72) (j:=72) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=149) (j:=157) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=96) (j:=207) (by decide +kernel)
  have eq : 6475186+30233088*z=97174450+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨97174450,30233088⟩) (clock:=9) (gs:=book17) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book17,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨97174450,30233088⟩) (g:=(⟨38389906,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w17,_,member,t,rfl,rfl⟩ live) (by change (97174450+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38389906,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38389906+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨38389906,11943936⟩ : Form) t%576=82 := by change (38389906+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book17,.b17,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97174450,30233088⟩) (g:=(⟨21594322,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w17,_,member,t,rfl,rfl⟩ live) (by change (97174450+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21594322,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21594322+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21594322,6718464⟩ : Form) t%576=82 := by change (21594322+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book17,.b17,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97174450,30233088⟩) (g:=(⟨265351030930,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w17,_,member,t,rfl,rfl⟩ live) (by change (97174450+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨265351030930,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (265351030930+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨265351030930,82556485632⟩ : Form) t%576=82 := by change (265351030930+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book17,.b17,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97174450,30233088⟩) (g:=(⟨33168878866,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w17,_,member,t,rfl,rfl⟩ live) (by change (97174450+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨33168878866,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (33168878866+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨33168878866,10319560704⟩ : Form) t%576=82 := by change (33168878866+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book17,.b17,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97174450,30233088⟩) (g:=(⟨314490110770,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w17,_,member,t,rfl,rfl⟩ live) (by change (97174450+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨314490110770,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (314490110770+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (314490110770+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (314490110770+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨314490110770,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨97174450,30233088⟩) (g:=(⟨796053093778,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w17,_,member,t,rfl,rfl⟩ live) (by change (97174450+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨796053093778,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (796053093778+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨796053093778,247669456896⟩ : Form) t%576=82 := by change (796053093778+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book17,.b17,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97174450,30233088⟩) (g:=(⟨1415205500050,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w17,_,member,t,rfl,rfl⟩ live) (by change (97174450+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1415205500050,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1415205500050+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1415205500050,440301256704⟩ : Form) t%576=82 := by change (1415205500050+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book17,.b17,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97174450,30233088⟩) (g:=(⟨176900687506,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w17,_,member,t,rfl,rfl⟩ live) (by change (97174450+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨176900687506,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (176900687506+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨176900687506,55037657088⟩ : Form) t%576=82 := by change (176900687506+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book17,.b17,_,member,t,rfl⟩)]
    decide

theorem child18 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (6848434+30233088*z))
    (below : TriplingAgreementBelowWith W P (6848434+30233088*z)) : Q P (6848434+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=88) (j:=183) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=130) (j:=73) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=161) (j:=142) (by decide +kernel)
  have eq : 6848434+30233088*z=97547698+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨97547698,30233088⟩) (clock:=9) (gs:=book18) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book18,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨97547698,30233088⟩) (g:=(⟨38537362,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w18,_,member,t,rfl,rfl⟩ live) (by change (97547698+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38537362,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38537362+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨38537362,11943936⟩ : Form) t%576=82 := by change (38537362+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book18,.b18,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97547698,30233088⟩) (g:=(⟨21677266,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w18,_,member,t,rfl,rfl⟩ live) (by change (97547698+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21677266,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21677266+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21677266,6718464⟩ : Form) t%576=82 := by change (21677266+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book18,.b18,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97547698,30233088⟩) (g:=(⟨266370246802,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w18,_,member,t,rfl,rfl⟩ live) (by change (97547698+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨266370246802,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (266370246802+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨266370246802,82556485632⟩ : Form) t%576=82 := by change (266370246802+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book18,.b18,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97547698,30233088⟩) (g:=(⟨33296280850,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w18,_,member,t,rfl,rfl⟩ live) (by change (97547698+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨33296280850,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (33296280850+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨33296280850,10319560704⟩ : Form) t%576=82 := by change (33296280850+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book18,.b18,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97547698,30233088⟩) (g:=(⟨315698070322,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w18,_,member,t,rfl,rfl⟩ live) (by change (97547698+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨315698070322,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (315698070322+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (315698070322+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (315698070322+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨315698070322,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨97547698,30233088⟩) (g:=(⟨799110741394,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w18,_,member,t,rfl,rfl⟩ live) (by change (97547698+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨799110741394,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (799110741394+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨799110741394,247669456896⟩ : Form) t%576=82 := by change (799110741394+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book18,.b18,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97547698,30233088⟩) (g:=(⟨1420641318034,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w18,_,member,t,rfl,rfl⟩ live) (by change (97547698+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1420641318034,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1420641318034+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1420641318034,440301256704⟩ : Form) t%576=82 := by change (1420641318034+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book18,.b18,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97547698,30233088⟩) (g:=(⟨177580164754,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w18,_,member,t,rfl,rfl⟩ live) (by change (97547698+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨177580164754,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (177580164754+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨177580164754,55037657088⟩ : Form) t%576=82 := by change (177580164754+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book18,.b18,_,member,t,rfl⟩)]
    decide

theorem child19 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (7221682+30233088*z))
    (below : TriplingAgreementBelowWith W P (7221682+30233088*z)) : Q P (7221682+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=96) (j:=64) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=195) (j:=138) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=199) (j:=115) (by decide +kernel)
  have eq : 7221682+30233088*z=97920946+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨97920946,30233088⟩) (clock:=9) (gs:=book19) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book19,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨97920946,30233088⟩) (g:=(⟨38684818,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w19,_,member,t,rfl,rfl⟩ live) (by change (97920946+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38684818,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38684818+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨38684818,11943936⟩ : Form) t%576=82 := by change (38684818+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book19,.b19,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97920946,30233088⟩) (g:=(⟨21760210,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w19,_,member,t,rfl,rfl⟩ live) (by change (97920946+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21760210,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21760210+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21760210,6718464⟩ : Form) t%576=82 := by change (21760210+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book19,.b19,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97920946,30233088⟩) (g:=(⟨267389462674,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w19,_,member,t,rfl,rfl⟩ live) (by change (97920946+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨267389462674,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (267389462674+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨267389462674,82556485632⟩ : Form) t%576=82 := by change (267389462674+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book19,.b19,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97920946,30233088⟩) (g:=(⟨33423682834,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w19,_,member,t,rfl,rfl⟩ live) (by change (97920946+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨33423682834,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (33423682834+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨33423682834,10319560704⟩ : Form) t%576=82 := by change (33423682834+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book19,.b19,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97920946,30233088⟩) (g:=(⟨316906029874,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w19,_,member,t,rfl,rfl⟩ live) (by change (97920946+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨316906029874,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (316906029874+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (316906029874+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (316906029874+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨316906029874,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨97920946,30233088⟩) (g:=(⟨802168389010,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w19,_,member,t,rfl,rfl⟩ live) (by change (97920946+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨802168389010,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (802168389010+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨802168389010,247669456896⟩ : Form) t%576=82 := by change (802168389010+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book19,.b19,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97920946,30233088⟩) (g:=(⟨1426077136018,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w19,_,member,t,rfl,rfl⟩ live) (by change (97920946+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1426077136018,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1426077136018+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1426077136018,440301256704⟩ : Form) t%576=82 := by change (1426077136018+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book19,.b19,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨97920946,30233088⟩) (g:=(⟨178259642002,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w19,_,member,t,rfl,rfl⟩ live) (by change (97920946+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨178259642002,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (178259642002+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨178259642002,55037657088⟩ : Form) t%576=82 := by change (178259642002+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book19,.b19,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

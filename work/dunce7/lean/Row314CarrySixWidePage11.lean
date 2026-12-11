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
theorem child44 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (16552882+30233088*z))
    (below : TriplingAgreementBelowWith W P (16552882+30233088*z)) : Q P (16552882+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=105) (j:=140) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=135) (j:=151) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=85) (j:=120) (by decide +kernel)
  have eq : 16552882+30233088*z=107252146+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨107252146,30233088⟩) (clock:=9) (gs:=book44) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book44,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨107252146,30233088⟩) (g:=(⟨42371218,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w44,_,member,t,rfl,rfl⟩ live) (by change (107252146+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨42371218,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (42371218+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨42371218,11943936⟩ : Form) t%576=82 := by change (42371218+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book44,.b44,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107252146,30233088⟩) (g:=(⟨23833810,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w44,_,member,t,rfl,rfl⟩ live) (by change (107252146+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23833810,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23833810+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23833810,6718464⟩ : Form) t%576=82 := by change (23833810+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book44,.b44,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107252146,30233088⟩) (g:=(⟨292869859474,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w44,_,member,t,rfl,rfl⟩ live) (by change (107252146+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨292869859474,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (292869859474+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨292869859474,82556485632⟩ : Form) t%576=82 := by change (292869859474+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book44,.b44,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107252146,30233088⟩) (g:=(⟨36608732434,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w44,_,member,t,rfl,rfl⟩ live) (by change (107252146+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36608732434,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36608732434+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨36608732434,10319560704⟩ : Form) t%576=82 := by change (36608732434+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book44,.b44,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107252146,30233088⟩) (g:=(⟨347105018674,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w44,_,member,t,rfl,rfl⟩ live) (by change (107252146+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨347105018674,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (347105018674+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (347105018674+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (347105018674+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨347105018674,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨107252146,30233088⟩) (g:=(⟨878609579410,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w44,_,member,t,rfl,rfl⟩ live) (by change (107252146+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨878609579410,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (878609579410+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨878609579410,247669456896⟩ : Form) t%576=82 := by change (878609579410+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book44,.b44,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107252146,30233088⟩) (g:=(⟨1561972585618,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w44,_,member,t,rfl,rfl⟩ live) (by change (107252146+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1561972585618,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1561972585618+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1561972585618,440301256704⟩ : Form) t%576=82 := by change (1561972585618+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book44,.b44,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107252146,30233088⟩) (g:=(⟨195246573202,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w44,_,member,t,rfl,rfl⟩ live) (by change (107252146+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨195246573202,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (195246573202+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨195246573202,55037657088⟩ : Form) t%576=82 := by change (195246573202+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book44,.b44,_,member,t,rfl⟩)]
    decide

theorem child45 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (16926130+30233088*z))
    (below : TriplingAgreementBelowWith W P (16926130+30233088*z)) : Q P (16926130+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=105) (j:=113) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=124) (j:=208) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=82) (j:=82) (by decide +kernel)
  have eq : 16926130+30233088*z=107625394+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨107625394,30233088⟩) (clock:=9) (gs:=book45) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book45,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨107625394,30233088⟩) (g:=(⟨42518674,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w45,_,member,t,rfl,rfl⟩ live) (by change (107625394+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨42518674,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (42518674+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨42518674,11943936⟩ : Form) t%576=82 := by change (42518674+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book45,.b45,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107625394,30233088⟩) (g:=(⟨23916754,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w45,_,member,t,rfl,rfl⟩ live) (by change (107625394+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23916754,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23916754+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23916754,6718464⟩ : Form) t%576=82 := by change (23916754+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book45,.b45,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107625394,30233088⟩) (g:=(⟨293889075346,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w45,_,member,t,rfl,rfl⟩ live) (by change (107625394+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨293889075346,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (293889075346+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨293889075346,82556485632⟩ : Form) t%576=82 := by change (293889075346+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book45,.b45,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107625394,30233088⟩) (g:=(⟨36736134418,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w45,_,member,t,rfl,rfl⟩ live) (by change (107625394+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36736134418,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36736134418+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨36736134418,10319560704⟩ : Form) t%576=82 := by change (36736134418+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book45,.b45,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107625394,30233088⟩) (g:=(⟨348312978226,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w45,_,member,t,rfl,rfl⟩ live) (by change (107625394+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨348312978226,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (348312978226+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (348312978226+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (348312978226+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨348312978226,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨107625394,30233088⟩) (g:=(⟨881667227026,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w45,_,member,t,rfl,rfl⟩ live) (by change (107625394+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨881667227026,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (881667227026+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨881667227026,247669456896⟩ : Form) t%576=82 := by change (881667227026+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book45,.b45,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107625394,30233088⟩) (g:=(⟨1567408403602,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w45,_,member,t,rfl,rfl⟩ live) (by change (107625394+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1567408403602,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1567408403602+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1567408403602,440301256704⟩ : Form) t%576=82 := by change (1567408403602+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book45,.b45,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107625394,30233088⟩) (g:=(⟨195926050450,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w45,_,member,t,rfl,rfl⟩ live) (by change (107625394+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨195926050450,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (195926050450+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨195926050450,55037657088⟩ : Form) t%576=82 := by change (195926050450+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book45,.b45,_,member,t,rfl⟩)]
    decide

theorem child46 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (17299378+30233088*z))
    (below : TriplingAgreementBelowWith W P (17299378+30233088*z)) : Q P (17299378+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=113) (j:=159) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=67) (j:=70) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=93) (j:=93) (by decide +kernel)
  have eq : 17299378+30233088*z=107998642+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨107998642,30233088⟩) (clock:=9) (gs:=book46) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book46,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨107998642,30233088⟩) (g:=(⟨42666130,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w46,_,member,t,rfl,rfl⟩ live) (by change (107998642+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨42666130,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (42666130+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨42666130,11943936⟩ : Form) t%576=82 := by change (42666130+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book46,.b46,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107998642,30233088⟩) (g:=(⟨23999698,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w46,_,member,t,rfl,rfl⟩ live) (by change (107998642+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨23999698,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (23999698+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨23999698,6718464⟩ : Form) t%576=82 := by change (23999698+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book46,.b46,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107998642,30233088⟩) (g:=(⟨294908291218,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w46,_,member,t,rfl,rfl⟩ live) (by change (107998642+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨294908291218,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (294908291218+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨294908291218,82556485632⟩ : Form) t%576=82 := by change (294908291218+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book46,.b46,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107998642,30233088⟩) (g:=(⟨36863536402,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w46,_,member,t,rfl,rfl⟩ live) (by change (107998642+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36863536402,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36863536402+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨36863536402,10319560704⟩ : Form) t%576=82 := by change (36863536402+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book46,.b46,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107998642,30233088⟩) (g:=(⟨349520937778,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w46,_,member,t,rfl,rfl⟩ live) (by change (107998642+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨349520937778,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (349520937778+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (349520937778+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (349520937778+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨349520937778,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨107998642,30233088⟩) (g:=(⟨884724874642,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w46,_,member,t,rfl,rfl⟩ live) (by change (107998642+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨884724874642,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (884724874642+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨884724874642,247669456896⟩ : Form) t%576=82 := by change (884724874642+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book46,.b46,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107998642,30233088⟩) (g:=(⟨1572844221586,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w46,_,member,t,rfl,rfl⟩ live) (by change (107998642+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1572844221586,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1572844221586+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1572844221586,440301256704⟩ : Form) t%576=82 := by change (1572844221586+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book46,.b46,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨107998642,30233088⟩) (g:=(⟨196605527698,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w46,_,member,t,rfl,rfl⟩ live) (by change (107998642+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨196605527698,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (196605527698+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨196605527698,55037657088⟩ : Form) t%576=82 := by change (196605527698+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book46,.b46,_,member,t,rfl⟩)]
    decide

theorem child47 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (17672626+30233088*z))
    (below : TriplingAgreementBelowWith W P (17672626+30233088*z)) : Q P (17672626+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=121) (j:=64) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=67) (j:=151) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=147) (j:=147) (by decide +kernel)
  have eq : 17672626+30233088*z=108371890+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨108371890,30233088⟩) (clock:=9) (gs:=book47) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book47,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨108371890,30233088⟩) (g:=(⟨42813586,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w47,_,member,t,rfl,rfl⟩ live) (by change (108371890+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨42813586,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (42813586+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨42813586,11943936⟩ : Form) t%576=82 := by change (42813586+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book47,.b47,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108371890,30233088⟩) (g:=(⟨24082642,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w47,_,member,t,rfl,rfl⟩ live) (by change (108371890+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨24082642,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (24082642+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨24082642,6718464⟩ : Form) t%576=82 := by change (24082642+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book47,.b47,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108371890,30233088⟩) (g:=(⟨295927507090,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w47,_,member,t,rfl,rfl⟩ live) (by change (108371890+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨295927507090,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (295927507090+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨295927507090,82556485632⟩ : Form) t%576=82 := by change (295927507090+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book47,.b47,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108371890,30233088⟩) (g:=(⟨36990938386,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w47,_,member,t,rfl,rfl⟩ live) (by change (108371890+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36990938386,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36990938386+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨36990938386,10319560704⟩ : Form) t%576=82 := by change (36990938386+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book47,.b47,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108371890,30233088⟩) (g:=(⟨350728897330,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w47,_,member,t,rfl,rfl⟩ live) (by change (108371890+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨350728897330,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (350728897330+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (350728897330+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (350728897330+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨350728897330,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨108371890,30233088⟩) (g:=(⟨887782522258,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w47,_,member,t,rfl,rfl⟩ live) (by change (108371890+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨887782522258,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (887782522258+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨887782522258,247669456896⟩ : Form) t%576=82 := by change (887782522258+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book47,.b47,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108371890,30233088⟩) (g:=(⟨1578280039570,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w47,_,member,t,rfl,rfl⟩ live) (by change (108371890+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1578280039570,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1578280039570+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1578280039570,440301256704⟩ : Form) t%576=82 := by change (1578280039570+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book47,.b47,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨108371890,30233088⟩) (g:=(⟨197285004946,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w47,_,member,t,rfl,rfl⟩ live) (by change (108371890+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨197285004946,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (197285004946+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨197285004946,55037657088⟩ : Form) t%576=82 := by change (197285004946+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book47,.b47,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

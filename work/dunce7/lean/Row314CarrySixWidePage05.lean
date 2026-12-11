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
theorem child20 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (7594930+30233088*z))
    (below : TriplingAgreementBelowWith W P (7594930+30233088*z)) : Q P (7594930+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=88) (j:=72) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=73) (j:=214) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=77) (j:=134) (by decide +kernel)
  have eq : 7594930+30233088*z=98294194+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨98294194,30233088⟩) (clock:=9) (gs:=book20) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book20,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨98294194,30233088⟩) (g:=(⟨38832274,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w20,_,member,t,rfl,rfl⟩ live) (by change (98294194+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38832274,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38832274+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨38832274,11943936⟩ : Form) t%576=82 := by change (38832274+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book20,.b20,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98294194,30233088⟩) (g:=(⟨21843154,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w20,_,member,t,rfl,rfl⟩ live) (by change (98294194+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21843154,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21843154+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21843154,6718464⟩ : Form) t%576=82 := by change (21843154+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book20,.b20,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98294194,30233088⟩) (g:=(⟨268408678546,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w20,_,member,t,rfl,rfl⟩ live) (by change (98294194+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨268408678546,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (268408678546+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨268408678546,82556485632⟩ : Form) t%576=82 := by change (268408678546+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book20,.b20,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98294194,30233088⟩) (g:=(⟨33551084818,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w20,_,member,t,rfl,rfl⟩ live) (by change (98294194+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨33551084818,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (33551084818+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨33551084818,10319560704⟩ : Form) t%576=82 := by change (33551084818+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book20,.b20,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98294194,30233088⟩) (g:=(⟨318113989426,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w20,_,member,t,rfl,rfl⟩ live) (by change (98294194+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨318113989426,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (318113989426+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (318113989426+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (318113989426+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨318113989426,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨98294194,30233088⟩) (g:=(⟨805226036626,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w20,_,member,t,rfl,rfl⟩ live) (by change (98294194+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨805226036626,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (805226036626+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨805226036626,247669456896⟩ : Form) t%576=82 := by change (805226036626+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book20,.b20,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98294194,30233088⟩) (g:=(⟨1431512954002,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w20,_,member,t,rfl,rfl⟩ live) (by change (98294194+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1431512954002,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1431512954002+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1431512954002,440301256704⟩ : Form) t%576=82 := by change (1431512954002+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book20,.b20,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98294194,30233088⟩) (g:=(⟨178939119250,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w20,_,member,t,rfl,rfl⟩ live) (by change (98294194+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨178939119250,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (178939119250+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨178939119250,55037657088⟩ : Form) t%576=82 := by change (178939119250+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book20,.b20,_,member,t,rfl⟩)]
    decide

theorem child21 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (7968178+30233088*z))
    (below : TriplingAgreementBelowWith W P (7968178+30233088*z)) : Q P (7968178+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=50) (j:=66) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=73) (j:=176) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=104) (j:=61) (by decide +kernel)
  have eq : 7968178+30233088*z=98667442+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨98667442,30233088⟩) (clock:=9) (gs:=book21) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book21,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨98667442,30233088⟩) (g:=(⟨38979730,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w21,_,member,t,rfl,rfl⟩ live) (by change (98667442+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨38979730,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (38979730+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨38979730,11943936⟩ : Form) t%576=82 := by change (38979730+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book21,.b21,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98667442,30233088⟩) (g:=(⟨21926098,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w21,_,member,t,rfl,rfl⟩ live) (by change (98667442+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨21926098,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (21926098+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨21926098,6718464⟩ : Form) t%576=82 := by change (21926098+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book21,.b21,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98667442,30233088⟩) (g:=(⟨269427894418,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w21,_,member,t,rfl,rfl⟩ live) (by change (98667442+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨269427894418,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (269427894418+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨269427894418,82556485632⟩ : Form) t%576=82 := by change (269427894418+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book21,.b21,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98667442,30233088⟩) (g:=(⟨33678486802,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w21,_,member,t,rfl,rfl⟩ live) (by change (98667442+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨33678486802,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (33678486802+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨33678486802,10319560704⟩ : Form) t%576=82 := by change (33678486802+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book21,.b21,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98667442,30233088⟩) (g:=(⟨319321948978,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w21,_,member,t,rfl,rfl⟩ live) (by change (98667442+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨319321948978,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (319321948978+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (319321948978+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (319321948978+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨319321948978,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨98667442,30233088⟩) (g:=(⟨808283684242,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w21,_,member,t,rfl,rfl⟩ live) (by change (98667442+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨808283684242,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (808283684242+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨808283684242,247669456896⟩ : Form) t%576=82 := by change (808283684242+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book21,.b21,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98667442,30233088⟩) (g:=(⟨1436948771986,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w21,_,member,t,rfl,rfl⟩ live) (by change (98667442+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1436948771986,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1436948771986+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1436948771986,440301256704⟩ : Form) t%576=82 := by change (1436948771986+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book21,.b21,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨98667442,30233088⟩) (g:=(⟨179618596498,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w21,_,member,t,rfl,rfl⟩ live) (by change (98667442+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨179618596498,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (179618596498+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨179618596498,55037657088⟩ : Form) t%576=82 := by change (179618596498+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book21,.b21,_,member,t,rfl⟩)]
    decide

theorem child22 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (8341426+30233088*z))
    (below : TriplingAgreementBelowWith W P (8341426+30233088*z)) : Q P (8341426+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=150) (j:=139) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=92) (j:=260) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=134) (j:=142) (by decide +kernel)
  have eq : 8341426+30233088*z=99040690+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨99040690,30233088⟩) (clock:=9) (gs:=book22) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book22,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨99040690,30233088⟩) (g:=(⟨39127186,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w22,_,member,t,rfl,rfl⟩ live) (by change (99040690+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39127186,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39127186+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨39127186,11943936⟩ : Form) t%576=82 := by change (39127186+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book22,.b22,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99040690,30233088⟩) (g:=(⟨22009042,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w22,_,member,t,rfl,rfl⟩ live) (by change (99040690+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨22009042,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (22009042+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨22009042,6718464⟩ : Form) t%576=82 := by change (22009042+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book22,.b22,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99040690,30233088⟩) (g:=(⟨270447110290,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w22,_,member,t,rfl,rfl⟩ live) (by change (99040690+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨270447110290,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (270447110290+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨270447110290,82556485632⟩ : Form) t%576=82 := by change (270447110290+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book22,.b22,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99040690,30233088⟩) (g:=(⟨33805888786,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w22,_,member,t,rfl,rfl⟩ live) (by change (99040690+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨33805888786,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (33805888786+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨33805888786,10319560704⟩ : Form) t%576=82 := by change (33805888786+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book22,.b22,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99040690,30233088⟩) (g:=(⟨320529908530,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w22,_,member,t,rfl,rfl⟩ live) (by change (99040690+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨320529908530,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (320529908530+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (320529908530+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (320529908530+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨320529908530,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨99040690,30233088⟩) (g:=(⟨811341331858,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w22,_,member,t,rfl,rfl⟩ live) (by change (99040690+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨811341331858,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (811341331858+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨811341331858,247669456896⟩ : Form) t%576=82 := by change (811341331858+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book22,.b22,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99040690,30233088⟩) (g:=(⟨1442384589970,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w22,_,member,t,rfl,rfl⟩ live) (by change (99040690+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1442384589970,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1442384589970+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1442384589970,440301256704⟩ : Form) t%576=82 := by change (1442384589970+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book22,.b22,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99040690,30233088⟩) (g:=(⟨180298073746,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w22,_,member,t,rfl,rfl⟩ live) (by change (99040690+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨180298073746,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (180298073746+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨180298073746,55037657088⟩ : Form) t%576=82 := by change (180298073746+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book22,.b22,_,member,t,rfl⟩)]
    decide

theorem child23 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (8714674+30233088*z))
    (below : TriplingAgreementBelowWith W P (8714674+30233088*z)) : Q P (8714674+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=147) (j:=66) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=81) (j:=81) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=85) (j:=104) (by decide +kernel)
  have eq : 8714674+30233088*z=99413938+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨99413938,30233088⟩) (clock:=9) (gs:=book23) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book23,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨99413938,30233088⟩) (g:=(⟨39274642,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w23,_,member,t,rfl,rfl⟩ live) (by change (99413938+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39274642,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39274642+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨39274642,11943936⟩ : Form) t%576=82 := by change (39274642+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book23,.b23,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99413938,30233088⟩) (g:=(⟨22091986,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w23,_,member,t,rfl,rfl⟩ live) (by change (99413938+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨22091986,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (22091986+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨22091986,6718464⟩ : Form) t%576=82 := by change (22091986+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book23,.b23,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99413938,30233088⟩) (g:=(⟨271466326162,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w23,_,member,t,rfl,rfl⟩ live) (by change (99413938+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨271466326162,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (271466326162+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨271466326162,82556485632⟩ : Form) t%576=82 := by change (271466326162+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book23,.b23,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99413938,30233088⟩) (g:=(⟨33933290770,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w23,_,member,t,rfl,rfl⟩ live) (by change (99413938+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨33933290770,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (33933290770+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨33933290770,10319560704⟩ : Form) t%576=82 := by change (33933290770+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book23,.b23,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99413938,30233088⟩) (g:=(⟨321737868082,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w23,_,member,t,rfl,rfl⟩ live) (by change (99413938+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨321737868082,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (321737868082+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (321737868082+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (321737868082+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨321737868082,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨99413938,30233088⟩) (g:=(⟨814398979474,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w23,_,member,t,rfl,rfl⟩ live) (by change (99413938+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨814398979474,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (814398979474+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨814398979474,247669456896⟩ : Form) t%576=82 := by change (814398979474+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book23,.b23,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99413938,30233088⟩) (g:=(⟨1447820407954,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w23,_,member,t,rfl,rfl⟩ live) (by change (99413938+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1447820407954,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1447820407954+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1447820407954,440301256704⟩ : Form) t%576=82 := by change (1447820407954+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book23,.b23,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99413938,30233088⟩) (g:=(⟨180977550994,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w23,_,member,t,rfl,rfl⟩ live) (by change (99413938+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨180977550994,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (180977550994+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨180977550994,55037657088⟩ : Form) t%576=82 := by change (180977550994+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book23,.b23,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

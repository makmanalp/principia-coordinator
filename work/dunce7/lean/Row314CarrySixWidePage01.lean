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
theorem child4 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (1622962+30233088*z))
    (below : TriplingAgreementBelowWith W P (1622962+30233088*z)) : Q P (1622962+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=78) (j:=116) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=87) (j:=68) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=99) (j:=145) (by decide +kernel)
  have eq : 1622962+30233088*z=92322226+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨92322226,30233088⟩) (clock:=9) (gs:=book4) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book4,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨92322226,30233088⟩) (g:=(⟨36472978,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w4,_,member,t,rfl,rfl⟩ live) (by change (92322226+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36472978,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36472978+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨36472978,11943936⟩ : Form) t%576=82 := by change (36472978+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book4,.b4,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92322226,30233088⟩) (g:=(⟨20516050,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w4,_,member,t,rfl,rfl⟩ live) (by change (92322226+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨20516050,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (20516050+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨20516050,6718464⟩ : Form) t%576=82 := by change (20516050+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book4,.b4,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92322226,30233088⟩) (g:=(⟨252101224594,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w4,_,member,t,rfl,rfl⟩ live) (by change (92322226+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨252101224594,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (252101224594+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨252101224594,82556485632⟩ : Form) t%576=82 := by change (252101224594+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book4,.b4,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92322226,30233088⟩) (g:=(⟨31512653074,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w4,_,member,t,rfl,rfl⟩ live) (by change (92322226+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨31512653074,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (31512653074+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨31512653074,10319560704⟩ : Form) t%576=82 := by change (31512653074+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book4,.b4,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92322226,30233088⟩) (g:=(⟨298786636594,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w4,_,member,t,rfl,rfl⟩ live) (by change (92322226+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨298786636594,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (298786636594+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (298786636594+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (298786636594+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨298786636594,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨92322226,30233088⟩) (g:=(⟨756303674770,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w4,_,member,t,rfl,rfl⟩ live) (by change (92322226+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨756303674770,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (756303674770+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨756303674770,247669456896⟩ : Form) t%576=82 := by change (756303674770+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book4,.b4,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92322226,30233088⟩) (g:=(⟨1344539866258,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w4,_,member,t,rfl,rfl⟩ live) (by change (92322226+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1344539866258,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1344539866258+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1344539866258,440301256704⟩ : Form) t%576=82 := by change (1344539866258+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book4,.b4,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92322226,30233088⟩) (g:=(⟨168067483282,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w4,_,member,t,rfl,rfl⟩ live) (by change (92322226+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨168067483282,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (168067483282+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨168067483282,55037657088⟩ : Form) t%576=82 := by change (168067483282+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book4,.b4,_,member,t,rfl⟩)]
    decide

theorem child5 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (1996210+30233088*z))
    (below : TriplingAgreementBelowWith W P (1996210+30233088*z)) : Q P (1996210+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=102) (j:=94) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=144) (j:=217) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=107) (j:=107) (by decide +kernel)
  have eq : 1996210+30233088*z=92695474+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨92695474,30233088⟩) (clock:=9) (gs:=book5) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book5,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨92695474,30233088⟩) (g:=(⟨36620434,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w5,_,member,t,rfl,rfl⟩ live) (by change (92695474+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36620434,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36620434+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨36620434,11943936⟩ : Form) t%576=82 := by change (36620434+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book5,.b5,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92695474,30233088⟩) (g:=(⟨20598994,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w5,_,member,t,rfl,rfl⟩ live) (by change (92695474+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨20598994,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (20598994+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨20598994,6718464⟩ : Form) t%576=82 := by change (20598994+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book5,.b5,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92695474,30233088⟩) (g:=(⟨253120440466,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w5,_,member,t,rfl,rfl⟩ live) (by change (92695474+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨253120440466,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (253120440466+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨253120440466,82556485632⟩ : Form) t%576=82 := by change (253120440466+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book5,.b5,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92695474,30233088⟩) (g:=(⟨31640055058,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w5,_,member,t,rfl,rfl⟩ live) (by change (92695474+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨31640055058,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (31640055058+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨31640055058,10319560704⟩ : Form) t%576=82 := by change (31640055058+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book5,.b5,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92695474,30233088⟩) (g:=(⟨299994596146,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w5,_,member,t,rfl,rfl⟩ live) (by change (92695474+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨299994596146,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (299994596146+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (299994596146+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (299994596146+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨299994596146,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨92695474,30233088⟩) (g:=(⟨759361322386,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w5,_,member,t,rfl,rfl⟩ live) (by change (92695474+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨759361322386,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (759361322386+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨759361322386,247669456896⟩ : Form) t%576=82 := by change (759361322386+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book5,.b5,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92695474,30233088⟩) (g:=(⟨1349975684242,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w5,_,member,t,rfl,rfl⟩ live) (by change (92695474+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1349975684242,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1349975684242+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1349975684242,440301256704⟩ : Form) t%576=82 := by change (1349975684242+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book5,.b5,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨92695474,30233088⟩) (g:=(⟨168746960530,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w5,_,member,t,rfl,rfl⟩ live) (by change (92695474+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨168746960530,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (168746960530+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨168746960530,55037657088⟩ : Form) t%576=82 := by change (168746960530+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book5,.b5,_,member,t,rfl⟩)]
    decide

theorem child6 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (2369458+30233088*z))
    (below : TriplingAgreementBelowWith W P (2369458+30233088*z)) : Q P (2369458+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=107) (j:=126) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=98) (j:=144) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=126) (j:=126) (by decide +kernel)
  have eq : 2369458+30233088*z=93068722+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨93068722,30233088⟩) (clock:=9) (gs:=book6) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book6,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨93068722,30233088⟩) (g:=(⟨36767890,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w6,_,member,t,rfl,rfl⟩ live) (by change (93068722+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36767890,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36767890+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨36767890,11943936⟩ : Form) t%576=82 := by change (36767890+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book6,.b6,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93068722,30233088⟩) (g:=(⟨20681938,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w6,_,member,t,rfl,rfl⟩ live) (by change (93068722+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨20681938,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (20681938+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨20681938,6718464⟩ : Form) t%576=82 := by change (20681938+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book6,.b6,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93068722,30233088⟩) (g:=(⟨254139656338,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w6,_,member,t,rfl,rfl⟩ live) (by change (93068722+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨254139656338,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (254139656338+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨254139656338,82556485632⟩ : Form) t%576=82 := by change (254139656338+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book6,.b6,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93068722,30233088⟩) (g:=(⟨31767457042,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w6,_,member,t,rfl,rfl⟩ live) (by change (93068722+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨31767457042,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (31767457042+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨31767457042,10319560704⟩ : Form) t%576=82 := by change (31767457042+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book6,.b6,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93068722,30233088⟩) (g:=(⟨301202555698,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w6,_,member,t,rfl,rfl⟩ live) (by change (93068722+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨301202555698,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (301202555698+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (301202555698+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (301202555698+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨301202555698,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨93068722,30233088⟩) (g:=(⟨762418970002,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w6,_,member,t,rfl,rfl⟩ live) (by change (93068722+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨762418970002,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (762418970002+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨762418970002,247669456896⟩ : Form) t%576=82 := by change (762418970002+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book6,.b6,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93068722,30233088⟩) (g:=(⟨1355411502226,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w6,_,member,t,rfl,rfl⟩ live) (by change (93068722+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1355411502226,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1355411502226+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1355411502226,440301256704⟩ : Form) t%576=82 := by change (1355411502226+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book6,.b6,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93068722,30233088⟩) (g:=(⟨169426437778,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w6,_,member,t,rfl,rfl⟩ live) (by change (93068722+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨169426437778,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (169426437778+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨169426437778,55037657088⟩ : Form) t%576=82 := by change (169426437778+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book6,.b6,_,member,t,rfl⟩)]
    decide

theorem child7 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (2742706+30233088*z))
    (below : TriplingAgreementBelowWith W P (2742706+30233088*z)) : Q P (2742706+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=74) (j:=112) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=152) (j:=160) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=191) (j:=126) (by decide +kernel)
  have eq : 2742706+30233088*z=93441970+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨93441970,30233088⟩) (clock:=9) (gs:=book7) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book7,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨93441970,30233088⟩) (g:=(⟨36915346,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w7,_,member,t,rfl,rfl⟩ live) (by change (93441970+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨36915346,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (36915346+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨36915346,11943936⟩ : Form) t%576=82 := by change (36915346+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book7,.b7,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93441970,30233088⟩) (g:=(⟨20764882,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w7,_,member,t,rfl,rfl⟩ live) (by change (93441970+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨20764882,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (20764882+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨20764882,6718464⟩ : Form) t%576=82 := by change (20764882+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book7,.b7,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93441970,30233088⟩) (g:=(⟨255158872210,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w7,_,member,t,rfl,rfl⟩ live) (by change (93441970+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨255158872210,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (255158872210+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨255158872210,82556485632⟩ : Form) t%576=82 := by change (255158872210+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book7,.b7,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93441970,30233088⟩) (g:=(⟨31894859026,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w7,_,member,t,rfl,rfl⟩ live) (by change (93441970+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨31894859026,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (31894859026+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨31894859026,10319560704⟩ : Form) t%576=82 := by change (31894859026+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book7,.b7,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93441970,30233088⟩) (g:=(⟨302410515250,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w7,_,member,t,rfl,rfl⟩ live) (by change (93441970+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨302410515250,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (302410515250+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (302410515250+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (302410515250+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨302410515250,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨93441970,30233088⟩) (g:=(⟨765476617618,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w7,_,member,t,rfl,rfl⟩ live) (by change (93441970+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨765476617618,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (765476617618+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨765476617618,247669456896⟩ : Form) t%576=82 := by change (765476617618+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book7,.b7,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93441970,30233088⟩) (g:=(⟨1360847320210,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w7,_,member,t,rfl,rfl⟩ live) (by change (93441970+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1360847320210,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1360847320210+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1360847320210,440301256704⟩ : Form) t%576=82 := by change (1360847320210+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book7,.b7,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨93441970,30233088⟩) (g:=(⟨170105915026,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w7,_,member,t,rfl,rfl⟩ live) (by change (93441970+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨170105915026,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (170105915026+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨170105915026,55037657088⟩ : Form) t%576=82 := by change (170105915026+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book7,.b7,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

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
theorem child24 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (9087922+30233088*z))
    (below : TriplingAgreementBelowWith W P (9087922+30233088*z)) : Q P (9087922+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=101) (j:=147) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=100) (j:=92) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=104) (j:=161) (by decide +kernel)
  have eq : 9087922+30233088*z=99787186+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨99787186,30233088⟩) (clock:=9) (gs:=book24) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book24,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨99787186,30233088⟩) (g:=(⟨39422098,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w24,_,member,t,rfl,rfl⟩ live) (by change (99787186+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39422098,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39422098+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨39422098,11943936⟩ : Form) t%576=82 := by change (39422098+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book24,.b24,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99787186,30233088⟩) (g:=(⟨22174930,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w24,_,member,t,rfl,rfl⟩ live) (by change (99787186+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨22174930,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (22174930+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨22174930,6718464⟩ : Form) t%576=82 := by change (22174930+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book24,.b24,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99787186,30233088⟩) (g:=(⟨272485542034,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w24,_,member,t,rfl,rfl⟩ live) (by change (99787186+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨272485542034,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (272485542034+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨272485542034,82556485632⟩ : Form) t%576=82 := by change (272485542034+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book24,.b24,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99787186,30233088⟩) (g:=(⟨34060692754,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w24,_,member,t,rfl,rfl⟩ live) (by change (99787186+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨34060692754,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (34060692754+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨34060692754,10319560704⟩ : Form) t%576=82 := by change (34060692754+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book24,.b24,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99787186,30233088⟩) (g:=(⟨322945827634,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w24,_,member,t,rfl,rfl⟩ live) (by change (99787186+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨322945827634,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (322945827634+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (322945827634+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (322945827634+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨322945827634,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨99787186,30233088⟩) (g:=(⟨817456627090,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w24,_,member,t,rfl,rfl⟩ live) (by change (99787186+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨817456627090,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (817456627090+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨817456627090,247669456896⟩ : Form) t%576=82 := by change (817456627090+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book24,.b24,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99787186,30233088⟩) (g:=(⟨1453256225938,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w24,_,member,t,rfl,rfl⟩ live) (by change (99787186+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1453256225938,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1453256225938+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1453256225938,440301256704⟩ : Form) t%576=82 := by change (1453256225938+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book24,.b24,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨99787186,30233088⟩) (g:=(⟨181657028242,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w24,_,member,t,rfl,rfl⟩ live) (by change (99787186+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨181657028242,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (181657028242+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨181657028242,55037657088⟩ : Form) t%576=82 := by change (181657028242+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book24,.b24,_,member,t,rfl⟩)]
    decide

theorem child25 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (9461170+30233088*z))
    (below : TriplingAgreementBelowWith W P (9461170+30233088*z)) : Q P (9461170+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=71) (j:=117) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=119) (j:=100) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=69) (j:=202) (by decide +kernel)
  have eq : 9461170+30233088*z=100160434+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨100160434,30233088⟩) (clock:=9) (gs:=book25) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book25,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · apply buy (f:=⟨100160434,30233088⟩) (g:=(⟨3073458129202,927712935936⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w25,_,member,t,rfl,rfl⟩ live) (by change (100160434+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨3073458129202,927712935936⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,Row314JointInterior.b13824_12978[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (3073458129202+927712935936*t)%309237645312=908794612018%309237645312
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (3073458129202+927712935936*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (3073458129202+927712935936*t)%2304=2098; omega) (low_at (f:=(⟨3073458129202,927712935936⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨100160434,30233088⟩) (g:=(⟨82983369609010,25048249270272⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w25,_,member,t,rfl,rfl⟩ live) (by change (100160434+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨82983369609010,25048249270272⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,Row314JointInterior.b13824_12978[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (82983369609010+25048249270272*t)%8349416423424=24537454645042%8349416423424
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (82983369609010+25048249270272*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (82983369609010+25048249270272*t)%2304=2098; omega) (low_at (f:=(⟨82983369609010,25048249270272⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le

theorem child26 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (9834418+30233088*z))
    (below : TriplingAgreementBelowWith W P (9834418+30233088*z)) : Q P (9834418+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=136) (j:=128) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=81) (j:=138) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=104) (j:=150) (by decide +kernel)
  have eq : 9834418+30233088*z=100533682+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨100533682,30233088⟩) (clock:=9) (gs:=book26) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book26,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · apply buy (f:=⟨100533682,30233088⟩) (g:=(⟨1028303792434,309237645312⟩ : Form)) (amount:=1) (shield.move _ _ ⟨_,_,.w26,_,member,t,rfl,rfl⟩ live) (by change (100533682+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314JointInterior.Donors (value (⟨1028303792434,309237645312⟩ : Form) t) := by
      refine ⟨Row314JointInterior.b41472_13490,.b41472_13490Path,Row314JointInterior.b41472_13490[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1028303792434+309237645312*t)%309237645312=719066147122%309237645312
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (1028303792434+309237645312*t)%576≠82; omega)]
    exact (Row314StratifiedPrice.of_A G (by change (1028303792434+309237645312*t)%2304=2098; omega) (low_at (f:=(⟨1028303792434,309237645312⟩ : Form)) (by decide +kernel) t) (shield.inside _ hit)).le
  · apply buy (f:=⟨100533682,30233088⟩) (g:=(⟨823571922322,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w26,_,member,t,rfl,rfl⟩ live) (by change (100533682+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨823571922322,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (823571922322+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨823571922322,247669456896⟩ : Form) t%576=82 := by change (823571922322+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book26,.b26,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨100533682,30233088⟩) (g:=(⟨1464127861906,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w26,_,member,t,rfl,rfl⟩ live) (by change (100533682+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1464127861906,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1464127861906+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1464127861906,440301256704⟩ : Form) t%576=82 := by change (1464127861906+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book26,.b26,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨100533682,30233088⟩) (g:=(⟨183015982738,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w26,_,member,t,rfl,rfl⟩ live) (by change (100533682+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨183015982738,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (183015982738+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨183015982738,55037657088⟩ : Form) t%576=82 := by change (183015982738+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book26,.b26,_,member,t,rfl⟩)]
    decide

theorem child27 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (10207666+30233088*z))
    (below : TriplingAgreementBelowWith W P (10207666+30233088*z)) : Q P (10207666+30233088*z) := by
  by_cases h0 : z=0
  · subst z; exact meet inv (i:=60) (j:=163) (by decide +kernel)
  by_cases h1 : z=1
  · subst z; exact meet inv (i:=76) (j:=111) (by decide +kernel)
  by_cases h2 : z=2
  · subst z; exact meet inv (i:=69) (j:=104) (by decide +kernel)
  have eq : 10207666+30233088*z=100906930+30233088*(z-3) := by omega
  rw [eq] at live below ⊢
  generalize z-3=t at live below ⊢
  apply replay inv (f:=⟨100906930,30233088⟩) (clock:=9) (gs:=book27) (by decide +kernel) t
  intro g hg
  have member := hg
  simp only [book27,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply buy (f:=⟨100906930,30233088⟩) (g:=(⟨39864466,11943936⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w27,_,member,t,rfl,rfl⟩ live) (by change (100906930+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨39864466,11943936⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (39864466+11943936*t)%147456=198802%147456
      omega
    have one : value (⟨39864466,11943936⟩ : Form) t%576=82 := by change (39864466+11943936*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book27,.b27,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨100906930,30233088⟩) (g:=(⟨22423762,6718464⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w27,_,member,t,rfl,rfl⟩ live) (by change (100906930+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨22423762,6718464⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (22423762+6718464*t)%82944=111826%82944
      omega
    have one : value (⟨22423762,6718464⟩ : Form) t%576=82 := by change (22423762+6718464*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book27,.b27,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨100906930,30233088⟩) (g:=(⟨275543189650,82556485632⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w27,_,member,t,rfl,rfl⟩ live) (by change (100906930+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨275543189650,82556485632⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (275543189650+82556485632*t)%1019215872=1374120082%1019215872
      omega
    have one : value (⟨275543189650,82556485632⟩ : Form) t%576=82 := by change (275543189650+82556485632*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book27,.b27,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨100906930,30233088⟩) (g:=(⟨34442898706,10319560704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w27,_,member,t,rfl,rfl⟩ live) (by change (100906930+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨34442898706,10319560704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (34442898706+10319560704*t)%127401984=171765010%127401984
      omega
    have one : value (⟨34442898706,10319560704⟩ : Form) t%576=82 := by change (34442898706+10319560704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book27,.b27,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨100906930,30233088⟩) (g:=(⟨326569706290,97844723712⟩ : Form)) (amount:=36893488147419103232) (shield.move _ _ ⟨_,_,.w27,_,member,t,rfl,rfl⟩ live) (by change (100906930+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨326569706290,97844723712⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (326569706290+97844723712*t)%1207959552=1628586802%1207959552
      omega
    rw [Row314FlexiblePrice.at_not_one G (by change (326569706290+97844723712*t)%576≠82; omega)]
    exact Row314StratifiedPrice.of_foot G (by change (326569706290+97844723712*t)%2304=2098; omega) (low_at (f:=(⟨326569706290,97844723712⟩ : Form)) (by decide +kernel) t) hit
  · apply buy (f:=⟨100906930,30233088⟩) (g:=(⟨826629569938,247669456896⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w27,_,member,t,rfl,rfl⟩ live) (by change (100906930+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨826629569938,247669456896⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (826629569938+247669456896*t)%3057647616=4122361234%3057647616
      omega
    have one : value (⟨826629569938,247669456896⟩ : Form) t%576=82 := by change (826629569938+247669456896*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book27,.b27,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨100906930,30233088⟩) (g:=(⟨1469563679890,440301256704⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w27,_,member,t,rfl,rfl⟩ live) (by change (100906930+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨1469563679890,440301256704⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1469563679890+440301256704*t)%5435817984=7328642194%5435817984
      omega
    have one : value (⟨1469563679890,440301256704⟩ : Form) t%576=82 := by change (1469563679890+440301256704*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book27,.b27,_,member,t,rfl⟩)]
    decide
  · apply buy (f:=⟨100906930,30233088⟩) (g:=(⟨183695459986,55037657088⟩ : Form)) (amount:=1073741824) (shield.move _ _ ⟨_,_,.w27,_,member,t,rfl,rfl⟩ live) (by change (100906930+30233088*t)%4608=946; omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ live below
    have hit : Row314FootRank.Foot (value (⟨183695459986,55037657088⟩ : Form) t) := by
      refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (183695459986+55037657088*t)%679477248=916080274%679477248
      omega
    have one : value (⟨183695459986,55037657088⟩ : Form) t%576=82 := by change (183695459986+55037657088*t)%576=82; omega
    rw [Row314FlexiblePrice.at_low G one (shield.one _ ⟨one,hit,book27,.b27,_,member,t,rfl⟩)]
    decide

end CollatzConjecture.Row314CarrySixWide

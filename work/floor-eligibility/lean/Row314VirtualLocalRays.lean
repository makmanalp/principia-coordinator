import Collatz.Community.Ledger.Row314VirtualLocalCore

namespace CollatzConjecture.Row314VirtualLocalRays
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314JointCheap
open Row314StratifiedPrice (weight price)
open private Legal replay from Collatz.Community.Ledger.Row314FootCore
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option exponentiation.threshold 2048
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000


inductive Used : List Gate → ℕ → ℕ → Prop where
  | u23748 : Used book729_212 18236 16384
  | u70404 : Used book729_131 21877 16384
  | u74724 : Used book729_218 22214 16384
  | u96324 : Used book729_653 23899 16384
  | u98916 : Used book729_653 3011 2048
  | u101508 : Used book729_131 3037 2048
  | u109284 : Used book729_185 24911 16384

def Donors (p : ℕ) : Prop := ∃ gs a d, Used gs a d ∧ ∃ g∈gs, ∃ t, p=value g.form (a+d*t)
theorem donors_are_extraCheap {p : ℕ} (hit : Donors p) : ExtraCheap p := by
  obtain ⟨gs,a,d,used,g,mem,t,rfl⟩ := hit
  have known : Known gs := by cases used <;> constructor
  exact Row314JointCheap.hits known mem _

theorem ray209952_23748 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Donors b → A b) (z : ℕ) (grow : 15270994838 ≤ price A X G (54717490+483729408*z)) (live : Live (54717490+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (54717490+483729408*z)) : Q P (54717490+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=91) (j:=167) (by decide +kernel)
  | succ t =>
    have eqn : 54717490+483729408*(t+1)=538446898+483729408*t := by omega
    rw [eqn] at grow live below ⊢
    apply replay inv (f:=⟨538446898,483729408⟩) (clock:=13) (gs:=[⟨⟨7657911442,6879707136⟩,20,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    change Q P (7657911442+6879707136*t)
    apply buy inv below (by omega) (by omega)
    · refine ⟨⟨542098,419904⟩,6,book729_212,18236+16384*t,Known.of729_212,by decide +kernel,?_,?_,?_⟩
      · have safe := safe_at (f:=(⟨7657911442,6879707136⟩ : Form)) (by decide +kernel) t
        exact ThreeRow224Price.live_of_cheap safe.1 (Or.inr (by change (7657911442+6879707136*t)%288=82; omega))
      · change 7657911442+6879707136*t=542098+419904*(18236+16384*t)
        omega
      · intro u mem
        exact cheap _ ⟨book729_212,18236,16384,.u23748,u,mem,t,rfl⟩
    · rw [weight,ThreeRow314Price.at_open314 live (by omega)]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ grow)
      change 1073741824*(7657911442+6879707136*t)<15270994838*(538446898+483729408*t)
      omega


theorem ray209952_70404 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Donors b → A b) (z : ℕ) (grow : 15270994837 ≤ price A X G (162212914+483729408*z)) (live : Live (162212914+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (162212914+483729408*z)) : Q P (162212914+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=110) (j:=194) (by decide +kernel)
  | succ t =>
    have eqn : 162212914+483729408*(t+1)=645942322+483729408*t := by omega
    rw [eqn] at grow live below ⊢
    apply replay inv (f:=⟨645942322,483729408⟩) (clock:=13) (gs:=[⟨⟨9186735250,6879707136⟩,20,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    change Q P (9186735250+6879707136*t)
    apply buy inv below (by omega) (by omega)
    · refine ⟨⟨495442,419904⟩,6,book729_131,21877+16384*t,Known.of729_131,by decide +kernel,?_,?_,?_⟩
      · have safe := safe_at (f:=(⟨9186735250,6879707136⟩ : Form)) (by decide +kernel) t
        exact ThreeRow224Price.live_of_cheap safe.1 (Or.inr (by change (9186735250+6879707136*t)%288=82; omega))
      · change 9186735250+6879707136*t=495442+419904*(21877+16384*t)
        omega
      · intro u mem
        exact cheap _ ⟨book729_131,21877,16384,.u70404,u,mem,t,rfl⟩
    · rw [weight,ThreeRow314Price.at_open314 live (by omega)]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ grow)
      change 1073741824*(9186735250+6879707136*t)<15270994837*(645942322+483729408*t)
      omega


theorem ray209952_74724 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Donors b → A b) (z : ℕ) (grow : 15270994837 ≤ price A X G (172166194+483729408*z)) (live : Live (172166194+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (172166194+483729408*z)) : Q P (172166194+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=99) (j:=99) (by decide +kernel)
  | succ t =>
    have eqn : 172166194+483729408*(t+1)=655895602+483729408*t := by omega
    rw [eqn] at grow live below ⊢
    apply replay inv (f:=⟨655895602,483729408⟩) (clock:=13) (gs:=[⟨⟨9328293010,6879707136⟩,20,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    change Q P (9328293010+6879707136*t)
    apply buy inv below (by omega) (by omega)
    · refine ⟨⟨545554,419904⟩,6,book729_218,22214+16384*t,Known.of729_218,by decide +kernel,?_,?_,?_⟩
      · have safe := safe_at (f:=(⟨9328293010,6879707136⟩ : Form)) (by decide +kernel) t
        exact ThreeRow224Price.live_of_cheap safe.1 (Or.inr (by change (9328293010+6879707136*t)%288=82; omega))
      · change 9328293010+6879707136*t=545554+419904*(22214+16384*t)
        omega
      · intro u mem
        exact cheap _ ⟨book729_218,22214,16384,.u74724,u,mem,t,rfl⟩
    · rw [weight,ThreeRow314Price.at_open314 live (by omega)]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ grow)
      change 1073741824*(9328293010+6879707136*t)<15270994837*(655895602+483729408*t)
      omega


theorem ray209952_96324 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Donors b → A b) (z : ℕ) (grow : 15270994836 ≤ price A X G (221932594+483729408*z)) (live : Live (221932594+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (221932594+483729408*z)) : Q P (221932594+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=142) (j:=242) (by decide +kernel)
  | succ t =>
    have eqn : 221932594+483729408*(t+1)=705662002+483729408*t := by omega
    rw [eqn] at grow live below ⊢
    apply replay inv (f:=⟨705662002,483729408⟩) (clock:=13) (gs:=[⟨⟨10036081810,6879707136⟩,20,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    change Q P (10036081810+6879707136*t)
    apply buy inv below (by omega) (by omega)
    · refine ⟨⟨796114,419904⟩,6,book729_653,23899+16384*t,Known.of729_653,by decide +kernel,?_,?_,?_⟩
      · have safe := safe_at (f:=(⟨10036081810,6879707136⟩ : Form)) (by decide +kernel) t
        exact ThreeRow224Price.live_of_cheap safe.1 (Or.inr (by change (10036081810+6879707136*t)%288=82; omega))
      · change 10036081810+6879707136*t=796114+419904*(23899+16384*t)
        omega
      · intro u mem
        exact cheap _ ⟨book729_653,23899,16384,.u96324,u,mem,t,rfl⟩
    · rw [weight,ThreeRow314Price.at_open314 live (by omega)]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ grow)
      change 1073741824*(10036081810+6879707136*t)<15270994836*(705662002+483729408*t)
      omega


theorem ray209952_98916 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Donors b → A b) (z : ℕ) (grow : 1908874355 ≤ price A X G (227904562+483729408*z)) (live : Live (227904562+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (227904562+483729408*z)) : Q P (227904562+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=112) (j:=280) (by decide +kernel)
  | succ t =>
    have eqn : 227904562+483729408*(t+1)=711633970+483729408*t := by omega
    rw [eqn] at grow live below ⊢
    apply replay inv (f:=⟨711633970,483729408⟩) (clock:=13) (gs:=[⟨⟨1265127058,859963392⟩,17,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    change Q P (1265127058+859963392*t)
    apply buy inv below (by omega) (by omega)
    · refine ⟨⟨796114,419904⟩,6,book729_653,3011+2048*t,Known.of729_653,by decide +kernel,?_,?_,?_⟩
      · have safe := safe_at (f:=(⟨1265127058,859963392⟩ : Form)) (by decide +kernel) t
        exact ThreeRow224Price.live_of_cheap safe.1 (Or.inr (by change (1265127058+859963392*t)%288=82; omega))
      · change 1265127058+859963392*t=796114+419904*(3011+2048*t)
        omega
      · intro u mem
        exact cheap _ ⟨book729_653,3011,2048,.u98916,u,mem,t,rfl⟩
    · rw [weight,ThreeRow314Price.at_open314 live (by omega)]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ grow)
      change 1073741824*(1265127058+859963392*t)<1908874355*(711633970+483729408*t)
      omega


theorem ray209952_101508 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Donors b → A b) (z : ℕ) (grow : 1908874355 ≤ price A X G (233876530+483729408*z)) (live : Live (233876530+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (233876530+483729408*z)) : Q P (233876530+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=120) (j:=134) (by decide +kernel)
  | succ t =>
    have eqn : 233876530+483729408*(t+1)=717605938+483729408*t := by omega
    rw [eqn] at grow live below ⊢
    apply replay inv (f:=⟨717605938,483729408⟩) (clock:=13) (gs:=[⟨⟨1275743890,859963392⟩,17,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    change Q P (1275743890+859963392*t)
    apply buy inv below (by omega) (by omega)
    · refine ⟨⟨495442,419904⟩,6,book729_131,3037+2048*t,Known.of729_131,by decide +kernel,?_,?_,?_⟩
      · have safe := safe_at (f:=(⟨1275743890,859963392⟩ : Form)) (by decide +kernel) t
        exact ThreeRow224Price.live_of_cheap safe.1 (Or.inr (by change (1275743890+859963392*t)%288=82; omega))
      · change 1275743890+859963392*t=495442+419904*(3037+2048*t)
        omega
      · intro u mem
        exact cheap _ ⟨book729_131,3037,2048,.u101508,u,mem,t,rfl⟩
    · rw [weight,ThreeRow314Price.at_open314 live (by omega)]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ grow)
      change 1073741824*(1275743890+859963392*t)<1908874355*(717605938+483729408*t)
      omega


theorem ray209952_109284 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Donors b → A b) (z : ℕ) (grow : 15270994836 ≤ price A X G (251792434+483729408*z)) (live : Live (251792434+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (251792434+483729408*z)) : Q P (251792434+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=166) (j:=166) (by decide +kernel)
  | succ t =>
    have eqn : 251792434+483729408*(t+1)=735521842+483729408*t := by omega
    rw [eqn] at grow live below ⊢
    apply replay inv (f:=⟨735521842,483729408⟩) (clock:=13) (gs:=[⟨⟨10460755090,6879707136⟩,20,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    change Q P (10460755090+6879707136*t)
    apply buy inv below (by omega) (by omega)
    · refine ⟨⟨526546,419904⟩,6,book729_185,24911+16384*t,Known.of729_185,by decide +kernel,?_,?_,?_⟩
      · have safe := safe_at (f:=(⟨10460755090,6879707136⟩ : Form)) (by decide +kernel) t
        exact ThreeRow224Price.live_of_cheap safe.1 (Or.inr (by change (10460755090+6879707136*t)%288=82; omega))
      · change 10460755090+6879707136*t=526546+419904*(24911+16384*t)
        omega
      · intro u mem
        exact cheap _ ⟨book729_185,24911,16384,.u109284,u,mem,t,rfl⟩
    · rw [weight,ThreeRow314Price.at_open314 live (by omega)]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ grow)
      change 1073741824*(10460755090+6879707136*t)<15270994836*(735521842+483729408*t)
      omega


inductive Cells (A X : ℕ → Prop) (G : ℕ → ℕ) : ℕ → Prop where
  | c23748 (z : ℕ) (grow : 15270994838≤price A X G (2098+2304*(23748+209952*z))) : Cells A X G (23748+209952*z)
  | c70404 (z : ℕ) (grow : 15270994837≤price A X G (2098+2304*(70404+209952*z))) : Cells A X G (70404+209952*z)
  | c74724 (z : ℕ) (grow : 15270994837≤price A X G (2098+2304*(74724+209952*z))) : Cells A X G (74724+209952*z)
  | c96324 (z : ℕ) (grow : 15270994836≤price A X G (2098+2304*(96324+209952*z))) : Cells A X G (96324+209952*z)
  | c98916 (z : ℕ) (grow : 1908874355≤price A X G (2098+2304*(98916+209952*z))) : Cells A X G (98916+209952*z)
  | c101508 (z : ℕ) (grow : 1908874355≤price A X G (2098+2304*(101508+209952*z))) : Cells A X G (101508+209952*z)
  | c109284 (z : ℕ) (grow : 15270994836≤price A X G (2098+2304*(109284+209952*z))) : Cells A X G (109284+209952*z)

theorem covered {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (cheap : ∀ b, Donors b → A b) {v : ℕ} (hit : Cells A X G v)
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith (weight A X G L) P (2098+2304*v)) : Q P (2098+2304*v) := by
  cases hit with

  | c23748 z grow =>
    have eqn : 2098+2304*(23748+209952*z)=54717490+483729408*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray209952_23748 inv cheap z grow live below

  | c70404 z grow =>
    have eqn : 2098+2304*(70404+209952*z)=162212914+483729408*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray209952_70404 inv cheap z grow live below

  | c74724 z grow =>
    have eqn : 2098+2304*(74724+209952*z)=172166194+483729408*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray209952_74724 inv cheap z grow live below

  | c96324 z grow =>
    have eqn : 2098+2304*(96324+209952*z)=221932594+483729408*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray209952_96324 inv cheap z grow live below

  | c98916 z grow =>
    have eqn : 2098+2304*(98916+209952*z)=227904562+483729408*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray209952_98916 inv cheap z grow live below

  | c101508 z grow =>
    have eqn : 2098+2304*(101508+209952*z)=233876530+483729408*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray209952_101508 inv cheap z grow live below

  | c109284 z grow =>
    have eqn : 2098+2304*(109284+209952*z)=251792434+483729408*z := by omega
    rw [eqn] at grow live below ⊢
    exact ray209952_109284 inv cheap z grow live below

#print axioms covered
end CollatzConjecture.Row314VirtualLocalRays

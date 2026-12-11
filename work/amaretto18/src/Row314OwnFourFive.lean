import Collatz.Community.Ledger.Row314OwnFiveSpecial
import Collatz.Community.Ledger.Row224HeightThreeTable
import Collatz.Community.Ledger.Row224HeightThreeComplete

namespace CollatzConjecture.Row314OwnFourFive

open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed


def scale : ℕ := 2^30
def ceiling : ℕ := scale * Row314OwnFiveSpecial.top
def price (b : ℕ) : ℕ :=
  if b%9216=2674 then ceiling else if b%9437184=6010930 then scale*2917
  else if b%4608=370 then scale else 1
noncomputable abbrev weight (L : ℕ) := ThreeRow314Price.weight L price ceiling

theorem bounded (b : ℕ) : price b ≤ ceiling := by unfold price; split_ifs <;> decide

private def RowForm (f : Form) : Prop := Safe f ∧ f.constant%288=82 ∧ f.slope%288=0
private instance (f : Form) : Decidable (RowForm f) := by unfold RowForm; infer_instance
private def lower (f : Form) : ℕ :=
  if f.constant%4608=370 ∧ f.slope%4608=0 then scale else 1
private def upperPrice (f : Form) : ℕ :=
  if Avoids f.constant f.slope 9216 2674 ∧ Avoids f.constant f.slope 9437184 6010930 then
    if Avoids f.constant f.slope 4608 370 then 1 else scale
  else ceiling

private theorem lower_ok (f : Form) (t : ℕ) : lower f ≤ price (value f t) := by
  unfold lower
  split
  · rename_i h
    have q := mod_val f t _ _ h.1 h.2
    unfold price
    split_ifs <;> first | decide | omega
  unfold price
  split_ifs <;> decide

private theorem upper_ok (f : Form) (t : ℕ) : price (value f t) ≤ upperPrice f := by
  unfold upperPrice
  split
  · rename_i hi
    have a : value f t%9216≠2674 := avoids_at hi.1 t
    have b : value f t%9437184≠6010930 := avoids_at hi.2 t
    split
    · rename_i lo
      have c : value f t%4608≠370 := avoids_at lo t
      simp [price,a,b,c]
    · simp only [price,if_neg a,if_neg b]
      split <;> decide
  exact bounded _
private def Allowed (f : Form) (g : Gate) : Prop :=
  RowForm g.form ∧ 2^g.clocks ∣ g.form.slope ∧
  upperPrice g.form*g.form.constant < lower f*f.constant ∧
  upperPrice g.form*g.form.slope ≤ lower f*f.slope
private instance (f : Form) (g : Gate) : Decidable (Allowed f g) := by unfold Allowed; infer_instance
private def Book (f : Form) (j : ℕ) (gs : List Gate) : Prop :=
  RowForm f ∧ 2^j∣f.slope ∧ gs.all (fun g => decide (Allowed f g))=true ∧
  connects (endpoint f j) gs (endpoint (upper f) j)=true
private instance (f : Form) (j : ℕ) (gs : List Gate) : Decidable (Book f j gs) := by
  unfold Book; infer_instance

private theorem live {f : Form} (ok : RowForm f) (t : ℕ) : Live (value f t) ∧ value f t%288=82 := by
  have row := mod_val f t _ _ ok.2.1 ok.2.2
  exact ⟨ThreeRow224Price.live_of_cheap (safe_at ok.1 t).1 (Or.inr row),row⟩

private theorem path {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {gs : List Gate} {x y : Form}
    (rf : RowForm f) (ok : gs.all (fun g => decide (Allowed f g))=true)
    (links : connects x gs y=true) (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (value f t)) :
    P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true links
    rw [eq]
  | cons g gs ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ent,tail⟩ := Bool.and_eq_true_iff.mp links
    have e : x=g.entry := of_decide_eq_true ent
    rw [e]
    obtain ⟨rg,prec,small,slope⟩ := of_decide_eq_true head
    obtain ⟨cl,cr⟩ := live rg t
    obtain ⟨bl,br⟩ := live rf t
    have pos : 0<g.form.constant := by have := rg.2.1; omega
    have size : upperPrice g.form * value g.form t < lower f * value f t := by
      unfold value
      rw [Nat.mul_add,Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
    have paid : Q P (value g.form t) := by
      apply below _ (by omega) (by omega)
      rw [weight,ThreeRow314Price.at_open314 cl cr,ThreeRow314Price.at_open314 bl br]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (upper_ok _ _))
        (lt_of_lt_of_le size (Nat.mul_le_mul_right _ (lower_ok _ _)))
    obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
    have forward := (left.symm.trans paid).trans right
    have labels : P (value g.entry t) ↔ P (value g.exit t) := by
      cases h : g.backwards
      · simpa [Gate.entry,Gate.exit,h] using forward
      · simpa [Gate.entry,Gate.exit,h] using forward.symm
    exact labels.trans (ih rest tail)

private theorem leaf {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock : ℕ} {gs : List Gate} (ok : Book f clock gs) (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (value f t)) : Q P (value f t) := by
  obtain ⟨rf,prec,allowed,links⟩ := ok
  have pos : 0<f.constant := by have := rf.2.1; omega
  obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
  exact left.trans ((path inv rf allowed links t below).trans right.symm)

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih _)

private theorem meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {n i j : ℕ}
    (ends : shortcutStep^[i] n=shortcutStep^[j] (9*n-1)) : Q P n :=
  (label inv i n).trans ((Iff.of_eq (congrArg P ends)).trans (label inv j (9*n-1)).symm)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000



private theorem dominated (b : ℕ) : price b ≤ scale*Row314OwnFiveSpecial.price b := by
  unfold price Row314OwnFiveSpecial.price
  split_ifs <;> decide

private theorem old_weight_bound (L c : ℕ) : weight L c ≤ scale * Row314OwnFiveSpecial.weight L c := by
  by_cases active : Live c ∧ c%288=82
  · rw [weight,Row314OwnFiveSpecial.weight,ThreeRow314Price.at_open314 active.1 active.2,
      ThreeRow314Price.at_open314 active.1 active.2,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (dominated c)
  · rw [weight,Row314OwnFiveSpecial.weight,ThreeRow314Price.at_protected active,
      ThreeRow314Price.at_protected active,ceiling,Nat.mul_assoc]

private theorem retained {P : ℕ → Prop} {L b : ℕ}
    (high : b%9216=2674 ∨ b%9437184=6010930)
    (below : TriplingAgreementBelowWith (weight L) P b) :
    TriplingAgreementBelowWith (Row314OwnFiveSpecial.weight L) P b := by
  have eq : scale * Row314OwnFiveSpecial.weight L b = weight L b := by
    by_cases active : Live b ∧ b%288=82
    · rw [weight,Row314OwnFiveSpecial.weight,ThreeRow314Price.at_open314 active.1 active.2,
        ThreeRow314Price.at_open314 active.1 active.2,←Nat.mul_assoc]
      congr 1
      unfold price Row314OwnFiveSpecial.price
      split_ifs <;> first | rfl | omega
    · rw [weight,Row314OwnFiveSpecial.weight,ThreeRow314Price.at_protected active,
        ThreeRow314Price.at_protected active,ceiling,Nat.mul_assoc]
  intro c cp cr less
  exact below c cp cr ((old_weight_bound L c).trans_lt
    ((Nat.mul_lt_mul_of_pos_left less (by decide : 0<scale)).trans_eq eq))

theorem special_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (special : h%32768=20871) (below : TriplingAgreementBelowWith (weight L) P (82+288*h)) :
    Q P (82+288*h) :=
  Row314OwnFiveSpecial.special_paid inv special (retained (Or.inr (by omega)) below)

theorem ownFive_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (five : h%32=9) (below : TriplingAgreementBelowWith (weight L) P (82+288*h)) :
    Q P (82+288*h) :=
  Row314OwnFiveSpecial.ownFive_paid inv five (retained (Or.inl (by omega)) below)
private theorem node9_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (370+41472*z)) : Q P (370+41472*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=25) (j:=55) (by decide +kernel)
  | succ t =>
    have e : 370+41472*(t+1)=41842+41472*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨41842,41472⟩) (clock:=9)
      (gs:=[⟨⟨74386,73728⟩,13,false⟩,⟨⟨76171186,75497472⟩,23,false⟩,⟨⟨609369490,603979776⟩,26,false⟩,⟨⟨514155826,509607936⟩,21,false⟩,⟨⟨342770482,339738624⟩,22,false⟩,⟨⟨6169868722,6115295232⟩,23,true⟩,⟨⟨3656218546,3623878656⟩,27,true⟩]) (by decide +kernel) t below

private theorem node243_3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (14194+1119744*z)) : Q P (14194+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=29) (j:=86) (by decide +kernel)
  | succ t =>
    have e : 14194+1119744*(t+1)=1133938+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1133938,1119744⟩) (clock:=9)
      (gs:=[⟨⟨2446544818,2415919104⟩,28,false⟩,⟨⟨14679268786,14495514624⟩,29,true⟩,⟨⟨2446543666,2415919104⟩,28,false⟩,⟨⟨99085018546,97844723712⟩,27,false⟩,⟨⟨19572347314,19327352832⟩,31,true⟩,⟨⟨9289219474,9172942848⟩,22,true⟩,⟨⟨1161152434,1146617856⟩,19,true⟩]) (by decide +kernel) t below

private theorem node243_84 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (387442+1119744*z)) : Q P (387442+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=63) (j:=98) (by decide +kernel)
  | succ t =>
    have e : 387442+1119744*(t+1)=1507186+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1507186,1119744⟩) (clock:=9)
      (gs:=[⟨⟨812962738,603979776⟩,26,false⟩,⟨⟨26014800178,19327352832⟩,31,true⟩,⟨⟨4115622322,3057647616⟩,22,true⟩,⟨⟨12346867090,9172942848⟩,22,true⟩,⟨⟨1543358386,1146617856⟩,19,true⟩]) (by decide +kernel) t below

private theorem node243_165 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (760690+1119744*z)) : Q P (760690+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=39) (j:=82) (by decide +kernel)
  | succ t =>
    have e : 760690+1119744*(t+1)=1880434+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1880434,1119744⟩) (clock:=9)
      (gs:=[⟨⟨1014289426,603979776⟩,26,false⟩,⟨⟨69320342962,41278242816⟩,21,false⟩,⟨⟨657259546546,391378894848⟩,29,false⟩,⟨⟨97371784594,57982058496⟩,31,true⟩,⟨⟨18257209138,10871635968⟩,27,false⟩,⟨⟨24342945490,14495514624⟩,29,true⟩,⟨⟨2028578194,1207959552⟩,27,false⟩,⟨⟨146057629618,86973087744⟩,30,true⟩]) (by decide +kernel) t below

private theorem node81_3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (14194+373248*z)) : Q P (14194+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14194+373248*z=14194+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_3 inv _ below
  · have e : 14194+373248*z=387442+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_84 inv _ below
  · have e : 14194+373248*z=760690+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_165 inv _ below

private theorem node81_30 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (138610+373248*z)) : Q P (138610+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=130) (j:=87) (by decide +kernel)
  | succ t =>
    have e : 138610+373248*(t+1)=511858+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨511858,373248⟩) (clock:=9)
      (gs:=[⟨⟨51767218,37748736⟩,22,false⟩,⟨⟨79514460946,57982058496⟩,31,false⟩,⟨⟨89453768626,65229815808⟩,28,true⟩,⟨⟨2484826930,1811939328⟩,26,true⟩,⟨⟨103534354,75497472⟩,23,true⟩]) (by decide +kernel) t below

private theorem node81_57 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (263026+373248*z)) : Q P (263026+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=41) (j:=41) (by decide +kernel)
  | succ t =>
    have e : 263026+373248*(t+1)=636274+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨636274,373248⟩) (clock:=9)
      (gs:=[⟨⟨32175154,18874368⟩,21,false⟩,⟨⟨74131555762,43486543872⟩,29,true⟩,⟨⟨49421035954,28991029248⟩,30,false⟩,⟨⟨434364562,254803968⟩,20,false⟩,⟨⟨2059205554,1207959552⟩,27,false⟩,⟨⟨289575730,169869312⟩,21,false⟩,⟨⟨51538258,30233088⟩,9,false⟩,⟨⟨444788316946,260919263232⟩,30,true⟩,⟨⟨23455633906,13759414272⟩,21,true⟩,⟨⟨222394158514,130459631616⟩,29,false⟩,⟨⟨651545362,382205952⟩,19,false⟩,⟨⟨3088807570,1811939328⟩,26,false⟩,⟨⟨386100946,226492416⟩,23,true⟩,⟨⟨5090194,2985984⟩,12,false⟩,⟨⟨12355219378,7247757312⟩,28,false⟩,⟨⟨49420876690,28991029248⟩,30,false⟩,⟨⟨257400370,150994944⟩,24,false⟩,⟨⟨434363122,254803968⟩,20,false⟩,⟨⟨296525224882,173946175488⟩,31,false⟩,⟨⟨5863902130,3439853568⟩,19,false⟩,⟨⟨13899618226,8153726976⟩,25,false⟩,⟨⟨83397709234,48922361856⟩,26,false⟩,⟨⟨148262594482,86973087744⟩,30,true⟩,⟨⟨49420865458,28991029248⟩,30,true⟩]) (by decide +kernel) t below

private theorem node27_3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (14194+124416*z)) : Q P (14194+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14194+124416*z=14194+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_3 inv _ below
  · have e : 14194+124416*z=138610+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_30 inv _ below
  · have e : 14194+124416*z=263026+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_57 inv _ below

private theorem node243_12 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (55666+1119744*z)) : Q P (55666+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=56) (j:=94) (by decide +kernel)
  | succ t =>
    have e : 55666+1119744*(t+1)=1175410+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1175410,1119744⟩) (clock:=9)
      (gs:=[⟨⟨5072043826,4831838208⟩,29,false⟩,⟨⟨9628958098,9172942848⟩,22,true⟩,⟨⟨1203619762,1146617856⟩,19,true⟩]) (by decide +kernel) t below

private theorem node243_93 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (428914+1119744*z)) : Q P (428914+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=74) (j:=66) (by decide +kernel)
  | succ t =>
    have e : 428914+1119744*(t+1)=1548658+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1548658,1119744⟩) (clock:=9)
      (gs:=[⟨⟨26730649522,19327352832⟩,31,false⟩,⟨⟨152239402450,110075314176⟩,24,true⟩,⟨⟨90215942194,65229815808⟩,28,true⟩,⟨⟨1623886958386,1174136684544⟩,29,false⟩,⟨⟨45107970994,32614907904⟩,27,true⟩,⟨⟨446013874,322486272⟩,14,false⟩,⟨⟨40095973810,28991029248⟩,30,false⟩,⟨⟨240575842738,173946175488⟩,31,true⟩,⟨⟨120287905426,86973087744⟩,30,false⟩,⟨⟨180431858098,130459631616⟩,29,true⟩,⟨⟨913436282674,660451885056⟩,25,true⟩,⟨⟨58459922128306,42268920643584⟩,31,true⟩,⟨⟨1585826866,1146617856⟩,19,false⟩,⟨⟨120287904562,86973087744⟩,30,true⟩,⟨⟨6682660786,4831838208⟩,29,false⟩,⟨⟨11276990002,8153726976⟩,25,true⟩,⟨⟨202985820082,146767085568⟩,26,false⟩,⟨⟨8028247762,5804752896⟩,15,false⟩,⟨⟨304478729938,220150628352⟩,25,true⟩,⟨⟨5011995538,3623878656⟩,27,true⟩,⟨⟨1252998802,905969664⟩,25,false⟩,⟨⟨156624850,113246208⟩,22,true⟩,⟨⟨12389266,8957952⟩,12,false⟩,⟨⟨80191891378,57982058496⟩,31,false⟩,⟨⟨60143916466,43486543872⟩,29,false⟩]) (by decide +kernel) t below

private theorem node729_174 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (802162+3359232*z)) : Q P (802162+3359232*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=61) (j:=77) (by decide +kernel)
  | succ t =>
    have e : 802162+3359232*(t+1)=4161394+3359232*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨4161394,3359232⟩) (clock:=9)
      (gs:=[⟨⟨11971299250,9663676416⟩,30,false⟩,⟨⟨1454512860946,1174136684544⟩,29,false⟩,⟨⟨323225080210,260919263232⟩,30,true⟩,⟨⟨80806269970,65229815808⟩,28,false⟩,⟨⟨8978474386,7247757312⟩,28,false⟩,⟨⟨969675232690,782757789696⟩,30,true⟩,⟨⟨6733855666,5435817984⟩,26,false⟩,⟨⟨1262597842,1019215872⟩,22,false⟩,⟨⟨215483361202,173946175488⟩,31,false⟩,⟨⟨161612518834,130459631616⟩,29,false⟩]) (by decide +kernel) t below

private theorem node729_417 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1921906+3359232*z)) : Q P (1921906+3359232*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  | succ t =>
    have e : 1921906+3359232*(t+1)=5281138+3359232*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨5281138,3359232⟩) (clock:=9)
      (gs:=[⟨⟨7596264466,4831838208⟩,29,false⟩,⟨⟨1230594843538,782757789696⟩,30,true⟩,⟨⟨273465520786,173946175488⟩,31,true⟩,⟨⟨1230594847282,782757789696⟩,30,true⟩,⟨⟨273465521650,173946175488⟩,31,true⟩,⟨⟨1602337042,1019215872⟩,22,true⟩,⟨⟨43263100306,27518828544⟩,22,true⟩,⟨⟨3798132274,2415919104⟩,28,true⟩,⟨⟨15192525106,9663676416⟩,30,false⟩,⟨⟨205099089202,130459631616⟩,29,false⟩,⟨⟨57684118834,36691771392⟩,24,false⟩,⟨⟨534112210,339738624⟩,22,true⟩,⟨⟨42249106,26873856⟩,12,false⟩,⟨⟨1602336466,1019215872⟩,22,true⟩,⟨⟨30385045810,19327352832⟩,31,false⟩]) (by decide +kernel) t below

private theorem node729_660 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (3041650+3359232*z)) : Q P (3041650+3359232*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=57) (j:=141) (by decide +kernel)
  | succ t =>
    have e : 3041650+3359232*(t+1)=6400882+3359232*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨6400882,3359232⟩) (clock:=9)
      (gs:=[⟨⟨31073210290,16307453952⟩,26,false⟩,⟨⟨78654063538,41278242816⟩,21,false⟩,⟨⟨20135440267570,10567230160896⟩,29,true⟩,⟨⟨471924381106,247669456896⟩,22,false⟩,⟨⟨36827508466,19327352832⟩,31,true⟩,⟨⟨1491514110514,782757789696⟩,30,true⟩,⟨⟨331447580146,173946175488⟩,31,true⟩,⟨⟨124292842642,65229815808⟩,28,true⟩,⟨⟨124292842930,65229815808⟩,28,true⟩,⟨⟨372878531506,195689447424⟩,28,true⟩,⟨⟨4369670290,2293235712⟩,20,false⟩,⟨⟨5178867634,2717908992⟩,25,false⟩,⟨⟨13109008690,6879707136⟩,20,false⟩,⟨⟨27620627410,14495514624⟩,29,false⟩,⟨⟨9206875666,4831838208⟩,29,false⟩,⟨⟨36827502130,19327352832⟩,31,true⟩,⟨⟨40270873615282,21134460321792⟩,30,false⟩,⟨⟨58990537522,30958682112⟩,19,true⟩,⟨⟨11652451858,6115295232⟩,23,true⟩,⟨⟨124292819890,65229815808⟩,28,true⟩,⟨⟨5178867346,2717908992⟩,25,false⟩,⟨⟨647358418,339738624⟩,22,true⟩,⟨⟨51207058,26873856⟩,12,false⟩,⟨⟨331447478194,173946175488⟩,31,false⟩,⟨⟨248585606578,130459631616⟩,29,false⟩]) (by decide +kernel) t below

private theorem node243_174 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (802162+1119744*z)) : Q P (802162+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 802162+1119744*z=802162+3359232*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_174 inv _ below
  · have e : 802162+1119744*z=1921906+3359232*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_417 inv _ below
  · have e : 802162+1119744*z=3041650+3359232*(z/3) := by omega
    rw [e] at below ⊢
    exact node729_660 inv _ below

private theorem node81_12 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (55666+373248*z)) : Q P (55666+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 55666+373248*z=55666+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_12 inv _ below
  · have e : 55666+373248*z=428914+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_93 inv _ below
  · have e : 55666+373248*z=802162+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_174 inv _ below

private theorem node243_39 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (180082+1119744*z)) : Q P (180082+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=43) (j:=75) (by decide +kernel)
  | succ t =>
    have e : 180082+1119744*(t+1)=1299826+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1299826,1119744⟩) (clock:=9)
      (gs:=[⟨⟨175278898,150994944⟩,24,false⟩,⟨⟨110918674,95551488⟩,17,false⟩,⟨⟨25240160530,21743271936⟩,28,false⟩,⟨⟨511113250738,440301256704⟩,26,true⟩,⟨⟨499134034,429981696⟩,16,true⟩,⟨⟨887349394,764411904⟩,20,false⟩,⟨⟨87639346,75497472⟩,23,false⟩,⟨⟨11217831346,9663676416⟩,30,false⟩,⟨⟨50480240050,43486543872⟩,29,false⟩]) (by decide +kernel) t below

private theorem node243_120 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (553330+1119744*z)) : Q P (553330+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=24) (j:=24) (by decide +kernel)
  | succ t =>
    have e : 553330+1119744*(t+1)=1673074+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1673074,1119744⟩) (clock:=9)
      (gs:=[⟨⟨56402578,37748736⟩,22,false⟩,⟨⟨28878120370,19327352832⟩,31,false⟩,⟨⟨43317181234,28991029248⟩,30,true⟩,⟨⟨54823307698,36691771392⟩,24,true⟩,⟨⟨20558740402,13759414272⟩,21,false⟩,⟨⟨7219530226,4831838208⟩,29,true⟩,⟨⟨507623122,339738624⟩,22,false⟩,⟨⟨8121969586,5435817984⟩,26,false⟩,⟨⟨3609764146,2415919104⟩,28,false⟩]) (by decide +kernel) t below

private theorem node243_201 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (926578+1119744*z)) : Q P (926578+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=106) (j:=125) (by decide +kernel)
  | succ t =>
    have e : 926578+1119744*(t+1)=2046322+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2046322,1119744⟩) (clock:=9)
      (gs:=[⟨⟨137971090,75497472⟩,23,false⟩,⟨⟨158942698930,86973087744⟩,30,false⟩,⟨⟨119207025586,65229815808⟩,28,true⟩,⟨⟨1396957330,764411904⟩,20,false⟩,⟨⟨2207535922,1207959552⟩,27,false⟩,⟨⟨52980862258,28991029248⟩,30,true⟩,⟨⟨8147049321394,4458050224128⟩,23,false⟩,⟨⟨953655521842,521838526464⟩,31,true⟩,⟨⟨310434706,169869312⟩,21,false⟩,⟨⟨2483477650,1358954496⟩,24,true⟩,⟨⟨52980857650,28991029248⟩,30,true⟩,⟨⟨4415071474,2415919104⟩,28,true⟩,⟨⟨620869330,339738624⟩,22,false⟩,⟨⟨9933908914,5435817984⟩,26,false⟩,⟨⟨79471269298,43486543872⟩,29,false⟩]) (by decide +kernel) t below

private theorem node81_39 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (180082+373248*z)) : Q P (180082+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 180082+373248*z=180082+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_39 inv _ below
  · have e : 180082+373248*z=553330+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_120 inv _ below
  · have e : 180082+373248*z=926578+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_201 inv _ below

private theorem node81_66 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (304498+373248*z)) : Q P (304498+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=41) (j:=125) (by decide +kernel)
  | succ t =>
    have e : 304498+373248*(t+1)=677746+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨677746,373248⟩) (clock:=9)
      (gs:=[⟨⟨35094759346,19327352832⟩,31,false⟩,⟨⟨19740801970,10871635968⟩,27,false⟩,⟨⟨102816658,56623104⟩,21,false⟩,⟨⟨822533266,452984832⟩,24,true⟩,⟨⟨8773688242,4831838208⟩,29,true⟩,⟨⟨2467599922,1358954496⟩,24,false⟩,⟨⟨548355538,301989888⟩,25,true⟩,⟨⟨5421970,2985984⟩,12,false⟩,⟨⟨3290131378,1811939328⟩,26,false⟩,⟨⟨26321049010,14495514624⟩,29,false⟩]) (by decide +kernel) t below

private theorem node27_12 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (55666+124416*z)) : Q P (55666+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 55666+124416*z=55666+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_12 inv _ below
  · have e : 55666+124416*z=180082+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_39 inv _ below
  · have e : 55666+124416*z=304498+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_66 inv _ below

private theorem node81_21 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (97138+373248*z)) : Q P (97138+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=36) (j:=55) (by decide +kernel)
  | succ t =>
    have e : 97138+373248*(t+1)=470386+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨470386,373248⟩) (clock:=9)
      (gs:=[⟨⟨380583730,301989888⟩,25,false⟩,⟨⟨1445028850,1146617856⟩,19,false⟩,⟨⟨219216228562,173946175488⟩,31,true⟩,⟨⟨13701014290,10871635968⟩,27,true⟩,⟨⟨9134009362,7247757312⟩,28,false⟩,⟨⟨46240922386,36691771392⟩,24,true⟩,⟨⟨214078258,169869312⟩,21,false⟩,⟨⟨18268011442,14495514624⟩,29,false⟩,⟨⟨3044668690,2415919104⟩,28,true⟩,⟨⟨24357349810,19327352832⟩,31,true⟩,⟨⟨6089328946,4831838208⟩,29,false⟩,⟨⟨963350866,764411904⟩,20,false⟩,⟨⟨214077970,169869312⟩,21,true⟩,⟨⟨12178654642,9663676416⟩,30,false⟩,⟨⟨190291474,150994944⟩,24,true⟩]) (by decide +kernel) t below

private theorem node81_48 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (221554+373248*z)) : Q P (221554+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=44) (j:=136) (by decide +kernel)
  | succ t =>
    have e : 221554+373248*(t+1)=594802+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨594802,373248⟩) (clock:=9)
      (gs:=[⟨⟨30799826866,19327352832⟩,31,false⟩,⟨⟨138599225650,86973087744⟩,30,false⟩,⟨⟨5774967730,3623878656⟩,27,true⟩,⟨⟨15399900082,9663676416⟩,30,false⟩,⟨⟨1443740626,905969664⟩,25,false⟩,⟨⟨1403315924914,880602513408⟩,27,false⟩,⟨⟨11549925298,7247757312⟩,28,true⟩,⟨⟨60155794,37748736⟩,22,false⟩,⟨⟨481246354,301989888⟩,25,true⟩,⟨⟨30799762354,19327352832⟩,31,false⟩,⟨⟨7308928306,4586471424⟩,21,false⟩,⟨⟨277197869458,173946175488⟩,31,false⟩,⟨⟨1443738898,905969664⟩,25,true⟩]) (by decide +kernel) t below

private theorem node81_75 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (345970+373248*z)) : Q P (345970+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=101) (j:=144) (by decide +kernel)
  | succ t =>
    have e : 345970+373248*(t+1)=719218+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨719218,373248⟩) (clock:=9)
      (gs:=[⟨⟨2327639986,1207959552⟩,27,false⟩,⟨⟨18621119890,9663676416⟩,30,true⟩,⟨⟨27931679794,14495514624⟩,29,true⟩,⟨⟨27149592780946,14089640214528⟩,31,false⟩,⟨⟨8837757874,4586471424⟩,21,false⟩,⟨⟨1745729938,905969664⟩,25,true⟩,⟨⟨4655276434,2415919104⟩,28,false⟩,⟨⟨1963944370,1019215872⟩,22,true⟩,⟨⟨872864146,452984832⟩,24,false⟩,⟨⟨290954674,150994944⟩,24,true⟩]) (by decide +kernel) t below

private theorem node27_21 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (97138+124416*z)) : Q P (97138+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 97138+124416*z=97138+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_21 inv _ below
  · have e : 97138+124416*z=221554+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_48 inv _ below
  · have e : 97138+124416*z=345970+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_75 inv _ below

private theorem node9_3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (14194+41472*z)) : Q P (14194+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14194+41472*z=14194+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_3 inv _ below
  · have e : 14194+41472*z=55666+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_12 inv _ below
  · have e : 14194+41472*z=97138+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_21 inv _ below

private theorem node27_6 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (28018+124416*z)) : Q P (28018+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  | succ t =>
    have e : 28018+124416*(t+1)=152434+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨152434,124416⟩) (clock:=9)
      (gs:=[⟨⟨554997682,452984832⟩,24,false⟩,⟨⟨71039702962,57982058496⟩,31,false⟩,⟨⟨4315661954866,3522410053632⟩,29,false⟩,⟨⟨3236746466098,2641807540224⟩,27,true⟩,⟨⟨8879962834,7247757312⟩,28,false⟩,⟨⟨71039702674,57982058496⟩,31,true⟩,⟨⟨52031026,42467328⟩,19,false⟩,⟨⟨639357245362,521838526464⟩,31,false⟩,⟨⟨79919655346,65229815808⟩,28,true⟩,⟨⟨4439979442,3623878656⟩,27,false⟩,⟨⟨1479988018,1207959552⟩,27,false⟩,⟨⟨14984878834,12230590464⟩,24,false⟩,⟨⟨53279567794,43486543872⟩,29,false⟩,⟨⟨33715976626,27518828544⟩,22,true⟩,⟨⟨12643491250,10319560704⟩,19,true⟩,⟨⟨739993906,603979776⟩,26,false⟩,⟨⟨13319890354,10871635968⟩,27,false⟩,⟨⟨184998322,150994944⟩,24,false⟩,⟨⟨156092338,127401984⟩,19,true⟩]) (by decide +kernel) t below

private theorem node27_15 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (69490+124416*z)) : Q P (69490+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=69) (j:=99) (by decide +kernel)
  | succ t =>
    have e : 69490+124416*(t+1)=193906+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨193906,124416⟩) (clock:=9)
      (gs:=[⟨⟨705992626,452984832⟩,24,false⟩,⟨⟨90367055794,57982058496⟩,31,false⟩,⟨⟨5489798639410,3522410053632⟩,29,false⟩,⟨⟨4117348979506,2641807540224⟩,27,true⟩,⟨⟨11295881938,7247757312⟩,28,false⟩,⟨⟨90367055506,57982058496⟩,31,true⟩,⟨⟨66186802,42467328⟩,19,false⟩,⟨⟨813303420850,521838526464⟩,31,false⟩,⟨⟨101662927282,65229815808⟩,28,true⟩,⟨⟨5647938994,3623878656⟩,27,false⟩,⟨⟨941320594,603979776⟩,26,false⟩,⟨⟨7530564754,4831838208⟩,29,true⟩,⟨⟨203325249970,130459631616⟩,29,true⟩,⟨⟨1829927250226,1174136684544⟩,29,true⟩,⟨⟨2680557490,1719926784⟩,18,true⟩,⟨⟨1787038642,1146617856⟩,19,true⟩,⟨⟨1588478770,1019215872⟩,22,false⟩,⟨⟨28592617906,18345885696⟩,23,true⟩,⟨⟨16943773618,10871635968⟩,27,true⟩]) (by decide +kernel) t below

private theorem node27_24 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (110962+124416*z)) : Q P (110962+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=95) (j:=49) (by decide +kernel)
  | succ t =>
    have e : 110962+124416*(t+1)=235378+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨235378,124416⟩) (clock:=9)
      (gs:=[⟨⟨4463506,2359296⟩,18,false⟩,⟨⟨6695218,3538944⟩,17,false⟩,⟨⟨1883026,995328⟩,12,false⟩,⟨⟨54847108018,28991029248⟩,30,false⟩,⟨⟨329082647698,173946175488⟩,31,false⟩,⟨⟨5141916370,2717908992⟩,25,true⟩,⟨⟨27423554482,14495514624⟩,29,false⟩,⟨⟨740435983282,391378894848⟩,29,true⟩,⟨⟨18282369970,9663676416⟩,30,true⟩,⟨⟨8926930,4718592⟩,19,false⟩]) (by decide +kernel) t below

private theorem node9_6 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (28018+41472*z)) : Q P (28018+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28018+41472*z=28018+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_6 inv _ below
  · have e : 28018+41472*z=69490+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_15 inv _ below
  · have e : 28018+41472*z=110962+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_24 inv _ below

private theorem node3_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (370+13824*z)) : Q P (370+13824*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 370+13824*z=370+41472*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_0 inv _ below
  · have e : 370+13824*z=14194+41472*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_3 inv _ below
  · have e : 370+13824*z=28018+41472*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_6 inv _ below

private theorem node27_1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (4978+124416*z)) : Q P (4978+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=20) (j:=39) (by decide +kernel)
  | succ t =>
    have e : 4978+124416*(t+1)=129394+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨129394,124416⟩) (clock:=9)
      (gs:=[⟨⟨314077906,301989888⟩,25,false⟩,⟨⟨1788771826,1719926784⟩,18,true⟩,⟨⟨99376210,95551488⟩,17,false⟩,⟨⟨795009682,764411904⟩,20,true⟩,⟨⟨20100986290,19327352832⟩,31,true⟩,⟨⟨3768935986,3623878656⟩,27,false⟩,⟨⟨407045086642,391378894848⟩,29,false⟩,⟨⟨157038994,150994944⟩,24,true⟩,⟨⟨76320982450,73383542784⟩,25,true⟩,⟨⟨60302998450,57982058496⟩,31,true⟩,⟨⟨3768937426,3623878656⟩,27,false⟩,⟨⟨16960218418,16307453952⟩,26,true⟩,⟨⟨45227249074,43486543872⟩,29,false⟩,⟨⟨9814834,9437184⟩,20,false⟩,⟨⟨135680298418,130459631616⟩,29,true⟩,⟨⟨22613383090,21743271936⟩,28,true⟩,⟨⟨176667058,169869312⟩,21,true⟩,⟨⟨1035154,995328⟩,12,false⟩,⟨⟨19629586,18874368⟩,21,true⟩,⟨⟨314073010,301989888⟩,25,false⟩,⟨⟨610557964210,587068342272⟩,28,false⟩,⟨⟨3663347785138,3522410053632⟩,29,true⟩,⟨⟨8479971730,8153726976⟩,25,true⟩,⟨⟨7154976178,6879707136⟩,20,false⟩,⟨⟨60302021554,57982058496⟩,31,true⟩]) (by decide +kernel) t below

private theorem node27_10 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (46450+124416*z)) : Q P (46450+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=89) (j:=70) (by decide +kernel)
  | succ t =>
    have e : 46450+124416*(t+1)=170866+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨170866,124416⟩) (clock:=9)
      (gs:=[⟨⟨12960658,9437184⟩,20,false⟩,⟨⟨403128328690,293534171136⟩,27,true⟩,⟨⟨4976892946,3623878656⟩,27,true⟩,⟨⟨2799503794,2038431744⟩,23,false⟩,⟨⟨1049813938,764411904⟩,20,true⟩,⟨⟨1399752082,1019215872⟩,22,true⟩,⟨⟨11198018962,8153726976⟩,25,false⟩,⟨⟨6635863090,4831838208⟩,29,true⟩,⟨⟨4976860978,3623878656⟩,27,false⟩,⟨⟨1658953522,1207959552⟩,27,false⟩,⟨⟨67187617714,48922361856⟩,26,true⟩,⟨⟨207369010,150994944⟩,24,false⟩,⟨⟨1866321298,1358954496⟩,24,true⟩,⟨⟨233290162,169869312⟩,21,true⟩,⟨⟨1366930,995328⟩,12,false⟩,⟨⟨787351474,573308928⟩,18,false⟩,⟨⟨179166202642,130459631616⟩,29,true⟩,⟨⟨2099603890,1528823808⟩,21,false⟩,⟨⟨19907353522,14495514624⟩,29,false⟩,⟨⟨67187318194,48922361856⟩,26,true⟩,⟨⟨39814707250,28991029248⟩,30,false⟩,⟨⟨89583087538,65229815808⟩,28,false⟩,⟨⟨2099603602,1528823808⟩,21,false⟩,⟨⟨262450450,191102976⟩,18,true⟩,⟨⟨26543128978,19327352832⟩,31,false⟩,⟨⟨39814693426,28991029248⟩,30,false⟩,⟨⟨3317891122,2415919104⟩,28,true⟩]) (by decide +kernel) t below

private theorem node27_19 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (87922+124416*z)) : Q P (87922+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=101) (j:=109) (by decide +kernel)
  | succ t =>
    have e : 87922+124416*(t+1)=212338+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨212338,124416⟩) (clock:=9)
      (gs:=[⟨⟨128849842,75497472⟩,23,false⟩,⟨⟨296870038930,173946175488⟩,31,false⟩,⟨⟨6011618287762,3522410053632⟩,29,true⟩,⟨⟨1304604658,764411904⟩,20,true⟩,⟨⟨289912114,169869312⟩,21,false⟩,⟨⟨8246389042,4831838208⟩,29,true⟩]) (by decide +kernel) t below

private theorem node9_1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (4978+41472*z)) : Q P (4978+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4978+41472*z=4978+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_1 inv _ below
  · have e : 4978+41472*z=46450+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_10 inv _ below
  · have e : 4978+41472*z=87922+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_19 inv _ below

private theorem node27_4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (18802+124416*z)) : Q P (18802+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=40) (j:=54) (by decide +kernel)
  | succ t =>
    have e : 18802+124416*(t+1)=143218+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨143218,124416⟩) (clock:=9)
      (gs:=[⟨⟨2085802930,1811939328⟩,26,false⟩,⟨⟨2781070354,2415919104⟩,28,false⟩,⟨⟨16686421426,14495514624⟩,29,false⟩,⟨⟨65181106,56623104⟩,21,false⟩,⟨⟨173814706,150994944⟩,24,false⟩,⟨⟨213824685106,185752092672⟩,20,false⟩,⟨⟨570199160242,495338913792⟩,23,true⟩,⟨⟨2027374793650,1761205026816⟩,28,true⟩,⟨⟨33372424594,28991029248⟩,30,true⟩,⟨⟨16295122,14155776⟩,19,false⟩,⟨⟨16686203698,14495514624⟩,29,false⟩,⟨⟨200234438578,173946175488⟩,31,false⟩,⟨⟨66744811954,57982058496⟩,31,false⟩,⟨⟨195541426,169869312⟩,21,true⟩,⟨⟨1145746,995328⟩,12,false⟩,⟨⟨1042883506,905969664⟩,25,true⟩,⟨⟨347627314,301989888⟩,25,false⟩,⟨⟨112631250322,97844723712⟩,27,true⟩,⟨⟨600700001842,521838526464⟩,31,true⟩,⟨⟨14078906290,12230590464⟩,24,true⟩]) (by decide +kernel) t below

private theorem node27_13 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (60274+124416*z)) : Q P (60274+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=18) (j:=64) (by decide +kernel)
  | succ t =>
    have e : 60274+124416*(t+1)=184690+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨184690,124416⟩) (clock:=9)
      (gs:=[⟨⟨14345506738,9663676416⟩,30,false⟩,⟨⟨21518259634,14495514624⟩,29,false⟩,⟨⟨84055474,56623104⟩,21,false⟩,⟨⟨15760306,10616832⟩,17,false⟩,⟨⟨7172689330,4831838208⟩,29,true⟩,⟨⟨145246960018,97844723712⟩,27,true⟩,⟨⟨1161975680722,782757789696⟩,30,true⟩,⟨⟨6971854183858,4696546738176⟩,31,false⟩,⟨⟨28690757938,19327352832⟩,31,true⟩,⟨⟨14345373106,9663676416⟩,30,true⟩,⟨⟨12103908274,8153726976⟩,25,false⟩,⟨⟨1008659026,679477248⟩,23,true⟩,⟨⟨1793171602,1207959552⟩,27,false⟩,⟨⟨94561714,63700992⟩,18,false⟩,⟨⟨28690727986,19327352832⟩,31,true⟩,⟨⟨21013714,14155776⟩,19,false⟩,⟨⟨21518041906,14495514624⟩,29,false⟩,⟨⟨3586340242,2415919104⟩,28,false⟩,⟨⟨1477522,995328⟩,12,false⟩,⟨⟨1344873394,905969664⟩,25,true⟩,⟨⟨28018162,18874368⟩,21,false⟩,⟨⟨28690598674,19327352832⟩,31,false⟩,⟨⟨64553840434,43486543872⟩,29,false⟩,⟨⟨2614430536498,1761205026816⟩,28,false⟩,⟨⟨326803817170,220150628352⟩,25,true⟩,⟨⟨24207690034,16307453952⟩,26,false⟩,⟨⟨2689743250,1811939328⟩,26,false⟩,⟨⟨336217906,226492416⟩,23,true⟩]) (by decide +kernel) t below

private theorem node81_22 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (101746+373248*z)) : Q P (101746+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=35) (j:=35) (by decide +kernel)
  | succ t =>
    have e : 101746+373248*(t+1)=474994+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨474994,373248⟩) (clock:=9)
      (gs:=[⟨⟨6917641138,5435817984⟩,26,false⟩,⟨⟨249035075506,195689447424⟩,28,false⟩,⟨⟨166023383986,130459631616⟩,29,false⟩,⟨⟨24596056882,19327352832⟩,31,true⟩,⟨⟨9223521202,7247757312⟩,28,false⟩,⟨⟨73788169618,57982058496⟩,31,false⟩,⟨⟨55341127090,43486543872⟩,29,false⟩,⟨⟨216176050,169869312⟩,21,false⟩,⟨⟨6148989874,4831838208⟩,29,false⟩,⟨⟨664090906546,521838526464⟩,31,false⟩,⟨⟨221363634610,173946175488⟩,31,false⟩,⟨⟨648526258,509607936⟩,21,true⟩,⟨⟨3799954,2985984⟩,12,false⟩,⟨⟨3458802610,2717908992⟩,25,true⟩,⟨⟨1729400626,1358954496⟩,24,false⟩,⟨⟨221363289010,173946175488⟩,31,false⟩,⟨⟨18446940658,14495514624⟩,29,false⟩,⟨⟨1260733101490,990677827584⟩,24,true⟩,⟨⟨144116722,113246208⟩,22,true⟩]) (by decide +kernel) t below

private theorem node81_49 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (226162+373248*z)) : Q P (226162+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=35) (j:=81) (by decide +kernel)
  | succ t =>
    have e : 226162+373248*(t+1)=599410+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨599410,373248⟩) (clock:=9)
      (gs:=[⟨⟨31038478642,19327352832⟩,31,true⟩,⟨⟨121244050,75497472⟩,23,true⟩,⟨⟨272799154,169869312⟩,21,false⟩,⟨⟨51149746,31850496⟩,17,false⟩,⟨⟨6547167154,4076863488⟩,24,false⟩,⟨⟨1885584140722,1174136684544⟩,29,true⟩,⟨⟨78566005810,48922361856⟩,26,false⟩,⟨⟨15519210994,9663676416⟩,30,true⟩,⟨⟨14731126066,9172942848⟩,22,false⟩,⟨⟨39283002802,24461180928⟩,25,false⟩,⟨⟨11639408050,7247757312⟩,28,false⟩,⟨⟨2909851570,1811939328⟩,26,false⟩,⟨⟨7759604242,4831838208⟩,29,true⟩,⟨⟨6547166002,4076863488⟩,24,false⟩,⟨⟨46557624754,28991029248⟩,30,false⟩,⟨⟨306898354,191102976⟩,18,false⟩,⟨⟨15519205522,9663676416⟩,30,true⟩,⟨⟨69836423986,43486543872⟩,29,false⟩,⟨⟨838037082034,521838526464⟩,31,false⟩,⟨⟨279345693106,173946175488⟩,31,false⟩,⟨⟨818395570,509607936⟩,21,true⟩,⟨⟨4795282,2985984⟩,12,false⟩,⟨⟨4364772274,2717908992⟩,25,true⟩,⟨⟨484974514,301989888⟩,25,false⟩,⟨⟨3879796114,2415919104⟩,28,false⟩,⟨⟨31038368050,19327352832⟩,31,true⟩,⟨⟨8729541010,5435817984⟩,26,false⟩,⟨⟨1091192626,679477248⟩,23,true⟩]) (by decide +kernel) t below

private theorem node81_76 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (350578+373248*z)) : Q P (350578+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=80) (j:=107) (by decide +kernel)
  | succ t =>
    have e : 350578+373248*(t+1)=723826+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨723826,373248⟩) (clock:=9)
      (gs:=[⟨⟨585638290,301989888⟩,25,false⟩,⟨⟨7906117042,4076863488⟩,24,false⟩,⟨⟨878457394,452984832⟩,24,false⟩,⟨⟨2635370290,1358954496⟩,24,false⟩,⟨⟨337327406002,173946175488⟩,31,false⟩,⟨⟨28110617074,14495514624⟩,29,false⟩,⟨⟨1921184986546,990677827584⟩,24,true⟩,⟨⟨219614194,113246208⟩,22,true⟩]) (by decide +kernel) t below

private theorem node27_22 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (101746+124416*z)) : Q P (101746+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 101746+124416*z=101746+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_22 inv _ below
  · have e : 101746+124416*z=226162+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_49 inv _ below
  · have e : 101746+124416*z=350578+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_76 inv _ below

private theorem node9_4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (18802+41472*z)) : Q P (18802+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 18802+41472*z=18802+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_4 inv _ below
  · have e : 18802+41472*z=60274+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_13 inv _ below
  · have e : 18802+41472*z=101746+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_22 inv _ below

private theorem node243_7 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (32626+1119744*z)) : Q P (32626+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=64) (j:=37) (by decide +kernel)
  | succ t =>
    have e : 32626+1119744*(t+1)=1152370+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1152370,1119744⟩) (clock:=9)
      (gs:=[⟨⟨1243156402,1207959552⟩,27,false⟩,⟨⟨2486311858,2415919104⟩,28,false⟩]) (by decide +kernel) t below

private theorem node243_88 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (405874+1119744*z)) : Q P (405874+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=130) (j:=125) (by decide +kernel)
  | succ t =>
    have e : 405874+1119744*(t+1)=1525618+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1525618,1119744⟩) (clock:=9)
      (gs:=[⟨⟨411452434,301989888⟩,25,false⟩,⟨⟨22218431410,16307453952⟩,26,false⟩,⟨⟨260372242,191102976⟩,18,true⟩,⟨⟨3291619474,2415919104⟩,28,true⟩,⟨⟨710989849522,521838526464⟩,31,false⟩,⟨⟨39499435954,28991029248⟩,30,true⟩,⟨⟨12204946,8957952⟩,12,false⟩,⟨⟨439378066,322486272⟩,14,true⟩,⟨⟨26332950322,19327352832⟩,31,true⟩,⟨⟨3291618322,2415919104⟩,28,false⟩,⟨⟨14812282450,10871635968⟩,27,true⟩,⟨⟨694325746,509607936⟩,21,true⟩]) (by decide +kernel) t below

private theorem node243_169 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (779122+1119744*z)) : Q P (779122+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=40) (j:=86) (by decide +kernel)
  | succ t =>
    have e : 779122+1119744*(t+1)=1898866+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1898866,1119744⟩) (clock:=9)
      (gs:=[⟨⟨8193851794,4831838208⟩,29,false⟩,⟨⟨14765586994,8707129344⟩,14,false⟩,⟨⟨2239994234386,1320903770112⟩,26,false⟩,⟨⟨118124695954,69657034752⟩,17,true⟩,⟨⟨1728390610,1019215872⟩,22,true⟩,⟨⟨1024231474,603979776⟩,26,true⟩,⟨⟨18436166578,10871635968⟩,27,false⟩,⟨⟨1093747186,644972544⟩,15,false⟩,⟨⟨294978664882,173946175488⟩,31,false⟩,⟨⟨884936025010,521838526464⟩,31,false⟩,⟨⟨49163112370,28991029248⟩,30,true⟩,⟨⟨512115634,301989888⟩,25,false⟩,⟨⟨48010834,28311552⟩,20,false⟩,⟨⟨4096924498,2415919104⟩,28,false⟩,⟨⟨576129970,339738624⟩,22,true⟩]) (by decide +kernel) t below

private theorem node81_7 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (32626+373248*z)) : Q P (32626+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 32626+373248*z=32626+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_7 inv _ below
  · have e : 32626+373248*z=405874+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_88 inv _ below
  · have e : 32626+373248*z=779122+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_169 inv _ below

private theorem node81_34 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (157042+373248*z)) : Q P (157042+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=25) (j:=25) (by decide +kernel)
  | succ t =>
    have e : 157042+373248*(t+1)=530290+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨530290,373248⟩) (clock:=9)
      (gs:=[⟨⟨965367730,679477248⟩,23,false⟩,⟨⟨7722941842,5435817984⟩,26,false⟩,⟨⟨417038865202,293534171136⟩,27,true⟩,⟨⟨469168723378,330225942528⟩,24,false⟩,⟨⟨41189023666,28991029248⟩,30,true⟩,⟨⟨5792206258,4076863488⟩,24,true⟩,⟨⟨26815762,18874368⟩,21,false⟩,⟨⟨214526098,150994944⟩,24,true⟩,⟨⟨120670642,84934656⟩,20,false⟩,⟨⟨6864817042,4831838208⟩,29,false⟩,⟨⟨469167345586,330225942528⟩,24,false⟩,⟨⟨3432408562,2415919104⟩,28,true⟩,⟨⟨160894162,113246208⟩,22,true⟩,⟨⟨4242322,2985984⟩,12,false⟩,⟨⟨152723602,107495424⟩,14,true⟩,⟨⟨33938578,23887872⟩,15,true⟩,⟨⟨19090450,13436928⟩,11,false⟩,⟨⟨13729621042,9663676416⟩,30,false⟩,⟨⟨1030884274,725594112⟩,12,false⟩,⟨⟨15445823410,10871635968⟩,27,true⟩,⟨⟨214525234,150994944⟩,24,false⟩]) (by decide +kernel) t below

private theorem node81_61 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (281458+373248*z)) : Q P (281458+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=82) (j:=52) (by decide +kernel)
  | succ t =>
    have e : 281458+373248*(t+1)=654706+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨654706,373248⟩) (clock:=9)
      (gs:=[⟨⟨33901711282,19327352832⟩,31,false⟩,⟨⟨954562258,544195584⟩,10,false⟩,⟨⟨8238115838098,4696546738176⟩,31,false⟩,⟨⟨1029764479762,587068342272⟩,28,true⟩,⟨⟨152557700914,86973087744⟩,30,true⟩,⟨⟨12713141746,7247757312⟩,28,true⟩,⟨⟨12713141170,7247757312⟩,28,false⟩,⟨⟨101705129362,57982058496⟩,31,false⟩,⟨⟨8475427378,4831838208⟩,29,false⟩,⟨⟨25426281970,14495514624⟩,29,true⟩,⟨⟨4237710130,2415919104⟩,28,false⟩]) (by decide +kernel) t below

private theorem node27_7 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (32626+124416*z)) : Q P (32626+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 32626+124416*z=32626+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_7 inv _ below
  · have e : 32626+124416*z=157042+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_34 inv _ below
  · have e : 32626+124416*z=281458+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_61 inv _ below

private theorem node81_16 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (74098+373248*z)) : Q P (74098+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=65) (j:=176) (by decide +kernel)
  | succ t =>
    have e : 74098+373248*(t+1)=447346+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨447346,373248⟩) (clock:=9)
      (gs:=[⟨⟨1447773202,1207959552⟩,27,false⟩,⟨⟨469078517746,391378894848⟩,29,true⟩,⟨⟨5628942212914,4696546738176⟩,31,true⟩,⟨⟨916168978,764411904⟩,20,true⟩,⟨⟨11582185618,9663676416⟩,30,true⟩,⟨⟨104239670194,86973087744⟩,30,false⟩,⟨⟨4343319442,3623878656⟩,27,false⟩,⟨⟨156359499922,130459631616⟩,29,true⟩,⟨⟨34746555538,28991029248⟩,30,true⟩,⟨⟨8686639666,7247757312⟩,28,true⟩,⟨⟨104239679410,86973087744⟩,30,true⟩,⟨⟨101796562,84934656⟩,20,true⟩,⟨⟨101796274,84934656⟩,20,false⟩,⟨⟨1447768882,1207959552⟩,27,false⟩,⟨⟨4886220178,4076863488⟩,24,true⟩,⟨⟨610777522,509607936⟩,21,true⟩,⟨⟨3578770,2985984⟩,12,false⟩,⟨⟨1085825170,905969664⟩,25,true⟩,⟨⟨39089706418,32614907904⟩,27,true⟩,⟨⟨69492811186,57982058496⟩,31,false⟩,⟨⟨2814458853682,2348273369088⟩,30,true⟩,⟨⟨8686601362,7247757312⟩,28,false⟩,⟨⟨69492810898,57982058496⟩,31,false⟩,⟨⟨104239215154,86973087744⟩,30,true⟩,⟨⟨2171649970,1811939328⟩,26,false⟩,⟨⟨234538196914,195689447424⟩,28,false⟩,⟨⟨625435192018,521838526464⟩,31,true⟩,⟨⟨203592178,169869312⟩,21,true⟩]) (by decide +kernel) t below

private theorem node81_43 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (198514+373248*z)) : Q P (198514+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  | succ t =>
    have e : 198514+373248*(t+1)=571762+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨571762,373248⟩) (clock:=9)
      (gs:=[⟨⟨29606778802,19327352832⟩,31,false⟩,⟨⟨1199074541554,782757789696⟩,30,false⟩,⟨⟨299768635378,195689447424⟩,28,false⟩,⟨⟨569092019122,371504185344⟩,21,true⟩,⟨⟨189697339954,123834728448⟩,21,false⟩,⟨⟨505859573170,330225942528⟩,24,true⟩,⟨⟨599537272114,391378894848⟩,29,false⟩,⟨⟨44410168306,28991029248⟩,30,true⟩,⟨⟨48790450,31850496⟩,17,true⟩,⟨⟨115651378,75497472⟩,23,false⟩,⟨⟨46312786,30233088⟩,9,false⟩,⟨⟨1561293586,1019215872⟩,22,false⟩,⟨⟨84309853618,55037657088⟩,23,false⟩,⟨⟨1387816498,905969664⟩,25,true⟩,⟨⟨6245174674,4076863488⟩,24,true⟩,⟨⟨780646834,509607936⟩,21,true⟩,⟨⟨4574098,2985984⟩,12,false⟩,⟨⟨1387815058,905969664⟩,25,true⟩,⟨⟨49961342386,32614907904⟩,27,true⟩,⟨⟨88820164018,57982058496⟩,31,false⟩,⟨⟨3597216643378,2348273369088⟩,30,true⟩,⟨⟨11102520466,7247757312⟩,28,false⟩,⟨⟨88820163730,57982058496⟩,31,false⟩,⟨⟨133230244402,86973087744⟩,30,true⟩,⟨⟨2775629746,1811939328⟩,26,false⟩,⟨⟨299768012722,195689447424⟩,28,false⟩,⟨⟨799381367506,521838526464⟩,31,true⟩,⟨⟨260215282,169869312⟩,21,true⟩]) (by decide +kernel) t below

private theorem node81_70 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (322930+373248*z)) : Q P (322930+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=22) (j:=22) (by decide +kernel)
  | succ t =>
    have e : 322930+373248*(t+1)=696178+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨696178,373248⟩) (clock:=9)
      (gs:=[⟨⟨1126537138,603979776⟩,26,false⟩,⟨⟨324442696114,173946175488⟩,31,true⟩,⟨⟨6759222706,3623878656⟩,27,false⟩,⟨⟨162221364658,86973087744⟩,30,true⟩,⟨⟨8554642354,4586471424⟩,21,true⟩,⟨⟨22812379570,12230590464⟩,24,false⟩,⟨⟨108147576754,57982058496⟩,31,true⟩,⟨⟨4506145714,2415919104⟩,28,false⟩,⟨⟨11086808312242,5944066965504⟩,25,true⟩,⟨⟨2919982436146,1565515579392⟩,31,true⟩,⟨⟨3379609234,1811939328⟩,26,false⟩,⟨⟨205311261106,110075314176⟩,24,true⟩,⟨⟨76991722930,41278242816⟩,21,true⟩,⟨⟨27036869554,14495514624⟩,29,false⟩,⟨⟨5703089554,3057647616⟩,22,true⟩,⟨⟨712886194,382205952⟩,19,true⟩]) (by decide +kernel) t below

private theorem node27_16 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (74098+124416*z)) : Q P (74098+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 74098+124416*z=74098+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_16 inv _ below
  · have e : 74098+124416*z=198514+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_43 inv _ below
  · have e : 74098+124416*z=322930+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_70 inv _ below

private theorem node27_25 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (115570+124416*z)) : Q P (115570+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=36) (j:=55) (by decide +kernel)
  | succ t =>
    have e : 115570+124416*(t+1)=239986+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨239986,124416⟩) (clock:=9)
      (gs:=[⟨⟨436885426,226492416⟩,23,false⟩,⟨⟨3495083410,1811939328⟩,26,false⟩,⟨⟨1165027762,603979776⟩,26,false⟩,⟨⟨2621312434,1358954496⟩,24,true⟩,⟨⟨2330054578,1207959552⟩,27,false⟩,⟨⟨55921310002,28991029248⟩,30,false⟩,⟨⟨436885138,226492416⟩,23,false⟩,⟨⟨54610642,28311552⟩,20,true⟩,⟨⟨54610354,28311552⟩,20,false⟩,⟨⟨37280647090,19327352832⟩,31,false⟩,⟨⟨4660080562,2415919104⟩,28,true⟩,⟨⟨1919890,995328⟩,12,false⟩,⟨⟨69116050,35831808⟩,14,true⟩,⟨⟨15359122,7962624⟩,15,true⟩,⟨⟨18640287154,9663676416⟩,30,false⟩,⟨⟨1310645170,679477248⟩,23,true⟩,⟨⟨291254194,150994944⟩,24,false⟩,⟨⟨2211711922,1146617856⟩,19,true⟩,⟨⟨2948949298,1528823808⟩,21,true⟩,⟨⟨109220338,56623104⟩,21,true⟩]) (by decide +kernel) t below

private theorem node9_7 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (32626+41472*z)) : Q P (32626+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 32626+41472*z=32626+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_7 inv _ below
  · have e : 32626+41472*z=74098+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_16 inv _ below
  · have e : 32626+41472*z=115570+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_25 inv _ below

private theorem node3_1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (4978+13824*z)) : Q P (4978+13824*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4978+13824*z=4978+41472*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_1 inv _ below
  · have e : 4978+13824*z=18802+41472*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_4 inv _ below
  · have e : 4978+13824*z=32626+41472*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_7 inv _ below

private theorem node27_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (9586+124416*z)) : Q P (9586+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=40) (j:=78) (by decide +kernel)
  | succ t =>
    have e : 9586+124416*(t+1)=134002+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨134002,124416⟩) (clock:=9)
      (gs:=[⟨⟨5204202418,4831838208⟩,29,false⟩,⟨⟨210770197426,195689447424⟩,28,false⟩,⟨⟨44459338546,41278242816⟩,21,true⟩,⟨⟨5854727602,5435817984⟩,26,false⟩,⟨⟨2195524018,2038431744⟩,23,false⟩,⟨⟨823321522,764411904⟩,20,true⟩,⟨⟨1097762194,1019215872⟩,22,true⟩,⟨⟨365920786,339738624⟩,22,false⟩,⟨⟨19759722418,18345885696⟩,23,true⟩,⟨⟨81315730,75497472⟩,23,true⟩,⟨⟨162629938,150994944⟩,24,false⟩,⟨⟨1301039506,1207959552⟩,27,false⟩,⟨⟨10408316050,9663676416⟩,30,true⟩,⟨⟨463114162,429981696⟩,16,true⟩,⟨⟨81314866,75497472⟩,23,false⟩,⟨⟨11709342514,10871635968⟩,27,false⟩,⟨⟨10854226,10077696⟩,9,true⟩,⟨⟨1463668210,1358954496⟩,24,true⟩,⟨⟨1072018,995328⟩,12,false⟩,⟨⟨38592658,35831808⟩,14,true⟩,⟨⟨650516626,603979776⟩,26,false⟩,⟨⟨81314578,75497472⟩,23,true⟩,⟨⟨487886770,452984832⟩,24,false⟩,⟨⟨2602062802,2415919104⟩,28,true⟩,⟨⟨52691771602,48922361856⟩,26,false⟩,⟨⟨62449507090,57982058496⟩,31,true⟩,⟨⟨187348521682,173946175488⟩,31,true⟩,⟨⟨31224753586,28991029248⟩,30,false⟩]) (by decide +kernel) t below

private theorem node81_11 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (51058+373248*z)) : Q P (51058+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=97) (j:=124) (by decide +kernel)
  | succ t =>
    have e : 51058+373248*(t+1)=424306+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨424306,373248⟩) (clock:=9)
      (gs:=[⟨⟨42912658,37748736⟩,22,false⟩,⟨⟨122200498,107495424⟩,14,false⟩,⟨⟨3089711314,2717908992⟩,25,false⟩,⟨⟨1466405938,1289945088⟩,16,false⟩,⟨⟨49435380370,43486543872⟩,29,false⟩,⟨⟨32956919218,28991029248⟩,30,false⟩,⟨⟨12358844722,10871635968⟩,27,true⟩,⟨⟨8239229938,7247757312⟩,28,true⟩,⟨⟨32956919794,28991029248⟩,30,true⟩,⟨⟨64368946,56623104⟩,21,false⟩,⟨⟨24717673522,21743271936⟩,28,false⟩,⟨⟨1373203378,1207959552⟩,27,false⟩,⟨⟨2059805170,1811939328⟩,26,false⟩,⟨⟨4634562034,4076863488⟩,24,true⟩,⟨⟨1373202226,1207959552⟩,27,false⟩,⟨⟨5213877202,4586471424⟩,21,false⟩,⟨⟨23462447410,20639121408⟩,20,true⟩,⟨⟨10985617810,9663676416⟩,30,true⟩,⟨⟨289659826,254803968⟩,20,true⟩,⟨⟨1544851378,1358954496⟩,24,false⟩,⟨⟨4119603634,3623878656⟩,27,true⟩]) (by decide +kernel) t below

private theorem node81_38 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (175474+373248*z)) : Q P (175474+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=29) (j:=64) (by decide +kernel)
  | succ t =>
    have e : 175474+373248*(t+1)=548722+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨548722,373248⟩) (clock:=9)
      (gs:=[⟨⟨10655143858,7247757312⟩,28,false⟩,⟨⟨85241150866,57982058496⟩,31,false⟩,⟨⟨28413716914,19327352832⟩,31,false⟩,⟨⟨998919730,679477248⟩,23,false⟩,⟨⟨85241148850,57982058496⟩,31,false⟩,⟨⟨7103426482,4831838208⟩,29,false⟩,⟨⟨5993516530,4076863488⟩,24,true⟩,⟨⟨3551709106,2415919104⟩,28,false⟩,⟨⟨28413672850,19327352832⟩,31,false⟩,⟨⟨1997836210,1358954496⟩,24,false⟩,⟨⟨5327563186,3623878656⟩,27,true⟩]) (by decide +kernel) t below

private theorem node243_65 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (299890+1119744*z)) : Q P (299890+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=44) (j:=58) (by decide +kernel)
  | succ t =>
    have e : 299890+1119744*(t+1)=1419634+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1419634,1119744⟩) (clock:=9)
      (gs:=[⟨⟨191434546,150994944⟩,24,false⟩,⟨⟨82699732018,65229815808⟩,28,true⟩,⟨⟨215363890,169869312⟩,21,true⟩,⟨⟨55133158834,43486543872⟩,29,true⟩,⟨⟨9188859826,7247757312⟩,28,true⟩,⟨⟨12251810098,9663676416⟩,30,false⟩,⟨⟨430727698,339738624⟩,22,true⟩,⟨⟨4594427794,3623878656⟩,27,false⟩,⟨⟨330798801106,260919263232⟩,30,true⟩,⟨⟨330798800818,260919263232⟩,30,false⟩,⟨⟨969137074,764411904⟩,20,true⟩,⟨⟨27566559154,21743271936⟩,28,false⟩,⟨⟨24503607442,19327352832⟩,31,false⟩]) (by decide +kernel) t below

private theorem node243_146 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (673138+1119744*z)) : Q P (673138+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=199) (j:=123) (by decide +kernel)
  | succ t =>
    have e : 673138+1119744*(t+1)=1792882+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1792882,1119744⟩) (clock:=9)
      (gs:=[⟨⟨15473029042,9663676416⟩,30,false⟩,⟨⟨23209543666,14495514624⟩,29,true⟩,⟨⟨313328840626,195689447424⟩,28,true⟩,⟨⟨69628632562,43486543872⟩,29,false⟩]) (by decide +kernel) t below

private theorem node243_227 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1046386+1119744*z)) : Q P (1046386+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=51) (j:=51) (by decide +kernel)
  | succ t =>
    have e : 1046386+1119744*(t+1)=2166130+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2166130,1119744⟩) (clock:=9)
      (gs:=[⟨⟨2336782258,1207959552⟩,27,false⟩,⟨⟨4990764466,2579890176⟩,17,true⟩,⟨⟨1478745010,764411904⟩,20,true⟩,⟨⟨7886639026,4076863488⟩,24,false⟩,⟨⟨21031037362,10871635968⟩,27,true⟩]) (by decide +kernel) t below

private theorem node81_65 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (299890+373248*z)) : Q P (299890+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 299890+373248*z=299890+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_65 inv _ below
  · have e : 299890+373248*z=673138+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_146 inv _ below
  · have e : 299890+373248*z=1046386+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_227 inv _ below

private theorem node27_11 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (51058+124416*z)) : Q P (51058+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 51058+124416*z=51058+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_11 inv _ below
  · have e : 51058+124416*z=175474+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_38 inv _ below
  · have e : 51058+124416*z=299890+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_65 inv _ below

private theorem node27_20 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (92530+124416*z)) : Q P (92530+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=42) (j:=42) (by decide +kernel)
  | succ t =>
    have e : 92530+124416*(t+1)=216946+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨216946,124416⟩) (clock:=9)
      (gs:=[⟨⟨263292850,150994944⟩,24,false⟩,⟨⟨18957085426,10871635968⟩,27,false⟩,⟨⟨12638056978,7247757312⟩,28,true⟩,⟨⟨11996280658,6879707136⟩,20,false⟩,⟨⟨454970051506,260919263232⟩,30,false⟩,⟨⟨50552221618,28991029248⟩,30,false⟩,⟨⟨28435624498,16307453952⟩,26,false⟩,⟨⟨4094729921458,2348273369088⟩,30,true⟩,⟨⟨341227492786,195689447424⟩,28,false⟩,⟨⟨8189459826994,4696546738176⟩,31,false⟩,⟨⟨9478541458,5435817984⟩,26,false⟩,⟨⟨789876658,452984832⟩,24,false⟩,⟨⟨2665833778,1528823808⟩,21,true⟩,⟨⟨151656326578,86973087744⟩,30,false⟩,⟨⟨65823058,37748736⟩,22,true⟩,⟨⟨71977518514,41278242816⟩,21,true⟩,⟨⟨303312670642,173946175488⟩,31,true⟩]) (by decide +kernel) t below

private theorem node9_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (9586+41472*z)) : Q P (9586+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9586+41472*z=9586+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_2 inv _ below
  · have e : 9586+41472*z=51058+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_11 inv _ below
  · have e : 9586+41472*z=92530+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_20 inv _ below

private theorem node81_5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (23410+373248*z)) : Q P (23410+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=28) (j:=28) (by decide +kernel)
  | succ t =>
    have e : 23410+373248*(t+1)=396658+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨396658,373248⟩) (clock:=9)
      (gs:=[⟨⟨5134898098,4831838208⟩,29,false⟩,⟨⟨5134897810,4831838208⟩,29,false⟩,⟨⟨641862226,603979776⟩,26,true⟩,⟨⟨11553519250,10871635968⟩,27,false⟩,⟨⟨1444189906,1358954496⟩,24,true⟩,⟨⟨3655605682,3439853568⟩,19,false⟩,⟨⟨61618768786,57982058496⟩,31,false⟩,⟨⟨30809383858,28991029248⟩,30,false⟩,⟨⟨184856303026,173946175488⟩,31,true⟩,⟨⟨361046962,339738624⟩,22,false⟩]) (by decide +kernel) t below

private theorem node243_32 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (147826+1119744*z)) : Q P (147826+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=62) (j:=76) (by decide +kernel)
  | succ t =>
    have e : 147826+1119744*(t+1)=1267570+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1267570,1119744⟩) (clock:=9)
      (gs:=[⟨⟨12306904498,10871635968⟩,27,false⟩,⟨⟨20767902130,18345885696⟩,23,false⟩,⟨⟨7787963314,6879707136⟩,20,true⟩,⟨⟨10383951250,9172942848⟩,22,true⟩,⟨⟨98455243186,86973087744⟩,30,true⟩,⟨⟨341858098,301989888⟩,25,false⟩,⟨⟨110762025778,97844723712⟩,27,false⟩,⟨⟨102673234,90699264⟩,9,true⟩,⟨⟨13845253618,12230590464⟩,24,true⟩,⟨⟨10140562,8957952⟩,12,false⟩,⟨⟨1538360722,1358954496⟩,24,false⟩,⟨⟨65636721298,57982058496⟩,31,false⟩,⟨⟨15575901490,13759414272⟩,21,false⟩,⟨⟨11681926066,10319560704⟩,19,false⟩,⟨⟨3076721074,2717908992⟩,25,false⟩]) (by decide +kernel) t below

private theorem node243_113 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (521074+1119744*z)) : Q P (521074+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=22) (j:=22) (by decide +kernel)
  | succ t =>
    have e : 521074+1119744*(t+1)=1640818+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1640818,1119744⟩) (clock:=9)
      (gs:=[⟨⟨3540174130,2415919104⟩,28,true⟩,⟨⟨127446272434,86973087744⟩,30,true⟩,⟨⟨221260690,150994944⟩,24,false⟩,⟨⟨63723079090,43486543872⟩,29,true⟩,⟨⟨1680198418,1146617856⟩,19,false⟩,⟨⟨14160684466,9663676416⟩,30,true⟩,⟨⟨13126546,8957952⟩,12,false⟩,⟨⟨1991345554,1358954496⟩,24,false⟩,⟨⟨84964074130,57982058496⟩,31,false⟩,⟨⟨20162372914,13759414272⟩,21,false⟩,⟨⟨15121779634,10319560704⟩,19,false⟩,⟨⟨3982690738,2717908992⟩,25,false⟩]) (by decide +kernel) t below

private theorem node243_194 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (894322+1119744*z)) : Q P (894322+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=60) (j:=117) (by decide +kernel)
  | succ t =>
    have e : 894322+1119744*(t+1)=2014066+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨2014066,1119744⟩) (clock:=9)
      (gs:=[⟨⟨135796114,75497472⟩,23,false⟩,⟨⟨34763805586,19327352832⟩,31,true⟩]) (by decide +kernel) t below

private theorem node81_32 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (147826+373248*z)) : Q P (147826+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 147826+373248*z=147826+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_32 inv _ below
  · have e : 147826+373248*z=521074+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_113 inv _ below
  · have e : 147826+373248*z=894322+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_194 inv _ below

private theorem node81_59 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (272242+373248*z)) : Q P (272242+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=71) (j:=55) (by decide +kernel)
  | succ t =>
    have e : 272242+373248*(t+1)=645490+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨645490,373248⟩) (clock:=9)
      (gs:=[⟨⟨8160274,4718592⟩,19,false⟩,⟨⟨451230525874,260919263232⟩,30,true⟩,⟨⟨1321964434,764411904⟩,20,true⟩,⟨⟨522257554,301989888⟩,25,true⟩,⟨⟨42302863666,24461180928⟩,25,true⟩,⟨⟨4700318194,2717908992⟩,25,true⟩,⟨⟨587539378,339738624⟩,22,false⟩]) (by decide +kernel) t below

private theorem node27_5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (23410+124416*z)) : Q P (23410+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 23410+124416*z=23410+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_5 inv _ below
  · have e : 23410+124416*z=147826+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_32 inv _ below
  · have e : 23410+124416*z=272242+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_59 inv _ below

private theorem node81_14 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (64882+373248*z)) : Q P (64882+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=40) (j:=67) (by decide +kernel)
  | succ t =>
    have e : 64882+373248*(t+1)=438130+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨438130,373248⟩) (clock:=9)
      (gs:=[⟨⟨2835897778,2415919104⟩,28,false⟩,⟨⟨51046159762,43486543872⟩,29,false⟩,⟨⟨5512985221042,4696546738176⟩,31,false⟩,⟨⟨68061545938,57982058496⟩,31,true⟩,⟨⟨612553913650,521838526464⟩,31,true⟩,⟨⟨141954994,120932352⟩,11,true⟩,⟨⟨88621714,75497472⟩,23,false⟩,⟨⟨708973714,603979776⟩,26,true⟩,⟨⟨6380763058,5435817984⟩,26,false⟩,⟨⟨51046104466,43486543872⟩,29,false⟩,⟨⟨17015368114,14495514624⟩,29,false⟩,⟨⟨708971410,603979776⟩,26,false⟩,⟨⟨25522970770,21743271936⟩,28,true⟩,⟨⟨5671771282,4831838208⟩,29,true⟩,⟨⟨459413476786,391378894848⟩,29,false⟩,⟨⟨153137825074,130459631616⟩,29,false⟩,⟨⟨172280053234,146767085568⟩,26,true⟩,⟨⟨204183766450,173946175488⟩,31,false⟩,⟨⟨354485170,301989888⟩,25,false⟩,⟨⟨398795698,339738624⟩,22,false⟩]) (by decide +kernel) t below

private theorem node81_41 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (189298+373248*z)) : Q P (189298+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=34) (j:=34) (by decide +kernel)
  | succ t =>
    have e : 189298+373248*(t+1)=562546+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨562546,373248⟩) (clock:=9)
      (gs:=[⟨⟨1536133042,1019215872⟩,22,false⟩,⟨⟨12289064338,8153726976⟩,25,false⟩,⟨⟨1365451570,905969664⟩,25,false⟩,⟨⟨11665010098,7739670528⟩,17,false⟩,⟨⟨10923612562,7247757312⟩,28,true⟩,⟨⟨65541674386,43486543872⟩,29,false⟩,⟨⟨7078500800434,4696546738176⟩,31,false⟩,⟨⟨87388898770,57982058496⟩,31,true⟩,⟨⟨786500089138,521838526464⟩,31,true⟩,⟨⟨182265778,120932352⟩,11,true⟩,⟨⟨170681266,113246208⟩,22,false⟩,⟨⟨1024087474,679477248⟩,23,false⟩,⟨⟨131083196338,86973087744⟩,30,false⟩,⟨⟨2730899890,1811939328⟩,26,true⟩,⟨⟨192016306,127401984⟩,19,false⟩,⟨⟨1820598994,1207959552⟩,27,false⟩,⟨⟨10368880210,6879707136⟩,20,true⟩,⟨⟨1152097714,764411904⟩,20,false⟩,⟨⟨16385390002,10871635968⟩,27,true⟩,⟨⟨7282382770,4831838208⟩,29,false⟩,⟨⟨87388593202,57982058496⟩,31,true⟩,⟨⟨16385361202,10871635968⟩,27,false⟩,⟨⟨910297810,603979776⟩,26,false⟩,⟨⟨910297522,603979776⟩,26,false⟩,⟨⟨2048169394,1358954496⟩,24,false⟩,⟨⟨10923570226,7247757312⟩,28,true⟩,⟨⟨32002642,21233664⟩,18,false⟩,⟨⟨393248467378,260919263232⟩,30,false⟩,⟨⟨2730892114,1811939328⟩,26,false⟩,⟨⟨384031666,254803968⟩,20,true⟩,⟨⟨512041906,339738624⟩,22,false⟩]) (by decide +kernel) t below

private theorem node81_68 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (313714+373248*z)) : Q P (313714+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=68) (j:=52) (by decide +kernel)
  | succ t =>
    have e : 313714+373248*(t+1)=686962+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨686962,373248⟩) (clock:=9)
      (gs:=[⟨⟨555813298,301989888⟩,25,false⟩,⟨⟨1250579890,679477248⟩,23,false⟩,⟨⟨160074225586,86973087744⟩,30,false⟩,⟨⟨3334879666,1811939328⟩,26,true⟩,⟨⟨11255220658,6115295232⟩,23,false⟩,⟨⟨4220707762,2293235712⟩,20,true⟩,⟨⟨5627610514,3057647616⟩,22,true⟩,⟨⟨1111626802,603979776⟩,26,true⟩,⟨⟨8892997426,4831838208⟩,29,false⟩,⟨⟨8643993505714,4696546738176⟩,31,true⟩,⟨⟨2223249202,1207959552⟩,27,false⟩,⟨⟨720332740018,391378894848⟩,29,false⟩,⟨⟨240110912818,130459631616⟩,29,false⟩,⟨⟨270124776946,146767085568⟩,26,true⟩,⟨⟨320147883442,173946175488⟩,31,false⟩,⟨⟨2223248338,1207959552⟩,27,true⟩,⟨⟨39080530,21233664⟩,18,false⟩,⟨⟨480221555122,260919263232⟩,30,false⟩,⟨⟨3334871890,1811939328⟩,26,false⟩,⟨⟨277905970,150994944⟩,24,true⟩,⟨⟨625288114,339738624⟩,22,false⟩]) (by decide +kernel) t below

private theorem node27_14 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (64882+124416*z)) : Q P (64882+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 64882+124416*z=64882+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_14 inv _ below
  · have e : 64882+124416*z=189298+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_41 inv _ below
  · have e : 64882+124416*z=313714+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_68 inv _ below

private theorem node27_23 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (106354+124416*z)) : Q P (106354+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=64) (j:=72) (by decide +kernel)
  | succ t =>
    have e : 106354+124416*(t+1)=230770+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨230770,124416⟩) (clock:=9)
      (gs:=[⟨⟨560140210,301989888⟩,25,false⟩,⟨⟨272228144050,146767085568⟩,26,false⟩,⟨⟨408342216178,220150628352⟩,25,true⟩,⟨⟨161320381714,86973087744⟩,30,false⟩,⟨⟨4481121682,2415919104⟩,28,false⟩,⟨⟨224309170,120932352⟩,11,false⟩,⟨⟨322640889490,173946175488⟩,31,false⟩,⟨⟨35848987570,19327352832⟩,31,true⟩,⟨⟨236309266,127401984⟩,19,true⟩,⟨⟨20165059378,10871635968⟩,27,false⟩,⟨⟨18692434,10077696⟩,9,true⟩,⟨⟨2520632818,1358954496⟩,24,true⟩,⟨⟨3360839986,1811939328⟩,26,true⟩,⟨⟨322640640946,173946175488⟩,31,false⟩,⟨⟨35848959922,19327352832⟩,31,true⟩,⟨⟨210052018,113246208⟩,22,false⟩]) (by decide +kernel) t below

private theorem node9_5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (23410+41472*z)) : Q P (23410+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 23410+41472*z=23410+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_5 inv _ below
  · have e : 23410+41472*z=64882+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_14 inv _ below
  · have e : 23410+41472*z=106354+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_23 inv _ below

private theorem node27_8 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (37234+124416*z)) : Q P (37234+124416*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=48) (j:=48) (by decide +kernel)
  | succ t =>
    have e : 37234+124416*(t+1)=161650+124416*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨161650,124416⟩) (clock:=9)
      (gs:=[⟨⟨784743346,603979776⟩,26,true⟩,⟨⟨508513841074,391378894848⟩,29,false⟩,⟨⟨25111794610,19327352832⟩,31,true⟩,⟨⟨784737586,603979776⟩,26,false⟩,⟨⟨6102119486386,4696546738176⟩,31,false⟩,⟨⟨678013273522,521838526464⟩,31,false⟩,⟨⟨84751659154,65229815808⟩,28,true⟩,⟨⟨10593957394,8153726976⟩,25,true⟩,⟨⟨55176850,42467328⟩,19,false⟩,⟨⟨441414802,339738624⟩,22,true⟩,⟨⟨6277894066,4831838208⟩,29,false⟩,⟨⟨13093714,10077696⟩,9,true⟩,⟨⟨1765658098,1358954496⟩,24,true⟩,⟨⟨1293202,995328⟩,12,false⟩,⟨⟨6277871026,4831838208⟩,29,false⟩,⟨⟨784733842,603979776⟩,26,true⟩,⟨⟨7062604210,5435817984⟩,26,false⟩,⟨⟨84751249330,65229815808⟩,28,false⟩,⟨⟨1986357394,1528823808⟩,21,false⟩,⟨⟨248294674,191102976⟩,18,true⟩,⟨⟨2354200498,1811939328⟩,26,false⟩,⟨⟨56500812082,43486543872⟩,29,true⟩,⟨⟨4708400050,3623878656⟩,27,false⟩,⟨⟨3138932530,2415919104⟩,28,false⟩,⟨⟨3531299122,2717908992⟩,25,false⟩,⟨⟨392366386,301989888⟩,25,false⟩,⟨⟨127126712242,97844723712⟩,27,false⟩,⟨⟨1569465586,1207959552⟩,27,true⟩]) (by decide +kernel) t below

private theorem node81_17 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (78706+373248*z)) : Q P (78706+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=64) (j:=29) (by decide +kernel)
  | succ t =>
    have e : 78706+373248*(t+1)=451954+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨451954,373248⟩) (clock:=9)
      (gs:=[⟨⟨23403009970,19327352832⟩,31,false⟩,⟨⟨168691935538,139314069504⟩,18,true⟩,⟨⟨70209029170,57982058496⟩,31,false⟩,⟨⟨23403009682,19327352832⟩,31,false⟩,⟨⟨731343250,603979776⟩,26,false⟩,⟨⟨5850746002,4831838208⟩,29,true⟩,⟨⟨17552238994,14495514624⟩,29,true⟩,⟨⟨4388047282,3623878656⟩,27,false⟩,⟨⟨14809659634,12230590464⟩,24,true⟩,⟨⟨52656567346,43486543872⟩,29,true⟩,⟨⟨23402918962,19327352832⟩,31,true⟩,⟨⟨154267282,127401984⟩,19,false⟩,⟨⟨1234138258,1019215872⟩,22,true⟩,⟨⟨731340946,603979776⟩,26,true⟩,⟨⟨3291034546,2717908992⟩,25,true⟩,⟨⟨2194021810,1811939328⟩,26,true⟩,⟨⟨8570386,7077888⟩,18,false⟩,⟨⟨23402867410,19327352832⟩,31,false⟩,⟨⟨23402867122,19327352832⟩,31,false⟩]) (by decide +kernel) t below

private theorem node81_44 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (203122+373248*z)) : Q P (203122+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=40) (j:=156) (by decide +kernel)
  | succ t =>
    have e : 203122+373248*(t+1)=576370+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨576370,373248⟩) (clock:=9)
      (gs:=[⟨⟨4197013426,2717908992⟩,25,false⟩,⟨⟨28329840658,18345885696⟩,23,true⟩,⟨⟨11192035762,7247757312⟩,28,false⟩,⟨⟨786939922,509607936⟩,21,false⟩,⟨⟨1813109575474,1174136684544⟩,29,false⟩,⟨⟨2417479433650,1565515579392⟩,31,false⟩,⟨⟨3730678066,2415919104⟩,28,false⟩,⟨⟨87437746,56623104⟩,21,false⟩,⟨⟨1865335186,1207959552⟩,27,false⟩,⟨⟨8394008338,5435817984⟩,26,true⟩,⟨⟨134304134194,86973087744⟩,30,true⟩,⟨⟨29845363186,19327352832⟩,31,false⟩,⟨⟨6295506418,4076863488⟩,24,true⟩,⟨⟨2798001586,1811939328⟩,26,true⟩,⟨⟨3730665394,2415919104⟩,28,false⟩,⟨⟨87437458,56623104⟩,21,false⟩]) (by decide +kernel) t below

private theorem node81_71 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (327538+373248*z)) : Q P (327538+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=41) (j:=60) (by decide +kernel)
  | succ t =>
    have e : 327538+373248*(t+1)=700786+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨700786,373248⟩) (clock:=9)
      (gs:=[⟨⟨566996914,301989888⟩,25,false⟩,⟨⟨30617838514,16307453952⟩,26,false⟩,⟨⟨1362329362,725594112⟩,12,false⟩,⟨⟨61235676946,32614907904⟩,27,true⟩,⟨⟨36287808562,19327352832⟩,31,true⟩,⟨⟨3401981362,1811939328⟩,26,true⟩,⟨⟨13288978,7077888⟩,18,false⟩,⟨⟨3827225746,2038431744⟩,23,true⟩,⟨⟨551120510386,293534171136⟩,27,true⟩,⟨⟨310005287218,165112971264⟩,23,true⟩,⟨⟨59800402,31850496⟩,17,true⟩,⟨⟨106311826,56623104⟩,21,false⟩]) (by decide +kernel) t below

private theorem node27_17 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (78706+124416*z)) : Q P (78706+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 78706+124416*z=78706+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_17 inv _ below
  · have e : 78706+124416*z=203122+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_44 inv _ below
  · have e : 78706+124416*z=327538+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_71 inv _ below

private theorem node243_26 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (120178+1119744*z)) : Q P (120178+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=44) (j:=114) (by decide +kernel)
  | succ t =>
    have e : 120178+1119744*(t+1)=1239922+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1239922,1119744⟩) (clock:=9)
      (gs:=[⟨⟨564303250,509607936⟩,21,false⟩,⟨⟨144461632402,130459631616⟩,29,true⟩,⟨⟨32102583346,28991029248⟩,30,false⟩,⟨⟨846454834,764411904⟩,20,true⟩,⟨⟨20314917298,18345885696⟩,23,false⟩,⟨⟨7618094002,6879707136⟩,20,true⟩,⟨⟨10157458834,9172942848⟩,22,true⟩,⟨⟨4012823314,3623878656⟩,27,true⟩,⟨⟨21401700274,19327352832⟩,31,false⟩,⟨⟨9028842418,8153726976⟩,25,true⟩,⟨⟨334401490,301989888⟩,25,true⟩,⟨⟨5350423474,4831838208⟩,29,false⟩,⟨⟨8025635314,7247757312⟩,28,true⟩,⟨⟨18057679858,16307453952⟩,26,true⟩,⟨⟨48153812914,43486543872⟩,29,true⟩,⟨⟨5350422322,4831838208⟩,29,false⟩,⟨⟨24076899730,21743271936⟩,28,false⟩,⟨⟨866768390290,782757789696⟩,30,true⟩,⟨⟨1733536780210,1565515579392⟩,31,true⟩]) (by decide +kernel) t below

private theorem node243_107 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (493426+1119744*z)) : Q P (493426+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=34) (j:=34) (by decide +kernel)
  | succ t =>
    have e : 493426+1119744*(t+1)=1613170+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1613170,1119744⟩) (clock:=9)
      (gs:=[⟨⟨870129586,603979776⟩,26,false⟩,⟨⟨6961036690,4831838208⟩,29,false⟩,⟨⟨13922073010,9663676416⟩,30,true⟩,⟨⟨5220777394,3623878656⟩,27,true⟩,⟨⟨3480517522,2415919104⟩,28,false⟩,⟨⟨140960960434,97844723712⟩,27,true⟩,⟨⟨108766162,75497472⟩,23,false⟩,⟨⟨13922068978,9663676416⟩,30,true⟩,⟨⟨870129298,603979776⟩,26,false⟩,⟨⟨6961034386,4831838208⟩,29,true⟩]) (by decide +kernel) t below

private theorem node243_188 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (866674+1119744*z)) : Q P (866674+1119744*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=50) (j:=69) (by decide +kernel)
  | succ t =>
    have e : 866674+1119744*(t+1)=1986418+1119744*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1986418,1119744⟩) (clock:=9)
      (gs:=[⟨⟨267863986,150994944⟩,24,false⟩,⟨⟨28929310642,16307453952⟩,26,false⟩,⟨⟨694303455538,391378894848⟩,29,true⟩,⟨⟨57858620338,32614907904⟩,27,false⟩,⟨⟨34286588722,19327352832⟩,31,false⟩]) (by decide +kernel) t below

private theorem node81_26 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (120178+373248*z)) : Q P (120178+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 120178+373248*z=120178+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_26 inv _ below
  · have e : 120178+373248*z=493426+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_107 inv _ below
  · have e : 120178+373248*z=866674+1119744*(z/3) := by omega
    rw [e] at below ⊢
    exact node243_188 inv _ below

private theorem node81_53 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (244594+373248*z)) : Q P (244594+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=40) (j:=86) (by decide +kernel)
  | succ t =>
    have e : 244594+373248*(t+1)=617842+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨617842,373248⟩) (clock:=9)
      (gs:=[⟨⟨5998657330,3623878656⟩,27,false⟩,⟨⟨461217079090,278628139008⟩,19,false⟩,⟨⟨5830694925778,3522410053632⟩,29,false⟩,⟨⟨485891243794,293534171136⟩,27,false⟩,⟨⟨1943564973490,1174136684544⟩,29,false⟩,⟨⟨30368202706,18345885696⟩,23,false⟩,⟨⟨364418432434,220150628352⟩,25,false⟩,⟨⟨71983887922,43486543872⟩,29,false⟩,⟨⟨249944050,150994944⟩,24,false⟩,⟨⟨30368202130,18345885696⟩,23,false⟩,⟨⟨2591419881394,1565515579392⟩,31,false⟩,⟨⟨23994628498,14495514624⟩,29,true⟩,⟨⟨95978506546,57982058496⟩,31,false⟩,⟨⟨1943564757778,1174136684544⟩,29,false⟩,⟨⟨26993954962,16307453952⟩,26,false⟩,⟨⟨1999550386,1207959552⟩,27,false⟩,⟨⟨187457842,113246208⟩,22,true⟩,⟨⟨17995955122,10871635968⟩,27,true⟩,⟨⟨215951472946,130459631616⟩,29,false⟩,⟨⟨8997978034,5435817984⟩,26,true⟩,⟨⟨11997304210,7247757312⟩,28,false⟩,⟨⟨431902951570,260919263232⟩,30,true⟩,⟨⟨863805902770,521838526464⟩,31,true⟩]) (by decide +kernel) t below

private theorem node81_80 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (369010+373248*z)) : Q P (369010+373248*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact meet inv (i:=23) (j:=88) (by decide +kernel)
  | succ t =>
    have e : 369010+373248*(t+1)=742258+373248*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨742258,373248⟩) (clock:=9)
      (gs:=[⟨⟨2402205490,1207959552⟩,27,false⟩,⟨⟨109450487602,55037657088⟩,23,false⟩,⟨⟨4432744747954,2229025112064⟩,22,true⟩,⟨⟨9339774944050,4696546738176⟩,31,false⟩,⟨⟨123131798578,61917364224⟩,20,true⟩,⟨⟨115305863410,57982058496⟩,31,false⟩,⟨⟨2026860850,1019215872⟩,22,false⟩,⟨⟨1801654066,905969664⟩,25,true⟩,⟨⟨28826469298,14495514624⟩,29,true⟩,⟨⟨4804412050,2415919104⟩,28,false⟩,⟨⟨38435296402,19327352832⟩,31,true⟩,⟨⟨8107445746,4076863488⟩,24,true⟩,⟨⟨300275506,150994944⟩,24,false⟩,⟨⟨10809917362,5435817984⟩,26,false⟩,⟨⟨38435261842,19327352832⟩,31,true⟩,⟨⟨4804407730,2415919104⟩,28,true⟩,⟨⟨246263432626,123834728448⟩,21,true⟩,⟨⟨1037752078258,521838526464⟩,31,true⟩]) (by decide +kernel) t below

private theorem node27_26 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (120178+124416*z)) : Q P (120178+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 120178+124416*z=120178+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_26 inv _ below
  · have e : 120178+124416*z=244594+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_53 inv _ below
  · have e : 120178+124416*z=369010+373248*(z/3) := by omega
    rw [e] at below ⊢
    exact node81_80 inv _ below

private theorem node9_8 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (37234+41472*z)) : Q P (37234+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 37234+41472*z=37234+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_8 inv _ below
  · have e : 37234+41472*z=78706+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_17 inv _ below
  · have e : 37234+41472*z=120178+124416*(z/3) := by omega
    rw [e] at below ⊢
    exact node27_26 inv _ below

private theorem node3_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (9586+13824*z)) : Q P (9586+13824*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9586+13824*z=9586+41472*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_2 inv _ below
  · have e : 9586+13824*z=23410+41472*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_5 inv _ below
  · have e : 9586+13824*z=37234+41472*(z/3) := by omega
    rw [e] at below ⊢
    exact node9_8 inv _ below

private theorem node1_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (370+4608*z)) : Q P (370+4608*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 370+4608*z=370+13824*(z/3) := by omega
    rw [e] at below ⊢
    exact node3_0 inv _ below
  · have e : 370+4608*z=4978+13824*(z/3) := by omega
    rw [e] at below ⊢
    exact node3_1 inv _ below
  · have e : 370+4608*z=9586+13824*(z/3) := by omega
    rw [e] at below ⊢
    exact node3_2 inv _ below


theorem ownFour_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (four : h%16=1) (below : TriplingAgreementBelowWith (weight L) P (82+288*h)) :
    Q P (82+288*h) := by
  have eq : 82+288*h=370+4608*(h/16) := by omega
  rw [eq] at below ⊢
  exact node1_0 inv _ below

theorem height_three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (big : 2^77<L) (t : ℕ) (below : TriplingAgreementBelowWith (Row224FourHeights.weight L) P (244+576*t)) :
    Q P (244+576*t) := by
  obtain ⟨i,n,idx,phase,fee⟩ := Row224HeightThreeComplete.select t
  apply Row224HeightThreeDAG.Node.pay (Row224HeightThreeTable.table_paid inv i n idx) phase
  intro c cheap row cp unit size
  exact Row224FourHeights.buy314 (D:=2^77) big t below cheap row cp unit
    (size.trans (Nat.mul_le_mul_right _ fee))
def Row314 (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    h%16 ≠ 1 → h%32 ≠ 9 → h%32768 ≠ 20871 → TriplingAgreementBelowWith (weight L) P (82+288*h) → Q P (82+288*h)

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (weight L) P (244+576*t) → Q P (244+576*t)) ∧ Row314 L P

theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2^30<L) : (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Remaining L P := by
  constructor
  · intro all
    exact ⟨fun t _ => all _ (by omega) (by omega), fun h _ _ _ _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨three,other⟩
  have lp : 0<L := by omega
  have cap (c : ℕ) : ThreeRow314Price.coefficient L price ceiling c ≤ ceiling*L^4 := by
    unfold ThreeRow314Price.coefficient
    split
    · exact (bounded c).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos lp))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (Row224FourHeights.grade_le c))
  apply (ThreeRow224Price.criterion inv (Nat.mul_pos (by decide) (Nat.pow_pos lp)) cap).mpr
  intro b liveB below
  rcases liveB.1 with ⟨k,rfl,lo⟩ | ⟨i,rfl,_⟩ | ⟨h,rfl,need⟩
  · by_cases a : k%2=0
    · have e : 244+288*k = 244+576*(k/2) := by omega
      rw [e] at below ⊢
      exact three _ below
    have old := ThreeRow314Price.below_preserved (by decide : 0<ceiling) bounded
      (by rintro ⟨_,bad⟩; omega : ¬(Live (244+288*k) ∧ (244+288*k)%288=82)) below
    by_cases d : k%4=3
    · have e : 244+288*k = 1108+1152*(k/4) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.four inv big _ old
    by_cases f : k%8=5
    · have e : 244+288*k = 1684+2304*(k/8) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.five inv big _ old
    by_cases s : k%16=9
    · have e : 244+288*k = 2836+4608*(k/16) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.six inv big _ old
    have e : 244+288*k = 532+9216*(k/32) := by omega
    rw [e] at old ⊢
    exact Row224FourHeights.seven inv big _ old
  · rcases liveB.2 with r|r <;> omega
  · by_cases eq : h % 32768 = 20871
    · exact special_paid inv eq below
    by_cases five : h%32 = 9
    · exact ownFive_paid inv five below
    by_cases four : h%16=1
    · exact ownFour_paid inv four below
    exact other h need four five eq below

theorem collatz_iff_remaining {L : ℕ} (big : 2^30<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  ⟨fun all => (residue_agreement_iff_remaining invariant big).mp
    (fun n pos _ => ⟨fun _ => all (9*n-1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (residue_agreement_iff_remaining invariant big).mpr h (10+288*k) (by omega) (by omega)⟩

theorem open_steps_iff_remaining {L : ℕ} (big : 2^30<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  ⟨fun h => (collatz_iff_remaining big).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_remaining big).mpr h)⟩


theorem collatz_iff_row {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Row314 L ReachesOne := by
  rw [collatz_iff_remaining (L:=L) (by omega)]
  refine ⟨And.right,fun row => ⟨?_,row⟩⟩
  intro t below
  exact height_three invariant big t (ThreeRow314Price.below_preserved (by decide : 0<ceiling) bounded
    (by rintro ⟨_,bad⟩; omega : ¬(Live (244+576*t) ∧ (244+576*t)%288=82)) below)

theorem open_steps_iff_row {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Row314 L ReachesOne :=
  ⟨fun h => (collatz_iff_row big).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_row big).mpr h)⟩

#print axioms ownFour_paid
#print axioms ownFive_paid
#print axioms special_paid
#print axioms collatz_iff_row
#print axioms open_steps_iff_row
end CollatzConjecture.Row314OwnFourFive

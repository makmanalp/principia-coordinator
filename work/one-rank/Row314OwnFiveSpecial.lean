import Collatz.Community.Ledger.ThreeRow314Price

namespace CollatzConjecture.Row314OwnFiveSpecial

open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def top : ℕ := 2^44
def price (b : ℕ) : ℕ :=
  if b%9216=2674 then top else if b%9437184=6010930 then 2917 else 1
noncomputable abbrev weight (L : ℕ) := ThreeRow314Price.weight L price top

theorem bounded (b : ℕ) : price b ≤ top := by unfold price; split_ifs <;> decide

private def RowForm (f : Form) : Prop := Safe f ∧ f.constant%288=82 ∧ f.slope%288=0
private instance (f : Form) : Decidable (RowForm f) := by unfold RowForm; infer_instance

private def lower (f : Form) : ℕ :=
  if f.constant%9216=2674 ∧ f.slope%9216=0 then top else
  if f.constant%9437184=6010930 ∧ f.slope%9437184=0 then 2917 else 1
private def upperPrice (f : Form) : ℕ :=
  if Avoids f.constant f.slope 9216 2674 then
    if Avoids f.constant f.slope 9437184 6010930 then 1 else 2917
  else top

private theorem lower_ok (f : Form) (t : ℕ) : lower f ≤ price (value f t) := by
  unfold lower
  split
  · rename_i h
    have q := mod_val f t _ _ h.1 h.2
    simp [price,q]
  split
  · rename_i h
    have q := mod_val f t _ _ h.1 h.2
    unfold price
    split_ifs <;> decide
  unfold price
  split_ifs <;> decide

private theorem upper_ok (f : Form) (t : ℕ) : price (value f t) ≤ upperPrice f := by
  unfold upperPrice
  split
  · rename_i hi
    have neq : value f t%9216≠2674 := avoids_at hi t
    split
    · rename_i lo
      have ne : value f t%9437184≠6010930 := avoids_at lo t
      simp [price,ne,neq]
    · unfold price
      split_ifs <;> omega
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


private theorem class0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (15448114+18874368*t)) : Q P (15448114+18874368*t) := by
  apply leaf inv (f:=⟨15448114,18874368⟩) (clock:=21)
    (gs:=[⟨⟨5498866,6718464⟩,10,false⟩,⟨⟨5630838706,6879707136⟩,20,false⟩,⟨⟨45046709650,55037657088⟩,23,false⟩,⟨⟨15015569842,18345885696⟩,23,false⟩]) (t:=t) (by decide +kernel) below

private theorem class1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (6010930+37748736*t)) : Q P (6010930+37748736*t) := by
  apply leaf inv (f:=⟨6010930,37748736⟩) (clock:=22)
    (gs:=[⟨⟨40573810,254803968⟩,20,false⟩,⟨⟨17117074,107495424⟩,14,false⟩,⟨⟨649180882,4076863488⟩,24,true⟩]) (t:=t) (by decide +kernel) below

private theorem class2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (24885298+37748736*t)) : Q P (24885298+37748736*t) := by
  apply leaf inv (f:=⟨24885298,37748736⟩) (clock:=22)
    (gs:=[⟨⟨8858098,13436928⟩,11,false⟩,⟨⟨24188512690,36691771392⟩,24,true⟩,⟨⟨2388988882,3623878656⟩,27,true⟩,⟨⟨41993938,63700992⟩,18,false⟩,⟨⟨335951506,509607936⟩,21,true⟩]) (t:=t) (by decide +kernel) below

/-- Three exact stopped comparison chains cover every cofactor of the special class. -/
theorem special_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (special : h%32768=20871) (below : TriplingAgreementBelowWith (weight L) P (82+288*h)) :
    Q P (82+288*h) := by
  by_cases odd : (h/32768)%2=1
  · have e : 82+288*h=15448114+18874368*(h/65536) := by omega
    rw [e] at below ⊢
    exact class0 inv _ below
  by_cases zero : (h/32768)%4=0
  · have e : 82+288*h=6010930+37748736*(h/131072) := by omega
    rw [e] at below ⊢
    exact class1 inv _ below
  have e : 82+288*h=24885298+37748736*(h/131072) := by omega
  rw [e] at below ⊢
  exact class2 inv _ below


private theorem ray0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (57970+82944*z)) : Q P (57970+82944*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=110) (j:=121) (by decide +kernel)
  | succ t =>
    have e : 57970+82944*(t+1)=140914+82944*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨140914,82944⟩) (clock:=10)
      (gs:=[⟨⟨1026119602,603979776⟩,26,false⟩,⟨⟨110820917170,65229815808⟩,28,false⟩,⟨⟨6156717490,3623878656⟩,27,false⟩,⟨⟨48099250,28311552⟩,20,false⟩,⟨⟨3078351730,1811939328⟩,26,false⟩,⟨⟨1298679634,764411904⟩,20,false⟩,⟨⟨147760882930,86973087744⟩,30,true⟩,⟨⟨16417875826,9663676416⟩,30,false⟩,⟨⟨769587922,452984832⟩,24,false⟩,⟨⟨6156703378,3623878656⟩,27,true⟩,⟨⟨288595378,169869312⟩,21,false⟩,⟨⟨68485042,40310784⟩,11,true⟩,⟨⟨1026114994,603979776⟩,26,false⟩,⟨⟨24626759986,14495514624⟩,29,false⟩,⟨⟨288594802,169869312⟩,21,true⟩,⟨⟨16033042,9437184⟩,20,false⟩,⟨⟨1026114706,603979776⟩,26,true⟩,⟨⟨1127314,663552⟩,13,false⟩,⟨⟨9018514,5308416⟩,16,true⟩,⟨⟨4104426898,2415919104⟩,28,false⟩,⟨⟨332458578802,195689447424⟩,28,false⟩,⟨⟨332458579378,195689447424⟩,28,true⟩,⟨⟨3078320050,1811939328⟩,26,true⟩]) (by decide +kernel) t below

private theorem ray1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (21106+82944*z)) : Q P (21106+82944*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=31) (j:=104) (by decide +kernel)
  | succ t =>
    have e : 21106+82944*(t+1)=104050+82944*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨104050,82944⟩) (clock:=10)
      (gs:=[⟨⟨184978,147456⟩,14,false⟩,⟨⟨1479826,1179648⟩,17,true⟩,⟨⟨832402,663552⟩,13,false⟩,⟨⟨2273012146,1811939328⟩,26,true⟩,⟨⟨138085494706,110075314176⟩,24,false⟩,⟨⟨18184098034,14495514624⟩,29,false⟩,⟨⟨4546024498,3623878656⟩,27,true⟩,⟨⟨163656883090,130459631616⟩,29,true⟩,⟨⟨20457110386,16307453952⟩,26,true⟩]) (by decide +kernel) t below

private theorem ray2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (48754+82944*z)) : Q P (48754+82944*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=59) (j:=89) (by decide +kernel)
  | succ t =>
    have e : 48754+82944*(t+1)=131698+82944*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨131698,82944⟩) (clock:=10)
      (gs:=[⟨⟨479500210,301989888⟩,25,false⟩,⟨⟨69048030610,43486543872⟩,29,true⟩,⟨⟨25893011602,16307453952⟩,26,true⟩,⟨⟨14564819026,9172942848⟩,22,false⟩,⟨⟨3236626450,2038431744⟩,23,true⟩,⟨⟨809156530,509607936⟩,21,false⟩,⟨⟨6473252242,4076863488⟩,24,false⟩,⟨⟨19419756850,12230590464⟩,24,true⟩,⟨⟨34524012178,21743271936⟩,28,false⟩,⟨⟨51786018226,32614907904⟩,27,false⟩,⟨⟨959000338,603979776⟩,26,true⟩,⟨⟨59937490,37748736⟩,22,false⟩,⟨⟨341362738,214990848⟩,15,true⟩,⟨⟨479499922,301989888⟩,25,true⟩,⟨⟨1618312114,1019215872⟩,22,false⟩,⟨⟨1917998002,1207959552⟩,27,false⟩,⟨⟨15343984018,9663676416⟩,30,false⟩,⟨⟨2876996530,1811939328⟩,26,true⟩,⟨⟨8630991154,5435817984⟩,26,true⟩,⟨⟨719249266,452984832⟩,24,true⟩,⟨⟨7671988018,4831838208⟩,29,false⟩,⟨⟨466073271730,293534171136⟩,27,true⟩,⟨⟨207143676370,130459631616⟩,29,true⟩,⟨⟨6473239858,4076863488⟩,24,false⟩,⟨⟨8428690,5308416⟩,16,false⟩,⟨⟨2876991922,1811939328⟩,26,true⟩,⟨⟨414286852978,260919263232⟩,30,true⟩,⟨⟨23015936242,14495514624⟩,29,false⟩,⟨⟨5753984050,3623878656⟩,27,true⟩,⟨⟨207143426962,130459631616⟩,29,true⟩,⟨⟨25892928370,16307453952⟩,26,true⟩]) (by decide +kernel) t below

private theorem ray3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (2674+248832*z)) : Q P (2674+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=29) (j:=45) (by decide +kernel)
  | succ t =>
    have e : 2674+248832*(t+1)=251506+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨251506,248832⟩) (clock:=10)
      (gs:=[⟨⟨4883802994,4831838208⟩,29,false⟩,⟨⟨10680877158418,10567230160896⟩,29,true⟩,⟨⟨131862680434,130459631616⟩,29,false⟩,⟨⟨2317898674,2293235712⟩,20,true⟩,⟨⟨85847986,84934656⟩,20,false⟩,⟨⟨610474546,603979776⟩,26,false⟩,⟨⟨18543164338,18345885696⟩,23,false⟩,⟨⟨1373567698,1358954496⟩,24,false⟩,⟨⟨10988541586,10871635968⟩,27,true⟩,⟨⟨457855858,452984832⟩,24,true⟩,⟨⟨114463666,113246208⟩,22,false⟩,⟨⟨29302697458,28991029248⟩,30,false⟩,⟨⟨7325674354,7247757312⟩,28,true⟩,⟨⟨2012050,1990656⟩,13,false⟩,⟨⟨16096402,15925248⟩,16,true⟩,⟨⟨8241361714,8153726976⟩,25,false⟩,⟨⟨87907858354,86973087744⟩,30,true⟩,⟨⟨171695026,169869312⟩,21,true⟩,⟨⟨228926386,226492416⟩,23,false⟩]) (by decide +kernel) t below

private theorem ray4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (85618+248832*z)) : Q P (85618+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=60) (j:=60) (by decide +kernel)
  | succ t =>
    have e : 85618+248832*(t+1)=334450+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨334450,248832⟩) (clock:=10)
      (gs:=[⟨⟨3247207858,2415919104⟩,28,false⟩,⟨⟨114159538,84934656⟩,20,false⟩,⟨⟨6494409586,4831838208⟩,29,true⟩,⟨⟨385288498,286654464⟩,17,false⟩,⟨⟨116899385266,86973087744⟩,30,true⟩,⟨⟨811801234,603979776⟩,26,true⟩,⟨⟨12988814770,9663676416⟩,30,false⟩,⟨⟨12988816210,9663676416⟩,30,true⟩,⟨⟨9741612466,7247757312⟩,28,true⟩,⟨⟨152212402,113246208⟩,22,false⟩,⟨⟨38966373874,28991029248⟩,30,false⟩,⟨⟨9741593458,7247757312⟩,28,true⟩,⟨⟨2675602,1990656⟩,13,false⟩,⟨⟨21404818,15925248⟩,16,true⟩,⟨⟨12988765234,9663676416⟩,30,false⟩,⟨⟨2435393458,1811939328⟩,26,true⟩,⟨⟨304423858,226492416⟩,23,false⟩]) (by decide +kernel) t below

private theorem ray5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (168562+248832*z)) : Q P (168562+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=116) (j:=54) (by decide +kernel)
  | succ t =>
    have e : 168562+248832*(t+1)=417394+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨417394,248832⟩) (clock:=10)
      (gs:=[⟨⟨4052506546,2415919104⟩,28,false⟩,⟨⟨20515814290,12230590464⟩,24,false⟩,⟨⟨164126514610,97844723712⟩,27,true⟩,⟨⟨9118139698,5435817984⟩,26,true⟩,⟨⟨24315039154,14495514624⟩,29,false⟩,⟨⟨16210027954,9663676416⟩,30,false⟩,⟨⟨189961138,113246208⟩,22,false⟩,⟨⟨48630050290,28991029248⟩,30,false⟩,⟨⟨12157512562,7247757312⟩,28,true⟩,⟨⟨3339154,1990656⟩,13,false⟩,⟨⟨26713234,15925248⟩,16,true⟩,⟨⟨13677179698,8153726976⟩,25,false⟩,⟨⟨145889916850,86973087744⟩,30,true⟩,⟨⟨284941234,169869312⟩,21,true⟩,⟨⟨379921330,226492416⟩,23,false⟩]) (by decide +kernel) t below

private theorem ray6 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (30322+248832*z)) : Q P (30322+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=52) (j:=109) (by decide +kernel)
  | succ t =>
    have e : 30322+248832*(t+1)=279154+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨279154,248832⟩) (clock:=10)
      (gs:=[⟨⟨338790322,301989888⟩,25,false⟩,⟨⟨2710322578,2415919104⟩,28,false⟩,⟨⟨16261935922,14495514624⟩,29,true⟩,⟨⟨329304204658,293534171136⟩,27,false⟩,⟨⟨493956306802,440301256704⟩,26,true⟩,⟨⟨32523872050,28991029248⟩,30,true⟩,⟨⟨677580850,603979776⟩,26,false⟩,⟨⟨5420646802,4831838208⟩,29,true⟩,⟨⟨2710320562,2415919104⟩,28,false⟩,⟨⟨643171762,573308928⟩,18,true⟩,⟨⟨190569394,169869312⟩,21,true⟩,⟨⟨1016369074,905969664⟩,25,false⟩,⟨⟨5420634994,4831838208⟩,29,true⟩]) (by decide +kernel) t below

private theorem ray7 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (196210+248832*z)) : Q P (196210+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=32) (j:=51) (by decide +kernel)
  | succ t =>
    have e : 196210+248832*(t+1)=445042+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨445042,248832⟩) (clock:=10)
      (gs:=[⟨⟨17283797938,9663676416⟩,30,false⟩,⟨⟨21874806802,12230590464⟩,24,false⟩,⟨⟨349996908466,195689447424⟩,28,false⟩,⟨⟨19444272562,10871635968⟩,27,false⟩,⟨⟨67514770,37748736⟩,22,false⟩,⟨⟨540118162,301989888⟩,25,true⟩,⟨⟨17283781522,9663676416⟩,30,true⟩,⟨⟨4320945874,2415919104⟩,28,true⟩,⟨⟨7291596178,4076863488⟩,24,true⟩,⟨⟨17283783538,9663676416⟩,30,true⟩,⟨⟨911449522,509607936⟩,21,false⟩,⟨⟨216291250,120932352⟩,11,true⟩,⟨⟨540117874,301989888⟩,25,false⟩,⟨⟨227862226,127401984⟩,19,false⟩,⟨⟨1822897810,1019215872⟩,22,true⟩,⟨⟨3560338,1990656⟩,13,false⟩,⟨⟨17283728818,9663676416⟩,30,false⟩,⟨⟨1620348850,905969664⟩,25,false⟩,⟨⟨6152262130,3439853568⟩,19,true⟩,⟨⟨9722093266,5435817984⟩,26,true⟩,⟨⟨21874710034,12230590464⟩,24,true⟩,⟨⟨4861046674,2717908992⟩,25,true⟩,⟨⟨151907698,84934656⟩,20,true⟩]) (by decide +kernel) t below

private theorem ray8 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (94834+248832*z)) : Q P (94834+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=63) (j:=147) (by decide +kernel)
  | succ t =>
    have e : 94834+248832*(t+1)=343666+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨343666,248832⟩) (clock:=10)
      (gs:=[⟨⟨417084850,301989888⟩,25,false⟩,⟨⟨22522582450,16307453952⟩,26,true⟩,⟨⟨10010037106,7247757312⟩,28,true⟩,⟨⟨29326258,21233664⟩,18,false⟩,⟨⟨1668333970,1207959552⟩,27,false⟩,⟨⟨7507502866,5435817984⟩,26,true⟩,⟨⟨22522508722,16307453952⟩,26,true⟩]) (by decide +kernel) t below

private theorem ray9 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (177778+248832*z)) : Q P (177778+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=62) (j:=124) (by decide +kernel)
  | succ t =>
    have e : 177778+248832*(t+1)=426610+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨426610,248832⟩) (clock:=10)
      (gs:=[⟨⟨1035496306,603979776⟩,26,false⟩,⟨⟨436850002,254803968⟩,20,false⟩,⟨⟨16567940818,9663676416⟩,30,true⟩,⟨⟨27958400434,16307453952⟩,26,true⟩,⟨⟨12425956210,7247757312⟩,28,true⟩,⟨⟨36404146,21233664⟩,18,false⟩,⟨⟨3412882,1990656⟩,13,false⟩,⟨⟨122863762,71663616⟩,15,true⟩,⟨⟨2329861042,1358954496⟩,24,true⟩,⟨⟨517746610,301989888⟩,25,false⟩,⟨⟨194154994,113246208⟩,22,true⟩]) (by decide +kernel) t below

private theorem ray10 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (122482+248832*z)) : Q P (122482+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=54) (j:=95) (by decide +kernel)
  | succ t =>
    have e : 122482+248832*(t+1)=371314+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨371314,248832⟩) (clock:=10)
      (gs:=[⟨⟨5407691698,3623878656⟩,27,false⟩,⟨⟨2956655449522,1981355655168⟩,25,false⟩,⟨⟨876046059154,587068342272⟩,28,true⟩,⟨⟨4331038258,2902376448⟩,14,true⟩,⟨⟨194676902290,130459631616⟩,29,true⟩,⟨⟨24334612786,16307453952⟩,26,true⟩,⟨⟨16223075218,10871635968⟩,27,true⟩,⟨⟨4055769010,2717908992⟩,25,true⟩,⟨⟨21630768562,14495514624⟩,29,true⟩,⟨⟨168990130,113246208⟩,22,false⟩,⟨⟨450640306,301989888⟩,25,false⟩,⟨⟨3605122450,2415919104⟩,28,false⟩,⟨⟨5407683634,3623878656⟩,27,true⟩,⟨⟨2640466,1769472⟩,16,false⟩,⟨⟨2703837106,1811939328⟩,26,false⟩,⟨⟨14420464498,9663676416⟩,30,false⟩,⟨⟨2165512114,1451188224⟩,13,true⟩,⟨⟨760454002,509607936⟩,21,false⟩,⟨⟨43261383538,28991029248⟩,30,false⟩,⟨⟨20532258226,13759414272⟩,21,false⟩,⟨⟨7210230418,4831838208⟩,29,false⟩,⟨⟨109505374642,73383542784⟩,25,true⟩,⟨⟨190113490,127401984⟩,19,false⟩,⟨⟨1520907922,1019215872⟩,22,true⟩,⟨⟨2970514,1990656⟩,13,false⟩,⟨⟨14420414386,9663676416⟩,30,false⟩,⟨⟨5407655410,3623878656⟩,27,true⟩,⟨⟨1971090460594,1320903770112⟩,26,false⟩,⟨⟨32445933490,21743271936⟩,28,true⟩]) (by decide +kernel) t below

private theorem ray11 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (67186+248832*z)) : Q P (67186+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=43) (j:=116) (by decide +kernel)
  | succ t =>
    have e : 67186+248832*(t+1)=316018+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨316018,248832⟩) (clock:=10)
      (gs:=[⟨⟨767062738,603979776⟩,26,false⟩,⟨⟨4368662002,3439853568⟩,19,true⟩,⟨⟨6136501906,4831838208⟩,29,true⟩,⟨⟨36819011602,28991029248⟩,30,true⟩,⟨⟨36819011890,28991029248⟩,30,true⟩,⟨⟨3068250418,2415919104⟩,28,false⟩,⟨⟨6903563122,5435817984⟩,26,false⟩,⟨⟨1534124818,1207959552⟩,27,false⟩,⟨⟨161802226,127401984⟩,19,true⟩,⟨⟨2588835250,2038431744⟩,23,true⟩,⟨⟨728109874,573308928⟩,18,false⟩,⟨⟨323604370,254803968⟩,20,false⟩,⟨⟨95882770,75497472⟩,23,false⟩,⟨⟨372792219058,293534171136⟩,27,false⟩,⟨⟨4473506636722,3522410053632⟩,29,true⟩,⟨⟨2588834674,2038431744⟩,23,false⟩,⟨⟨1534123954,1207959552⟩,27,true⟩,⟨⟨18409490866,14495514624⟩,29,true⟩,⟨⟨12272994226,9663676416⟩,30,true⟩,⟨⟨26966962,21233664⟩,18,false⟩,⟨⟨2528146,1990656⟩,13,false⟩,⟨⟨91013266,71663616⟩,15,true⟩,⟨⟨1725881266,1358954496⟩,24,true⟩,⟨⟨47941138,37748736⟩,22,false⟩]) (by decide +kernel) t below

private theorem ray12 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (150130+248832*z)) : Q P (150130+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=83) (j:=83) (by decide +kernel)
  | succ t =>
    have e : 150130+248832*(t+1)=398962+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨398962,248832⟩) (clock:=10)
      (gs:=[⟨⟨1891378,1179648⟩,17,false⟩,⟨⟨968385970,603979776⟩,26,true⟩,⟨⟨3191698,1990656⟩,13,false⟩,⟨⟨3268298674,2038431744⟩,23,false⟩,⟨⟨26146389394,16307453952⟩,26,false⟩,⟨⟨209171115442,130459631616⟩,29,false⟩,⟨⟨34861852594,21743271936⟩,28,true⟩]) (by decide +kernel) t below

private theorem ray13 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (233074+248832*z)) : Q P (233074+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=25) (j:=25) (by decide +kernel)
  | succ t =>
    have e : 233074+248832*(t+1)=481906+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨481906,248832⟩) (clock:=10)
      (gs:=[⟨⟨36553618,18874368⟩,21,false⟩,⟨⟨1136963756530,587068342272⟩,28,true⟩,⟨⟨14036589586,7247757312⟩,28,true⟩,⟨⟨584857522,301989888⟩,25,false⟩,⟨⟨4678860178,2415919104⟩,28,false⟩,⟨⟨142120379314,73383542784⟩,25,true⟩,⟨⟨568481518450,293534171136⟩,27,true⟩,⟨⟨986946994,509607936⟩,21,false⟩,⟨⟨234207154,120932352⟩,11,true⟩,⟨⟨877285810,452984832⟩,24,true⟩,⟨⟨986946418,509607936⟩,21,false⟩,⟨⟨416368018,214990848⟩,15,false⟩,⟨⟨15791142610,8153726976⟩,25,true⟩,⟨⟨5263714162,2717908992⟩,25,false⟩,⟨⟨142120282546,73383542784⟩,25,true⟩,⟨⟨246736594,127401984⟩,19,false⟩,⟨⟨1973892754,1019215872⟩,22,true⟩,⟨⟨3855250,1990656⟩,13,false⟩,⟨⟨18715382578,9663676416⟩,30,false⟩,⟨⟨9357691186,4831838208⟩,29,false⟩,⟨⟨2631850642,1358954496⟩,24,false⟩]) (by decide +kernel) t below

private theorem ray14 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (159346+248832*z)) : Q P (159346+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=39) (j:=104) (by decide +kernel)
  | succ t =>
    have e : 159346+248832*(t+1)=408178+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨408178,248832⟩) (clock:=10)
      (gs:=[⟨⟨3963030418,2415919104⟩,28,false⟩,⟨⟨11556196704658,7044820107264⟩,30,true⟩,⟨⟨142669090738,86973087744⟩,30,true⟩,⟨⟨123844690,75497472⟩,23,false⟩,⟨⟨1926032625586,1174136684544⟩,29,false⟩,⟨⟨7926060178,4831838208⟩,29,true⟩,⟨⟨1981514674,1207959552⟩,27,false⟩,⟨⟨11889087346,7247757312⟩,28,false⟩,⟨⟨208987858,127401984⟩,19,false⟩,⟨⟨1671902866,1019215872⟩,22,true⟩,⟨⟨3265426,1990656⟩,13,false⟩,⟨⟨1981508914,1207959552⟩,27,false⟩,⟨⟨35667160498,21743271936⟩,28,true⟩,⟨⟨3761770834,2293235712⟩,20,false⟩,⟨⟨30094166674,18345885696⟩,23,true⟩,⟨⟨1486131634,905969664⟩,25,false⟩]) (by decide +kernel) t below

private theorem ray15 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (242290+248832*z)) : Q P (242290+248832*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=104) (j:=93) (by decide +kernel)
  | succ t =>
    have e : 242290+248832*(t+1)=491122+248832*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨491122,248832⟩) (clock:=10)
      (gs:=[⟨⟨9313138,4718592⟩,19,false⟩,⟨⟨3928978,1990656⟩,13,false⟩,⟨⟨9536648050,4831838208⟩,29,true⟩]) (by decide +kernel) t below

private theorem ray16 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (113266+746496*z)) : Q P (113266+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=160) (j:=122) (by decide +kernel)
  | succ t =>
    have e : 113266+746496*(t+1)=859762+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨859762,746496⟩) (clock:=10)
      (gs:=[⟨⟨2782491346,2415919104⟩,28,false⟩,⟨⟨1352290794130,1174136684544⟩,29,true⟩,⟨⟨17328866993074,15045919506432⟩,20,true⟩,⟨⟨2028436191154,1761205026816⟩,28,true⟩,⟨⟨200339376562,173946175488⟩,31,false⟩,⟨⟨7043181202,6115295232⟩,23,true⟩,⟨⟨1352290799026,1174136684544⟩,29,false⟩,⟨⟨21129543730,18345885696⟩,23,false⟩,⟨⟨4695454162,4076863488⟩,24,true⟩,⟨⟨56345449906,48922361856⟩,26,false⟩,⟨⟨10564771762,9172942848⟩,22,false⟩,⟨⟨112690898866,97844723712⟩,27,true⟩,⟨⟨601018150834,521838526464⟩,31,false⟩,⟨⟨11129965714,9663676416⟩,30,false⟩,⟨⟨1391245714,1207959552⟩,27,true⟩,⟨⟨86952754,75497472⟩,23,false⟩,⟨⟨28172694322,24461180928⟩,25,false⟩,⟨⟨300508739506,260919263232⟩,30,true⟩,⟨⟨586931122,509607936⟩,21,true⟩,⟨⟨3130298290,2717908992⟩,25,false⟩,⟨⟨8347462066,7247757312⟩,28,true⟩]) (by decide +kernel) t below

private theorem ray17 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (362098+746496*z)) : Q P (362098+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=103) (j:=138) (by decide +kernel)
  | succ t =>
    have e : 362098+746496*(t+1)=1108594+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1108594,746496⟩) (clock:=10)
      (gs:=[⟨⟨3027208114,2038431744⟩,23,false⟩,⟨⟨24217664914,16307453952⟩,26,false⟩,⟨⟨1793901106,1207959552⟩,27,true⟩,⟨⟨15325241266,10319560704⟩,19,false⟩,⟨⟨258321762226,173946175488⟩,31,true⟩,⟨⟨252267346,169869312⟩,21,true⟩,⟨⟨3487343861170,2348273369088⟩,30,false⟩,⟨⟨43053627826,28991029248⟩,30,true⟩,⟨⟨1345425202,905969664⟩,25,false⟩,⟨⟨14351202226,9663676416⟩,30,true⟩,⟨⟨7175601010,4831838208⟩,29,false⟩,⟨⟨378400690,254803968⟩,20,false⟩,⟨⟨24217644466,16307453952⟩,26,false⟩,⟨⟨1277102386,859963392⟩,17,false⟩,⟨⟨387482324914,260919263232⟩,30,true⟩,⟨⟨61300917298,41278242816⟩,21,false⟩,⟨⟨980814675826,660451885056⟩,25,false⟩,⟨⟨2324894046130,1565515579392⟩,31,true⟩,⟨⟨18163234738,12230590464⟩,24,true⟩,⟨⟨448474546,301989888⟩,25,true⟩,⟨⟨168177970,113246208⟩,22,true⟩,⟨⟨56059282,37748736⟩,22,false⟩]) (by decide +kernel) t below

private theorem ray18 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (610930+746496*z)) : Q P (610930+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=69) (j:=126) (by decide +kernel)
  | succ t =>
    have e : 610930+746496*(t+1)=1357426+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1357426,746496⟩) (clock:=10)
      (gs:=[⟨⟨137284498,75497472⟩,23,false⟩,⟨⟨231667570,127401984⟩,19,false⟩,⟨⟨13179310642,7247757312⟩,28,false⟩,⟨⟨26358621490,14495514624⟩,29,true⟩,⟨⟨10859410,5971968⟩,13,false⟩,⟨⟨86875282,47775744⟩,16,true⟩,⟨⟨44480148274,24461180928⟩,25,false⟩,⟨⟨474454914994,260919263232⟩,30,true⟩,⟨⟨926669746,509607936⟩,21,true⟩,⟨⟨4942237618,2717908992⟩,25,false⟩,⟨⟨13179300274,7247757312⟩,28,true⟩]) (by decide +kernel) t below

private theorem ray19 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (11890+746496*z)) : Q P (11890+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=30) (j:=33) (by decide +kernel)
  | succ t =>
    have e : 11890+746496*(t+1)=758386+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨758386,746496⟩) (clock:=10)
      (gs:=[⟨⟨306800434,301989888⟩,25,false⟩,⟨⟨795226729906,782757789696⟩,30,true⟩,⟨⟨12425417650,12230590464⟩,24,true⟩,⟨⟨22089632626,21743271936⟩,28,true⟩,⟨⟨64715698,63700992⟩,18,false⟩,⟨⟨6067090,5971968⟩,13,false⟩,⟨⟨1840800178,1811939328⟩,26,true⟩]) (by decide +kernel) t below

private theorem ray20 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (260722+746496*z)) : Q P (260722+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=101) (j:=128) (by decide +kernel)
  | succ t =>
    have e : 260722+746496*(t+1)=1007218+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1007218,746496⟩) (clock:=10)
      (gs:=[⟨⟨76399570,56623104⟩,21,false⟩,⟨⟨352049219506,260919263232⟩,30,false⟩,⟨⟨9779144626,7247757312⟩,28,false⟩,⟨⟨19558289170,14495514624⟩,29,true⟩,⟨⟨1160318386,859963392⟩,17,false⟩,⟨⟨916794226,679477248⟩,23,false⟩,⟨⟨1833588370,1358954496⟩,24,false⟩,⟨⟨14668706962,10871635968⟩,27,true⟩,⟨⟨4889567026,3623878656⟩,27,false⟩,⟨⟨58674804562,43486543872⟩,29,false⟩,⟨⟨66009155122,48922361856⟩,26,false⟩,⟨⟨26077690738,19327352832⟩,31,false⟩,⟨⟨101865970,75497472⟩,23,true⟩,⟨⟨85949362,63700992⟩,18,false⟩,⟨⟨8057746,5971968⟩,13,false⟩,⟨⟨2444779954,1811939328⟩,26,true⟩]) (by decide +kernel) t below

private theorem ray21 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (509554+746496*z)) : Q P (509554+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=94) (j:=121) (by decide +kernel)
  | succ t =>
    have e : 509554+746496*(t+1)=1256050+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1256050,746496⟩) (clock:=10)
      (gs:=[⟨⟨15878962,9437184⟩,20,false⟩,⟨⟨10048402,5971968⟩,13,false⟩,⟨⟨3048759730,1811939328⟩,26,true⟩]) (by decide +kernel) t below

private theorem ray22 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (39538+746496*z)) : Q P (39538+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=79) (j:=63) (by decide +kernel)
  | succ t =>
    have e : 39538+746496*(t+1)=786034+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨786034,746496⟩) (clock:=10)
      (gs:=[⟨⟨20351076274,19327352832⟩,31,false⟩,⟨⟨45789921586,43486543872⟩,29,false⟩,⟨⟨274739526514,260919263232⟩,30,false⟩,⟨⟨7417967216050,7044820107264⟩,30,false⟩,⟨⟨86929303474,82556485632⟩,22,true⟩,⟨⟨17171219890,16307453952⟩,26,false⟩,⟨⟨61053226930,57982058496⟩,31,true⟩,⟨⟨5589586,5308416⟩,16,false⟩,⟨⟨5723735986,5435817984⟩,26,false⟩,⟨⟨3708980924338,3522410053632⟩,29,false⟩,⟨⟨20351061298,19327352832⟩,31,true⟩,⟨⟨2543883058,2415919104⟩,28,true⟩,⟨⟨20351065906,19327352832⟩,31,true⟩,⟨⟨67074994,63700992⟩,18,false⟩,⟨⟨6288274,5971968⟩,13,false⟩,⟨⟨6439192498,6115295232⟩,23,false⟩,⟨⟨30526542226,28991029248⟩,30,true⟩]) (by decide +kernel) t below

private theorem ray23 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (288370+746496*z)) : Q P (288370+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=71) (j:=117) (by decide +kernel)
  | succ t =>
    have e : 288370+746496*(t+1)=1034866+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1034866,746496⟩) (clock:=10)
      (gs:=[⟨⟨13082770,9437184⟩,20,true⟩,⟨⟨627973138,452984832⟩,24,false⟩,⟨⟨180856263826,130459631616⟩,29,true⟩,⟨⟨723425057074,521838526464⟩,31,false⟩,⟨⟨1192167730,859963392⟩,17,false⟩,⟨⟨10047569842,7247757312⟩,28,false⟩,⟨⟨80380558738,57982058496⟩,31,false⟩,⟨⟨26793516466,19327352832⟩,31,false⟩,⟨⟨90428118418,65229815808⟩,28,true⟩,⟨⟨33910544530,24461180928⟩,25,false⟩,⟨⟨4238818066,3057647616⟩,22,true⟩,⟨⟨1674594802,1207959552⟩,27,true⟩,⟨⟨88308658,63700992⟩,18,false⟩,⟨⟨8278930,5971968⟩,13,false⟩,⟨⟨8477624242,6115295232⟩,23,false⟩,⟨⟨40190218642,28991029248⟩,30,true⟩]) (by decide +kernel) t below

private theorem ray24 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (537202+746496*z)) : Q P (537202+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=102) (j:=148) (by decide +kernel)
  | succ t =>
    have e : 537202+746496*(t+1)=1283698+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1283698,746496⟩) (clock:=10)
      (gs:=[⟨⟨1038623122,603979776⟩,26,false⟩,⟨⟨1557934642,905969664⟩,25,true⟩,⟨⟨49853913490,28991029248⟩,30,false⟩,⟨⟨6231739186,3623878656⟩,27,true⟩,⟨⟨33235942834,19327352832⟩,31,true⟩,⟨⟨10269586,5971968⟩,13,false⟩,⟨⟨10516055986,6115295232⟩,23,false⟩,⟨⟨49853895058,28991029248⟩,30,true⟩]) (by decide +kernel) t below

private theorem ray25 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (205426+746496*z)) : Q P (205426+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=28) (j:=28) (by decide +kernel)
  | succ t =>
    have e : 205426+746496*(t+1)=951922+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨951922,746496⟩) (clock:=10)
      (gs:=[⟨⟨385094674,301989888⟩,25,false⟩,⟨⟨499082697586,391378894848⟩,29,false⟩,⟨⟨332721798418,260919263232⟩,30,true⟩,⟨⟨221814532018,173946175488⟩,31,true⟩,⟨⟨10397556658,8153726976⟩,25,true⟩,⟨⟨55453636018,43486543872⟩,29,true⟩,⟨⟨433231282,339738624⟩,22,false⟩,⟨⟨24646045618,19327352832⟩,31,false⟩,⟨⟨13863400498,10871635968⟩,27,true⟩,⟨⟨1540377010,1207959552⟩,27,false⟩,⟨⟨41590181170,32614907904⟩,27,false⟩,⟨⟨62385271858,48922361856⟩,26,true⟩,⟨⟨577641394,452984832⟩,24,true⟩,⟨⟨81230770,63700992⟩,18,false⟩,⟨⟨7615378,5971968⟩,13,false⟩,⟨⟨36968995666,28991029248⟩,30,false⟩,⟨⟨433230418,339738624⟩,22,true⟩]) (by decide +kernel) t below

private theorem ray26 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (454258+746496*z)) : Q P (454258+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=91) (j:=99) (by decide +kernel)
  | succ t =>
    have e : 454258+746496*(t+1)=1200754+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1200754,746496⟩) (clock:=10)
      (gs:=[⟨⟨971514802,603979776⟩,26,false⟩,⟨⟨6557725234,4076863488⟩,24,true⟩,⟨⟨364318066,226492416⟩,23,true⟩,⟨⟨9606034,5971968⟩,13,false⟩,⟨⟨9836578738,6115295232⟩,23,false⟩,⟨⟨3886055794,2415919104⟩,28,true⟩]) (by decide +kernel) t below

private theorem ray27 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (703090+746496*z)) : Q P (703090+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=131) (j:=207) (by decide +kernel)
  | succ t =>
    have e : 703090+746496*(t+1)=1449586+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1449586,746496⟩) (clock:=10)
      (gs:=[⟨⟨3518526898,1811939328⟩,26,false⟩,⟨⟨18765476722,9663676416⟩,30,false⟩,⟨⟨3339851698,1719926784⟩,18,true⟩,⟨⟨659723698,339738624⟩,22,false⟩,⟨⟨9382736818,4831838208⟩,29,false⟩,⟨⟨10308178,5308416⟩,16,false⟩,⟨⟨126666894034,65229815808⟩,28,false⟩,⟨⟨126666893746,65229815808⟩,28,false⟩,⟨⟨28148198770,14495514624⟩,29,false⟩,⟨⟨82465426,42467328⟩,19,true⟩,⟨⟨112592799154,57982058496⟩,31,false⟩,⟨⟨168889199986,86973087744⟩,30,true⟩,⟨⟨2280004219954,1174136684544⟩,29,false⟩,⟨⟨834962482,429981696⟩,16,true⟩,⟨⟨18765463474,9663676416⟩,30,false⟩,⟨⟨47500079986,24461180928⟩,25,false⟩,⟨⟨11596690,5971968⟩,13,false⟩,⟨⟨10555564978,5435817984⟩,26,true⟩,⟨⟨5277781810,2717908992⟩,25,false⟩,⟨⟨9382722994,4831838208⟩,29,true⟩]) (by decide +kernel) t below

private theorem ray28 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (76402+746496*z)) : Q P (76402+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=54) (j:=127) (by decide +kernel)
  | succ t =>
    have e : 76402+746496*(t+1)=822898+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨822898,746496⟩) (clock:=10)
      (gs:=[⟨⟨2663189938,2415919104⟩,28,true⟩,⟨⟨2663189362,2415919104⟩,28,false⟩,⟨⟨4494132082,4076863488⟩,24,true⟩,⟨⟨1498043314,1358954496⟩,24,false⟩,⟨⟨11984346514,10871635968⟩,27,false⟩,⟨⟨431436474802,391378894848⟩,29,false⟩,⟨⟨21305504818,19327352832⟩,31,false⟩,⟨⟨1294309418482,1174136684544⟩,29,true⟩,⟨⟨5687883154,5159780352⟩,18,false⟩,⟨⟨3370597426,3057647616⟩,22,true⟩,⟨⟨47937385522,43486543872⟩,29,false⟩,⟨⟨21305503666,19327352832⟩,31,false⟩,⟨⟨399929266,362797056⟩,11,true⟩,⟨⟨5326373746,4831838208⟩,29,false⟩,⟨⟨1331593426,1207959552⟩,27,false⟩,⟨⟨26964767602,24461180928⟩,25,false⟩,⟨⟨6583186,5971968⟩,13,false⟩,⟨⟨6741182386,6115295232⟩,23,false⟩,⟨⟨7989549490,7247757312⟩,28,true⟩]) (by decide +kernel) t below

private theorem ray29 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (325234+746496*z)) : Q P (325234+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=62) (j:=62) (by decide +kernel)
  | succ t =>
    have e : 325234+746496*(t+1)=1071730+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1071730,746496⟩) (clock:=10)
      (gs:=[⟨⟨108390322,75497472⟩,23,false⟩,⟨⟨6936980338,4831838208⟩,29,false⟩,⟨⟨23412308626,16307453952⟩,26,false⟩,⟨⟨16667551666,11609505792⟩,16,false⟩,⟨⟨13873960594,9663676416⟩,30,true⟩,⟨⟨216780562,150994944⟩,24,true⟩]) (by decide +kernel) t below

private theorem ray30 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (574066+746496*z)) : Q P (574066+746496*z) := by
  cases z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact meet inv (i:=39) (j:=58) (by decide +kernel)
  | succ t =>
    have e : 574066+746496*(t+1)=1320562+746496*t := by omega
    rw [e] at below ⊢
    exact leaf inv (f:=⟨1320562,746496⟩) (clock:=10)
      (gs:=[⟨⟨33389074,18874368⟩,21,false⟩,⟨⟨4273801138,2415919104⟩,28,false⟩,⟨⟨34190409106,19327352832⟩,31,false⟩,⟨⟨153856842130,86973087744⟩,30,false⟩,⟨⟨259633421074,146767085568⟩,26,false⟩,⟨⟨102571228018,57982058496⟩,31,true⟩,⟨⟨534224818,301989888⟩,25,false⟩,⟨⟨10564498,5971968⟩,13,false⟩,⟨⟨10818045874,6115295232⟩,23,false⟩,⟨⟨12821387698,7247757312⟩,28,true⟩]) (by decide +kernel) t below

/-- Every row-314 caller of own height five is discharged at `weight L`. -/
theorem ownFive_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (height : h%32=9) (below : TriplingAgreementBelowWith (weight L) P (82+288*h)) :
    Q P (82+288*h) := by
  let k := h/32
  have base : 82+288*h=2674+9216*k := by dsimp [k]; omega
  rw [base] at below ⊢
  by_cases rr0 : k%9=6
  · have e : 2674+9216*k=57970+82944*(k/9) := by omega
    rw [e] at below ⊢
    exact ray0 inv _ below
  by_cases rr1 : k%9=2
  · have e : 2674+9216*k=21106+82944*(k/9) := by omega
    rw [e] at below ⊢
    exact ray1 inv _ below
  by_cases rr2 : k%9=5
  · have e : 2674+9216*k=48754+82944*(k/9) := by omega
    rw [e] at below ⊢
    exact ray2 inv _ below
  by_cases rr3 : k%27=0
  · have e : 2674+9216*k=2674+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray3 inv _ below
  by_cases rr4 : k%27=9
  · have e : 2674+9216*k=85618+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray4 inv _ below
  by_cases rr5 : k%27=18
  · have e : 2674+9216*k=168562+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray5 inv _ below
  by_cases rr6 : k%27=3
  · have e : 2674+9216*k=30322+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray6 inv _ below
  by_cases rr7 : k%27=21
  · have e : 2674+9216*k=196210+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray7 inv _ below
  by_cases rr8 : k%27=10
  · have e : 2674+9216*k=94834+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray8 inv _ below
  by_cases rr9 : k%27=19
  · have e : 2674+9216*k=177778+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray9 inv _ below
  by_cases rr10 : k%27=13
  · have e : 2674+9216*k=122482+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray10 inv _ below
  by_cases rr11 : k%27=7
  · have e : 2674+9216*k=67186+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray11 inv _ below
  by_cases rr12 : k%27=16
  · have e : 2674+9216*k=150130+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray12 inv _ below
  by_cases rr13 : k%27=25
  · have e : 2674+9216*k=233074+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray13 inv _ below
  by_cases rr14 : k%27=17
  · have e : 2674+9216*k=159346+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray14 inv _ below
  by_cases rr15 : k%27=26
  · have e : 2674+9216*k=242290+248832*(k/27) := by omega
    rw [e] at below ⊢
    exact ray15 inv _ below
  by_cases rr16 : k%81=12
  · have e : 2674+9216*k=113266+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray16 inv _ below
  by_cases rr17 : k%81=39
  · have e : 2674+9216*k=362098+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray17 inv _ below
  by_cases rr18 : k%81=66
  · have e : 2674+9216*k=610930+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray18 inv _ below
  by_cases rr19 : k%81=1
  · have e : 2674+9216*k=11890+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray19 inv _ below
  by_cases rr20 : k%81=28
  · have e : 2674+9216*k=260722+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray20 inv _ below
  by_cases rr21 : k%81=55
  · have e : 2674+9216*k=509554+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray21 inv _ below
  by_cases rr22 : k%81=4
  · have e : 2674+9216*k=39538+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray22 inv _ below
  by_cases rr23 : k%81=31
  · have e : 2674+9216*k=288370+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray23 inv _ below
  by_cases rr24 : k%81=58
  · have e : 2674+9216*k=537202+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray24 inv _ below
  by_cases rr25 : k%81=22
  · have e : 2674+9216*k=205426+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray25 inv _ below
  by_cases rr26 : k%81=49
  · have e : 2674+9216*k=454258+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray26 inv _ below
  by_cases rr27 : k%81=76
  · have e : 2674+9216*k=703090+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray27 inv _ below
  by_cases rr28 : k%81=8
  · have e : 2674+9216*k=76402+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray28 inv _ below
  by_cases rr29 : k%81=35
  · have e : 2674+9216*k=325234+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray29 inv _ below
  by_cases rr30 : k%81=62
  · have e : 2674+9216*k=574066+746496*(k/81) := by omega
    rw [e] at below ⊢
    exact ray30 inv _ below
  have contradiction : ∀ z : Fin 81, z.val%9=6 ∨ z.val%9=2 ∨ z.val%9=5 ∨ z.val%27=0 ∨ z.val%27=9 ∨ z.val%27=18 ∨ z.val%27=3 ∨ z.val%27=21 ∨ z.val%27=10 ∨ z.val%27=19 ∨ z.val%27=13 ∨ z.val%27=7 ∨ z.val%27=16 ∨ z.val%27=25 ∨ z.val%27=17 ∨ z.val%27=26 ∨ z.val%81=12 ∨ z.val%81=39 ∨ z.val%81=66 ∨ z.val%81=1 ∨ z.val%81=28 ∨ z.val%81=55 ∨ z.val%81=4 ∨ z.val%81=31 ∨ z.val%81=58 ∨ z.val%81=22 ∨ z.val%81=49 ∨ z.val%81=76 ∨ z.val%81=8 ∨ z.val%81=35 ∨ z.val%81=62 := by decide +kernel
  have hz := contradiction ⟨k%81,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd k (by decide : 3 ∣ 81), Nat.mod_mod_of_dvd k (by decide : 9 ∣ 81), Nat.mod_mod_of_dvd k (by decide : 27 ∣ 81), Nat.mod_mod_of_dvd k (by decide : 81 ∣ 81)] at hz
  simp_all only [false_or]

def Row314 (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    h%32 ≠ 9 → h%32768 ≠ 20871 → TriplingAgreementBelowWith (weight L) P (82+288*h) → Q P (82+288*h)

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (weight L) P (244+576*t) → Q P (244+576*t)) ∧ Row314 L P

theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2^30<L) : (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Remaining L P := by
  constructor
  · intro all
    exact ⟨fun t _ => all _ (by omega) (by omega), fun h _ _ _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨three,other⟩
  have lp : 0<L := by omega
  have cap (c : ℕ) : ThreeRow314Price.coefficient L price top c ≤ top*L^4 := by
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
    have old := ThreeRow314Price.below_preserved (by decide : 0<top) bounded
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
    exact other h need five eq below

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

/-- Once row 224 is paid at the protected old rank, the only residual is row 314 outside the two funded classes. -/
theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (big : 2^30<L)
    (h3 : ∀ t, TriplingAgreementBelowWith (Row224FourHeights.weight L) P (244+576*t) →
      Q P (244+576*t)) : (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Row314 L P := by
  rw [residue_agreement_iff_remaining inv big]
  constructor
  · exact And.right
  intro row
  refine ⟨?_,row⟩
  intro t below
  exact h3 t (ThreeRow314Price.below_preserved (by decide : 0<top) bounded
    (by rintro ⟨_,bad⟩; omega : ¬(Live (244+576*t) ∧ (244+576*t)%288=82)) below)

#print axioms special_paid
#print axioms ownFive_paid
#print axioms open_steps_iff_remaining
#print axioms criterion
end CollatzConjecture.Row314OwnFiveSpecial

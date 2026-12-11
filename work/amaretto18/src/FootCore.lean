import Collatz.Community.Ledger.Row314FootData

namespace CollatzConjecture.Row314FootRank

open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed



open private Allowed lower upperPrice lower_ok upper_ok live from Collatz.Community.Ledger.Row314CompSixCore

set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

def low : ℕ := 2^30
def high : ℕ := 2^640
def factor (k : ℕ) : ℕ := 2^(96+32*min 15 k)
def idx (b : ℕ) : ℕ := ((b%419904)-82)/576
theorem factor_upper (k : ℕ) : factor k ≤ high := by
  unfold factor high
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.min_le_left 15 k
  omega
theorem factor_ge (k : ℕ) : low*Row314CompSixRank.scale ≤ factor k := by
  change 2^94 ≤ 2^(96+32*min 15 k)
  apply Nat.pow_le_pow_right (by decide)
  omega
theorem factor_mono {a b : ℕ} (le : a≤b) : factor a≤factor b := by
  unfold factor
  apply Nat.pow_le_pow_right (by decide)
  have : min 15 a ≤ min 15 b := min_le_min_left _ le
  omega
def ceiling : ℕ := high * Row314CompSixRank.ceiling
noncomputable def price (G : ℕ → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if Row314OwnThreeFourFive.Raised b then high*Row314CompSixRank.price b
    else if b%4608=946 then low*Row314CompSixRank.scale
    else if b%576=82 then (if Foot b then low else factor (G (idx b))) else 1
noncomputable abbrev weight (G : ℕ → ℕ) (L : ℕ) := ThreeRow314Price.weight L (price G) ceiling
private theorem dominated (G : ℕ → ℕ) (b : ℕ) : price G b ≤ high*Row314CompSixRank.price b := by
  classical
  unfold price Row314CompSixRank.price
  split_ifs <;> first | exact le_rfl | simpa using factor_upper (G (idx b)) | decide
theorem bounded (G : ℕ → ℕ) (b : ℕ) : price G b ≤ ceiling :=
  (dominated G b).trans (Nat.mul_le_mul_left _ (Row314CompSixRank.bounded b))
private theorem comp6price (G : ℕ → ℕ) {b : ℕ} (hyp : b%4608=946) :
    price G b=low*Row314CompSixRank.price b := by
  have no : ¬Row314OwnThreeFourFive.Raised b := by unfold Row314OwnThreeFourFive.Raised; omega
  simp [price,Row314CompSixRank.price,no,hyp]
private theorem donorprice (G : ℕ → ℕ) {b : ℕ} (no : ¬Row314OwnThreeFourFive.Raised b) (hit : Foot b) :
    price G b ≤ low*Row314CompSixRank.price b := by
  classical
  simp only [price,Row314CompSixRank.price,if_neg no]
  split_ifs <;> first | contradiction | decide
private def LowForm (f : Form) : Prop :=
  Avoids f.constant f.slope 2304 1522 ∧ Avoids f.constant f.slope 4608 370 ∧
  Avoids f.constant f.slope 9216 2674 ∧ Avoids f.constant f.slope 9437184 6010930
private instance (f : Form) : Decidable (LowForm f) := by unfold LowForm; infer_instance
private theorem low_at {f : Form} (h : LowForm f) (t : ℕ) : ¬Row314OwnThreeFourFive.Raised (value f t) := by
  obtain ⟨a,b,c,d⟩ := h
  rintro (e|e|e|e)
  · exact avoids_at a t e
  · exact avoids_at b t e
  · exact avoids_at c t e
  · exact avoids_at d t e

private def Ticket (f : Form) (g : Gate) : Prop := Allowed f g ∧ LowForm g.form
private instance (f : Form) (g : Gate) : Decidable (Ticket f g) := by unfold Ticket; infer_instance
def Book (f : Form) (j : ℕ) (gs : List Gate) : Prop :=
  (f.constant%288=82 ∧ f.slope%288=0) ∧ (f.constant%4608=946 ∧ f.slope%4608=0) ∧
  2^j∣f.slope ∧ gs.all (fun g => decide (Ticket f g))=true ∧
  connects (endpoint f j) gs (endpoint (upper f) j)=true
instance (f : Form) (j : ℕ) (gs : List Gate) : Decidable (Book f j gs) := by unfold Book; infer_instance
private def Legal (f : Form) (clock : ℕ) (gs : List Gate) : Prop :=
  0<f.constant ∧ 2^clock ∣ f.slope ∧
  gs.all (fun g => decide (0<g.form.constant ∧ 2^g.clocks ∣ g.form.slope)) = true ∧
  connects (endpoint f clock) gs (endpoint (upper f) clock)=true

private instance (f : Form) (clock : ℕ) (gs : List Gate) : Decidable (Legal f clock gs) := by
  unfold Legal; infer_instance

private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (0<g.form.constant ∧ 2^g.clocks ∣ g.form.slope)) = true)
    (links : connects x gs y = true) (t : ℕ) (buy : ∀ g ∈ gs, Q P (value g.form t)) :
    P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true links
    rw [eq]
  | cons g gs ih =>
    obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨entry,tail⟩ := Bool.and_eq_true_iff.mp links
    have e : x=g.entry := of_decide_eq_true entry
    rw [e]
    obtain ⟨pos,prec⟩ := of_decide_eq_true ok
    obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
    have forward := (left.symm.trans (buy g (by simp))).trans right
    have step : P (value g.entry t) ↔ P (value g.exit t) := by
      cases hh : g.backwards
      · simpa [Gate.entry,Gate.exit,hh] using forward
      · simpa [Gate.entry,Gate.exit,hh] using forward.symm
    exact step.trans (ih rest tail fun k hk => buy k (List.mem_cons_of_mem _ hk))

private theorem replay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {clock : ℕ} {gs : List Gate} (ok : Legal f clock gs) (t : ℕ)
    (buy : ∀ g∈gs, Q P (value g.form t)) : Q P (value f t) := by
  obtain ⟨pos,prec,safe,links⟩ := ok
  obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
  exact left.trans ((labels inv safe links t buy).trans right.symm)


theorem c6leaf {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock : ℕ} {gs : List Gate} (known : CompanionBook gs) (ok : Book f clock gs) (t : ℕ)
    (sourceLive : Live (value f t)) (below : TriplingAgreementBelowWith (weight G L) P (value f t)) : Q P (value f t) := by
  obtain ⟨rf,six,prec,allowed,links⟩ := ok
  have pos : 0<f.constant := by have := rf.1; omega
  have basic : gs.all (fun g => decide (0<g.form.constant ∧ 2^g.clocks∣g.form.slope))=true := by
    apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨⟨rg,j,_,_⟩,_⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
    exact decide_eq_true (And.intro (by have := rg.2.1; omega) j)
  apply replay inv (f:=f) (clock:=clock) (gs:=gs) ⟨pos,prec,basic,links⟩ t
  intro g hg
  obtain ⟨⟨rg,j,small,slope⟩,lo⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
  obtain ⟨cl,cr⟩ := live rg t
  have br := mod_val f t _ _ rf.1 rf.2
  have b6 := mod_val f t _ _ six.1 six.2
  have size : upperPrice g.form * value g.form t < lower f * value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  have old : Row314CompSixRank.price (value g.form t)*value g.form t <
      Row314CompSixRank.price (value f t)*value f t :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (upper_ok _ _)) (lt_of_lt_of_le size (Nat.mul_le_mul_right _ (lower_ok _ _)))
  apply below _ (by omega) (by omega)
  rw [weight,ThreeRow314Price.at_open314 cl cr,ThreeRow314Price.at_open314 sourceLive br,comp6price G b6,Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (donorprice G (low_at lo t) (in_foot known hg t)))
    (by rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left old (by decide : 0<low))
private theorem old_weight_bound (G : ℕ → ℕ) (L c : ℕ) : weight G L c ≤ high * Row314CompSixRank.weight L c := by
  by_cases active : Live c ∧ c%288=82
  · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_open314 active.1 active.2,
      ThreeRow314Price.at_open314 active.1 active.2,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (dominated G c)
  · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_protected active,
      ThreeRow314Price.at_protected active,ceiling,Nat.mul_assoc]


private theorem retained {G : ℕ → ℕ} {P : ℕ → Prop} {L b : ℕ} (raised : Row314OwnThreeFourFive.Raised b)
    (below : TriplingAgreementBelowWith (weight G L) P b) :
    TriplingAgreementBelowWith (Row314CompSixRank.weight L) P b := by
  have eq : high * Row314CompSixRank.weight L b = weight G L b := by
    by_cases live : Live b ∧ b%288=82
    · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_open314 live.1 live.2,
        ThreeRow314Price.at_open314 live.1 live.2,←Nat.mul_assoc,price,if_pos raised]
    · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_protected live,
        ThreeRow314Price.at_protected live,ceiling,Nat.mul_assoc]
  intro c cp cr lt
  exact below c cp cr ((old_weight_bound G L c).trans_lt
    ((Nat.mul_lt_mul_of_pos_left lt (by decide : 0<high)).trans_eq eq))

theorem ownFour_paid {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%16=1) (below : TriplingAgreementBelowWith (weight G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.ownFour_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)

theorem ownFive_paid {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%32=9) (below : TriplingAgreementBelowWith (weight G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.ownFive_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)

theorem special_paid {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%32768=20871) (below : TriplingAgreementBelowWith (weight G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.special_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)
theorem ownThree_paid {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%8=5) (below : TriplingAgreementBelowWith (weight G L) P (82+288*h)) : Q P (82+288*h) :=
  Row314CompSixRank.ownThree_paid inv ok (retained (by unfold Row314OwnThreeFourFive.Raised; omega) below)

#print axioms c6leaf
end CollatzConjecture.Row314FootRank

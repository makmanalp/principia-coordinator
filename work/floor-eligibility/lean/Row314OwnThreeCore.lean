import Collatz.Community.Ledger.Row314OwnFourFive

namespace CollatzConjecture.Row314OwnThreeFourFive

open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed



def scale : ℕ := 2^29
def ceiling : ℕ := scale * Row314OwnFourFive.ceiling
def Raised (b : ℕ) : Prop := b%2304=1522 ∨ b%4608=370 ∨ b%9216=2674 ∨ b%9437184=6010930
instance (b : ℕ) : Decidable (Raised b) := by unfold Raised; infer_instance
def price (b : ℕ) : ℕ := if Raised b then scale * Row314OwnFourFive.price b else 1
noncomputable abbrev weight (L : ℕ) := ThreeRow314Price.weight L price ceiling

theorem bounded (b : ℕ) : price b ≤ ceiling := by
  unfold price
  split
  · exact Nat.mul_le_mul_left _ (Row314OwnFourFive.bounded b)
  · decide

private def RowForm (f : Form) : Prop := Safe f ∧ f.constant%288=82 ∧ f.slope%288=0
private instance (f : Form) : Decidable (RowForm f) := by unfold RowForm; infer_instance
private def lower (f : Form) : ℕ :=
  if f.constant%2304=1522 ∧ f.slope%2304=0 then scale else 1
private def upperPrice (f : Form) : ℕ :=
  if Avoids f.constant f.slope 2304 1522 ∧ Avoids f.constant f.slope 4608 370 ∧
    Avoids f.constant f.slope 9216 2674 ∧ Avoids f.constant f.slope 9437184 6010930 then 1
  else ceiling

private theorem lower_ok (f : Form) (t : ℕ) : lower f ≤ price (value f t) := by
  unfold lower
  split
  · rename_i h
    have q := mod_val f t _ _ h.1 h.2
    have r : Raised (value f t) := Or.inl q
    rw [price,if_pos r]
    unfold Row314OwnFourFive.price
    split_ifs <;> decide
  unfold price Row314OwnFourFive.price
  split_ifs <;> decide

private theorem upper_ok (f : Form) (t : ℕ) : price (value f t) ≤ upperPrice f := by
  unfold upperPrice
  split
  · rename_i h
    obtain ⟨a,b,c,d⟩ := h
    have no : ¬Raised (value f t) := by
      rintro (e|e|e|e)
      · exact avoids_at a t e
      · exact avoids_at b t e
      · exact avoids_at c t e
      · exact avoids_at d t e
    simp [price,no]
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




private theorem dominated (b : ℕ) : price b ≤ scale * Row314OwnFourFive.price b := by
  unfold price Row314OwnFourFive.price
  split_ifs <;> decide
private theorem old_weight_bound (L c : ℕ) : weight L c ≤ scale * Row314OwnFourFive.weight L c := by
  by_cases active : Live c ∧ c%288=82
  · rw [weight,Row314OwnFourFive.weight,ThreeRow314Price.at_open314 active.1 active.2,
      ThreeRow314Price.at_open314 active.1 active.2,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (dominated c)
  · rw [weight,Row314OwnFourFive.weight,ThreeRow314Price.at_protected active,
      ThreeRow314Price.at_protected active,ceiling,Nat.mul_assoc]


private theorem retained {P : ℕ → Prop} {L b : ℕ} (raised : Raised b)
    (below : TriplingAgreementBelowWith (weight L) P b) :
    TriplingAgreementBelowWith (Row314OwnFourFive.weight L) P b := by
  have eq : scale * Row314OwnFourFive.weight L b = weight L b := by
    by_cases live : Live b ∧ b%288=82
    · rw [weight,Row314OwnFourFive.weight,ThreeRow314Price.at_open314 live.1 live.2,
        ThreeRow314Price.at_open314 live.1 live.2,←Nat.mul_assoc,price,if_pos raised]
    · rw [weight,Row314OwnFourFive.weight,ThreeRow314Price.at_protected live,
        ThreeRow314Price.at_protected live,ceiling,Nat.mul_assoc]
  intro c cp cr lt
  exact below c cp cr ((old_weight_bound L c).trans_lt
    ((Nat.mul_lt_mul_of_pos_left lt (by decide : 0<scale)).trans_eq eq))

theorem ownFour_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%16=1) (below : TriplingAgreementBelowWith (weight L) P (82+288*h)) : Q P (82+288*h) :=
  Row314OwnFourFive.ownFour_paid inv ok (retained (by unfold Raised; omega) below)

theorem ownFive_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%32=9) (below : TriplingAgreementBelowWith (weight L) P (82+288*h)) : Q P (82+288*h) :=
  Row314OwnFourFive.ownFive_paid inv ok (retained (by unfold Raised; omega) below)

theorem special_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (ok : h%32768=20871) (below : TriplingAgreementBelowWith (weight L) P (82+288*h)) : Q P (82+288*h) :=
  Row314OwnFourFive.special_paid inv ok (retained (by unfold Raised; omega) below)
end CollatzConjecture.Row314OwnThreeFourFive

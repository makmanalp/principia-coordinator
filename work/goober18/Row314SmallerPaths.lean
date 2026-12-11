import Collatz.Community.Ledger.ThreeRow314Price
import Collatz.Community.Ledger.Row224FourHeights

namespace CollatzConjecture.Row314SmallerPaths

open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open private endpoints_labels mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def RowForm (f : Form) : Prop :=
  Safe f ∧ f.constant % 288 = 82 ∧ f.slope % 288 = 0

instance (f : Form) : Decidable (RowForm f) := by unfold RowForm; infer_instance

def Smaller (f : Form) (g : Gate) : Prop :=
  RowForm g.form ∧ 2^g.clocks ∣ g.form.slope ∧
    g.form.constant < f.constant ∧ g.form.slope ≤ f.slope

instance (f : Form) (g : Gate) : Decidable (Smaller f g) := by unfold Smaller; infer_instance

def Book (f : Form) (clock : ℕ) (gates : List Gate) : Prop :=
  RowForm f ∧ 2^clock ∣ f.slope ∧ gates.all (fun g => decide (Smaller f g)) = true ∧
    connects (endpoint f clock) gates (endpoint (upper f) clock) = true

instance (f : Form) (clock : ℕ) (gates : List Gate) : Decidable (Book f clock gates) := by
  unfold Book; infer_instance

private theorem live {f : Form} (ok : RowForm f) (t : ℕ) :
    ThreeRow224Price.Live (value f t) ∧ value f t % 288 = 82 := by
  have row := mod_val f t _ _ ok.2.1 ok.2.2
  exact ⟨ThreeRow224Price.live_of_cheap (safe_at ok.1 t).1 (Or.inr row),row⟩

private theorem path {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (Smaller f g)) = true) (links : connects x gs y = true)
    (t : ℕ) (buy : ∀ c, ThreeRow224Price.Live c → c%288=82 → c < value f t → Q P c) :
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
    obtain ⟨rf,prec,small,slope⟩ := of_decide_eq_true ok
    obtain ⟨cl,cr⟩ := live rf t
    have pos : 0<g.form.constant := by have := rf.2.1; omega
    have paid := buy (value g.form t) cl cr (Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope))
    obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
    have forward := (left.symm.trans paid).trans right
    have labels : P (value g.entry t) ↔ P (value g.exit t) := by
      cases h : g.backwards
      · simpa [Gate.entry, Gate.exit, h] using forward
      · simpa [Gate.entry, Gate.exit, h] using forward.symm
    exact labels.trans (ih rest tail)

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {clock : ℕ} {gs : List Gate} (ok : Book f clock gs) (t : ℕ)
    (buy : ∀ c, ThreeRow224Price.Live c → c%288=82 → c < value f t → Q P c) :
    Q P (value f t) := by
  obtain ⟨rf,prec,safe,links⟩ := ok
  have pos : 0<f.constant := by have := rf.2.1; omega
  obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) pos prec
  exact left.trans ((path inv safe links t buy).trans right.symm)

def Covered (h : ℕ) : Prop := ∃ (f : Form) (clock : ℕ) (gs : List Gate) (t : ℕ),
  Book f clock gs ∧ value f t = 82+288*h

theorem smaller_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (found : Covered h) (W : ℕ → ℕ)
    (lt : ∀ c, ThreeRow224Price.Live c → c%288=82 → c < 82+288*h → W c < W (82+288*h))
    (below : TriplingAgreementBelowWith W P (82+288*h)) : Q P (82+288*h) := by
  obtain ⟨f,j,gs,t,ok,eq⟩ := found
  rw [← eq] at lt below ⊢
  apply pay inv ok
  intro c live row smaller
  exact below c (by omega) (by omega) (lt c live row smaller)

theorem funded {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (pos : 0<L) {h : ℕ} (found : Covered h)
    (below : TriplingAgreementBelowWith (Row224FourHeights.weight L) P (82+288*h)) :
    Q P (82+288*h) := by
  obtain ⟨f,j,gs,t,ok,eq⟩ := found
  obtain ⟨bl,br⟩ := live ok.1 t
  rw [eq] at bl br
  refine smaller_pay inv ⟨f,j,gs,t,ok,eq⟩ _ ?_ below
  intro c cl cr smaller
  exact Row224FourHeights.same_grade pos bl cl (by simp [Row224FourHeights.grade,cr,br]) smaller

def Residual (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (Row224FourHeights.weight L) P (244+576*t) → Q P (244+576*t)) ∧
  (∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    ¬Covered h → TriplingAgreementBelowWith (Row224FourHeights.weight L) P (82+288*h) → Q P (82+288*h))

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (pos : 0<L) :
    Row224FourHeights.Remaining L P ↔ Residual L P := by
  constructor
  · rintro ⟨three,other⟩
    exact ⟨three, fun h live _ => other h live⟩
  rintro ⟨three,other⟩
  refine ⟨three, ?_⟩
  intro h live below
  by_cases found : Covered h
  · exact funded inv pos found below
  · exact other h live found below

theorem open_steps_iff {L : ℕ} (big : 2^30<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Residual L ReachesOne :=
  (Row224FourHeights.open_steps_iff_remaining big).trans (remaining_iff invariant (by omega))

theorem two_gate (t : ℕ) : Covered (4370+8192*t) := by
  refine ⟨⟨1258642,2359296⟩,18,[⟨⟨88498,165888⟩,11,true⟩,⟨⟨157330,294912⟩,15,false⟩],t,?_,?_⟩
  · decide +kernel
  · unfold value
    dsimp
    omega

#print axioms pay
#print axioms funded
#print axioms open_steps_iff
#print axioms two_gate
end CollatzConjecture.Row314SmallerPaths

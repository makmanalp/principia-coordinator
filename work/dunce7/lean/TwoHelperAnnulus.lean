import Collatz.Community.Ledger.TwoHelperBook
namespace CollatzConjecture.TwoHelperAnnulus
open TwoHelperPath (Path)
open Function
set_option maxHeartbeats 1800000
def z (t : ℕ) := 121333697182+417942208512*t
def B (t : ℕ) := 9380236703402699919154+32310866109186950823936*t
def D (t : ℕ) := 7336584688547267218+25271367137715290112*t
def E (t : ℕ) := 58692677508378137746+202170937101722320896*t

theorem contacts (t : ℕ) : Path (B t) (D t) (E t) false false := by
  have a : TwoHelperBook.B 3 (z t)=B t := by
    change 12467441458+77309411328*z t=B t
    unfold B z
    omega
  have d : TwoHelperBook.D 3 (z t)=D t := by
    change 9751186+60466176*z t=D t
    unfold D z
    omega
  have e : TwoHelperBook.E 3 (z t)=E t := by
    change 78009490+483729408*z t=E t
    unfold E z
    omega
  rw [←a,←d,←e]
  exact TwoHelperBook.contacts 3 _

theorem geometry (t : ℕ) : E t=8*D t+2 ∧ D t<E t ∧ 1278*D t<B t ∧ 159*E t<B t ∧
    D t%576=82 ∧ E t%576=82 ∧ B t%2304=2098 := by unfold E D B;omega

theorem minimum (p : ℕ) :
    (∀ t : ℕ, max (2^30*D t) (2^30*E t)<p*B t) ↔ 6718464≤p := by
  unfold D E B
  rw [TwoHelperPath.constant_fees]
  omega

theorem buy {P : ℕ→Prop} (inv : ∀ n, P n↔P (shortcutStep n)) {W : ℕ→ℕ} (t : ℕ)
    (priceB : 6718464*B t≤W (B t)) (priceD : W (D t)≤2^30*D t) (priceE : W (E t)≤2^30*E t)
    (below : TriplingAgreementBelowWith W P (B t)) : P (B t) ↔ P (9*B t-1) := by
  apply TwoHelperPath.buy inv (contacts t) (by unfold D;omega) (by unfold D;omega)
    (by unfold E;omega) (by unfold E;omega) _ below
  exact (max_le_max priceD priceE).trans_lt (((minimum 6718464).mpr le_rfl t).trans_le priceB)

#print axioms contacts
#print axioms minimum
#print axioms buy
end CollatzConjecture.TwoHelperAnnulus

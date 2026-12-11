import Collatz.Community.Ledger.TwoHelperBook
namespace CollatzConjecture.TwoHelperH1
open TwoHelperPath (Path)
open Function
set_option maxHeartbeats 1800000
def z (t : ℕ) := 2542075554+6115295232*t
def B (t : ℕ) := 47980069502283154+115422332637413376*t
def D (t : ℕ) := 632549744414866+1521681143169024*t
def E (t : ℕ) := 355809231233362+855945643032576*t

theorem contacts (t : ℕ) : Path (B t) (D t) (E t) true true := by
  have a : TwoHelperBook.B 7 (z t)=B t := by
    change 12283282+18874368*z t=B t
    unfold B z
    omega
  have d : TwoHelperBook.D 7 (z t)=D t := by
    change 161938+248832*z t=D t
    unfold D z
    omega
  have e : TwoHelperBook.E 7 (z t)=E t := by
    change 91090+139968*z t=E t
    unfold E z
    omega
  rw [←a,←d,←e]
  exact TwoHelperBook.contacts 7 _

theorem geometry (t : ℕ) : E t<D t ∧ 75*D t<B t ∧ 134*E t<B t ∧
    D t%576=82 ∧ E t%576=82 ∧ B t%576=82 := by unfold E D B;omega

theorem minimum (p : ℕ) :
    (∀ t : ℕ, max (2^30*D t) (2^30*E t)<p*B t) ↔ 14155777≤p := by
  unfold D E B
  rw [TwoHelperPath.constant_fees]
  omega

theorem buy {P : ℕ→Prop} (inv : ∀ n, P n↔P (shortcutStep n)) {W : ℕ→ℕ} (t : ℕ)
    (priceB : 14155777*B t≤W (B t)) (priceD : W (D t)≤2^30*D t) (priceE : W (E t)≤2^30*E t)
    (below : TriplingAgreementBelowWith W P (B t)) : P (B t) ↔ P (9*B t-1) := by
  apply TwoHelperPath.buy inv (contacts t) (by unfold D;omega) (by unfold D;omega)
    (by unfold E;omega) (by unfold E;omega) _ below
  exact (max_le_max priceD priceE).trans_lt (((minimum 14155777).mpr le_rfl t).trans_le priceB)

#print axioms contacts
#print axioms minimum
#print axioms buy
end CollatzConjecture.TwoHelperH1

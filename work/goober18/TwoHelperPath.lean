import Collatz.Ledger.TriplingRevisedRank
import Collatz.Community.Ledger.RebookedCrossedOverlap
import Collatz.Community.Ledger.Original54HeightOneBook
namespace CollatzConjecture.TwoHelperPath
open Function
open RebookedCrossedOverlap (Contact)

def limb (d : ℕ) (side : Bool) := if side then 9*d-1 else d

def Path (b d e : ℕ) (a c : Bool) : Prop :=
  Contact b (limb d a) ∧ Contact (limb d (!a)) (limb e (!c)) ∧ Contact (limb e c) (9*b-1)

private theorem labels {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (m : Contact x y) : P x ↔ P y := by
  obtain ⟨i,j,q⟩:=m
  have p:=OriginalGate54Contacts.labels inv i x
  rw [q] at p
  exact p.trans (OriginalGate54Contacts.labels inv j y).symm

theorem buy {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    {B D E : ℕ} {a c : Bool} (contacts : Path B D E a c)
    (dp : 0<D) (dr : D%9=1) (ep : 0<E) (er : E%9=1)
    (fund : max (W D) (W E) < W B) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9*B-1) := by
  obtain ⟨x,y,z⟩:=contacts
  have d:=below D dp dr ((le_max_left _ _).trans_lt fund)
  have e:=below E ep er ((le_max_right _ _).trans_lt fund)
  have rev {n} (u : P n ↔ P (9*n-1)) (side : Bool) : P (limb n side) ↔ P (limb n (!side)) := by
    cases side
    · exact u
    · exact u.symm
  exact (labels inv x).trans ((rev d a).trans ((labels inv y).trans ((rev e c).symm.trans (labels inv z))))

theorem affine_lt_iff (x dx y dy : ℕ) :
    (∀ t : ℕ, x+dx*t<y+dy*t) ↔ x<y ∧ dx≤dy := by
  constructor
  · intro h
    constructor
    · simpa using h 0
    · by_contra! bad
      have grow:=Nat.mul_le_mul_right (y+1) (show dy+1≤dx by omega)
      rw [Nat.add_mul,Nat.one_mul] at grow
      have fails:=h (y+1)
      omega
  · rintro ⟨a,b⟩ t
    exact Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right _ b)

theorem constant_fees (p q f B S D A E C : ℕ) :
    (∀ t : ℕ, max (q*(D+A*t)) (f*(E+C*t)) < p*(B+S*t)) ↔
      q*D<p*B ∧ q*A≤p*S ∧ f*E<p*B ∧ f*C≤p*S := by
  simp only [Nat.mul_add,←Nat.mul_assoc,max_lt_iff,forall_and,affine_lt_iff]
  tauto

#print axioms buy
#print axioms constant_fees
end CollatzConjecture.TwoHelperPath

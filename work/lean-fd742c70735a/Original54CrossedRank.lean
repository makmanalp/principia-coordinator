import Collatz.Community.Ledger.Original54Crossed
import Collatz.Community.Ledger.Original54HeightOneRank
namespace CollatzConjecture.Original54CrossedRank
open Function
open Original54Crossed (B D cell)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

def Swapped (W : ℕ→ℕ) (b : ℕ) : Prop := ∃ d i j k l : ℕ,
    0<d ∧ d%9=1 ∧ W d<W b ∧ shortcutStep^[i] (9*b-1)=shortcutStep^[j] d ∧
    shortcutStep^[k] b=shortcutStep^[l] (9*d-1)

theorem buy {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {W b}
    (swap : Swapped W b) (below : TriplingAgreementBelowWith W P b) : Q P b := by
  obtain ⟨d,i,j,k,l,dp,dr,fee,up,low⟩:=swap
  have a:=OriginalGate54Contacts.labels inv k b
  have e:=OriginalGate54Contacts.labels inv i (9*b-1)
  rw [low] at a;rw [up] at e
  exact (a.trans (OriginalGate54Contacts.labels inv _ _).symm).trans
    ((below d dp dr fee).symm.trans ((OriginalGate54Contacts.labels inv _ _).trans e.symm))

theorem guarded_iff {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (W : ℕ→ℕ) (guard : ℕ→Prop) :
    (∀ h, guard h → TriplingAgreementBelowWith W P (82+288*h) → Q P (82+288*h)) ↔
    (∀ h, guard h → ¬Swapped W (82+288*h) → TriplingAgreementBelowWith W P (82+288*h) →
      Q P (82+288*h)) := by
  refine ⟨fun old h gh _ below=>old h gh below,?_⟩
  intro residual h gh below
  by_cases hit : Swapped W (82+288*h)
  · exact buy inv hit below
  · exact residual h gh hit below

theorem h2live (u : ℕ) : Live (2098+2304*u) := by
  refine ⟨Or.inr (Or.inr ⟨7+8*u,by ring,?_⟩),Or.inr (by omega)⟩
  rintro (⟨z,h⟩|⟨z,h⟩|⟨g,w,h,_⟩)
  · omega
  · omega
  · have dv : 256∣4^(g+11)*w := dvd_mul_of_dvd_left
        (by exact (show (4:ℕ)^4∣4^(g+11) from Nat.pow_dvd_pow 4 (by omega))) _
    omega

theorem weighted (L M : ℕ) (price : ℕ→ℕ) (v : Fin 36) (q : ℕ)
    (pos : 0<price (B v q)) (ratio : price (D v q)≤(cell v).margin*price (B v q)) :
    Swapped (ThreeRow314Price.weight L price M) (B v q) := by
  obtain ⟨row,don,mpos,small⟩:=Original54Crossed.rows v q
  have helper : D v q=82+576*(D v q/576) := by omega
  have lb : Live (B v q) ∧ B v q%288=82 := by
    rcases row with ⟨lo,_⟩|⟨hi,_⟩
    · exact ⟨(show B v q=82+576*(B v q/576) by omega) ▸ Original54HeightOneRank.live _,by omega⟩
    · exact ⟨(show B v q=2098+2304*(B v q/2304) by omega) ▸ h2live _,by omega⟩
  have ld : Live (D v q) := (show Live (82+576*(D v q/576)) from Original54HeightOneRank.live _) |> (helper.symm ▸ ·)
  have a:=ThreeRow314Price.at_open314 (L:=L) (price:=price) (multiplier:=M) lb.1 lb.2
  have c:=ThreeRow314Price.at_open314 (L:=L) (price:=price) (multiplier:=M) ld (by omega)
  obtain ⟨up,low⟩:=Original54Crossed.contacts v q
  refine ⟨D v q,_,_,_,_,by omega,by omega,?_,up,low⟩
  rw [a,c]
  calc
    _≤((cell v).margin*price (B v q))*D v q := Nat.mul_le_mul_right _ ratio
    _=price (B v q)*((cell v).margin*D v q) := by ring
    _<_ := Nat.mul_lt_mul_of_pos_left small pos

theorem hosted (L : ℕ) (v : Fin 36) (q : ℕ) :
    Swapped (Row314OwnThreeFourFive.weight L) (B v q) := by
  obtain ⟨row,don,mpos,_⟩:=Original54Crossed.rows v q
  have ex:=Original54Crossed.nonspecial v q
  have off : ¬Row314OwnThreeFourFive.Raised (B v q) := by
    unfold Row314OwnThreeFourFive.Raised;rcases row with ⟨x,_⟩|⟨x,_⟩ <;> omega
  have price : Row314OwnThreeFourFive.price (B v q)=1 := by
    simp [Row314OwnThreeFourFive.price,off]
  have helper := Original54HeightOneRank.one_price (D v q/576)
  rw [←show D v q=82+576*(D v q/576) by omega] at helper
  apply weighted L Row314OwnThreeFourFive.ceiling Row314OwnThreeFourFive.price
  · rw [price];decide
  · rw [price,helper];omega

#print axioms hosted
#print axioms guarded_iff
end CollatzConjecture.Original54CrossedRank

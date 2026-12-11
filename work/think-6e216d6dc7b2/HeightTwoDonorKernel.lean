import Collatz.Community.Ledger.TernaryDonorWords
namespace CollatzConjecture.HeightTwoDonorKernel
open Function
open private affine from Collatz.Community.Ledger.TernaryDonorWords
set_option maxHeartbeats 1800000

structure Ray where
  base : ℕ
  stride : ℕ
  deriving DecidableEq

def Ray.atIndex (p : Ray) (i : ℕ) := p.base+p.stride*i
def Ray.upper (p : Ray) : Ray := ⟨9*p.base-1,9*p.stride⟩

theorem upper_at (p : Ray) (i : ℕ) (pos : 0 < p.base) : p.upper.atIndex i=9*p.atIndex i-1 := by
  unfold Ray.atIndex Ray.upper;dsimp only
  rw [Nat.mul_add,Nat.mul_assoc];omega

def meets (p q : Ray) (a b : ℕ) : Bool :=
  decide (2^a ∣ p.stride ∧ 2^b ∣ q.stride ∧ shortcutStep^[a] p.base=shortcutStep^[b] q.base ∧
    shortcutSlope a p.base*(p.stride/2^a)=shortcutSlope b q.base*(q.stride/2^b))

theorem contact {p q : Ray} {a b : ℕ} (ok : meets p q a b=true) (i : ℕ) :
    shortcutStep^[a] (p.atIndex i)=shortcutStep^[b] (q.atIndex i) := by
  obtain ⟨hp,hq,first,slopes⟩:=of_decide_eq_true ok
  unfold Ray.atIndex
  rw [affine a _ _ _ hp,affine b _ _ _ hq,first,slopes]

structure Strip where
  modulus : ℕ
  phase : ℕ
  seed : ℕ
  stride : ℕ
  lowerSource : ℕ
  upperSource : ℕ
  lowerDonor : ℕ
  upperDonor : ℕ
  exchange : Bool
  deriving DecidableEq

def Strip.source (s : Strip) : Ray := ⟨946+1152*s.phase,1152*s.modulus⟩
def Strip.donor (s : Strip) : Ray := ⟨s.seed,s.stride⟩
def Strip.first (s : Strip) := if s.exchange then s.source.upper else s.source
def Strip.second (s : Strip) := if s.exchange then s.source else s.source.upper

def valid (s : Strip) : Bool := decide (s.phase < s.modulus ∧ s.modulus∣2187 ∧
    1152∣s.stride ∧ ((s.seed%144=91 ∧ s.seed%128≠43) ∨ s.seed%576=244) ∧
    s.source.base < s.seed ∧ s.source.stride ≤ s.stride ∧
    81*s.seed<16384*s.source.base ∧ 81*s.stride≤16384*s.source.stride) &&
  (meets s.donor s.first s.lowerDonor s.lowerSource &&
   meets s.donor.upper s.second s.upperDonor s.upperSource)

theorem terms {s : Strip} (ok : valid s=true) :
    s.phase < s.modulus ∧ s.modulus∣2187 ∧ 1152∣s.stride ∧
    ((s.seed%144=91 ∧ s.seed%128≠43) ∨ s.seed%576=244) ∧
    s.source.base < s.seed ∧ s.source.stride ≤ s.stride ∧
    81*s.seed<16384*s.source.base ∧ 81*s.stride≤16384*s.source.stride :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem label {s : Strip} (ok : valid s=true) (i : ℕ) :
    shortcutStep^[s.lowerDonor] (s.donor.atIndex i)=shortcutStep^[s.lowerSource] (s.first.atIndex i) ∧
    shortcutStep^[s.upperDonor] (s.donor.upper.atIndex i)=shortcutStep^[s.upperSource] (s.second.atIndex i) := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  exact ⟨contact a i,contact b i⟩

theorem prices {s : Strip} (ok : valid s=true) (i : ℕ) :
    s.source.atIndex i < s.donor.atIndex i ∧ 81000*s.donor.atIndex i<16384000*s.source.atIndex i ∧
    ((s.donor.atIndex i%144=91 ∧ s.donor.atIndex i%128≠43) ∨ s.donor.atIndex i%576=244) := by
  obtain ⟨_,_,divs,row,big,slope,cheap,rate⟩:=terms ok
  obtain ⟨v,dv⟩:=divs
  have dd : s.stride*i=1152*(v*i) := by rw [dv,Nat.mul_assoc]
  have both:=Nat.mul_le_mul_right i slope
  have fee:=Nat.mul_le_mul_right i rate
  change _*i≤_*i at both
  change 81*s.stride*i≤16384*s.source.stride*i at fee
  rw [Nat.mul_assoc,Nat.mul_assoc] at fee
  change s.source.base+s.source.stride*i < s.seed+s.stride*i ∧
    81000*(s.seed+s.stride*i)<16384000*(s.source.base+s.source.stride*i) ∧ _
  refine ⟨by omega,by omega,?_⟩
  change ((s.seed+s.stride*i)%144=91 ∧ (s.seed+s.stride*i)%128≠43) ∨ (s.seed+s.stride*i)%576=244
  rw [dd];rcases row with ⟨left,right⟩|last
  · left;omega
  right;omega

#print axioms contact
#print axioms label
#print axioms prices
end CollatzConjecture.HeightTwoDonorKernel

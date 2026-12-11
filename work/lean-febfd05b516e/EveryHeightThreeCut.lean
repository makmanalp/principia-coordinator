import Collatz.Community.Ledger.AllDyadicPhysicalGates
import Collatz.Community.Ledger.IndependentParentEndpoints
import Collatz.Community.Ledger.ScaledResidualRecursion
import Collatz.Community.Ledger.MixedPhysicalMember
namespace CollatzConjecture.EveryHeightThreeCut
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentEndpoints (horizon)
open AllDyadicPhysicalGates (gate)
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2000

private theorem next (p : ℕ) (early : 769 ≤ p) : gate (p+1)=2*gate p+1430 := by
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16 ≤ p by omega)
  unfold gate;rw [pow_succ];omega

theorem choose {x : ℕ} (lo : gate 769<x) : ∃ p,769 ≤ p ∧ x ≤ gate p ∧ gate p<2*x+1430 := by
  have unbounded : ∃ i : ℕ, x ≤ gate (769+i) := by
    refine ⟨x+1430,?_⟩
    have:=Nat.lt_two_pow_self (n:=769+(x+1430))
    unfold gate;omega
  let i:=Nat.find unbounded
  have hit : x ≤ gate (769+i) := Nat.find_spec unbounded
  have ip : 0< i := by
    by_contra! bad
    have z : i=0 := by omega
    rw [z] at hit;simp only [Nat.add_zero] at hit;omega
  have prev:=Nat.lt_of_not_ge (Nat.find_min unbounded (show i-1< i by omega))
  have eq:=next (769+(i-1)) (by omega)
  rw [show 769+(i-1)+1=769+i by omega] at eq
  exact ⟨769+i,by omega,hit,by omega⟩

theorem old {b p : ℕ} (large : 769 ≤ p) (below : W b ≤ ExactEvenGatePrice.rate*gate p)
    (inside : gate p<196609*ScaledOuterTrajectories.top b) :
    gate p∈ScaledResidualRecursion.frontier b := by
  let n:=gate p
  have row:=AllDyadicPhysicalGates.phase p large
  have form : n=10+288*(n/288) := by dsimp [n];omega
  have price : W n=ExactEvenGatePrice.rate*n := by
    simpa only [←form] using ExactEvenGatePrice.price (n/288)
  have paid:=MixedPhysicalMember.excluding (AllDyadicPhysicalGates.residual p · large)
  have mem:=(MixedPhysicalMember.membership (by omega : gate p%288=10) inside (below.trans_eq price.symm) paid).2
  refine mem_filter.mpr ⟨mem,?_⟩
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨yes,_⟩:=Bool.and_eq_true_iff.mp pass
  obtain ⟨j,memb,hit⟩:=List.any_eq_true.mp yes
  obtain ⟨px,small⟩:=of_decide_eq_true hit
  have lim:=List.mem_range.mp memb
  have expensive:=(AllDyadicPhysicalGates.residual p j large (by omega)).2.1
  have fit : 10+288*(n/288)<196609*shortcutStep^[j] (gate p) := by change n<_ at expensive;omega
  have reject:=((ExactEvenGatePrice.maximum px).2 (n/288)).mp fit
  change ExactEvenGatePrice.last (shortcutStep^[j] (gate p))<n at small
  omega

/-- A whole previous frontier fails to be minimal whenever its old interval
contains this factor-two window beyond the best independently reachable bound. -/
theorem window {F : ℕ → Finset ℕ} (keep : ∀ b n,n∈ScaledResidualRecursion.frontier b →
    n%3456≠298 → n∈F b) {b x : ℕ} (start : gate 769<x) (cut : 196609*IndependentParentEndpoints.cap b ≤ x)
    (price : W b ≤ ExactEvenGatePrice.rate*x) (wide : 2*x+1430 ≤ 196609*ScaledOuterTrajectories.top b) :
    ∃ n∈F b, n%3456=2026 ∧ n∉(F b).filter (fun k => k<196609*IndependentParentEndpoints.cap b) := by
  obtain ⟨p,big,above,high⟩:=choose start
  have was:=old big (price.trans (Nat.mul_le_mul_left _ above)) (high.trans_le wide)
  have row:=AllDyadicPhysicalGates.phase p big
  refine ⟨gate p,keep b _ was (by omega),row,?_⟩
  intro body
  have small:=(mem_filter.mp body).2
  omega

def source (i : ℕ) := 2548+4608*i

private theorem geometry (i : ℕ) : IndependentParentEndpoints.cap (source i) ≤ 2*source i ∧
    9*source i<2*shortcutStep^[4] (9*source i-1) := by
  let u:=5+9*i
  have b : source i=512*u-12 := by dsimp [source,u];omega
  have pos : 5 ≤ u := by dsimp [u];omega
  have h : 9*source i-1=403+2^9*(9*u-1) := by omega
  have hi : shortcutStep^[9] (9*source i-1)=729*u-17 := by
    rw [h,shortcutIterate_add_pow,show shortcutStep^[9] 403=64 by decide,show shortcutSlope 9 403=81 by decide];omega
  have f : 9*source i-1=3+2^4*(288*u-7) := by omega
  have old : shortcutStep^[4] (9*source i-1)=2592*u-61 := by
    rw [f,shortcutIterate_add_pow,show shortcutStep^[4] 3=2 by decide,show shortcutSlope 4 3=9 by decide];omega
  have smallest:=IndependentParentEndpoints.optimal (b:=source i) (i:=0) (j:=9) (Nat.zero_le _)
    (by unfold horizon;omega)
  change IndependentParentEndpoints.cap (source i) ≤ max (source i) (shortcutStep^[9] (9*source i-1)) at smallest
  rw [hi] at smallest;omega

/-- The strictly smaller menu occurs at *every* sufficiently large caller
2548+4608i. No restriction to powers of two or a finite sample is involved. -/
theorem progression {F : ℕ → Finset ℕ} (keep : ∀ b n,n∈ScaledResidualRecursion.frontier b →
    n%3456≠298 → n∈F b) (i : ℕ) (large : 2^770 ≤ source i) :
    ((F (source i)).filter fun k => k<196609*IndependentParentEndpoints.cap (source i)) ⊂ F (source i) := by
  obtain ⟨short,old⟩:=geometry i
  have clk : ScaledOuterTrajectories.clock (source i)=4 := by
    unfold ScaledOuterTrajectories.clock;exact ite_eq_right (by unfold source;omega)
  change 9*source i<2*shortcutStep^[4] (9*source i-1) at old
  have top : 9*source i<2*ScaledOuterTrajectories.top (source i) := by
    unfold ScaledOuterTrajectories.top;rw [clk];exact old
  have chart : source i=HeightThreeNormalForm.source (4+8*i) := by unfold source HeightThreeNormalForm.source;omega
  have money : W (source i)=81000*source i := by rw [chart,HeightThreeNormalForm.price]
  have start : gate 769<393218*source i := by unfold gate;omega
  have price : W (source i) ≤ ExactEvenGatePrice.rate*(393218*source i) := by
    have p:=Nat.le_mul_of_pos_left (393218*source i) (by decide +kernel : 0<ExactEvenGatePrice.rate)
    omega
  obtain ⟨n,was,_,out⟩:=window keep start (by omega) price (by omega)
  exact (Finset.ssubset_iff_of_subset (filter_subset ..)).mpr ⟨n,was,out⟩

#print axioms choose
#print axioms old
#print axioms window
#print axioms progression
end CollatzConjecture.EveryHeightThreeCut

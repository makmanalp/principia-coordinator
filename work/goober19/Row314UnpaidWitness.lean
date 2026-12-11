import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.Row314Anchor51PriceAdapter

/-! # A pointwise test for an unpaid row-314 caller

A terminating helper cheaper than the caller witnesses the third alternative
of Paid whenever both caller arms terminate. One existing direct donor has
its face value as its weight for every middle/buyer price. The last two
theorems locate fixed odd cofactors in a published Floor ball. Membership
there supplies a price condition, separate from the unpaid hypothesis.
-/
namespace CollatzConjecture.Row314UnpaidWitness

open Function
open Row314CommonRank (Paid parent)
open ThreeRow224Price (Live)
open Row314LocalizedFootprints (LowDonors)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 10000

private theorem meet_of_termination {x y : ℕ} (a : ReachesOne x) (b : ReachesOne y) :
    Row314SmallerTransfers.Meets x y := by
  obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut x).mp a
  obtain ⟨j,hj⟩ := (reachesOne_iff_shortcut y).mp b
  exact ⟨i,j,hi.trans hj.symm⟩

theorem paid_of_terminating_helper {W : ℕ → ℕ} {h c : ℕ} (pos : 0<c) (phase : c%9=1)
    (cheap : W c<W (parent h)) (a : ReachesOne c) (b : ReachesOne (9*c-1))
    (l : ReachesOne (parent h)) (r : ReachesOne (9*parent h-1)) : Paid W h :=
  Or.inr (Or.inr (Or.inl ⟨c,pos,phase,cheap,meet_of_termination l a,meet_of_termination r b⟩))

theorem unpaid_at_one {W : ℕ → ℕ} {h : ℕ} (order : W 1<W (parent h)) (unpaid : ¬Paid W h) :
    ¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1) := by
  by_contra! both
  apply unpaid
  exact paid_of_terminating_helper (by decide) (by decide) order
    ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)
    ((reachesOne_iff_shortcut (9*1-1)).mpr ⟨3,by decide +kernel⟩) both.1 both.2

private theorem live_end {h : ℕ} (last : h%32=31) : Live (parent h) := by
  apply Row314Anchor51PriceAdapter.live_parent
  rintro (first|second|⟨g,w,eqn,_⟩)
  · omega
  · omega
  · have div : 256∣4^(g+11)*w := dvd_mul_of_dvd_left
      ((by decide : 256∣4^11).trans (Nat.pow_dvd_pow 4 (by omega : 11≤g+11))) w
    change 3*(82+288*h)=278+4^(g+11)*w at eqn
    omega

/-- A landed direct donor, at its parameter zero. -/
abbrev donor : ℕ := 14296163122

private theorem donor_key (E : ℕ → Prop) (L : ℕ) : Row314MiddleRaise.weight E L donor=donor := by
  have live : Live donor := live_end (h:=49639455) (by decide)
  have low : LowDonors donor := Or.inr (Or.inr (Or.inl (.gate5 0)))
  have phase : ¬Row314OwnThreeFourFive.Raised donor := by
    unfold Row314OwnThreeFourFive.Raised donor
    omega
  change ThreeRow314Price.weight L _ _ donor=donor
  rw [ThreeRow314Price.at_open314 live (by decide : donor%288=82),
    Row314MiddleRaise.at_floor (Or.inl low), Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six Row314OwnOneFullGradeTable.grade (by decide : donor%4608≠946),
    Row314FlexiblePrice.at_not_one Row314OwnOneFullGradeTable.grade (by decide : donor%576≠82),
    Row314StratifiedPrice.of_A Row314OwnOneFullGradeTable.grade (by decide : donor%2304=2098) phase low, Nat.one_mul]

/-- The cutoff is independent of L and of the predicate used to raise Middle prices. -/
theorem unpaid_above_donor {h L : ℕ} {E : ℕ → Prop} (live : Live (parent h))
    (large : donor<parent h) (unpaid : ¬Paid (Row314MiddleRaise.weight E L) h) :
    ¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1) := by
  have rank : parent h ≤ Row314MiddleRaise.weight E L (parent h) := by
    change parent h ≤ ThreeRow314Price.weight L _ _ (parent h)
    rw [ThreeRow314Price.at_open314 live (show parent h%288=82 by unfold parent; omega)]
    exact Nat.le_mul_of_pos_left _ (Row314MiddleRaise.positive _ _)
  have cheap : Row314MiddleRaise.weight E L donor<Row314MiddleRaise.weight E L (parent h) := by
    rw [donor_key]
    exact large.trans_le rank
  by_contra! both
  apply unpaid
  exact paid_of_terminating_helper (by decide) (by decide) cheap
    ((reachesOne_iff_shortcut donor).mpr ⟨145,by decide +kernel⟩)
    ((reachesOne_iff_shortcut (9*donor-1)).mpr ⟨164,by decide +kernel⟩) both.1 both.2

theorem unpaid_shell {k u L : ℕ} {E : ℕ → Prop} (depth : 26≤k) (pos : 0<u)
    (unpaid : ¬Paid (Row314MiddleRaise.weight E L) (2^k*u-1)) :
    ¬ReachesOne (parent (2^k*u-1)) ∨ ¬ReachesOne (9*parent (2^k*u-1)-1) := by
  have mass : 2^26≤2^k*u :=
    (Nat.pow_le_pow_right (by decide : 0<2) depth).trans (Nat.le_mul_of_pos_right _ pos)
  have div : 32∣2^k*u := dvd_mul_of_dvd_left
    (show 2^5∣2^k from Nat.pow_dvd_pow 2 (by omega)) _
  refine unpaid_above_donor (h:=2^k*u-1) (live_end (by omega)) ?_ unpaid
  unfold parent donor
  omega

/-- This gate in the published companion book is the witness for Floor ball 1. -/
theorem floor_ball (q : ℕ) :
    Row314StratifiedPrice.Floor LowDonors (parent (127+288*(95159+3^11*q))) := by
  refine Or.inr (Or.inl ⟨95159+3^11*q,rfl,?_⟩)
  let g := Row314FootRank.b729_54[16]'(by decide +kernel)
  refine ⟨Row314FootRank.b729_54,.of729_54,g,List.getElem_mem (by decide +kernel),?_⟩
  change (82+288*(226+512*(95159+3^11*q)))%13060694016=14031830674%13060694016
  rw [show 82+288*(226+512*(95159+3^11*q))=14031830674+13060694016*(2*q) by ring]
  simp

private theorem ball_address {e u : ℕ} (start : 2^e*u ≡ 856435 [MOD 1594323]) (n : ℕ) :
    ∃ q, 2^(e+5+1062882*n)*u-1=127+288*(95159+3^11*q) := by
  have period : (2:ℕ)^1062882 ≡ 1 [MOD 1594323] := by decide +kernel
  have turn := (period.pow n).mul start
  have addr : (2^(1062882*n)*(2^e*u))%1594323=856435 := by
    simpa only [Nat.ModEq,pow_mul,one_pow,one_mul,Nat.mod_eq_of_lt (by decide : 856435<1594323)] using turn
  let x:=2^(1062882*n)*(2^e*u)
  change x%1594323=856435 at addr
  have exactMass := Nat.mod_add_div x 1594323
  rw [addr] at exactMass
  refine ⟨x/1594323,?_⟩
  rw [show 2^(e+5+1062882*n)*u=32*x by dsimp only [x];rw [pow_add,pow_add];ring]
  omega

/-- Both fixed-cofactor sequences are in the actual Floor and Buyer Kept predicates.
The first meets the test with cofactor one; the second begins at depth 54. -/
theorem fixed_floor {e u : ℕ} (start : 2^e*u ≡ 856435 [MOD 1594323]) (n : ℕ) (E : ℕ → Prop) :
    let h:=2^(e+5+1062882*n)*u-1
    Row314StratifiedPrice.Floor LowDonors (parent h) ∧
      Row314StratifiedPrice.Keep LowDonors Row314TwoFamilyIndependentFootprints.Donors (parent h) ∧
      ¬Row314MiddleRaise.Promoted E (parent h) := by
  obtain ⟨q,eqn⟩:=ball_address start n
  have f:=floor_ball q
  dsimp only
  rw [eqn]
  exact ⟨f,(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inl f),
    fun promoted => promoted.2.2.2.1 f⟩

theorem fixed_cofactors (n : ℕ) :
    Row314StratifiedPrice.Floor LowDonors (parent (2^(700021+1062882*n)-1)) ∧
    Row314StratifiedPrice.Floor LowDonors (parent (2^(54+1062882*n)*6779-1)) := by
  have a:= (fixed_floor (e:=700016) (u:=1) (by decide +kernel) n (fun _ => True)).1
  have b:= (fixed_floor (e:=49) (u:=6779) (by decide +kernel) n (fun _ => True)).1
  exact ⟨by simpa only [Nat.mul_one] using a,b⟩

#print axioms unpaid_at_one
#print axioms unpaid_above_donor
#print axioms unpaid_shell
#print axioms fixed_cofactors
end CollatzConjecture.Row314UnpaidWitness

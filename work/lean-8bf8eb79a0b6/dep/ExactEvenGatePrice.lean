import Collatz.Community.Ledger.EvenCoverStrictPrice

namespace CollatzConjecture.ExactEvenGatePrice
open TriplingNineStackedThree EvenCoverActualParent
open private free_mod from Collatz.Community.Ledger.TriplingNineStackedThree
open private off_rank from Collatz.Community.Ledger.ThreeLow224RankWindow

def rate : ℕ := 2097152000*weight 5
def last (x : ℕ) := 10+288*((196609*x-11)/288)

theorem free (k : ℕ) : Free (10+288*k) := by
  apply (free_mod _).mp
  have residues : (10+288*k)%576=10 ∨ (10+288*k)%576=298 := by omega
  rcases residues with hit|hit <;> rw [hit] <;> decide +kernel

theorem price (k : ℕ) : W (10+288*k)=rate*(10+288*k) := by
  let c:=10+288*k
  have off : ¬Bottom c := by unfold Bottom;dsimp [c];omega
  have freeC : Free c := free k
  have tierC : tier c=5 := by simp [tier,show c%144=10 by dsimp [c];omega]
  change ThreeLow224RankWindow.W 1 c=rate*c
  rw [off_rank 1 c off]
  unfold rank
  rw [ite_eq_left freeC,tierC]
  unfold rate
  ring

theorem factor : cost=152*(rate*196609) := by decide +kernel

theorem maximum {x : ℕ} (pos : 0<x) : last x<196609*x ∧
    ∀ k, 10+288*k<196609*x ↔ 10+288*k≤last x := by
  unfold last
  constructor
  · omega
  intro k;omega

theorem exact {x B : ℕ} (pos : 0<x) :
    (∀ k, 10+288*k<196609*x → W (10+288*k)<W B) ↔ rate*last x<W B := by
  constructor
  · intro all
    have h:=all ((196609*x-11)/288) (maximum pos).1
    rwa [price] at h
  intro bound k ht
  rw [price]
  exact (Nat.mul_le_mul_left rate (((maximum pos).2 k).mp ht)).trans_lt bound

#print axioms free
#print axioms price
#print axioms maximum
#print axioms exact
end CollatzConjecture.ExactEvenGatePrice

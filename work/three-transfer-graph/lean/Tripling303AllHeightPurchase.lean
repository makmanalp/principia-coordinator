import Collatz.Community.Ledger.Tripling303CofactorPurchase

namespace CollatzConjecture.Tripling303AllHeightPurchase
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private halves plain lower_terminal from Collatz.Community.Ledger.Tripling303CofactorPurchase

/-- An odd number of halvings can be chosen at every binary height, with
a factor-four window for the subsequent physical comparison. -/
theorem window (h : ℕ) (height : 31 ≤ h) : ∃ i : ℕ,
    64 ≤ (2:ℕ)^(1+2*i) ∧ 16*3^h ≤ 2^(h+(1+2*i)) ∧ 2^(h+(1+2*i)) < 64*3^h := by
  let ok := fun i : ℕ => 16*3^h ≤ (2:ℕ)^(h+(1+2*i))
  have exists_ok : ∃ i, ok i := by
    refine ⟨h+4, ?_⟩
    change 16*3^h ≤ (2:ℕ)^(h+(1+2*(h+4)))
    have a : (3:ℕ)^h ≤ 4^h := Nat.pow_le_pow_left (by decide) h
    have b := Nat.mul_le_mul_left 16 a
    calc
      16*3^h ≤ 16*4^h := b
      _ = 2^(4+2*h) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  let i := Nat.find exists_ok
  have good : 16*3^h ≤ 2^(h+(1+2*i)) := Nat.find_spec exists_ok
  have ratio : 2*(2:ℕ)^h < 3^h := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ h)
    rw [hj, pow_add (2:ℕ) 2 j, pow_add (3:ℕ) 2 j]
    have p := Nat.pow_le_pow_left (by decide : 2 ≤ 3) j
    have q : (0:ℕ) < 2^j := by positivity
    norm_num
    omega
  have six : 6 ≤ 1+2*i := by
    by_contra! bad
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+(1+2*i) ≤ h+5 by omega)
    rw [pow_add (2:ℕ) h 5] at p
    norm_num at p
    omega
  have bad := Nat.find_min exists_ok (show i-1 < i by omega)
  change ¬ 16*3^h ≤ 2^(h+(1+2*(i-1))) at bad
  have shift : (2:ℕ)^(h+(1+2*i)) = 4*2^(h+(1+2*(i-1))) := by
    rw [show h+(1+2*i) = (h+(1+2*(i-1)))+2 by omega, pow_add]
    ring
  exact ⟨i, Nat.pow_le_pow_right (by decide : 0 < 2) six, good, by omega⟩

/-- The named helper costs between B/26 and B/6 when the parent's free
class is priced at its physical value. -/
theorem wallet (k j h s t : ℕ) (ht : 0 < t) (long : 64 ≤ (2:ℕ)^s)
    (lo : 16*3^h ≤ 2^(h+s)) (hi : 2^(h+s) < 64*3^h)
    (physical : 2^h*t = 308+486*k) (cut : 3^h*t = 1+2^s*(8377+12288*j)) :
    6*(6283+9216*j) < 91+144*k ∧ 91+144*k < 26*(6283+9216*j) := by
  let W := 308+486*k
  let Y := 8377+12288*j
  change 3^h*t = 1+2^s*Y at cut
  have factor : 2^(h+s)*t = 2^s*W := by
    rw [pow_add, show 2^h*2^s*t = 2^s*(2^h*t) by ring, physical]
  have left := Nat.mul_le_mul_right t lo
  have right := Nat.mul_lt_mul_of_pos_right hi ht
  rw [factor, show 16*3^h*t = 16*(3^h*t) by ring, cut] at left
  rw [factor, show 64*3^h*t = 64*(3^h*t) by ring, cut] at right
  have wlo : 16*Y < W := by
    by_contra! bad
    have x := Nat.mul_le_mul_left (2^s) bad
    nlinarith only [left, x]
  have whi : W ≤ 64*Y := by
    by_contra! bad
    have x := Nat.mul_le_mul_left (2^s) (show 64*Y+1 ≤ W by omega)
    nlinarith only [right, x, long]
  dsimp [W,Y] at wlo whi
  omega

theorem at_original_rank {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {bl : List (ℕ × ℕ)} {tree : TriplingLowClockTree.NCover}
    (safe : gSafe bl 38 38 tree 2 1 = true) (p303 : permit bl (91,144) = true)
    (k j h s t : ℕ) (ht : 0 < t) (height : 31 ≤ h) (long : 64 ≤ (2:ℕ)^s)
    (lo : 16*3^h ≤ 2^(h+s)) (hi : 2^(h+s) < 64*3^h)
    (physical : 2^h*t = 308+486*k) (cut : 3^h*t = 1+2^s*(8377+12288*j))
    (below : TriplingAgreementBelowWith (rank bl) P (91+144*k)) :
    (P (91+144*k) ↔ P (307+486*k)) ∧ (P (91+144*k) ↔ P (9*(91+144*k)-1)) := by
  obtain ⟨wlo, whi⟩ := wallet k j h s t ht long lo hi physical cut
  have bf := permit_free p303 k
  change Free bl (91+144*k) at bf
  have cf := permit_free p303 (43+64*j)
  change Free bl (91+144*(43+64*j)) at cf
  rw [show 91+144*(43+64*j) = 6283+9216*j by ring] at cf
  have br := rank_free bf
  have cr := rank_free cf
  have paid := below (6283+9216*j) (by omega) (by omega)
    (show rank bl (6283+9216*j) < rank bl (91+144*k) by rw [cr,br]; omega)
  have rise := iter_label hp (adaptive_odd_shift h t ht)
  rw [physical,cut,show 308+486*k-1=307+486*k by omega,
    show 1+2^s*(8377+12288*j)-1=2^s*(8377+12288*j) by omega] at rise
  have near := plain hp "OH" (8377,12288) (6283,9216) (by decide +kernel) j
  change P (8377+12288*j) ↔ P (6283+9216*j) at near
  have exit_path := plain hp "HOHOHHHHHH" (56546,82944) (497,729) (by decide +kernel) j
  change P (56546+82944*j) ↔ P (497+729*j) at exit_path
  rw [show 9*(6283+9216*j)-1=56546+82944*j by omega] at paid
  obtain ⟨x,xpos,xs,lx⟩ := lower_terminal hp k h t height physical
  have l1 := interval_of safe hp (prices bl) below xpos (by rw [br]; exact xs)
  have r1 := interval_of safe hp (prices bl) below (n:=497+729*j) (by omega) (by rw [br]; omega)
  have up := rise.trans ((halves hp s _).trans (near.trans (paid.trans (exit_path.trans r1))))
  have answer := (lx.trans l1).trans up.symm
  have route := plain hp "HOH" (818,1296) (307,486) (by decide +kernel) k
  change P (818+1296*k) ↔ P (307+486*k) at route
  rw [show 9*(91+144*k)-1=818+1296*k by omega]
  exact ⟨answer, answer.trans route.symm⟩

def seven : List (ℕ × ℕ) := [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),
  (288,262),(288,136),(576,172),(576,280),(288,28),(288,244)]
def six := seven ++ [(576,460)]
def five := six ++ [(288,82)]

theorem actual_permissions : permit seven (91,144) = true ∧
    permit six (91,144) = true ∧ permit five (91,144) = true := by decide +kernel

#print axioms window
#print axioms wallet
#print axioms at_original_rank
#print axioms actual_permissions
end CollatzConjecture.Tripling303AllHeightPurchase

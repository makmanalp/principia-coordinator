import Collatz.Community.Ledger.TriplingChargedClassRank

/-! A variable-length ordinary prefix reaches a genuinely priced smaller
303-parent. All subsequent uses of the interval keep the original Below. -/
namespace CollatzConjecture.Tripling303CofactorPurchase
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (w : String) (a b : Form) (test : follow (fun _ => false) a (digits w) = some b)
    (k : ℕ) : P (value a k) ↔ P (value b k) :=
  walk_label hp (afford := fun _ => false) (by intros; contradiction) (digits w) a b test

private theorem halves {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s c : ℕ) : P (2^s*c) ↔ P c := by
  induction s with
  | zero => simp
  | succ s ih =>
    have first := hp (2*(2^s*c))
    have even : Even (2*(2^s*c)) := ⟨2^s*c, by omega⟩
    rw [shortcutStep, if_pos even, show 2*(2^s*c)/2 = 2^s*c by omega] at first
    rw [pow_succ, show 2^s*2*c = 2*(2^s*c) by ring]
    exact first.trans ih

/-- The physical wallet bounds, including a lower bound that places the helper
strictly above the ordinary input interval. -/
theorem wallet (k j h s t : ℕ) (ht : 0 < t) (hs : 16 < 2^s)
    (low : 2^(h+s) ≤ 16*3^h) (high : 32*3^h < 3*2^(h+s))
    (physical : 2^h*t = 308+486*k) (cut : 3^h*t = 1+2^s*(6283+9216*j)) :
    91+144*k < 5*(6283+9216*j) ∧ 25*(6283+9216*j) < 8*(91+144*k) := by
  let W := 308+486*k
  let C := 6283+9216*j
  change 3^h*t = 1+2^s*C at cut
  have factor : 2^(h+s)*t = 2^s*W := by
    rw [pow_add, show 2^h*2^s*t = 2^s*(2^h*t) by ring, physical]
  have left := Nat.mul_le_mul_right t low
  have right := Nat.mul_lt_mul_of_pos_right high ht
  rw [factor, show 16*3^h*t = 16*(3^h*t) by ring, cut] at left
  rw [show 32*3^h*t = 32*(3^h*t) by ring, cut,
    show 3*2^(h+s)*t = 3*(2^(h+s)*t) by ring, factor] at right
  have wlow : W ≤ 16*C := by
    by_contra! bad
    have x := Nat.mul_le_mul_left (2^s) (show 16*C+1 ≤ W by omega)
    nlinarith only [left, x, hs]
  have whigh : 32*C < 3*W := by
    by_contra! bad
    have x := Nat.mul_le_mul_left (2^s) bad
    nlinarith only [right, x]
  dsimp [W,C] at wlow whigh
  omega

private theorem lower_terminal {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k h t : ℕ) (height : 31 ≤ h) (physical : 2^h*t = 308+486*k) :
    ∃ n, 0 < n ∧ 38*n < 91+144*k ∧ (P (91+144*k) ↔ P n) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le height
  have shape : 2147483648*(2^a*t) = 308+486*k := by
    rw [pow_add] at physical
    norm_num at physical
    simpa only [Nat.mul_assoc] using physical
  have pre := plain hp "OOHO" (91,144) (155,243) (by decide +kernel) k
  have ladder := plain hp "OHOHOHOHOHOHOHOHOHOHOHOHOHOHOH" (1,1073741824) (1,14348907)
    (by decide +kernel) (2^a*t)
  change P (91+144*k) ↔ P (155+243*k) at pre
  change P (1+1073741824*(2^a*t)) ↔ P (1+14348907*(2^a*t)) at ladder
  rw [show 155+243*k = 1+1073741824*(2^a*t) by omega] at pre
  exact ⟨_, by omega, by omega, pre.trans ladder⟩

/-- One call to Below at the original B, followed by the same original interval
on the two numerical endpoints. C is a smaller member of the physical 303 row. -/
theorem at_original_rank {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {bl : List (ℕ × ℕ)} {tree : TriplingLowClockTree.NCover}
    (safe : gSafe bl 38 38 tree 2 1 = true) (p303 : permit bl (91,144) = true)
    (k j h s t : ℕ) (ht : 0 < t) (height : 31 ≤ h) (hs : 16 < 2^s)
    (low : 2^(h+s) ≤ 16*3^h) (high : 32*3^h < 3*2^(h+s))
    (physical : 2^h*t = 308+486*k) (cut : 3^h*t = 1+2^s*(6283+9216*j))
    (below : TriplingAgreementBelowWith (rank bl) P (91+144*k)) :
    (P (91+144*k) ↔ P (307+486*k)) ∧ (P (91+144*k) ↔ P (9*(91+144*k)-1)) := by
  obtain ⟨wlo, whi⟩ := wallet k j h s t ht hs low high physical cut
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
  rw [physical,cut] at rise
  have high_label : P (307+486*k) ↔ P (6283+9216*j) := by
    rw [show 308+486*k-1=307+486*k by omega,
      show 1+2^s*(6283+9216*j)-1=2^s*(6283+9216*j) by omega] at rise
    exact rise.trans (halves hp s _)
  have exit_path := plain hp "HOHOHHHHHH" (56546,82944) (497,729) (by decide +kernel) j
  change P (56546+82944*j) ↔ P (497+729*j) at exit_path
  rw [show 9*(6283+9216*j)-1=56546+82944*j by omega] at paid
  obtain ⟨x, xpos, xs, lx⟩ := lower_terminal hp k h t height physical
  have l1 := interval_of safe hp (prices bl) below xpos (by rw [br]; exact xs)
  have r1 := interval_of safe hp (prices bl) below (n:=497+729*j) (by omega) (by rw [br]; omega)
  have physical_label := (lx.trans l1).trans (high_label.trans (paid.trans (exit_path.trans r1))).symm
  have route := plain hp "HOH" (818,1296) (307,486) (by decide +kernel) k
  change P (818+1296*k) ↔ P (307+486*k) at route
  rw [show 9*(91+144*k)-1=818+1296*k by omega]
  exact ⟨physical_label,physical_label.trans route.symm⟩

/-- The two index reductions cannot make a first move at any sufficiently
accurate representative of the canonical mixed germ. -/
theorem normalization_obstruction (k : ℕ) (dyadic : 8 ∣ 308+486*k) (ternary : 27 ∣ k) :
    k%4=2 ∧ k%27=0 ∧ (3*(91+144*k)+10)%4≠0 ∧ ((2*(91+144*k)-182)/27)%9=0 := by
  obtain ⟨a,ha⟩ := dyadic
  obtain ⟨b,hb⟩ := ternary
  omega

#print axioms wallet
#print axioms at_original_rank
#print axioms normalization_obstruction
end CollatzConjecture.Tripling303CofactorPurchase

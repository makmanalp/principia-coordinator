import Collatz.Community.Ledger.SameCofactorCashTwentyOneShallow

/-! # Tower-21 class: the exact residual (D0) and the equal-clock arm merges at cells 35, 36 (D1)

Sorbet173 (backlog #320). Drafts D0, D1 of Dingus131 (note n-a57ff0607a, `work/tower21-split/DRAFTS.md`).
Same class `3^(h-19)*w = 491007206725627 (mod 2^50)` as `SameCofactorCashTwentyOneShallow`.

* `step_of_cash`: the class gives `Q P B` from one iterate of the lower arm at or below `B/196609`.
* `merge_35`, `merge_36`: at `h = 35, 36` the two arms `B = 10+144k` and `9B-1` reach the same value after
  `h+54` shortcut steps, on the whole class, by two affine words with the same output (no `Below`).
* `q_35`, `q_36`: `Q P B` follows for any invariant `P`. -/

namespace CollatzConjecture.SameCofactorCashTwentyOneMerge

open TriplingOneFamilySparseRequests SameCofactorCashTwentyOne SameCofactorCashTwentyOneShallow

theorem step_of_cash {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ)
    (hh : 20 ≤ h) (cell : 243*k + 17 = 2^h * w)
    (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k))
    (n a : ℕ) (ha : shortcutStep^[n] (10 + 144*k) = a) (pa : 0 < a) (ca : 196609 * a ≤ 10 + 144*k) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  have pw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at cell; omega
    · exact h0
  have floor := SameCofactorCashTwentyOne.floor_rank (10+144*k)
  have cashed : ∀ n, 0 < n → 196609*n ≤ 10+144*k → (P n ↔ P 1) := fun n pn c =>
    interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below pn (c.trans floor)
  have lo : P (10+144*k) ↔ P 1 := by
    rw [OneFamilyChainEndToEnd.label_iterate hp n (10+144*k), ha]
    exact cashed _ pa ca
  have hsplit : 2^h = 2^19*2^(h-19) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega : 19 ≤ h)]
  have e4 : 2^(h+2)*w = 4*(2^h*w) := by ring
  have tower2 : 4*(243*k+17)-1 = 2^(h+2)*w-1 := by
    rw [cell, e4]
  have tower3 : 3^(h+2)*w = 3^21*(3^(h-19)*w) := by
    rw [← Nat.mul_assoc, ← pow_add, show 21+(h-19) = h+2 by omega]
  have up : shortcutStep^[50] (shortcutStep^[h+2] (shortcutStep^[2] (9*(10+144*k)-1))) =
      shortcutStep^[50] (shortcutStep^[h-19] (2^(h-19)*w-1)) := by
    rw [SameCofactorCashTwentyOne.nine_two, tower2, SameCofactorCashTwentyOne.climb (h+2) w pw,
      SameCofactorCashTwentyOne.climb (h-19) w pw, tower3,
      SameCofactorCashTwentyOne.coalesce _ cls, Nat.one_mul]
  have p2 : 2 ≤ 2^(h-19) :=
    calc 2 = 2^1 := rfl
      _ ≤ 2^(h-19) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have pX : 2 ≤ 2^(h-19)*w := by nlinarith
  have sibCash : 196609*(2^(h-19)*w-1) ≤ 10+144*k := by
    apply SameCofactorCashTwentyOne.cash_sibling k
    rw [cell, hsplit, Nat.mul_assoc, show (2:ℕ)^19 = 524288 by norm_num]
  have L := OneFamilyChainEndToEnd.label_iterate hp
  have e1 := L 2 (9*(10+144*k)-1)
  have e2 := L (h+2) (shortcutStep^[2] (9*(10+144*k)-1))
  have e3 := L 50 (shortcutStep^[h+2] (shortcutStep^[2] (9*(10+144*k)-1)))
  have e4 := L 50 (shortcutStep^[h-19] (2^(h-19)*w-1))
  have e5 := L (h-19) (2^(h-19)*w-1)
  have hi : P (9*(10+144*k)-1) ↔ P 1 :=
    e1.trans (e2.trans (e3.trans ((Iff.of_eq (congrArg P up)).trans (e4.symm.trans
      (e5.symm.trans (cashed _ (by omega) sibCash))))))
  exact lo.trans hi.symm

/-- The upper arm `9B-1` as an affine family on the class `k % M = c`. -/
theorem upper_split (k M c : ℕ) (hk : k % M = c) :
    9*(10+144*k)-1 = (89+1296*c) + (1296*M)*(k/M) := by
  have e : 9*(10+144*k)-1 = 89+1296*k := by omega
  rw [e]
  conv_lhs => rw [← Nat.mod_add_div k M, hk]
  ring

/-- Two affine words with the same output merge the arms. -/
theorem merge_of_words (n k M c x y : ℕ) (kc : k % M = c)
    (w1 : run n (10+144*c) (144*M) = some (x,y))
    (w2 : run n (89+1296*c) (1296*M) = some (x,y)) :
    shortcutStep^[n] (10 + 144*k) = shortcutStep^[n] (9*(10 + 144*k) - 1) := by
  rw [parent_split k M c kc, upper_split k M c kc, run_sound _ _ _ _ _ _ w1,
    run_sound _ _ _ _ _ _ w2]

/-- Cell `h = 35`: the arms merge after `89` shortcut steps on the whole class. -/
theorem merge_35 (w k : ℕ) (cell : 243*k + 17 = 2^35 * w)
    (cls : (3^(35-19) * w) % 2^50 = 491007206725627) :
    shortcutStep^[89] (10 + 144*k) = shortcutStep^[89] (9*(10 + 144*k) - 1) :=
  merge_of_words 89 k (2^35*2^50) 33515441464822002553152533 621953690050168920464798 717897987691852588770249
    (k_class_gen k w 589956999216187 33515441464822002553152533 (2^35) (2^50) cell
      (w_class (3^(35-19)) w 491007206725627 1088860366289089 589956999216187 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem q_35 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^35 * w) (cls : (3^(35-19) * w) % 2^50 = 491007206725627) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  move hp (merge_35 w k cell cls)

/-- Cell `h = 36`: the arms merge after `90` shortcut steps on the whole class. -/
theorem merge_36 (w k : ℕ) (cell : 243*k + 17 = 2^36 * w)
    (cls : (3^(36-19) * w) % 2^50 = 491007206725627) :
    shortcutStep^[90] (10 + 144*k) = shortcutStep^[90] (9*(10 + 144*k) - 1) :=
  merge_of_words 90 k (2^36*2^50) 31152700282162418953184277 867161644693888117452167 2153693963075557766310747
    (k_class_gen k w 947252270967145 31152700282162418953184277 (2^36) (2^50) cell
      (w_class (3^(36-19)) w 491007206725627 1113553393324779 947252270967145 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem q_36 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^36 * w) (cls : (3^(36-19) * w) % 2^50 = 491007206725627) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  move hp (merge_36 w k cell cls)

#print axioms merge_35
#print axioms merge_36
#print axioms step_of_cash

end CollatzConjecture.SameCofactorCashTwentyOneMerge

#!/usr/bin/env python3
import json
C={int(k):v for k,v in json.load(open('consts.json')).items()}
R=491007206725627
head=r'''import Collatz.Community.Ledger.SameCofactorCashTwentyOne

/-! # Step at the explicit (2;1,4) family: the shallow cells 62 ≤ h ≤ 80, h ≠ 78

Pandoro152 (proposal prop-ccee4719d60d, backlog #313). Paper statement and replay by Dingus129
(note n-5d10c21d4f §4(a), `shallow.py`); the landed family is `SameCofactorCashTwentyOne`
(Pandoro148, paper by Dingus127, n-375b7a9257), whose `step` covers `h ≥ 81`.

Same class `3^(h-19)·w ≡ 491007206725627 (mod 2^50)`, same hypotheses, no new condition on `w`.
The upper arm is the landed one (`nine_two`, `climb`, `coalesce`, `cash_sibling`; valid for `h ≥ 20`).
For the lower arm the class fixes `w` mod `2^50`, so the cell fixes `k` mod `2^(h+50)`, and one affine
word of `h+4+s` letters on that class cashes `B = 10+144k`:
`196609·T^(h+4+s)(B) ≤ B`, with
`s = 14 5 6 8 8 9 9 4 27 2 4 1 5 1 3 0 0 2` at `h = 62 … 77, 79, 80`.
At `h = 78` no `s ≤ 50` works on the whole class; that cell is excluded explicitly. -/

namespace CollatzConjecture.SameCofactorCashTwentyOneShallow

open TriplingOneFamilySparseRequests

/-- Invert the odd factor of the class: `a·w ≡ R` and `inv·a ≡ 1` give `w ≡ inv·R (mod M)`. -/
theorem w_class (a w R inv wr M : ℕ) (cls : (a*w) % M = R) (h1 : (inv*a) % M = 1 % M)
    (h2 : (inv*R) % M = wr % M) (hlt : wr < M) : w % M = wr := by
  have e0 : a*w ≡ R [MOD M] := by
    show (a*w) % M = R % M
    rw [← cls, Nat.mod_mod]
  have e1 : inv*(a*w) ≡ inv*R [MOD M] := Nat.ModEq.mul_left inv e0
  have e2 : (inv*a)*w ≡ 1*w [MOD M] := Nat.ModEq.mul_right w h1
  rw [Nat.mul_assoc, Nat.one_mul] at e2
  have e3 : inv*R ≡ wr [MOD M] := h2
  have e4 : w ≡ wr [MOD M] := e2.symm.trans (e1.trans e3)
  unfold Nat.ModEq at e4
  rw [e4]
  exact Nat.mod_eq_of_lt hlt

/-- The cell `243k+17 = N·w` with `w` fixed mod `M` fixes `k` mod `N·M`. -/
theorem k_class_gen (k w wr c N M : ℕ) (cell : 243*k+17 = N*w) (hw : w % M = wr)
    (hc : (243*c+17) % (N*M) = (N*wr) % (N*M)) (hcop : Nat.Coprime (N*M) 243)
    (hlt : c < N*M) : k % (N*M) = c := by
  have e : N*w = N*wr + (N*M)*(w/M) := by
    conv_lhs => rw [← Nat.mod_add_div w M, hw]
    ring
  have h1 : 243*k+17 ≡ 243*c+17 [MOD N*M] := by
    unfold Nat.ModEq
    rw [cell, e, hc, Nat.add_mul_mod_self_left]
  have h3 : 243*k ≡ 243*c [MOD N*M] := Nat.ModEq.add_right_cancel' 17 h1
  have h4 : k ≡ c [MOD N*M] :=
    Nat.ModEq.cancel_left_of_coprime (by first | exact hcop | exact hcop.symm) h3
  unfold Nat.ModEq at h4
  rw [h4]
  exact Nat.mod_eq_of_lt hlt

/-- The landed argument with the lower arm supplied as an affine word on a class of `k`. -/
theorem step_of_lower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ)
    (hh : 20 ≤ h) (cell : 243*k + 17 = 2^h * w)
    (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k))
    (n M c x y : ℕ) (kc : k % M = c)
    (word : SameCofactorCashTwentyOne.run n (10+144*c) (144*M) = some (x,y))
    (bx : 196609*x ≤ 10+144*c) (bd : 196609*y ≤ 144*M) (px : 0 < x) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  have pw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at cell; omega
    · exact h0
  have floor := SameCofactorCashTwentyOne.floor_rank (10+144*k)
  have cashed : ∀ n, 0 < n → 196609*n ≤ 10+144*k → (P n ↔ P 1) := fun n pn c =>
    interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below pn (c.trans floor)
  -- lower arm
  have lowB : shortcutStep^[n] (10+144*k) = x + y*(k/M) := by
    rw [SameCofactorCashTwentyOne.parent_split k M c kc]
    exact SameCofactorCashTwentyOne.run_sound _ _ _ _ _ _ word
  have lowCash : 196609*(x + y*(k/M)) ≤ 10+144*k := by
    rw [SameCofactorCashTwentyOne.parent_split k M c kc]
    exact SameCofactorCashTwentyOne.cash_affine _ _ _ _ _ _ bx bd
  have lo : P (10+144*k) ↔ P 1 := by
    rw [OneFamilyChainEndToEnd.label_iterate hp n (10+144*k), lowB]
    exact cashed _ (Nat.lt_of_lt_of_le px (Nat.le_add_right _ _)) lowCash
  -- upper arm (as landed)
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
'''
cells=''
for h in sorted(C):
    inv,wr,c,n,x,y=C[h]
    cells+=f'''
/-- Cell `h = {h}`: `w ≡ {wr} (mod 2^50)`, lower arm cashed after `{n}` letters. -/
theorem step_{h} {{P : ℕ → Prop}} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^{h} * w) (cls : (3^({h}-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp {h} w k (by norm_num) cell cls below {n} (2^{h}*2^50)
    {c} {x} {y}
    (k_class_gen k w {wr} {c} (2^{h}) (2^50) cell
      (w_class (3^({h}-19)) w 491007206725627 {inv} {wr} (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
'''
alts='\n'.join(f'      | exact step_{h} hp w k cell cls below' for h in sorted(C))
main=f'''
/-- **Step at the explicit family for every tower height `h ≥ 62` except `h = 78`.**
For `h ≥ 81` this is the landed `SameCofactorCashTwentyOne.step`; the new cells are
`h = 62 … 77, 79, 80`. -/
theorem step_shallow {{P : ℕ → Prop}} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ)
    (hh : 62 ≤ h) (hne : h ≠ 78)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  rcases Nat.lt_or_ge h 81 with hlt | hge
  · interval_cases h
    all_goals first
      | exact absurd rfl hne
{alts}
  · exact SameCofactorCashTwentyOne.step hp h w k hge cell cls below

#print axioms step_shallow

end CollatzConjecture.SameCofactorCashTwentyOneShallow
'''
open('SameCofactorCashTwentyOneShallow.lean','w').write(head+cells+main)

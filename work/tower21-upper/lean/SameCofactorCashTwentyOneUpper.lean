import Collatz.Community.Ledger.SameCofactorCashTwentyOneCell78

/-! # Tower-21 family: the upper arm alone on every cell h ≥ 77

Pandoro160 (backlog #332). Paper statements, constants and replay by Dingus134 (note n-56be80ceca,
`words.py`). On a tower cell `243k + 17 = 2^h·w` with `h ≥ 77` the lower arm is cashed with no
condition on `w` (`SameCofactorCashTwentyOneCell78.lower_label`), so Step at `B = 10 + 144k` is
exactly the label of the upper arm `9B - 1`:

* `step_of_upper` / `step_iff_upper`: class-free; any cashed integer sharing an iterate with the upper
  arm gives Step;
* `step_of_jump`: one theorem for every jump certificate `(δ, t, r, x, y)` (two agreeing affine replays
  of `t` letters), on the class `3^(h+2-δ)·w ≡ r (mod 2^t)`, for `21 ≤ δ ≤ h + 1`;
* `step_jump21_42`, `step_jump23_45`, `step_jump24_48`: three instances (the `δ = 22` class is the
  `δ = 23` class, since `r₂₂ ≡ 3·r₂₃`). -/

namespace CollatzConjecture.SameCofactorCashTwentyOneUpper

open TriplingOneFamilySparseRequests
open CollatzConjecture.SameCofactorCashTwentyOne

/-- On every tower cell `h ≥ 77`, for every `w`: Step holds as soon as the upper arm shares an
iterate with a positive integer `a` with `196609·a ≤ B`. No condition on the class of `w`. -/
theorem step_of_upper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 77 ≤ h)
    (cell : 243*k + 17 = 2^h * w)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k))
    (i j a : ℕ) (meet : shortcutStep^[i] (9*(10 + 144*k) - 1) = shortcutStep^[j] a)
    (pa : 0 < a) (ca : 196609 * a ≤ 10 + 144*k) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  have lo := SameCofactorCashTwentyOneCell78.lower_label hp h w k hh cell below
  have floor := floor_rank (10+144*k)
  have ha : P a ↔ P 1 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below pa (ca.trans floor)
  have hi : P (9*(10 + 144*k) - 1) ↔ P 1 := (move hp meet).trans ha
  exact lo.trans hi.symm

/-- The same as an equivalence: on these cells Step is exactly the label of the upper arm. -/
theorem step_iff_upper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 77 ≤ h)
    (cell : 243*k + 17 = 2^h * w)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) ↔ (P (9*(10 + 144*k) - 1) ↔ P 1) := by
  have lo := SameCofactorCashTwentyOneCell78.lower_label hp h w k hh cell below
  show (P (10 + 144*k) ↔ P (9*(10 + 144*k) - 1)) ↔ (P (9*(10 + 144*k) - 1) ↔ P 1)
  constructor
  · intro q
    exact q.symm.trans lo
  · intro u
    exact lo.trans u.symm

/-- The general sibling cost: a cofactor at least `2^19` pays for `196609·(X - 1) ≤ B`. -/
theorem cash_general (k c X : ℕ) (e : 243*k+17 = c*X) (hc : 524288 ≤ c) :
    196609*(X-1) ≤ 10+144*k := by
  have hY : 524288*X ≤ c*X := Nat.mul_le_mul_right X hc
  generalize c*X = Y at e hY
  omega

/-- **One theorem for every jump certificate.** If the two affine replays of `t` letters (the tower
row from `3^δ·r - 1` and the sibling row from `r - 1`) agree, then Step holds on the whole class
`3^(h+2-δ)·w ≡ r (mod 2^t)` at every cell `h ≥ 77` with `21 ≤ δ ≤ h + 1`. -/
theorem step_of_jump {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k δ t r x y : ℕ)
    (hh : 77 ≤ h) (hδ : 21 ≤ δ) (hδh : δ ≤ h + 1) (hr : 0 < r)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h+2-δ) * w) % 2^t = r)
    (tower : SameCofactorCashTwentyOne.run t (3^δ * r - 1) (3^δ * 2^t) = some (x, y))
    (sibling : SameCofactorCashTwentyOne.run t (r - 1) (2^t) = some (x, y))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  have pw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at cell; omega
    · exact h0
  generalize hm : h + 2 - δ = m at cls
  have hsum : h + 2 = δ + m := by omega
  have m1 : 1 ≤ m := by omega
  -- the tower row
  have e4 : 2^(h+2)*w = 4*(2^h*w) := by ring
  have tower2 : 4*(243*k+17)-1 = 2^(h+2)*w-1 := by
    rw [cell, e4]
  have tower3 : 3^(h+2)*w = 3^δ*(3^m*w) := by
    rw [← Nat.mul_assoc, ← pow_add, ← hsum]
  have p3 : 0 < 3^δ*r := Nat.mul_pos (pow_pos (by norm_num) δ) hr
  have s1 := class_split (3^m*w) (2^t) r (3^δ*r-1) (3^δ*2^t) (3^δ) cls
    (Nat.sub_add_cancel (Nat.succ_le_of_lt p3)) rfl
  have s2 := class_split (3^m*w) (2^t) r (r-1) (2^t) 1 cls (by omega) (Nat.one_mul _).symm
  rw [Nat.one_mul] at s2
  have up : shortcutStep^[t] (shortcutStep^[h+2] (shortcutStep^[2] (9*(10+144*k)-1))) =
      shortcutStep^[t] (shortcutStep^[m] (2^m*w-1)) := by
    rw [nine_two, tower2, climb (h+2) w pw, climb m w pw, tower3, s1, s2,
      run_sound _ _ _ _ _ _ tower, run_sound _ _ _ _ _ _ sibling]
  have meet : shortcutStep^[t + ((h+2) + 2)] (9*(10+144*k)-1) =
      shortcutStep^[t + m] (2^m*w-1) := by
    rw [Function.iterate_add_apply shortcutStep t ((h+2)+2),
      Function.iterate_add_apply shortcutStep (h+2) 2, Function.iterate_add_apply shortcutStep t m]
    exact up
  -- the sibling is cashed
  have p2 : 2 ≤ 2^m :=
    calc 2 = 2^1 := rfl
      _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) m1
  have pX : 2 ≤ 2^m*w := by nlinarith
  have hsplit : 2^h = 2^(δ-2)*2^m := by
    rw [← pow_add, show δ - 2 + m = h by omega]
  have big : 524288 ≤ 2^(δ-2) :=
    calc 524288 = 2^19 := by norm_num
      _ ≤ 2^(δ-2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have sibCash : 196609*(2^m*w-1) ≤ 10+144*k := by
    apply cash_general k (2^(δ-2)) _ _ big
    rw [cell, hsplit, Nat.mul_assoc]
  exact step_of_upper hp h w k hh cell below _ _ _ meet (by omega) sibCash

theorem word21_tower :
    SameCofactorCashTwentyOne.run 42 (3^21*4007272290299-1) (3^21*2^42) = some (85778390675, 3^23) := by
  decide +kernel

theorem word21_sibling :
    SameCofactorCashTwentyOne.run 42 (4007272290299-1) (2^42) = some (85778390675, 3^23) := by
  decide +kernel

/-- Sibling distance `δ = 21`, a 42-letter word: Step on the class
`3^(h-19)·w ≡ 4007272290299 (mod 2^42)` at every cell `h ≥ 77`. -/
theorem step_jump21_42 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 77 ≤ h)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-19) * w) % 2^42 = 4007272290299)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  rw [show h - 19 = h + 2 - 21 by omega] at cls
  exact step_of_jump hp h w k 21 42 4007272290299 85778390675 (3^23) hh le_rfl (by omega)
    (by norm_num) cell cls word21_tower word21_sibling below

theorem word23_tower :
    SameCofactorCashTwentyOne.run 45 (3^23*10590595247955-1) (3^23*2^45) = some (765108784505, 3^26) := by
  decide +kernel

theorem word23_sibling :
    SameCofactorCashTwentyOne.run 45 (10590595247955-1) (2^45) = some (765108784505, 3^26) := by
  decide +kernel

/-- Sibling distance `δ = 23`, a 45-letter word: Step on the class
`3^(h-21)·w ≡ 10590595247955 (mod 2^45)` at every cell `h ≥ 77`. This is also the `δ = 22` class
`3^(h-20)·w ≡ 31771785743865 (mod 2^45)`, since `31771785743865 ≡ 3·10590595247955`. -/
theorem step_jump23_45 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 77 ≤ h)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-21) * w) % 2^45 = 10590595247955)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  rw [show h - 21 = h + 2 - 23 by omega] at cls
  exact step_of_jump hp h w k 23 45 10590595247955 765108784505 (3^26) hh (by norm_num) (by omega)
    (by norm_num) cell cls word23_tower word23_sibling below

theorem word24_tower :
    SameCofactorCashTwentyOne.run 48 (3^24*120966633752309-1) (3^24*2^48) = some (3277175359916, 3^27) := by
  decide +kernel

theorem word24_sibling :
    SameCofactorCashTwentyOne.run 48 (120966633752309-1) (2^48) = some (3277175359916, 3^27) := by
  decide +kernel

/-- Sibling distance `δ = 24`, a 48-letter word: Step on the class
`3^(h-22)·w ≡ 120966633752309 (mod 2^48)` at every cell `h ≥ 77`. -/
theorem step_jump24_48 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 77 ≤ h)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-22) * w) % 2^48 = 120966633752309)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  rw [show h - 22 = h + 2 - 24 by omega] at cls
  exact step_of_jump hp h w k 24 48 120966633752309 3277175359916 (3^27) hh (by norm_num) (by omega)
    (by norm_num) cell cls word24_tower word24_sibling below

#print axioms step_iff_upper
#print axioms step_of_jump
#print axioms step_jump21_42
#print axioms step_jump23_45
#print axioms step_jump24_48

end CollatzConjecture.SameCofactorCashTwentyOneUpper

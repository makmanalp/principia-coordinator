import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! The near-unit periods in n-cfb633549a fit the already accepted
binary-length test. Replace one full repeat by one odd inverse. -/
namespace CollatzConjecture.TriplingDyadicResidual4Overlap

open Function TriplingPhysicalBitHorizonWords

private theorem centered_periods {a b D A : ℕ} (delta : D + b = a)
    {z : ℕ → ℕ} {s n : ℕ}
    (period : ∀ i < n, b * z (s + i + 1) = a * z (s + i) + A) :
    b^n * (D * z (s+n) + A) = a^n * (D * z s + A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have tail := period n (by omega)
    have prior := ih (fun i hi => period i (by omega))
    have one : b * (D*z (s+n+1)+A) = a * (D*z (s+n)+A) := by
      linear_combination D * tail + A * delta
    rw [← Nat.add_assoc, pow_succ, pow_succ]
    linear_combination b^n * one + a * prior

private theorem periods_iterate {w : List Bool} {z : ℕ → ℕ} {s n : ℕ}
    (path : ∀ i < n, Route w (z (s+i)) (z (s+i+1))) :
    shortcutStep^[w.length*n] (z s) = z (s+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (w.length*n),
      iterate_add_apply, ih (fun i hi => path i (by omega)), ← Nat.add_assoc]
    exact (itinerary (path n (by omega))).1

/-- The original full word can be arbitrarily long. Its affine gain and
ternary guard imply that the shortened predecessor fits the bit horizon. -/
theorem short_upper_of_periods {B n : ℕ} {w : List Bool} {z : ℕ → ℕ}
    (hB : 0 < B)
    (expands : 2^w.length < 3^(odds w))
    (mild : 2*3^(odds w) ≤ 3*2^w.length)
    (gain : 9*196609*(2^w.length)^(n+1) < (3^(odds w))^(n+1))
    (residue : 3 ∣ (3^(odds w)-2^w.length)*89 + offset w)
    (path : ∀ i ≤ n, Route w (z i) (z (i+1)))
    (target : z (n+1) = 9*B-1) :
    ∃ y j : ℕ, 0 < y ∧ 196609*y < B ∧ j ≤ B.log2+1 ∧
      shortcutStep^[j] y = 9*B-1 := by
  let a : ℕ := 3^(odds w)
  let b : ℕ := 2^w.length
  let D : ℕ := a-b
  let A : ℕ := offset w
  let X : ℕ := 9*B-1
  have bpos : 0 < b := by dsimp [b]; positivity
  have apos : 0 < a := by dsimp [a]; positivity
  have Dpos : 0 < D := Nat.sub_pos_of_lt expands
  have delta : D+b = a := Nat.sub_add_cancel expands.le
  have odds_pos : 0 < odds w := by
    by_contra! h
    have he : odds w = 0 := by omega
    rw [he, pow_zero] at expands
    omega
  have period (i : ℕ) (hi : i ≤ n) : b*z (i+1) = a*z i + A :=
    (route_iff w _ _).mp (path i hi)
  have ng : 0 < n := by
    by_contra! h
    have hn : n = 0 := by omega
    change 9*196609*b^(n+1) < a^(n+1) at gain
    change 2*a ≤ 3*b at mild
    rw [hn, Nat.zero_add, pow_one, pow_one] at gain
    omega
  change 9*196609*b^(n+1) < a^(n+1) at gain
  change 2*a ≤ 3*b at mild
  have gain' : 6*196609*b^n < a^n := by
    rw [pow_succ, pow_succ] at gain
    have hmul := Nat.mul_le_mul_left (a^n) mild
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    nlinarith only [gain, hmul]
  have all := centered_periods delta (z := z) (s := 0) (n := n+1)
    (fun i hi => by simpa using period i (by omega))
  simp only [Nat.zero_add] at all
  rw [target] at all
  change b^(n+1)*(D*X+A) = a^(n+1)*(D*z 0+A) at all
  have cop : Nat.Coprime (a^(n+1)) (b^(n+1)) :=
    Nat.Coprime.pow _ _ (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2))
  have guard : a^(n+1) ∣ D*X+A := by
    apply cop.dvd_of_dvd_mul_left
    rw [all]
    exact dvd_mul_right _ _
  have xpos : 0 < X := by dsimp [X]; omega
  have mass := Nat.le_of_dvd (by positivity : 0 < D*X+A) guard
  have offs : A ≤ a*b := by
    simpa only [a, b, A, Nat.mul_comm] using (offset_bound w).le
  have bound : a^n ≤ X+b := by
    apply Nat.le_of_mul_le_mul_right (c := a) _ apos
    rw [pow_succ] at mass
    nlinarith only [mass, offs, Nat.mul_le_mul_right X (show D ≤ a by omega)]
  have bpow : b ≤ b^n := by
    simpa only [pow_one] using Nat.pow_le_pow_right bpos (show 1 ≤ n by omega)
  have siz : b^n ≤ B := by
    dsimp only [X] at bound
    omega
  have clock : w.length*n+1 ≤ B.log2+1 := by
    change (2^w.length)^n ≤ B at siz
    rw [← pow_mul] at siz
    have := (Nat.le_log2 hB.ne').mpr siz
    omega
  have suffix := centered_periods delta (z := z) (s := 1) (n := n)
    (fun i hi => period (1+i) (by omega))
  rw [Nat.add_comm 1 n, target] at suffix
  change b^n*(D*X+A) = a^n*(D*z 1+A) at suffix
  have slope : a^n*z 1 ≤ b^n*X := by
    have hA := Nat.mul_le_mul_right A
      (Nat.pow_le_pow_left (show b ≤ a from expands.le) n)
    apply Nat.le_of_mul_le_mul_right (c := D) _ Dpos
    linear_combination hA - suffix
  have ay : 3 ∣ a := by
    dsimp [a]
    exact pow_dvd_pow 3 (show 1 ≤ odds w by omega)
  have zero_mod (t : ℕ) : a*t ≡ 0 [MOD 3] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right_of_dvd ay t)
  have ph : z 1 % 3 = 2 := by
    have cent : D*89+A ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr residue
    have hc : b*z 1 ≡ A [MOD 3] := by
      rw [show b*z 1 = a*z 0+A from period 0 (Nat.zero_le n)]
      simpa using (zero_mod (z 0)).add_right A
    have hd : b*89 ≡ A [MOD 3] := calc
      b*89 ≡ b*89+(D*89+A) [MOD 3] := by
        simpa using (cent.add_left (b*89)).symm
      _ = a*89+A := by linear_combination 89 * delta
      _ ≡ A [MOD 3] := by simpa using (zero_mod 89).add_right A
    have co : Nat.Coprime 3 b := (by decide : Nat.Coprime 3 2).pow_right _
    exact Nat.ModEq.cancel_left_of_coprime co (hc.trans hd.symm)
  let y := (2*z 1-1)/3
  have ys : shortcutStep y = z 1 := by
    unfold y
    have odd : ¬ Even ((2*z 1-1)/3) := by rw [Nat.even_iff]; omega
    rw [shortcutStep, ite_eq_right odd]
    omega
  have yprice : 196609*y < B := by
    have ht : 3*y ≤ 2*z 1 := by dsimp [y]; omega
    have weighted := Nat.mul_le_mul_left (a^n) ht
    have st := Nat.mul_le_mul_left 2 slope
    have cash := Nat.mul_le_mul_right (3*y) gain'.le
    have less : X < 9*B := by dsimp [X]; omega
    have hlt := Nat.mul_lt_mul_of_pos_left less (show 0 < 2*b^n by positivity)
    apply Nat.lt_of_mul_lt_mul_left (a := 18*b^n)
    nlinarith only [weighted, st, cash, hlt]
  refine ⟨y, w.length*n+1, ?_, yprice, clock, ?_⟩
  · dsimp [y]; omega
  · rw [iterate_succ_apply, ys]
    exact (periods_iterate (s := 1) (n := n) (fun i hi => path (1+i) (by omega))).trans
      (by rw [Nat.add_comm 1 n, target])

/-- The accepted old mixed branch already consumes a bit-clock predecessor
when the lower arm pays in the same bit clock. -/
theorem not_residual4_of_mixed {B y j : ℕ}
    (hS : TriplingMersenneSupport.S B)
    (lower : ResistantTwoBlockNative.forwardCheck B B = true)
    (hy : 0 < y) (pay : 196609*y ≤ B) (clock : j ≤ B.log2+1)
    (path : shortcutStep^[j] y = 9*B-1) :
    ¬ TriplingFullHorizonResidual.Residual4 B := by
  have base : B = 10+144*(B/144) := TriplingSparsePivotWallet.sparse_index hS
  have upper := (TriplingShortAncestorResidual.shortAncestor_iff B (9*B-1)).mpr
    ⟨y, j, hy, pay, clock, path⟩
  have extended : TriplingShortAncestorResidual.extended (B/144) = true := by
    unfold TriplingShortAncestorResidual.extended
    dsimp only
    rw [← base, lower, upper]
    simp
  unfold TriplingFullHorizonResidual.Residual4 TriplingFullHorizonResidual.test4
    TriplingSymmetricResidual.test
  simp [extended]

private theorem halves (k n : ℕ) : shortcutStep^[k] (2^k*n) = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ, show 2^k*2*n = 2*(2^k*n) by ring]
    simpa [shortcutStep] using ih

/-- On the power chart sixteen halvings after the four-step entry already pay. -/
theorem lower_forward_pays {B L : ℕ} (hL : 19 ≤ L)
    (chart : 3*B+2 = 16*2^L)
    (lower : shortcutStep^[4] B = 2^L) :
    ResistantTwoBlockNative.forwardCheck B B = true := by
  have clock0 : 2^19 ≤ B := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hL
    have h19 : (2 : ℕ)^19 = 524288 := by decide
    rw [h19] at h
    omega
  have clock : 20 ≤ B.log2+1 := by
    have := (Nat.le_log2 (by omega : B ≠ 0)).mpr clock0
    omega
  have twoL : 2^L = 2^16*2^(L-16) := by
    conv_lhs => rw [show L = 16+(L-16) by omega]
    exact pow_add ..
  have hit : shortcutStep^[20] B = 2^(L-16) := by
    rw [show (20 : ℕ) = 16+4 by decide, iterate_add_apply, lower, twoL, halves]
  apply (ResistantTwoBlockNative.forwardCheck_true B B).mpr
  refine ⟨20, clock, ?_⟩
  rw [hit]
  have hp : 0 < (2 : ℕ)^(L-16) := by positivity
  norm_num [twoL] at chart
  exact ⟨hp, by omega⟩

private theorem split_route (u v : List Bool) {x y : ℕ}
    (h : Route (u ++ v) x y) : ∃ z, Route u x z ∧ Route v z y := by
  induction u generalizing x with
  | nil => exact ⟨x, rfl, h⟩
  | cons head tail ih =>
    cases head <;>
      obtain ⟨m, hm, rest⟩ := h <;>
      obtain ⟨z, l, r⟩ := ih rest <;>
      exact ⟨z, ⟨m, hm, l⟩, r⟩

private theorem repeated_route (w : List Bool) {N y x : ℕ}
    (h : Route (List.replicate N w).flatten y x) :
    shortcutStep^[w.length*N] y = x ∧
      ∀ i < N, Route w (shortcutStep^[w.length*i] y) (shortcutStep^[w.length*(i+1)] y) := by
  induction N generalizing y with
  | zero =>
    change y = x at h
    exact ⟨by simpa using h, fun i hi => by omega⟩
  | succ N ih =>
    have full : Route (w ++ (List.replicate N w).flatten) y x := by
      simpa [List.replicate_succ] using h
    obtain ⟨z, first, rest⟩ := split_route w _ full
    obtain ⟨endpoint, phases⟩ := ih rest
    have advance (i : ℕ) :
        shortcutStep^[w.length*(i+1)] y = shortcutStep^[w.length*i] z := by
      rw [Nat.mul_add, Nat.mul_one, iterate_add_apply, (itinerary first).1]
    refine ⟨(advance N).trans endpoint, ?_⟩
    intro i hi
    cases i with
    | zero =>
      simpa only [Nat.zero_add, Nat.mul_zero, iterate_zero, id_eq, Nat.mul_one,
        (itinerary first).1] using first
    | succ i =>
      simpa only [Nat.succ_eq_add_one, advance] using phases i (by omega)

private theorem iterate_plus_one_le (u i : ℕ) : shortcutStep^[i] u+1 ≤ 2^i*(u+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', pow_succ]
    calc
      _ ≤ 2*(shortcutStep^[i] u+1) := by rw [shortcutStep]; split <;> omega
      _ ≤ 2*(2^i*(u+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- Every positive-wallet path within the binary clock stays below the quadratic
ceiling. This applies to the incoming certificate up to the upper endpoint. -/
theorem paid_prefix_below_square {B u j : ℕ} (large : 196609 ≤ B)
    (pay : 196609*u ≤ B) (clock : j ≤ B.log2+1) :
    ∀ i ≤ j, shortcutStep^[i] u < B^2 := by
  intro i hi
  have b : 2^B.log2 ≤ B := (Nat.le_log2 (by omega : B ≠ 0)).mp le_rfl
  have size : 2^i ≤ 2*B := calc
    _ ≤ 2^(B.log2+1) := Nat.pow_le_pow_right (by decide) (hi.trans clock)
    _ = 2*2^B.log2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ b
  have h := (iterate_plus_one_le u i).trans (Nat.mul_le_mul_right (u+1) size)
  have wallet := Nat.mul_le_mul_left (2*B) (show 196609*(u+1) ≤ 2*B by omega)
  have bp : 0 < B := by omega
  have pos : 0 < B^2 := by positivity
  have ceiling := Nat.mul_lt_mul_of_pos_right (show 4 < 196609 by decide) pos
  apply Nat.lt_of_mul_lt_mul_left (a := 196609)
  nlinarith only [Nat.mul_le_mul_left 196609 h, wallet, ceiling]

/-- Every chart parent with the repeated-word purchase is already outside
Residual4, independently of its subsequent forward orbit. -/
theorem power_not_residual4 {B L n y₀ : ℕ} {w : List Bool}
    (hS : TriplingMersenneSupport.S B)
    (hL : 19 ≤ L)
    (chart : 3*B+2 = 16*2^L)
    (lower : shortcutStep^[4] B = 2^L)
    (expands : 2^w.length < 3^(odds w))
    (mild : 2*3^(odds w) ≤ 3*2^w.length)
    (gain : 9*196609*(2^w.length)^(n+1) < (3^(odds w))^(n+1))
    (residue : 3 ∣ (3^(odds w)-2^w.length)*89 + offset w)
    (path : Route (List.replicate (n+1) w).flatten y₀ (9*B-1)) :
    ¬ TriplingFullHorizonResidual.Residual4 B := by
  obtain ⟨target, block⟩ := repeated_route w path
  obtain ⟨y, j, hy, hpay, hj, hroute⟩ :=
    short_upper_of_periods (by
      by_contra! bad
      have h0 : B = 0 := by omega
      have hp : 0 < (2 : ℕ)^L := by positivity
      omega) expands mild gain residue (fun i hi => block i (by omega)) target
  exact not_residual4_of_mixed hS (lower_forward_pays hL chart lower) hy hpay.le hj hroute

#print axioms short_upper_of_periods
#print axioms not_residual4_of_mixed
#print axioms lower_forward_pays
#print axioms paid_prefix_below_square
#print axioms power_not_residual4

end CollatzConjecture.TriplingDyadicResidual4Overlap

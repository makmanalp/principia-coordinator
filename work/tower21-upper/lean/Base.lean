import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! # Step at an explicit (2;1,4) family, every tower height h ≥ 81

Part lean-21a8434a7dd5; paper proof and exact-integer replay by Dingus127 (note n-375b7a9257).

For `B = 10 + 144k` with `243k + 17 = 2^h·w`, `h ≥ 81` and `3^(h-19)·w ≡ 491007206725627 (mod 2^50)`,
the comparison `Q P B` (`P B ↔ P (9B-1)`) holds under the one-family `Below` at `B`:

* lower arm: `81` shortcut steps take `B` to `x₀ + y₀·⌊k/2^81⌋`, one affine word on the class
  `k ≡ k* (mod 2^81)` forced by the cell, and `196609` times it is at most `B`;
* upper arm: two steps take `9B-1` to `2^(h+2)w - 1`, the climb `2^j u - 1 ↦ 3^j u - 1` takes it to
  `3^21·u₀ - 1` with `u₀ = 3^(h-19)w`, and the same climb takes the sibling `2^(h-19)w - 1` to `u₀ - 1`;
  one 50-letter affine word on the class of `u₀` mod `2^50` sends both to the same value;
* the sibling costs `196609·(2^(h-19)w - 1) ≤ B`.

Both cashed numbers are labelled like `1` by `TriplingOneFamilySparseRequests.interval` with the
landed source rule and ray bounds. No sparse-membership hypothesis on `B` is used. -/

namespace CollatzConjecture.SameCofactorCashTwentyOne

open TriplingOneFamilySparseRequests

theorem step_two_mul (v : ℕ) : shortcutStep (2*v) = v := by
  unfold shortcutStep
  split_ifs <;> rename_i h
  all_goals try (rw [Nat.even_iff] at *)
  all_goals omega

theorem step_two_mul_add_one (v : ℕ) : shortcutStep (2*v+1) = 3*v+2 := by
  unfold shortcutStep
  split_ifs <;> rename_i h
  all_goals try (rw [Nat.even_iff] at *)
  all_goals omega

theorem step_affine (x z k : ℕ) (even : z%2 = 0) :
    shortcutStep (x+z*k) = if x%2 = 0 then x/2+(z/2)*k else (3*x+1)/2+3*(z/2)*k := by
  have div : z = 2*(z/2) := by omega
  have mul : z*k = 2*((z/2)*k) := by
    calc z*k = (2*(z/2))*k := congrArg (·*k) div
         _ = _ := Nat.mul_assoc _ _ _
  rw [mul,Nat.mul_assoc 3 (z/2) k]
  unfold shortcutStep
  split_ifs <;> rename_i h
  all_goals try (rw [Nat.even_iff] at *)
  all_goals omega

/-- Affine replay of `h` shortcut steps on the family `a + d·j`. -/
def run : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, a, d => some (a,d)
  | h+1, a, d =>
    if d%2=0 then
      if a%2=0 then run h (a/2) (d/2)
      else run h ((3*a+1)/2) (3*(d/2))
    else none

theorem run_sound (h a d x y j : ℕ) (ok : run h a d = some (x,y)) :
    shortcutStep^[h] (a+d*j)=x+y*j := by
  induction h generalizing a d with
  | zero =>
    simp [run] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rfl
  | succ h ih =>
    simp only [run] at ok
    split at ok
    · rename_i hd
      rw [Function.iterate_succ_apply,step_affine a d j hd]
      split at ok
      · rename_i hp
        simpa only [hp,if_true] using ih (a/2) (d/2) ok
      · rename_i hp
        simpa only [hp,if_false] using ih ((3*a+1)/2) (3*(d/2)) ok
    · contradiction

theorem move {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {i j x y : ℕ}
    (hit : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y :=
  (OneFamilyChainEndToEnd.label_iterate hp i x).trans
    ((Iff.of_eq (congrArg P hit)).trans (OneFamilyChainEndToEnd.label_iterate hp j y).symm)

/-- The climb along a Mersenne-type tower: `2^j·u - 1 ↦ 3^j·u - 1` in `j` shortcut steps. -/
theorem climb : ∀ j u, 0 < u → shortcutStep^[j] (2^j*u-1) = 3^j*u-1
  | 0, u, _ => by simp
  | j+1, u, pu => by
    have pa : 0 < 2^j*u := Nat.mul_pos (Nat.two_pow_pos j) pu
    have e1 : 2^(j+1)*u = 2*(2^j*u) := by ring
    have e2 : 2^j*(3*u) = 3*(2^j*u) := by ring
    have e3 : 3^(j+1)*u = 3^j*(3*u) := by ring
    have o1 : 2*(2^j*u)-1 = 2*(2^j*u-1)+1 := by omega
    have o2 : 3*(2^j*u-1)+2 = 3*(2^j*u)-1 := by omega
    rw [Function.iterate_succ_apply, e1, o1, step_two_mul_add_one, o2, ← e2,
      climb j (3*u) (by omega), e3]

/-- The two members of the residue class of `u` modulo `M`, read as one affine family. -/
theorem class_split (u M c a d L : ℕ) (hu : u % M = c) (ha : a + 1 = L*c) (hd : d = L*M) :
    L*u - 1 = a + d*(u/M) := by
  have e : L*u = (a+1) + d*(u/M) := by
    rw [ha, hd]
    conv_lhs => rw [← Nat.mod_add_div u M, hu]
    ring
  omega

theorem class_word_tower :
    run 50 (3^21*491007206725627-1) (3^21*2^50) = some (29929845167993, 3^29) := by
  decide +kernel

theorem class_word_sibling :
    run 50 (491007206725627-1) (2^50) = some (29929845167993, 3^29) := by
  decide +kernel

/-- (a) The coalescence on the class, uniform in the quotient `m = ⌊u/2^50⌋`. -/
theorem coalesce (u : ℕ) (hu : u % 2^50 = 491007206725627) :
    shortcutStep^[50] (3^21*u-1) = shortcutStep^[50] (1*u-1) := by
  rw [class_split u (2^50) 491007206725627 (3^21*491007206725627-1) (3^21*2^50) (3^21) hu
      (by decide +kernel) rfl,
    class_split u (2^50) 491007206725627 (491007206725627-1) (2^50) 1 hu (by decide +kernel)
      (by rw [Nat.one_mul]),
    run_sound _ _ _ _ _ _ class_word_tower, run_sound _ _ _ _ _ _ class_word_sibling]

/-- The cell forces `k` into one class modulo `2^81`. -/
theorem k_class (h w k : ℕ) (hh : 81 ≤ h) (cell : 243*k+17 = 2^h*w) :
    k % 2^81 = 2248701524550668259124245 := by
  have dv : 2^81 ∣ 243*k+17 := by
    rw [cell]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 hh) w
  have h1 : 243*k+17 ≡ 0 [MOD 2^81] := Nat.modEq_zero_iff_dvd.mpr dv
  have h2 : 243*2248701524550668259124245+17 ≡ 0 [MOD 2^81] := by
    unfold Nat.ModEq; decide +kernel
  have h3 : 243*k ≡ 243*2248701524550668259124245 [MOD 2^81] :=
    Nat.ModEq.add_right_cancel' 17 (h1.trans h2.symm)
  have h4 : k ≡ 2248701524550668259124245 [MOD 2^81] :=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel) h3
  unfold Nat.ModEq at h4
  rw [h4]
  decide +kernel

theorem parent_split (k M c : ℕ) (hk : k % M = c) :
    10+144*k = (10+144*c) + (144*M)*(k/M) := by
  conv_lhs => rw [← Nat.mod_add_div k M, hk]
  ring

theorem lower_word :
    run 81 (10+144*2248701524550668259124245) (144*2^81) =
      some (1628226603701846464609, 1750703826104197747344) := by
  decide +kernel

theorem cash_affine (a d x y K j : ℕ) (bx : K*x ≤ a) (bd : K*y ≤ d) :
    K*(x+y*j) ≤ a+d*j := by
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add bx (Nat.mul_le_mul_right _ bd)

theorem cash_sibling (k X : ℕ) (e : 243*k+17 = 524288*X) : 196609*(X-1) ≤ 10+144*k := by
  omega

theorem nine_two (k : ℕ) : shortcutStep^[2] (9*(10+144*k)-1) = 4*(243*k+17)-1 := by
  have o1 : 9*(10+144*k)-1 = 2*(44+648*k)+1 := by omega
  have o2 : 3*(44+648*k)+2 = 2*(67+972*k) := by ring
  have o3 : 4*(243*k+17)-1 = 67+972*k := by omega
  rw [o1, o3]
  show shortcutStep (shortcutStep (2*(44+648*k)+1)) = 67+972*k
  rw [step_two_mul_add_one, o2, step_two_mul]

theorem floor_rank (B : ℕ) : B ≤ OneFamilyChainEndToEnd.V B := by
  show B ≤ (if sparse Nat.size TriplingMersenneSupport.paperRequests B = true then B
    else 9*196609*B)
  split <;> omega

/-- **Step at the explicit family, every tower height `h ≥ 81`.** -/
theorem step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 81 ≤ h)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  have pw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at cell; omega
    · exact h0
  have floor := floor_rank (10+144*k)
  have cashed : ∀ n, 0 < n → 196609*n ≤ 10+144*k → (P n ↔ P 1) := fun n pn c =>
    interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below pn (c.trans floor)
  -- lower arm
  have kc := k_class h w k hh cell
  have lowB : shortcutStep^[81] (10+144*k) =
      1628226603701846464609 + 1750703826104197747344*(k/2^81) := by
    rw [parent_split k (2^81) _ kc]
    exact run_sound _ _ _ _ _ _ lower_word
  have lowCash : 196609*(1628226603701846464609 + 1750703826104197747344*(k/2^81)) ≤
      10+144*k := by
    rw [parent_split k (2^81) _ kc]
    exact cash_affine _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have lo : P (10+144*k) ↔ P 1 := by
    rw [OneFamilyChainEndToEnd.label_iterate hp 81 (10+144*k), lowB]
    exact cashed _ (Nat.lt_of_lt_of_le (by decide +kernel : 0 < 1628226603701846464609)
      (Nat.le_add_right _ _)) lowCash
  -- upper arm
  have hsplit : 2^h = 2^19*2^(h-19) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega : 19 ≤ h)]
  have e4 : 2^(h+2)*w = 4*(2^h*w) := by ring
  have tower2 : 4*(243*k+17)-1 = 2^(h+2)*w-1 := by
    rw [cell, e4]
  have tower3 : 3^(h+2)*w = 3^21*(3^(h-19)*w) := by
    rw [← Nat.mul_assoc, ← pow_add, show 21+(h-19) = h+2 by omega]
  have up : shortcutStep^[50] (shortcutStep^[h+2] (shortcutStep^[2] (9*(10+144*k)-1))) =
      shortcutStep^[50] (shortcutStep^[h-19] (2^(h-19)*w-1)) := by
    rw [nine_two, tower2, climb (h+2) w pw, climb (h-19) w pw, tower3, coalesce _ cls,
      Nat.one_mul]
  have p2 : 2 ≤ 2^(h-19) :=
    calc 2 = 2^1 := rfl
      _ ≤ 2^(h-19) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have pX : 2 ≤ 2^(h-19)*w := by nlinarith
  have sibCash : 196609*(2^(h-19)*w-1) ≤ 10+144*k := by
    apply cash_sibling k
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

#print axioms coalesce
#print axioms step

end CollatzConjecture.SameCofactorCashTwentyOne

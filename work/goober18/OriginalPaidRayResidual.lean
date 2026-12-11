import Collatz.Community.Ledger.OriginalCallbackMixedTower
import Collatz.Community.Ledger.ThreeProfilePaidRays

namespace CollatzConjecture.OriginalPaidRayResidual

open Function OriginalCallbackMixedTower ThreeProfilePaidRays

/-- The two physical callback arms have an ordinary merger at a common clock. -/
def Merged (B : ℕ) : Prop :=
  ∃ t : ℕ, (shortcutStep^[t]) B = (shortcutStep^[t]) (9 * B - 1)

/-- The original unfunded domains, restricted to parents without an ordinary
equal-clock merger. The original Three rank is used at each parent. -/
def ResidualMixed (P : ℕ → Prop) : Prop :=
  (∀ k j n : ℕ, n % 2 = 1 → 56 + 72*k = 2^j*n → ¬(j = 20 ∨ 22 ≤ j) →
    ¬ Merged (244 + 288*k) →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k) →
    Mixed P 4 (61 + 72*k)) ∧
  (∀ i a n : ℕ, n % 2 = 1 → 272 + 432*i = 2^a*n → ¬(a = 37 ∨ a = 39 ∨ 41 ≤ a) →
    ¬ Merged (91 + 144*i) →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P (91 + 144*i) →
    Mixed P 2 (91 + 144*i)) ∧
  (∀ k a n : ℕ, n % 2 = 1 → 46 + 162*k = 2^a*n → ¬(a = 38 ∨ a = 40 ∨ 42 ≤ a) →
    ¬ Merged (82 + 288*k) →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k) →
    Mixed P 3 (41 + 144*k))

private theorem callback_of_merged {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B : ℕ} (merged : Merged B) : P B ↔ P (9 * B - 1) := by
  obtain ⟨t, ht⟩ := merged
  have inv (k x : ℕ) : P x ↔ P ((shortcutStep^[k]) x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      exact ih.trans (hp _)
  exact (inv t B).trans ((Iff.of_eq (congrArg P ht)).trans (inv t (9 * B - 1)).symm)

theorem unfunded_iff_residual {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    UnfundedMixed P ↔ ResidualMixed P := by
  constructor
  · rintro ⟨r224, r303, r314⟩
    exact ⟨fun k j n odd fac height _ below => r224 k j n odd fac height below,
      fun i a n odd fac height _ below => r303 i a n odd fac height below,
      fun k a n odd fac height _ below => r314 k a n odd fac height below⟩
  · rintro ⟨r224, r303, r314⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k j n odd fac height below
      by_cases h : Merged (244 + 288*k)
      · exact (bottom_iff hp k).1.mp (callback_of_merged hp h)
      · exact r224 k j n odd fac height h below
    · intro i a n odd fac height below
      by_cases h : Merged (91 + 144*i)
      · exact (bottom_iff hp i).2.1.mp (callback_of_merged hp h)
      · exact r303 i a n odd fac height h below
    · intro k a n odd fac height below
      by_cases h : Merged (82 + 288*k)
      · exact (bottom_iff hp k).2.2.mp (callback_of_merged hp h)
      · exact r314 k a n odd fac height h below

/-- At the original Three rank, only the unfunded and unmerged physical
parents need separate mixed tower comparisons. -/
theorem collatz_iff_residual : (∀ n, 0 < n → ReachesOne n) ↔ ResidualMixed ReachesOne := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_iff_unfunded_mixed.trans (unfunded_iff_residual hp)

/-- The row's paid rays lie in the class removed from the residual predicate. -/
theorem paidRay_merged {W b d r e s t : ℕ} (h : PaidRay W b d r e s t) (n : ℕ) :
    Merged (W * (2^d * (2^e*n+s) + r) + b) := ⟨t, h n⟩

/-- In each physical row and each dyadic refinement, a deeper arithmetic
ray belongs to the class removed by `ResidualMixed`. -/
theorem every_prefix_removed (d r : ℕ) :
    (∃ e s : ℕ, ∀ n, Merged (244 + 288 * (2^d * (2^e*n+s) + r))) ∧
    (∃ e s : ℕ, ∀ n, Merged (91 + 144 * (2^d * (2^e*n+s) + r))) ∧
    (∃ e s : ℕ, ∀ n, Merged (82 + 288 * (2^d * (2^e*n+s) + r))) := by
  obtain ⟨e₁, s₁, _, h₁⟩ := row224 d r
  obtain ⟨e₂, s₂, _, h₂⟩ := row303 d r
  obtain ⟨e₃, s₃, _, h₃⟩ := row314 d r
  exact ⟨⟨e₁, s₁, fun n => by simpa only [Nat.add_comm] using paidRay_merged h₁ n⟩,
    ⟨e₂, s₂, fun n => by simpa only [Nat.add_comm] using paidRay_merged h₂ n⟩,
    ⟨e₃, s₃, fun n => by simpa only [Nat.add_comm] using paidRay_merged h₃ n⟩⟩

private theorem phases_distinct (j : ℕ) :
    (shortcutStep^[j]) 1 ≠ (shortcutStep^[j]) 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    simpa only [iterate_succ_apply, show shortcutStep 1 = 2 by decide,
      show shortcutStep 2 = 1 by decide] using ih.symm

private theorem not_merged_of_phases {B s : ℕ}
    (h : ((shortcutStep^[s]) B = 1 ∧ (shortcutStep^[s]) (9*B-1) = 2) ∨
      ((shortcutStep^[s]) B = 2 ∧ (shortcutStep^[s]) (9*B-1) = 1)) : ¬ Merged B := by
  rintro ⟨t, ht⟩
  rcases le_total t s with hts | hst
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hts
    have hsame : (shortcutStep^[s]) B = (shortcutStep^[s]) (9*B-1) := by
      rw [hj, Nat.add_comm t j, iterate_add_apply, iterate_add_apply, ht]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at hsame <;> contradiction
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hst
    rw [hj, Nat.add_comm s j, iterate_add_apply, iterate_add_apply] at ht
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact phases_distinct j (by simpa only [h₁, h₂] using ht)
    · exact (phases_distinct j).symm (by simpa only [h₁, h₂] using ht)

set_option maxRecDepth 4096 in
private theorem controls : ¬ Merged 244 ∧ ¬ Merged 235 ∧ ¬ Merged 82 :=
  ⟨not_merged_of_phases (s := 88) (Or.inl ⟨by decide, by decide⟩),
    not_merged_of_phases (s := 80) (Or.inr ⟨by decide, by decide⟩),
    not_merged_of_phases (s := 88) (Or.inl ⟨by decide, by decide⟩)⟩

/-- Each row contains an unfunded parent that has no ordinary equal-clock
merger. The witnesses are `244`, `235`, and `82`, respectively. -/
theorem unmerged_unfunded_witnesses :
    (∃ k j n : ℕ, n % 2 = 1 ∧ 56 + 72*k = 2^j*n ∧ ¬(j = 20 ∨ 22 ≤ j) ∧
      ¬ Merged (244 + 288*k)) ∧
    (∃ i a n : ℕ, n % 2 = 1 ∧ 272 + 432*i = 2^a*n ∧ ¬(a = 37 ∨ a = 39 ∨ 41 ≤ a) ∧
      ¬ Merged (91 + 144*i)) ∧
    (∃ k a n : ℕ, n % 2 = 1 ∧ 46 + 162*k = 2^a*n ∧ ¬(a = 38 ∨ a = 40 ∨ 42 ≤ a) ∧
      ¬ Merged (82 + 288*k)) := by
  exact ⟨⟨0, 3, 7, by decide, by decide, by decide, controls.1⟩,
    ⟨1, 6, 11, by decide, by decide, by decide, controls.2.1⟩,
    ⟨0, 1, 23, by decide, by decide, by decide, controls.2.2⟩⟩

/-- On a prefix based at an unmerged parent, an ordinary merger valid on an
entire deeper ray has clock greater than the prefix depth. -/
theorem clock_gt_of_unmerged {W b d r e s t : ℕ}
    (h : PaidRay W b d r e s t) (hu : ¬ Merged (W*r+b)) : d < t := by
  by_contra! ht
  let B := W*r+b
  let A := W * 2^(d-t)
  change ¬ Merged B at hu
  have hB : 0 < B := Nat.pos_of_ne_zero (fun hz => hu ⟨0, by simp [hz]⟩)
  have lower (m : ℕ) : W * (2^d*m+r)+b = B+2^t*(A*m) := by
    have hpow : (2 : ℕ)^d = 2^t * 2^(d-t) := by rw [← pow_add, Nat.add_sub_of_le ht]
    dsimp [B, A]
    rw [hpow]
    ring
  have upper (m : ℕ) : 9*(W * (2^d*m+r)+b)-1 = (9*B-1)+2^t*(9*A*m) := by
    rw [lower, show 9*(B+2^t*(A*m)) = 2^t*(9*A*m)+9*B by ring]
    omega
  let a := (shortcutStep^[t]) B
  let c := (shortcutStep^[t]) (9*B-1)
  let L := shortcutSlope t B * A
  let R := shortcutSlope t (9*B-1) * (9*A)
  have eqn (n : ℕ) : a + L*(2^e*n+s) = c + R*(2^e*n+s) := by
    have hn := h n
    dsimp only at hn
    rw [upper, lower, shortcutIterate_add_pow, shortcutIterate_add_pow] at hn
    simpa only [a, c, L, R, Nat.mul_assoc] using hn
  have e₀ : a + L*s = c + R*s := by simpa using eqn 0
  have e₁ : a + (L*2^e + L*s) = c + (R*2^e + R*s) := by
    simpa only [Nat.mul_one, Nat.mul_add] using eqn 1
  have em : L*2^e = R*2^e := by omega
  have eLR : L = R := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos e) em
  rw [eLR] at e₀
  have ec : a = c := by omega
  exact hu ⟨t, ec⟩

/-- The nested prefixes through the three unmerged controls force
arbitrarily large ordinary merger clocks on the deeper paid rays. -/
theorem arbitrarily_large_paid_clocks (d : ℕ) :
    (∃ e s t : ℕ, d < t ∧ PaidRay 288 244 d 0 e s t) ∧
    (∃ e s t : ℕ, d < t ∧ PaidRay 144 91 d 1 e s t) ∧
    (∃ e s t : ℕ, d < t ∧ PaidRay 288 82 d 0 e s t) := by
  obtain ⟨e₁, s₁, t₁, h₁⟩ := row224 d 0
  obtain ⟨e₂, s₂, t₂, h₂⟩ := row303 d 1
  obtain ⟨e₃, s₃, t₃, h₃⟩ := row314 d 0
  exact ⟨⟨e₁, s₁, t₁, clock_gt_of_unmerged h₁ controls.1, h₁⟩,
    ⟨e₂, s₂, t₂, clock_gt_of_unmerged h₂ controls.2.1, h₂⟩,
    ⟨e₃, s₃, t₃, clock_gt_of_unmerged h₃ controls.2.2, h₃⟩⟩

end CollatzConjecture.OriginalPaidRayResidual

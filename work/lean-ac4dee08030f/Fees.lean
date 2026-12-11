import Collatz.Community.Ledger.Row314RebookedCrossedCells1533
import Collatz.Community.Ledger.Row314RebookedFootprints

/-!
# EC2 adapter: the Rebooked fees of the three crossed H2 families

Discharges the `Fees` premise of `Row314RebookedCrossedCells1533` (@mali / Amaretto14, check
74b33d39, note n-92a9622206) at the actual Rebooked price
`Row314FlexiblePrice.price Row314RebookedFootprints.Shield LowDonors GradedDonors grade`:

* callers `B 15 (359+6144t)`, `B 33 (8063+19683t)`, `B 33 (10763+19683t)` are `≡ 2098 mod 2304`,
  not `Raised`, and not in `Floor LowDonors` (no `LowDonors` congruence meets them: a
  kernel-decided gcd separation over every `Row314JointCheap.Known` book and every
  `Row314JointInterior.PathData` receipt), so their fee is `highCharge`, `2^65` or `2^94`, all `≥ 2^65`;
* helpers `D 15 (359+6144t)` (via `b243_55[0]`) and `D 33 (8063/10763+19683t)` (via `b729_491[12]`)
  are `Row314RebookCompSix.LegacyH1` seeds, hence in `Shield`, with fee `low = 2^30`.

Composing with `Row314RebookedFootprints.open_steps_iff_remaining` and `rebooked_iff_cut` removes
the three families from the Rebooked callback unconditionally, at the same rank.
-/

namespace CollatzConjecture.Row314RebookedCrossedCells1533Fees

open ThreeHeightSixGateCertificates
open Original54Crossed (B D)
open Row314RebookedCrossedCells1533
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors GradedDonors Checked)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

/-- The Rebooked fee. -/
noncomputable abbrev fee := Row314FlexiblePrice.price Row314RebookedFootprints.Shield LowDonors GradedDonors grade

/-! ## Arithmetic of affine progressions -/

theorem avoid {b0 m s c : ℕ} (hd : b0 % Nat.gcd m s ≠ c % Nat.gcd m s) (t : ℕ) :
    (b0 + m * t) % s ≠ c % s := by
  intro e
  apply hd
  have h1 : (b0 + m * t) % Nat.gcd m s = c % Nat.gcd m s :=
    Nat.ModEq.of_dvd (Nat.gcd_dvd_right m s) e
  have h2 : (b0 + m * t) % Nat.gcd m s = b0 % Nat.gcd m s := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left m s
    calc (b0 + m * t) % Nat.gcd m s = (b0 + Nat.gcd m s * (k * t)) % Nat.gcd m s := by
          rw [← Nat.mul_assoc, ← hk]
      _ = b0 % Nat.gcd m s := Nat.add_mul_mod_self_left _ _ _
  rw [← h2, h1]

theorem avoid' {b0 m s k : ℕ} (hd : b0 % Nat.gcd m s ≠ k % Nat.gcd m s) (hk : k < s) (t : ℕ) :
    (b0 + m * t) % s ≠ k := by
  have := avoid hd t
  rwa [Nat.mod_eq_of_lt hk] at this

theorem mod_affine {c m s k : ℕ} (hm : m % s = 0) (hc : c % s = k) (t : ℕ) :
    (c + m * t) % s = k := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
  exact hc

/-! ## The three caller progressions -/

def b15 : ℕ := 13578950962
def m15 : ℕ := 231928233984
def b33a : ℕ := 2553377147140787506
def b33b : ℕ := 3408357388899405106
def m33 : ℕ := 6232805962420322304

theorem caller15' (t : ℕ) : B 15 (addr15 t) = b15 + m15 * t := by
  rw [caller15]; unfold h15 b15 m15; ring
theorem caller33a' (t : ℕ) : B 33 (addr33a t) = b33a + m33 * t := by
  rw [caller33a]; unfold h33a b33a m33; ring
theorem caller33b' (t : ℕ) : B 33 (addr33b t) = b33b + m33 * t := by
  rw [caller33b]; unfold h33b b33b m33; ring

/-- Separation test: the progression `b0 + m*t` never meets the gate congruence. -/
def sep (b0 m : ℕ) (g : Gate) : Bool :=
  b0 % Nat.gcd m g.form.slope != g.form.constant % Nat.gcd m g.form.slope

def sepAll (g : Gate) : Bool := sep b15 m15 g && sep b33a m33 g && sep b33b m33 g

theorem sepAll_known : ∀ gs, Row314JointCheap.Known gs → ∀ g ∈ gs, sepAll g = true := by
  intro gs k
  cases k <;> decide +kernel

theorem sepAll_path : ∀ rs, Row314JointInterior.PathData rs → ∀ r ∈ rs, sepAll r.gate = true := by
  intro rs k
  cases k <;> decide +kernel

theorem gate_avoid {b0 m : ℕ} {g : Gate} (h : sep b0 m g = true) (t : ℕ) :
    (b0 + m * t) % g.form.slope ≠ g.form.constant % g.form.slope := by
  unfold sep at h
  exact avoid (bne_iff_ne.mp h) t

/-- No `LowDonors` congruence meets a separated progression. -/
theorem not_low {b0 m : ℕ}
    (hk : ∀ gs, Row314JointCheap.Known gs → ∀ g ∈ gs, sep b0 m g = true)
    (hp : ∀ rs, Row314JointInterior.PathData rs → ∀ r ∈ rs, sep b0 m r.gate = true) (t : ℕ) :
    ¬ LowDonors (b0 + m * t) := by
  have ofCheap : ¬ Row314JointCheap.ExtraCheap (b0 + m * t) := by
    rintro ⟨gs, k, g, mem, e⟩
    exact gate_avoid (hk gs k g mem) t e
  rintro (called | inter | direct | virt)
  · exact ofCheap (Row314FootCallerCheap.called_in_original called)
  · obtain ⟨rs, k, r, mem, e⟩ := inter
    exact gate_avoid (hp rs k r mem) t e
  · exact ofCheap (Row314DirectSupport.subset_cheap direct)
  · exact ofCheap (Row314VirtualLocalRays.donors_are_extraCheap virt)

theorem not_low15 (t : ℕ) : ¬ LowDonors (b15 + m15 * t) :=
  not_low (fun gs k g mem => by
      have := sepAll_known gs k g mem; unfold sepAll at this
      simp only [Bool.and_eq_true] at this; exact this.1.1)
    (fun rs k r mem => by
      have := sepAll_path rs k r mem; unfold sepAll at this
      simp only [Bool.and_eq_true] at this; exact this.1.1) t
theorem not_low33a (t : ℕ) : ¬ LowDonors (b33a + m33 * t) :=
  not_low (fun gs k g mem => by
      have := sepAll_known gs k g mem; unfold sepAll at this
      simp only [Bool.and_eq_true] at this; exact this.1.2)
    (fun rs k r mem => by
      have := sepAll_path rs k r mem; unfold sepAll at this
      simp only [Bool.and_eq_true] at this; exact this.1.2) t
theorem not_low33b (t : ℕ) : ¬ LowDonors (b33b + m33 * t) :=
  not_low (fun gs k g mem => by
      have := sepAll_known gs k g mem; unfold sepAll at this
      simp only [Bool.and_eq_true] at this; exact this.2)
    (fun rs k r mem => by
      have := sepAll_path rs k r mem; unfold sepAll at this
      simp only [Bool.and_eq_true] at this; exact this.2) t

/-- The caller-side facts, for a progression with the stated separations. -/
structure CallerOK (b0 m : ℕ) : Prop where
  five : b0 % Nat.gcd m 2304 = 2098 % Nat.gcd m 2304 ∧ m % 2304 = 0
  r1 : b0 % Nat.gcd m 2304 ≠ 1522 % Nat.gcd m 2304
  r2 : b0 % Nat.gcd m 4608 ≠ 370 % Nat.gcd m 4608
  r3 : b0 % Nat.gcd m 9216 ≠ 2674 % Nat.gcd m 9216
  r4 : b0 % Nat.gcd m 9437184 ≠ 6010930 % Nat.gcd m 9437184
  f1 : b0 % Nat.gcd m 82944 ≠ 36658 % Nat.gcd m 82944
  f2 : b0 % Nat.gcd m 497664 ≠ 290098 % Nat.gcd m 497664

theorem ok15 : CallerOK b15 m15 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok33a : CallerOK b33a m33 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok33b : CallerOK b33b m33 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem caller_five {b0 m : ℕ} (ok : CallerOK b0 m) (t : ℕ) : (b0 + m * t) % 2304 = 2098 := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ok.five.2
  have g : Nat.gcd m 2304 = 2304 := by
    rw [hq]; exact Nat.gcd_eq_right (Nat.dvd_mul_right 2304 q)
  have e := ok.five.1
  rw [g] at e
  rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left, e]

theorem caller_not_raised {b0 m : ℕ} (ok : CallerOK b0 m) (t : ℕ) :
    ¬ Row314OwnThreeFourFive.Raised (b0 + m * t) := by
  unfold Row314OwnThreeFourFive.Raised
  rintro (e | e | e | e)
  · exact avoid' ok.r1 (by decide) t e
  · exact avoid' ok.r2 (by decide) t e
  · exact avoid' ok.r3 (by decide) t e
  · exact avoid' ok.r4 (by decide) t e

theorem caller_not_floor {b0 m : ℕ} (ok : CallerOK b0 m) (low : ∀ t, ¬ LowDonors (b0 + m * t))
    (t : ℕ) : ¬ Row314StratifiedPrice.Floor LowDonors (b0 + m * t) := by
  rintro (hit | ⟨u, e, _⟩ | ⟨u, e, _⟩)
  · exact low t hit
  · apply avoid' ok.f1 (by decide) t
    rw [e]
    show (82 + 288 * (127 + 288 * u)) % 82944 = 36658
    omega
  · apply avoid' ok.f2 (by decide) t
    rw [e]
    show (82 + 288 * (1007 + 1728 * u)) % 497664 = 290098
    omega

/-- Caller fee: off the floor, a companion-five caller pays at least `2^65`. -/
theorem stratified_ge {A X : ℕ → Prop} (G : ℕ → ℕ) {b : ℕ} (five : b % 2304 = 2098)
    (good : ¬ Row314OwnThreeFourFive.Raised b) (nf : ¬ Row314StratifiedPrice.Floor A b) :
    2 ^ 65 ≤ Row314StratifiedPrice.price A X G b := by
  classical
  by_cases keep : Row314StratifiedPrice.Keep A X b
  · rw [Row314StratifiedPrice.price, if_pos ⟨five, good⟩, if_neg (not_not_intro keep), if_neg nf]
    split_ifs <;> decide
  · rw [Row314StratifiedPrice.at_high G five good keep]
    decide

theorem caller_fee {b0 m : ℕ} (ok : CallerOK b0 m) (low : ∀ t, ¬ LowDonors (b0 + m * t))
    (t : ℕ) : 2 ^ 65 ≤ fee (b0 + m * t) := by
  have five := caller_five ok t
  show 2 ^ 65 ≤ Row314FlexiblePrice.price Row314RebookedFootprints.Shield LowDonors GradedDonors grade
    (b0 + m * t)
  rw [Row314FlexiblePrice.at_not_one grade (by omega)]
  exact stratified_ge grade five (caller_not_raised ok t) (caller_not_floor ok low t)

/-! ## The helpers are `LegacyH1` seeds -/

theorem helper_fee {b : ℕ} (one : b % 576 = 82) (legacy : Row314RebookCompSix.LegacyH1 b) :
    fee b = 2 ^ 30 :=
  (Row314FlexiblePrice.at_low grade one
    (Row314RebookedFootprints.Shield.seed (Or.inl legacy))).trans rfl

theorem legacy15 (t : ℕ) : Row314RebookCompSix.LegacyH1 (134264530 + 2293235712 * t) := by
  refine ⟨mod_affine (by decide) (by decide) t, Row314FootRank.b243_55, .of243_55,
    by decide +kernel, Row314FootRank.b243_55[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel), ?_⟩
  show (134264530 + 2293235712 * t) % 9437184 = 11581138 % 9437184
  exact mod_affine (by decide) (by decide) t

theorem legacy33 (c t : ℕ) (hc : c % 26873856 = 18107794) (h1 : c % 576 = 82) :
    Row314RebookCompSix.LegacyH1 (c + 1871953121312243712 * t) := by
  refine ⟨mod_affine (by decide) h1 t, Row314FootRank.b729_491, .of729_491,
    by decide +kernel, Row314FootRank.b729_491[12]'(by decide +kernel),
    List.getElem_mem (by decide +kernel), ?_⟩
  show (c + 1871953121312243712 * t) % 26873856 = 44981650 % 26873856
  exact mod_affine (by decide) hc t

/-! ## The fees -/

theorem fees : Fees fee := by
  refine ⟨fun t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · rw [caller15']; exact caller_fee ok15 not_low15 t
  · rw [helper15]; exact helper_fee (mod_affine (by decide) (by decide) t) (legacy15 t)
  · rw [caller33a']; exact caller_fee ok33a not_low33a t
  · rw [helper33a]
    exact helper_fee (mod_affine (by decide) (by decide) t) (legacy33 _ t (by decide) (by decide))
  · rw [caller33b']; exact caller_fee ok33b not_low33b t
  · rw [helper33b]
    exact helper_fee (mod_affine (by decide) (by decide) t) (legacy33 _ t (by decide) (by decide))

/-- The Rebooked open-step equivalence with the three crossed H2 families removed. -/
theorem open_steps_iff_cut {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      SparseCallbackCut (Row314FlexibleCriterion.Here Row314RebookedFootprints.Shield L)
        Row314RebookedFootprints.Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors)
        Row314CompSixCuts.Six Checked ReachesOne :=
  (Row314RebookedFootprints.open_steps_iff_remaining big).trans
    (rebooked_iff_cut invariant L (Row314TariffBottom.ceiling Row314FootRank.high) fee fees
      Row314RebookedFootprints.Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors)
      Row314CompSixCuts.Six Checked)

/-- Same, for the full statement `∀ n > 0, ReachesOne n`. -/
theorem collatz_iff_cut {L : ℕ} (big : 2 ^ 77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      SparseCallbackCut (Row314FlexibleCriterion.Here Row314RebookedFootprints.Shield L)
        Row314RebookedFootprints.Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors)
        Row314CompSixCuts.Six Checked ReachesOne :=
  (Row314RebookedFootprints.collatz_iff_remaining big).trans
    (rebooked_iff_cut invariant L (Row314TariffBottom.ceiling Row314FootRank.high) fee fees
      Row314RebookedFootprints.Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors)
      Row314CompSixCuts.Six Checked)

#print axioms fees
#print axioms open_steps_iff_cut
#print axioms collatz_iff_cut

end CollatzConjecture.Row314RebookedCrossedCells1533Fees

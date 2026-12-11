import Collatz.Community.Ledger.MixedPhaseSixWide
import Collatz.Community.Ledger.PhaseSixCorridor

/-!
# Phase-six corridor plugged into the exact common-rank criterion

Part lean-990b4cf5f26c (delegated by @vadymshvydun). Combines
`MixedPhaseSixWide` (lifted contacts, one-donor payment `family`/`family_original` for
every cofactor `u ≡ 1 mod 9*2^17`) with `PhaseSixCorridor` (vadymshvydun: `separate`,
`lower_floor`, `corridor_exists`).

For a cell `i`, period `t`, `a = expo i t = 11g+9+r`, `H₀ = 4g-2+(r+17)+p-q` and every
height `h ≥ 4g-2`, put `k = h - H₀` (truncated, i.e. `max 0 (h-H₀)`). For a cofactor
`2^h < u < 2^(h+1)`, `u ≡ 1 mod 9*2^17`, with `2^k ∣ T^17(3^(a-4)u-1)+1`, the source
`B = 2^a u - 12`:

* (1) `family`: `P B ↔ P (9B-1)` from agreement below `B` at the one-donor rank `R`
  (and `family_original` at `W`), from `MixedPhaseSixWide`;
* (2) `corridor_open`: lies on the low row 224 callback (`¬2^19 ∣ 56+72k`), is outside
  `MixedThreeHelperRank.Bundle`, is not exactly accepted (the two arms meet at no clock
  `≤ a+h` by `PhaseSixCorridor.separate`, and `B ≤ 12 T^j B` there by
  `ExactGateReflection.bound` for `j ≤ a` and `PhaseSixCorridor.lower_floor` for `a ≤ j ≤ a+h`),
  is not ternary-bought, and has a nonempty `ExactGateIndependentCriterion.frontier`.
  This extends `MixedPhaseSixWide.range_open` (only `h = 4g-2`) to every height `h ≥ 4g-2`.
* `corridor_every_height`: every cell, period and height `h ≥ 4g-2` has such a source.
* (3) `criterion`: the exact criterion with the corridor purchase inserted in the 224
  callback only (all other branches as in `MixedPhaseSixCriterion`), and `to_wide`: it
  implies the `MixedPhaseSixWide.Remaining` obligation (corridor sources are `Wide`).
-/

namespace CollatzConjecture.PhaseSixCorridorCriterion
open Function Finset TriplingNineStackedThree
open EvenCoverActualParent (W)
open MixedThreeHelperRank (R Bundle)
open MixedPhaseSixOrbit (v)
open MixedPhaseSixContacts (exponent sourceParameter cell)
open ExactGateIndependentCriterion (frontier)
open ExactEvenGateCriterion (accepts)
open MixedPhaseSixWide (source)
open PhaseSixCorridor (corr expo gg)
open private shape no_exact_of no_ternary_of frontier_of from Collatz.Community.Ledger.MixedPhaseSixWide
open private Paid314 from Collatz.Community.Ledger.MixedHeightThreeRank

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

/-- The corridor height threshold `H₀ = 4g-2+(r+17)+p-q` of cell `i` at period `t`. -/
def H0 (i : Fin 17) (t : ℕ) : ℕ :=
  4*gg i t-2+((corr i).r+17)+(corr i).p-(corr i).q

private theorem data (i : Fin 17) (t : ℕ) :
    expo i t=11*gg i t+9+(corr i).r ∧ 19694 ≤ gg i t ∧ (corr i).r < 11 ∧
      (corr i).q ≤ 16 ∧ 4*gg i t-1 ≤ H0 i t := by
  obtain ⟨_,hr,_,_,_,_,_,hq,_⟩ := PhaseSixCorridor.corr_valid i
  obtain ⟨_,ha,hg,_,_⟩ := PhaseSixCorridor.cell_data i t
  have rlt : (corr i).r < 11 := by rw [←hr];exact Nat.mod_lt _ (by decide)
  refine ⟨ha,hg,rlt,hq,?_⟩
  unfold H0
  omega

private theorem upper_form (g r u : ℕ) : 27*(v g r*u)=2^r*3^(7*g+6)*u := by
  unfold v
  rw [pow_add,pow_mul,show (3:ℕ)^7=2187 by norm_num]
  ring

/-- Strict arm separation at the full horizon `a+h` for the actual source. -/
private theorem separated (i : Fin 17) (t h u : ℕ) (hh : 4*gg i t-2 ≤ h) (pu : 0 < u)
    (hu : u%2^17=1)
    (hcong : 2^(h-H0 i t) ∣ shortcutStep^[17] (3^(expo i t-4)*u-1)+1) :
    shortcutStep^[expo i t+h] (9*source (expo i t) u-1) <
      shortcutStep^[expo i t+h] (source (expo i t) u) := by
  obtain ⟨ha,hg,_,_,hH⟩ := data i t
  have sep := PhaseSixCorridor.separate i t u h (h-H0 i t) hu (by omega)
    (by unfold H0 at hH ⊢;omega) hcong
  obtain ⟨_,hi⟩ := MixedPhaseSixWide.terminal (a:=expo i t) (g:=gg i t) (r:=(corr i).r) (u:=u) ha pu
  have upper : shortcutStep^[expo i t+h] (9*source (expo i t) u-1)=
      shortcutStep^[(corr i).r+h] (2^(corr i).r*3^(7*gg i t+6)*u-17) := by
    rw [show expo i t+h=((corr i).r+h)+(11*gg i t+9) by omega,iterate_add_apply,hi,upper_form]
  have lower : shortcutStep^[expo i t+h] (source (expo i t) u)=
      shortcutStep^[h] (3^(expo i t-4)*u-1) := by
    rw [show expo i t+h=h+expo i t by omega,iterate_add_apply,
      MixedPhaseSixWide.source_lower (by omega) pu]
  rw [upper,lower]
  exact sep

private theorem apart (i : Fin 17) (t h u : ℕ) (hh : 4*gg i t-2 ≤ h) (pu : 0 < u)
    (hu : u%2^17=1)
    (hcong : 2^(h-H0 i t) ∣ shortcutStep^[17] (3^(expo i t-4)*u-1)+1)
    (j : ℕ) (limit : j ≤ expo i t+h) :
    shortcutStep^[j] (source (expo i t) u) ≠ shortcutStep^[j] (9*source (expo i t) u-1) := by
  intro equal
  have fire := separated i t h u hh pu hu hcong
  rw [show expo i t+h=(expo i t+h-j)+j by omega,iterate_add_apply,iterate_add_apply,equal] at fire
  exact Nat.lt_irrefl _ fire

private theorem floor (i : Fin 17) (t h u : ℕ) (hh : 4*gg i t-2 ≤ h) (pu : 0 < u)
    (hu : u%2^17=1)
    (hcong : 2^(h-H0 i t) ∣ shortcutStep^[17] (3^(expo i t-4)*u-1)+1)
    (j : ℕ) (limit : j ≤ expo i t+h) :
    source (expo i t) u ≤ 12*shortcutStep^[j] (source (expo i t) u) := by
  obtain ⟨ha,hg,_,_,hH⟩ := data i t
  have sh := shape (a:=expo i t) (u:=u) (by omega) pu
  by_cases early : j ≤ expo i t
  · apply ExactGateReflection.bound (by decide)
    rw [sh]
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 early) u
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show expo i t ≤ j by omega)
  have fl := PhaseSixCorridor.lower_floor i t u h (h-H0 i t) hu (by omega)
    (by unfold H0 at hH ⊢;omega) hcong q (by omega)
  rw [hq,Nat.add_comm (expo i t) q,iterate_add_apply,MixedPhaseSixWide.source_lower (by omega) pu]
  omega

private theorem horizon {a h u : ℕ} (large : 768 ≤ a) (pu : 0 < u) (hi : u < 2^(h+1)) :
    max 768 (source a u).log2 ≤ a+h := by
  have sh := shape (a:=a) (u:=u) (by omega) pu
  have strict : source a u < 2^(a+h+1) := by
    have lt : 2^a*u < 2^a*2^(h+1) := Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos _)
    rw [←pow_add,show a+(h+1)=a+h+1 by omega] at lt
    omega
  have p : (2:ℕ)^4 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  have m : 2^a ≤ 2^a*u := Nat.le_mul_of_pos_right _ pu
  have log := (Nat.log2_lt (by omega : source a u≠0)).mpr strict
  exact max_le (by omega) (by omega)

/-- Outside the discounted mixed bundle: only needs `2^(4g-2) < u`
(argument of `MixedPhaseSixWide.range_open`). -/
private theorem not_bundle {a g r u : ℕ} (clock : a=11*g+9+r) (rlt : r < 11) (large : 817 ≤ a)
    (lo : 2^(4*g-2) < u) (odd : u%2=1) : ¬Bundle (source a u) := by
  have pu : 0 < u := by omega
  have sh := shape (a:=a) (u:=u) (by omega) pu
  rintro ⟨t',i',lim,eq⟩
  unfold MixedBundleHeight.parent MixedBundleTrajectory.B MixedBundleTrajectory.a at eq
  unfold MixedBundleHeight.limitV at lim
  generalize MixedBundleHeight.grade t'=k at eq lim
  have pV : 0 < 1+9*i' := by omega
  have b1 : 512 ≤ 2^(11*k+9)*(1+9*i') := calc
    (512:ℕ) = 2^9 := by norm_num
    _ ≤ 2^(11*k+9) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ pV
  have prod : 2^(11*k+9)*(1+9*i')=2^a*u := by omega
  by_cases le : 11*k+9 ≤ a
  · have split : 2^a*u=2^(11*k+9)*(2^(a-(11*k+9))*u) := by
      rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le]
    rw [split] at prod
    have hv := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) prod
    have ge : u ≤ 1+9*i' := by
      rw [hv]
      exact Nat.le_mul_of_pos_left u (Nat.two_pow_pos _)
    have mono : (2:ℕ)^(4*k-2) ≤ 2^(4*g-2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have e : (2:ℕ)^(11*k+9)=2^a*(2*2^(11*k+9-(a+1))) := by
      rw [←Nat.mul_assoc,←pow_succ,←pow_add]
      congr 1
      omega
    rw [e] at prod
    have hv : 2*(2^(11*k+9-(a+1))*(1+9*i'))=u :=
      Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) (by rw [←prod];ring)
    omega

/-- (2) Every corridor source at every height `h ≥ 4g-2` is a genuinely open low-224
callback before this purchase: 224 physical row, outside `Bundle`, not exactly accepted,
not ternary-bought, nonempty latest frontier. -/
theorem corridor_open (i : Fin 17) (t h u : ℕ) (hh : 4*gg i t-2 ≤ h)
    (lo : 2^h < u) (hi : u < 2^(h+1)) (hu : u%1179648=1)
    (hcong : 2^(h-H0 i t) ∣ shortcutStep^[17] (3^(expo i t-4)*u-1)+1) :
    (∀ k, source (expo i t) u=244+288*k → ¬2^19 ∣ 56+72*k) ∧
    ¬Bundle (source (expo i t) u) ∧
    accepts (source (expo i t) u)=false ∧
    ¬HeightThreeTernaryTrade.Bought (source (expo i t) u) ∧
    (frontier (source (expo i t) u)).Nonempty := by
  obtain ⟨ha,hg,rlt,_,_⟩ := data i t
  have pu : 0 < u := by omega
  have hu17 : u%2^17=1 := by rw [show (2:ℕ)^17=131072 by norm_num];omega
  have large : 817 ≤ expo i t := by omega
  have sh := shape (a:=expo i t) (u:=u) (by omega) pu
  have row : source (expo i t) u%576=244 :=
    (MixedPhaseSixWide.phase (sourceParameter i t) u (by omega)).1
  have hor := horizon (a:=expo i t) (h:=h) (by omega) pu hi
  have fl : ∀ j ≤ expo i t+h, source (expo i t) u ≤ 12*shortcutStep^[j] (source (expo i t) u) :=
    fun j hj => floor i t h u hh pu hu17 hcong j hj
  have lo' : 2^(4*gg i t-2) < u :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hh) lo
  refine ⟨?_,not_bundle ha rlt large lo' (by omega),
    no_exact_of row hor fl (fun j hj => apart i t h u hh pu hu17 hcong j hj),
    no_ternary_of (by rw [sh];exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) u),?_⟩
  · intro k hk hdiv
    obtain ⟨m,hm⟩ := hdiv
    rw [show (2:ℕ)^19=524288 by norm_num] at hm
    have e : 2^(expo i t)*u=2097152*(2^(expo i t-21)*u) := by
      rw [show (2097152:ℕ)=2^21 by norm_num,←Nat.mul_assoc,←pow_add,
        show 21+(expo i t-21)=expo i t by omega]
    omega
  · apply frontier_of row _ hor fl
    have p : (2:ℕ)^817 ≤ 2^(expo i t)*u :=
      (Nat.pow_le_pow_right (by decide) large).trans (Nat.le_mul_of_pos_right _ pu)
    rw [show (817:ℕ)=816+1 by decide,pow_succ] at p
    have z : (2:ℕ)^8 ≤ 2^816 := Nat.pow_le_pow_right (by decide) (by decide)
    omega

/-- The phase-six corridor sources at every height `h ≥ 4g-2`. -/
def Corridor (B : ℕ) : Prop := ∃ i : Fin 17, ∃ t h u : ℕ,
  4*gg i t-2 ≤ h ∧ 2^h < u ∧ u < 2^(h+1) ∧ u%1179648=1 ∧
  2^(h-H0 i t) ∣ shortcutStep^[17] (3^(expo i t-4)*u-1)+1 ∧ source (expo i t) u=B

theorem corridor_wide {B : ℕ} (hit : Corridor B) : MixedPhaseSixWide.Wide B := by
  obtain ⟨i,t,h,u,_,lo,_,hu,_,eq⟩ := hit
  exact ⟨i,t,u,lt_of_le_of_lt (Nat.zero_le _) lo,hu,eq⟩

/-- Every cell, every period and every height `h ≥ 4g-2` has a corridor source that is
still open before this purchase (`corridor_exists` with `k = h - H₀`). -/
theorem corridor_every_height (i : Fin 17) (t h : ℕ) (hh : 4*gg i t-2 ≤ h) :
    ∃ B, Corridor B ∧ ¬Bundle B ∧ accepts B=false ∧
      ¬HeightThreeTernaryTrade.Bought B ∧ (frontier B).Nonempty := by
  obtain ⟨_,hg,_,_,hH⟩ := data i t
  obtain ⟨u,lo,hi,hu,hc⟩ := PhaseSixCorridor.corridor_exists i t h (h-H0 i t) (by omega)
  have hu' : u%1179648=1 := by rw [show (9:ℕ)*2^17=1179648 by norm_num] at hu;exact hu
  obtain ⟨_,o2,o3,o4,o5⟩ := corridor_open i t h u hh lo hi hu' hc
  exact ⟨_,⟨i,t,h,u,hh,lo,hi,hu',hc,rfl⟩,o2,o3,o4,o5⟩

/-- (1) The one-donor payment at rank `R` for every corridor source. -/
theorem family {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (hit : Corridor B)
    (below : TriplingAgreementBelowWith R P B) : P B ↔ P (9*B-1) := by
  obtain ⟨i,t,h,u,_,lo,_,hu,_,eq⟩ := hit
  subst eq
  exact MixedPhaseSixWide.family inv i t u (lt_of_le_of_lt (Nat.zero_le _) lo) hu below

theorem family_original {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (hit : Corridor B) (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  obtain ⟨i,t,h,u,_,lo,_,hu,_,eq⟩ := hit
  subst eq
  exact MixedPhaseSixWide.family_original inv i t u (lt_of_le_of_lt (Nat.zero_le _) lo) hu below

/-! ## (3) The criterion with the corridor branch on the 224 callback only -/

private abbrev Gates (P : ℕ→Prop) (B : ℕ) : Prop :=
  ∀ d∈frontier B, P d ↔ P (9*d-1)

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬MixedPhaseSixCriterion.Covered (244+288*k) →
    ¬Corridor (244+288*k) →
    TriplingAgreementBelowWith W P (244+288*k) → Gates P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → Gates P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith W P (82+288*h) → Gates P (82+288*h))

/-- The older obligation implies the new one (one more excluded family on row 224). -/
theorem strengthens {P : ℕ→Prop} (old : MixedPhaseSixCriterion.Remaining P) : Remaining P :=
  ⟨fun k h1 h2 h3 h4 _ => old.1 k h1 h2 h3 h4,old.2.1,old.2.2⟩

/-- The new obligation implies the `MixedPhaseSixWide` one (corridor sources are wide). -/
theorem to_wide {P : ℕ→Prop} (rem : Remaining P) : MixedPhaseSixWide.Remaining P :=
  ⟨fun k h1 h2 h3 wide => rem.1 k h1 h2 h3 (fun cov => wide (MixedPhaseSixWide.covered_wide cov))
    (fun cor => wide (corridor_wide cor)),rem.2.1,rem.2.2⟩

/-- (3) The exact criterion with the corridor purchase inserted on the 224 callback. -/
theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P :=
  ⟨fun all => strengthens ((MixedPhaseSixCriterion.criterion inv).mp all),
    fun rem => (MixedPhaseSixWide.criterion inv).mpr (to_wide rem)⟩

#print axioms corridor_open
#print axioms corridor_wide
#print axioms corridor_every_height
#print axioms family
#print axioms family_original
#print axioms strengthens
#print axioms to_wide
#print axioms criterion
end CollatzConjecture.PhaseSixCorridorCriterion

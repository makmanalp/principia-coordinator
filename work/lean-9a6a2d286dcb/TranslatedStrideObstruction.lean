import Collatz.Community.Ledger.TranslatedParentSaving
import Collatz.Community.Ledger.HeightThreeSurvivors

namespace CollatzConjecture.TranslatedStrideObstruction
open Finset
open MixedBundleHeight (grade limitV parent)
open TranslatedParentSaving (row)

def strideFactor (t : ℕ) := 2^(MixedBundleTrajectory.a (grade t))
def length (t : ℕ) := (limitV t-1)/9

private theorem factor_large (t : ℕ) : 12 ≤ strideFactor t := by
  exact (by decide : 12 ≤ (2:ℕ)^4).trans (Nat.pow_le_pow_right (by decide)
    (by unfold MixedBundleTrajectory.a MixedBundleHeight.grade;omega : 4≤MixedBundleTrajectory.a (grade t)))

theorem progression (t i : ℕ) :
    parent t i=(strideFactor t-12)+(strideFactor t*9)*i := by
  change strideFactor t*(1+9*i)-12=_
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc]
  have := factor_large t
  omega

/-- Every index in this interval represents an actual height-three caller which
fails even the separate-wallet test and the designated bounded helper. -/
theorem physical (t i : ℕ) (hi : i≤length t) :
    parent t i%576=244 ∧ SeparateWalletCriterion.passes (parent t i)=false ∧
    HeightThreeSurvivors.blocked (parent t i)=true := by
  have pos : 0<limitV t := Nat.two_pow_pos _
  have inside : 1+9*i ≤ limitV t := by unfold length at hi;omega
  exact ⟨MixedBundleHeight.row t i,HeightThreeSurvivors.fails t i inside⟩

theorem full (t : ℕ) :
    row (strideFactor t-12) (strideFactor t*9) 0 (length t)=Ioc 0 (length t) := by
  ext i
  simp only [TranslatedParentSaving.row,Nat.zero_add,mem_filter]
  constructor
  · exact And.left
  intro mem
  obtain ⟨res,bad,_⟩:=physical t i (mem_Ioc.mp mem).2
  rw [←progression]
  refine ⟨mem,Or.inl (by omega),?_⟩
  intro paid
  have := SeparateWalletCriterion.before paid
  simp_all

theorem card (t : ℕ) : (row (strideFactor t-12) (strideFactor t*9) 0 (length t)).card=length t := by
  rw [full];simp

private theorem late_length (t : ℕ) : t < length t := by
  have high : 9*(t+1)+1 ≤ 4*grade t-2 := by unfold MixedBundleHeight.grade;omega
  have big : 4*grade t-2 < 2^(4*grade t-2) := Nat.lt_two_pow_self
  unfold length limitV
  omega

/-- Any coefficient for an X^(19/20) estimate on all translated rows
of odd part 9 must dominate the length of each test interval. -/
theorem forced {F : ℕ→ℕ} {Y₀ : ℕ}
    (bound : ∀ a H A Y, 0<H → Y₀≤Y → (row a (H*9) A Y).card^20 ≤ F H*Y^19)
    (t : ℕ) (late : Y₀≤length t) : length t ≤ F (strideFactor t) := by
  have h:=bound (strideFactor t-12) (strideFactor t) 0 (length t) (Nat.two_pow_pos _) late
  rw [card,show (length t)^20=(length t)*(length t)^19 by ring] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by have :=late_length t;omega))

theorem scale (t : ℕ) : (strideFactor t)^4=2^58*(9*length t+4)^11 := by
  have rem (n : ℕ) : 2^(4*grade n-2)%9=4 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      rw [show 4*grade (n+1)-2=(4*grade n-2)+24 by unfold MixedBundleHeight.grade;omega,pow_add,Nat.mul_mod,ih]
      decide +kernel
  have eq : 9*length t+4=limitV t := by
    have h := rem t
    change limitV t%9=4 at h
    unfold length
    omega
  rw [eq]
  unfold strideFactor limitV
  rw [←pow_mul,←pow_mul,←pow_add]
  congr 1
  unfold MixedBundleTrajectory.a MixedBundleHeight.grade
  omega

theorem forced_scale {F : ℕ→ℕ} {Y₀ : ℕ}
    (bound : ∀ a H A Y, 0<H → Y₀≤Y → (row a (H*9) A Y).card^20 ≤ F H*Y^19)
    (t : ℕ) (late : Y₀≤length t) : (strideFactor t)^4 ≤ 2^58*(9*F (strideFactor t)+4)^11 := by
  rw [scale]
  gcongr
  exact forced bound t late

theorem no_uniform (C Y₀ : ℕ) : ∃ t, Y₀≤length t ∧
    C*(length t)^19 < (row (strideFactor t-12) (strideFactor t*9) 0 (length t)).card^20 := by
  let t:=max C Y₀
  have h:=late_length t
  have hc : C<length t := (le_max_left _ _).trans_lt h
  refine ⟨t,(le_max_right _ _).trans h.le,?_⟩
  rw [card,show (length t)^20=(length t)*(length t)^19 by ring]
  exact Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by omega))

#print axioms physical
#print axioms full
#print axioms forced_scale
#print axioms no_uniform
end CollatzConjecture.TranslatedStrideObstruction

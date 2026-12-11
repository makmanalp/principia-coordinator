import Collatz.Community.Ledger.MixedBundleTrajectory

namespace CollatzConjecture.MixedBundleHeight
open Function MixedBundleTrajectory

def grade (t : ℕ) := 73+6*t
def limitV (t : ℕ) := 2^(4*grade t-2)
def parent (t i : ℕ) := B (grade t) (1+9*i)
def upperX (t : ℕ) := 2^(15*grade t+7)

private theorem high (t : ℕ) : 812 ≤ a (grade t) := by unfold a grade;omega
private theorem kg (t : ℕ) : 73 ≤ grade t := by unfold grade;omega

theorem positive (t i : ℕ) : 1000 < parent t i := by
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ((by decide : 12≤812).trans (high t))
  have m:=Nat.le_mul_of_pos_right (2^(a (grade t))) (by omega : 0<1+9*i)
  unfold parent B;omega

theorem row (t i : ℕ) : parent t i%576=244 := by
  have md (t : ℕ) : 2^(a (grade t))%576=256 := by
    induction t with
    | zero => decide +kernel
    | succ t ih =>
      rw [show a (grade (t+1))=a (grade t)+66 by unfold a grade;omega,pow_add,Nat.mul_mod,ih];decide +kernel
  have prod : (2^(a (grade t))*(1+9*i))%576=256 := by
    rw [Nat.mul_mod,md]
    omega
  have p:=positive t i
  unfold parent B at p ⊢
  omega

theorem within (t i : ℕ) (ok : 1+9*i ≤ limitV t) :
    parent t i ≤ upperX t ∧ max 768 (parent t i).log2 ≤ a (grade t)+(4*grade t-2) := by
  let k:=grade t
  have g:=kg t
  have identity : a k+(4*k-2)=15*k+7 := by dsimp [a,k];omega
  have size:=Nat.mul_le_mul_left (2^(a k)) ok
  change 2^(a k)*(1+9*i) ≤ 2^(a k)*2^(4*k-2) at size
  rw [←pow_add] at size
  have pay:=positive t i
  have strict : parent t i < 2^(a k+(4*k-2)) := by unfold parent B at pay ⊢;dsimp only [k] at size ⊢;omega
  have log:=(Nat.log2_lt (by omega : parent t i≠0)).mpr strict
  constructor
  · change parent t i ≤ 2^(15*k+7)
    rw [←identity];exact strict.le
  · apply max_le _ log.le
    exact ((by decide : 768≤812).trans (high t)).trans (Nat.le_add_right _ _)

theorem stubborn (t i j : ℕ) (ok : 1+9*i ≤ limitV t) (clock : j ≤ max 768 (parent t i).log2) :
    parent t i ≤ 32*shortcutStep^[j] (parent t i) ∧ 2 < shortcutStep^[j] (parent t i) ∧
    shortcutStep^[j] (parent t i) ≠ shortcutStep^[j] (9*parent t i-1) := by
  let k:=grade t
  let v:=1+9*i
  have pv : 0<v := by dsimp [v];omega
  have g:=kg t
  have size:=positive t i
  have bound:=clock.trans (within t i ok).2
  have lim : j ≤ a k+(4*k-2) := bound
  by_cases early : j ≤ a k
  · have floor:=early_floor k v j pv early
    change parent t i ≤ 32*shortcutStep^[j] (parent t i) at floor
    refine ⟨floor,by omega,?_⟩
    intro equal
    obtain ⟨q,eq⟩:=Nat.exists_eq_add_of_le early
    have endHit : shortcutStep^[a k] (B k v)=shortcutStep^[a k] (9*B k v-1) := by
      change shortcutStep^[j] (B k v)=shortcutStep^[j] (9*B k v-1) at equal
      rw [show a k=q+j by omega,iterate_add_apply,iterate_add_apply,equal]
    have sep:=(late k v 0 pv (by dsimp only [k];omega)).2
    simp only [Nat.add_zero] at sep
    rw [endHit] at sep;omega
  obtain ⟨r,eq⟩:=Nat.exists_eq_add_of_le (show a k ≤ j by omega)
  have extra : r+2 ≤ 4*k := by dsimp only [k] at *;omega
  obtain ⟨floor,sep⟩:=late k v r pv extra
  rw [←eq] at floor sep
  change parent t i ≤ shortcutStep^[j] (parent t i) at floor
  change shortcutStep^[j] (9*parent t i-1)+1 < shortcutStep^[j] (parent t i) at sep
  exact ⟨by omega,by omega,by omega⟩

theorem injective (t : ℕ) : Function.Injective (parent t) := by
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ((by decide : 4≤812).trans (high t))
  intro x y eq
  have lin (i : ℕ) : parent t i+12 = 2^(a (grade t))*(1+9*i) := by
    have h:=Nat.le_mul_of_pos_right (2^(a (grade t))) (by omega : 0<1+9*i)
    unfold parent B;omega
  have e : 2^(a (grade t))*(1+9*x)=2^(a (grade t))*(1+9*y) := by rw [←lin,←lin,eq]
  have :=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e
  omega

#print axioms row
#print axioms stubborn
#print axioms injective
#print axioms within
end CollatzConjecture.MixedBundleHeight

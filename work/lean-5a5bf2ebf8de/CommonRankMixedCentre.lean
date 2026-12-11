import Collatz.Community.Ledger.CommonRankNegativeCentre
namespace CollatzConjecture.CommonRankMixedCentre
open Function CommonRankParentTail
open private minimum run from Collatz.Community.Ledger.CommonRankNegativeCentre

def a (t : ℕ) := 812+66*t
def B (t : ℕ) := 2^(a t)-12

private theorem halves (t : ℕ) : 2^(a t)=32*2^(a t-5) ∧ 2^(a t)=512*2^(a t-9) := by
  have big : 9 ≤ a t := by dsimp [a];omega
  constructor
  · calc
      _ = 2^(5+(a t-5)) := congrArg (fun i : ℕ=>2^i) (by omega)
      _ = _ := by rw [pow_add];rfl
  · calc
      _ = 2^(9+(a t-9)) := congrArg (fun i : ℕ=>2^i) (by omega)
      _ = _ := by rw [pow_add];rfl

private theorem lo5 (t : ℕ) : shortcutStep^[5] (B t)=3*2^(a t-5)-1 := by
  let u:=2^(a t-5)
  have pos : 0<u := Nat.two_pow_pos _
  have eq : B t=20+2^5*(u-1) := by unfold B;rw [(halves t).1];change 32*u-12=20+32*(u-1);omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[5] 20=2 by decide,show shortcutSlope 5 20=3 by decide]
  change 2+3*(u-1)=3*u-1
  omega

private theorem loA (t : ℕ) : shortcutStep^[a t] (B t)=3^(a t-5)*3-1 := by
  have split : a t=(a t-5)+5 := by unfold a;omega
  calc
    _ = shortcutStep^[(a t-5)+5] (B t) := congrArg (fun i : ℕ=>shortcutStep^[i] (B t)) split
    _ = _ := by rw [iterate_add_apply,lo5,Nat.mul_comm 3,run _ _ (by decide)]

private theorem hi9 (t : ℕ) : shortcutStep^[9] (9*B t-1)=2^(a t-9)*729-17 := by
  let u:=2^(a t-9)
  have pos : 0<u := Nat.two_pow_pos _
  have f : 9*B t-1=4499+2^9*(9*(u-1)) := by unfold B;rw [(halves t).2];change 9*(512*u-12)-1=4499+512*(9*(u-1));omega
  rw [f,shortcutIterate_add_pow,show shortcutStep^[9] 4499=712 by decide,show shortcutSlope 9 4499=81 by decide]
  change 712+81*(9*(u-1))=u*729-17
  omega

private theorem eleven (u : ℕ) (pos : 0<u) : shortcutStep^[11] (2048*u-17)=2187*u-17 := by
  have f : 2048*u-17=2031+2^11*(u-1) := by omega
  rw [f,shortcutIterate_add_pow,show shortcutStep^[11] 2031=2170 by decide,show shortcutSlope 11 2031=2187 by decide]
  omega

private theorem blocks (k u : ℕ) (pos : 17 ≤ u) :
    shortcutStep^[11*k] (2^(11*k)*u-17)=2187^k*u-17 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have pp : 0 < 2^(11*k)*u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [Nat.mul_succ,iterate_add_apply,pow_add (2:ℕ)]
    have form : 2^(11*k)*2^11*u=2048*(2^(11*k)*u) := by ring
    rw [form,eleven _ pp,show 2187*(2^(11*k)*u)=2^(11*k)*(2187*u) by ring,ih _ (by omega),pow_succ]
    congr 1;ring

theorem unequal (t : ℕ) : shortcutStep^[a t] (B t) ≠ shortcutStep^[a t] (9*B t-1) := by
  let k:=73+6*t
  have f : a t=11*k+9 := by dsimp [a,k];omega
  have hi : shortcutStep^[a t] (9*B t-1)=2187^k*729-17 := by
    calc
      _ = shortcutStep^[11*k+9] (9*B t-1) := congrArg (fun i : ℕ=>shortcutStep^[i] (9*B t-1)) f
      _ = _ := by rw [iterate_add_apply,hi9,show a t-9=11*k by omega,blocks _ _ (by decide)]
  have pa:=Nat.pow_pos (by decide : 0<(2187:ℕ)) (n:=k)
  have pb:=Nat.pow_pos (by decide : 0<(3:ℕ)) (n:=a t-5)
  rw [hi,loA]
  omega

theorem stubborn (t j : ℕ) (le : j ≤ a t) :
    B t ≤ 32*shortcutStep^[j] (B t) ∧ shortcutStep^[j] (B t) ≠ shortcutStep^[j] (9*B t-1) := by
  constructor
  · by_cases e : j ≤ 5
    · exact (minimum _ j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) e))
    obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le (show 5 ≤ j by omega)
    have rem : k ≤ a t-5 := by omega
    let u:=3*2^(a t-5-k)
    have pu : 0<u := by dsimp [u];positivity
    have pw : (2:ℕ)^k*2^(a t-5-k)=2^(a t-5) := by rw [←pow_add,Nat.add_sub_of_le rem]
    have piece : 3*2^(a t-5)=2^k*u := by dsimp [u];rw [←pw];ring
    have out : shortcutStep^[j] (B t)=3^k*u-1 := by
      rw [show j=k+5 by omega,iterate_add_apply,lo5,piece,run _ _ pu]
    have inc:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) k)
    apply (minimum (B t) 5).trans
    apply Nat.mul_le_mul_left 32
    rw [lo5,piece,out];omega
  · intro hit
    obtain ⟨u,eq⟩:=Nat.exists_eq_add_of_le le
    apply unequal t
    rw [show a t=u+j by omega,iterate_add_apply,iterate_add_apply,hit]

theorem previous_low (t : ℕ) :
    ∃ k, B t=244+288*k ∧ ¬2^19 ∣ 56+72*k ∧
      (∀ j ≤ max 768 (B t).log2, B t ≤ budget*shortcutStep^[j] (B t) ∧
        2<shortcutStep^[j] (B t) ∧ shortcutStep^[j] (B t) ≠ shortcutStep^[j] (9*B t-1)) := by
  have md (t : ℕ) : 2^(a t)%576=256 := by
    induction t with
    | zero => decide +kernel
    | succ t ih =>
      have e : a (t+1)=a t+66 := by unfold a;omega
      rw [e,pow_add,Nat.mul_mod,ih];decide +kernel
  have large : 812 ≤ a t := by unfold a;omega
  have hi:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 12 ≤ a t)
  change 4096 ≤ 2^(a t) at hi
  have bpos : 100 < B t := by unfold B;omega
  have par := md t
  have row : B t=244+288*(B t/288) ∧ (B t/288)%2=0 := by unfold B;omega
  have miss : ¬2^19 ∣ 56+72*(B t/288) := by
    intro h
    obtain ⟨q,eq⟩:=(by decide : (16:ℕ) ∣ 2^19).trans h
    omega
  have log : (B t).log2<a t := (Nat.log2_lt (by omega : B t ≠ 0)).mpr (by unfold B;omega)
  refine ⟨_,row.1,miss,fun j hj => ?_⟩
  obtain ⟨floor,ne⟩:=stubborn t j (hj.trans (max_le (by omega) log.le))
  exact ⟨floor.trans (Nat.mul_le_mul_right _ (by decide : 32 ≤ budget)),by omega,ne⟩
#print axioms unequal
#print axioms previous_low
end CollatzConjecture.CommonRankMixedCentre

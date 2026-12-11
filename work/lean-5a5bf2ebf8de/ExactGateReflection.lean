import Collatz.Ledger.ShortcutOddCountMoment

namespace CollatzConjecture.ExactGateReflection
open Function

/-- The positive trajectory n and the magnitude of the signed trajectory
starting at −d have the same parity until the reserved dyadic precision ends.
Their ratio cannot decrease. -/
private theorem next {n d j : ℕ} (hd : 0<d) (cong : 2^(j+1) ∣ n+d) :
    ∃ d', 0<d' ∧ 2^j ∣ shortcutStep n+d' ∧ n*d' ≤ d*shortcutStep n := by
  obtain ⟨w,eq⟩:=cong
  rw [pow_succ',Nat.mul_assoc] at eq
  by_cases ev : Even n
  · have ed : Even d := by rw [Nat.even_iff] at ev ⊢;omega
    obtain ⟨a,ha⟩:=ev
    obtain ⟨b,hb⟩:=ed
    have out : shortcutStep n=a := by rw [shortcutStep,if_pos ⟨a,ha⟩];omega
    refine ⟨b,by omega,⟨w,by rw [out];omega⟩,?_⟩
    rw [out,ha,hb];ring_nf
    exact le_rfl
  have nd : n=2*(n/2)+1 := by rw [Nat.even_iff] at ev;omega
  have dd : d=2*(d/2)+1 := by omega
  let a:=n/2
  let b:=d/2
  have nform : n=2*a+1 := nd
  have dform : d=2*b+1 := dd
  have out : shortcutStep n=3*a+2 := by rw [shortcutStep,if_neg ev];omega
  refine ⟨3*b+1,by omega,⟨3*w,?_⟩,?_⟩
  · rw [out,show 2^j*(3*w)=3*(2^j*w) by ring];omega
  rw [out,nform,dform];nlinarith

theorem bound {n d j : ℕ} (hd : 0<d) (cong : 2^j ∣ n+d) :
    n ≤ d*shortcutStep^[j] n := by
  induction j generalizing n d with
  | zero => exact Nat.le_mul_of_pos_left n hd
  | succ j ih =>
    obtain ⟨e,he,div,ratio⟩:=next hd cong
    have paid:=Nat.mul_le_mul_left d (ih he div)
    apply Nat.le_of_mul_le_mul_right _ he
    calc
      n*e ≤ d*shortcutStep n := ratio
      _ ≤ d*(e*shortcutStep^[j] (shortcutStep n)) := paid
      _ = (d*shortcutStep^[j+1] n)*e := by rw [iterate_succ_apply];ring

#print axioms bound
end CollatzConjecture.ExactGateReflection

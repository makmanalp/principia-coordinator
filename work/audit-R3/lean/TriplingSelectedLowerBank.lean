import Collatz.Community.Ledger.TriplingGenuineSparseSymmetricResidual

/-! The lower bank pays no member of the positive symmetric sparse selection.
The economic restriction is the predicate of the original R₂. This reuses
TriplingSparseOneBlockTax.lower_wallet_tail with the same order-of-two lemma
from the hosted TriplingResistantTwoBlockNative. No enumeration is needed.
-/
namespace CollatzConjecture.TriplingSelectedLowerBank
open TriplingGenuineSparseSymmetricResidual

private theorem small_impossible {h : ℕ} (large : 4≤h) : h+3≤3^(h-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le large
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 4+(i+1)-1=(4+i-1)+1 by omega,pow_succ]
    omega

/-- The original lower single-block bank on a negative-eight center needs a
large doubling count, and even its least possible height fixes a residue.
There is one residue per doubling count irrespective of how many heights pay. -/
theorem lower_wallet_tail {q B : ℕ} (phase : 3^q ∣ B+8)
    (paid : TriplingExactWordDecision.Buys B B) :
    ∃ d, 3^(q-1) ≤ d+3 ∧ d < (B+1).log2 ∧ 3^(d+1) ∣ 2^d*B+1 := by
  obtain ⟨d,h,u,y,up,yp,dy,ter,fee⟩ := paid
  obtain ⟨dh,cap⟩ := TriplingExactWordDecision.bounds le_rfl up yp dy ter fee
  have d3 : 3^h ∣ 2^d*B+1 := ⟨u,ter.symm⟩
  have tax := ResistantTwoBlockNative.Single.order_constraint (c:=3) phase d3
  have necessary := Nat.le_of_dvd (by omega : 0<d+3) tax
  have h4 : 4≤h := by
    by_contra! no
    have small := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show h≤3 by omega)
    have ub : u≤y+1 := dy ▸ Nat.le_mul_of_pos_left u (by positivity)
    have bcap : B≤2^d*B := Nat.le_mul_of_pos_left B (by positivity)
    have thin := Nat.mul_le_mul_right u small
    norm_num at thin
    omega
  have qh : q≤h := by
    by_contra! no
    rw [Nat.min_eq_right (by omega : h≤q)] at necessary
    have wide := small_impossible h4
    omega
  rw [Nat.min_eq_left qh] at necessary
  exact ⟨d,necessary,by omega,(pow_dvd_pow 3 dh).trans d3⟩

/-- On the selected genuine sparse parents, the literal lower economic bank
cannot pay at any exponents, including those at the edge of the full search. -/
theorem bank_miss {s k v : ℕ} (hs : 8 ≤ s) (phys : Physical s k v) :
    ¬TriplingExactWordDecision.Buys (10+144*k) (10+144*k) := by
  obtain ⟨_,_,_,phase,_,_,cap⟩ := phys
  intro paid
  obtain ⟨d,lower,upper,_⟩ := lower_wallet_tail phase paid
  have logbound := (Nat.log2_lt (by omega : (10+144*k)+1≠0)).mpr cap
  have refine : s+2-1=s+1 := by omega
  rw [refine,pow_succ] at lower
  have large : 6561≤(3:ℕ)^s := Nat.pow_le_pow_right (n:=3) (by decide) hs
  omega

end CollatzConjecture.TriplingSelectedLowerBank

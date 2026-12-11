import Collatz.Community.Ledger.CommonRankMixedCentre

namespace CollatzConjecture.CommonRankIndependentWall
open Function CommonRankMixedCentre
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private halves hi9 eleven from Collatz.Community.Ledger.CommonRankMixedCentre

private def rate (n b j : ℕ) := 2^(n-j)*shortcutSlope j b
private theorem lift (n b j w : ℕ) (bound : j ≤ n) :
    shortcutStep^[j] (b+2^n*w)=shortcutStep^[j] b+rate n b j*w := by
  have exp : 2^n*w=2^j*(2^(n-j)*w) := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le bound]
  rw [exp,shortcutIterate_add_pow,rate];ring

private theorem remainder (b A v m : ℕ) :
    (b+A*v+1)%m=(b+A*(v%m)+1)%m := by
  have e : v ≡ v%m [MOD m] := (Nat.mod_modEq _ _).symm
  exact (((e.mul_left A).add_left b).add_right 1)

private theorem low_head (w j : ℕ) (early : j < 9) :
    shortcutStep^[j] (500+512*w) ≤ 500+512*w := by
  have table : ∀ i : Fin 9, shortcutStep^[i.val] 500 ≤ 500 ∧ rate 9 500 i.val ≤ 512 := by decide +kernel
  obtain ⟨l,r⟩:=table ⟨j,early⟩
  change shortcutStep^[j] (500+2^9*w) ≤ _
  rw [lift _ _ _ _ (by omega)]
  exact Nat.add_le_add l (Nat.mul_le_mul_right w r)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem upper_head (w j : ℕ) (early : j ≤ 9) (unit3 : (w+1)%3 ≠ 0) :
    500+512*w < shortcutStep^[j] (4499+512*(9*w)) ∧
      (shortcutStep^[j] (4499+512*(9*w))+1)%243 ≠ 0 := by
  have table : ∀ i : Fin 10, 500 < shortcutStep^[i.val] 4499 ∧ 512 ≤ 9*rate 9 4499 i.val := by decide +kernel
  have exclude : ∀ i : Fin 10, ∀ v : Fin 243, (v.val+1)%3 ≠ 0 →
      (shortcutStep^[i.val] 4499+(rate 9 4499 i.val*9)*v.val+1)%243 ≠ 0 := by decide +kernel
  obtain ⟨lo,up⟩:=table ⟨j,by omega⟩
  change _ < shortcutStep^[j] (4499+2^9*(9*w)) ∧ _
  rw [show (512:ℕ)=2^9 by decide,lift 9 4499 j (9*w) early]
  have form : rate 9 4499 j*(9*w)=(rate 9 4499 j*9)*w := (Nat.mul_assoc ..).symm
  rw [form]
  constructor
  · have pay:=Nat.mul_le_mul_right w up
    change 500+512*w < _
    nlinarith only [lo,pay]
  · rw [remainder]
    exact exclude ⟨j,by omega⟩ ⟨w%243,Nat.mod_lt _ (by decide)⟩ (by change (w%243+1)%3 ≠ 0;omega)

private theorem block (v j : ℕ) (pos : 0<v) (unit3 : 243 ∣ v) (limit : j ≤ 11) :
    2048*v-17 ≤ shortcutStep^[j] (2048*v-17) ∧ (shortcutStep^[j] (2048*v-17)+1)%243 ≠ 0 := by
  have table : ∀ i : Fin 12,
      2031 ≤ shortcutStep^[i.val] 2031 ∧ 2048 ≤ rate 11 2031 i.val ∧
      (shortcutStep^[i.val] 2031+rate 11 2031 i.val*242+1)%243 ≠ 0 := by decide +kernel
  obtain ⟨lo,up,mod⟩:=table ⟨j,by omega⟩
  have f : 2048*v-17=2031+2^11*(v-1) := by omega
  rw [f,lift _ _ _ _ limit]
  constructor
  · exact Nat.add_le_add lo (Nat.mul_le_mul_right (v-1) up)
  · rw [remainder,show (v-1)%243=242 by omega]
    exact mod

private theorem cycles (k u : ℕ) (pos : 17 ≤ u) (factor : 243 ∣ u) (j : ℕ) (limit : j ≤ 11*k) :
    let x:=2^(11*k)*u-17
    x ≤ shortcutStep^[j] x ∧ (shortcutStep^[j] x+1)%243 ≠ 0 := by
  dsimp only
  induction k generalizing u j with
  | zero =>
    have eq : j=0 := by omega
    simp only [eq,Nat.mul_zero,pow_zero,one_mul,iterate_zero_apply,le_refl,true_and]
    omega
  | succ k ih =>
    let v:=2^(11*k)*u
    have vp : 0<v := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have vd : 243 ∣ v := dvd_mul_of_dvd_right factor _
    have form : 2^(11*(k+1))*u=2048*v := by dsimp [v];rw [Nat.mul_succ,pow_add];ring
    rw [form]
    by_cases early : j ≤ 11
    · exact block v j vp vd early
    obtain ⟨z,eq⟩:=Nat.exists_eq_add_of_le (show 11 ≤ j by omega)
    have after:=ih (2187*u) (by omega) (dvd_mul_of_dvd_right factor _) z (by omega)
    have e : 2^(11*k)*(2187*u)=2187*v := by dsimp [v];ring
    rw [e] at after
    rw [show j=z+11 by omega,iterate_add_apply,eleven v vp]
    exact ⟨(by omega : 2048*v-17 ≤ 2187*v-17).trans after.1,after.2⟩

private theorem upper (t j : ℕ) (limit : j ≤ a t) :
    B t < shortcutStep^[j] (9*B t-1) ∧ (shortcutStep^[j] (9*B t-1)+1)%243 ≠ 0 := by
  let u:=2^(a t-9)
  have pos : 0<u := Nat.two_pow_pos _
  have one : (u-1+1)%3 ≠ 0 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]
    intro e
    have d:=Nat.dvd_of_mod_eq_zero e
    exact (by decide : ¬3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow d)
  have b : B t=500+512*(u-1) := by unfold B;rw [(halves t).2];change 512*u-12=500+512*(u-1);omega
  have hi : 9*B t-1=4499+512*(9*(u-1)) := by rw [b];omega
  have start (h : ℕ) (le : h ≤ 9) : B t < shortcutStep^[h] (9*B t-1) ∧
      (shortcutStep^[h] (9*B t-1)+1)%243 ≠ 0 := by
    rw [hi,b];exact upper_head _ _ le one
  by_cases early : j ≤ 9
  · exact start j early
  let k:=73+6*t
  have exp : a t=11*k+9 := by dsimp [a,k];omega
  obtain ⟨z,e⟩:=Nat.exists_eq_add_of_le (show 9 ≤ j by omega)
  have valid:=cycles k 729 (by decide) (by decide) z (by omega)
  have head:=hi9 t
  rw [show a t-9=11*k by omega] at head
  rw [←head] at valid
  rw [show j=z+9 by omega,iterate_add_apply]
  exact ⟨(start 9 le_rfl).1.trans_le valid.1,valid.2⟩

private theorem lower (t i : ℕ) (limit : i ≤ a t) :
    shortcutStep^[i] (B t) ≤ B t ∨ (shortcutStep^[i] (B t)+1)%243=0 := by
  let u:=2^(a t-9)
  have pos : 0<u := Nat.two_pow_pos _
  have b : B t=500+512*(u-1) := by unfold B;rw [(halves t).2];change 512*u-12=500+512*(u-1);omega
  by_cases early : i<9
  · left;rw [b];exact low_head (u-1) i early
  right
  have h9 : shortcutStep^[9] (B t)=243*u-1 := by
    rw [b,show (512:ℕ)=2^9 by decide,shortcutIterate_add_pow,
      show shortcutStep^[9] 500=242 by decide,show shortcutSlope 9 500=243 by decide];omega
  obtain ⟨z,e⟩:=Nat.exists_eq_add_of_le (show 9 ≤ i by omega)
  have le : z ≤ a t-9 := by omega
  let v:=243*2^(a t-9-z)
  have vp : 0<v := by dsimp [v];positivity
  have fact : 243*u=2^z*v := by
    have pw : (2:ℕ)^z*2^(a t-9-z)=2^(a t-9) := by rw [←pow_add,Nat.add_sub_of_le le]
    dsimp [u,v];rw [←pw];ring
  rw [show i=z+9 by omega,iterate_add_apply,h9,fact,run z v vp,
      Nat.sub_add_cancel (Nat.mul_pos (by positivity) vp)]
  apply Nat.mod_eq_zero_of_dvd
  exact dvd_mul_of_dvd_right (dvd_mul_right 243 _) _

/-- No pair of independent clocks in the full square, even at different
times, produces a common positive state on these two actual trajectories. -/
theorem rectangle (t i j : ℕ) (li : i ≤ a t) (lj : j ≤ a t) :
    shortcutStep^[i] (B t) ≠ shortcutStep^[j] (9*B t-1) := by
  obtain ⟨large,mod⟩:=upper t j lj
  rcases lower t i li with low|multiple
  · omega
  · intro same
    exact mod (same ▸ multiple)
#print axioms rectangle
end CollatzConjecture.CommonRankIndependentWall

namespace CollatzConjecture.MixedCentreExtraClocks
open Function CommonRankMixedCentre
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
open private loA hi9 blocks from Collatz.Community.Ledger.CommonRankMixedCentre

private theorem upper_bound (x r : ℕ) :
    2^r*(shortcutStep^[r] x+1) ≤ 3^r*(x+1) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have step : 2*(shortcutStep x+1) ≤ 3*(x+1) := by
      simp only [shortcutStep,Nat.even_iff];split <;> omega
    rw [iterate_succ_apply,pow_succ,pow_succ]
    calc
      _ = 2*(2^r*(shortcutStep^[r] (shortcutStep x)+1)) := by ring
      _ ≤ 2*(3^r*(shortcutStep x+1)) := Nat.mul_le_mul_left _ (ih _)
      _ = 3^r*(2*(shortcutStep x+1)) := by ring
      _ ≤ 3^r*(3*(x+1)) := Nat.mul_le_mul_left _ step
      _ = _ := by ring

theorem extra (t r : ℕ) (small : r+2 ≤ 4*(73+6*t)) :
    shortcutStep^[a t+r] (9*B t-1)+1 < shortcutStep^[a t+r] (B t) := by
  let k:=73+6*t
  have f : a t=11*k+9 := by dsimp [a,k];omega
  let U:=shortcutStep^[a t] (9*B t-1)
  let L:=shortcutStep^[a t] (B t)
  have hi : U=2187^k*729-17 := by
    change shortcutStep^[a t] (9*B t-1)=_
    calc
      _ = shortcutStep^[11*k+9] (9*B t-1) := congrArg (fun i : ℕ=>shortcutStep^[i] (9*B t-1)) f
      _ = _ := by rw [iterate_add_apply,hi9,show a t-9=11*k by omega,blocks _ _ (by decide)]
  have lo : L=3^(11*k+5)-1 := by
    dsimp only [L];rw [loA,show 11*k+5=(a t-5)+1 by omega,pow_succ]
  have hp : (2187:ℕ)^k*729=3^(7*k+6) := by rw [pow_add (3:ℕ) (7*k) 6,pow_mul (3:ℕ) 7 k];rfl
  have pu : 17 ≤ (2187:ℕ)^k*729 := by have :=Nat.pow_pos (by decide : 0<(2187:ℕ)) (n:=k);omega
  have inc : 3^r*(U+1) ≤ 3^(11*k+4) := by
    apply le_trans (Nat.mul_le_mul_left _ (show U+1 ≤ 3^(7*k+6) by rw [hi,←hp];omega))
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp only [k] at *; omega
  have room : 3^(11*k+4)<L := by
    have pos:=Nat.pow_pos (by decide : 0<(3:ℕ)) (n:=11*k+4)
    have endpow : (3:ℕ)^(11*k+5)=3^(11*k+4)*3 := pow_succ _ _
    rw [lo,endpow];omega
  have strict:=(upper_bound U r).trans_lt ((inc.trans_lt room).trans_le (minimum L r))
  rw [Nat.add_comm (a t) r,iterate_add_apply,iterate_add_apply]
  exact Nat.lt_of_mul_lt_mul_left strict

#print axioms extra
end CollatzConjecture.MixedCentreExtraClocks

import Collatz.Community.Ledger.SparseRow6138Meeting
import Collatz.Community.Ledger.OriginalSourceShareTransfer

namespace CollatzConjecture.SparseOriginalCountGrowth
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OriginalSourceShareTransfer (sites)
open SparseRow6138Meeting (row)

private theorem site_mono {Y Z : ℕ} (le : Y ≤ Z) : sites Y ⊆ sites Z := by
  classical
  intro b hb
  simp only [sites,Finset.mem_filter,Finset.mem_Icc] at hb ⊢
  exact ⟨⟨hb.1.1,hb.1.2.trans le⟩,hb.2⟩

/-- All 94k free cofactor bits fit the inclusive binary-length reserve on
this progression of tower heights. -/
private theorem reserve {k j : ℕ} (band : j < 2^(94*k)) :
    2^(Nat.size (329+243*j-1))*(2^((9+162*(k+1))+2)*(329+243*j)-1) ≤
      3^((9+162*(k+1))+2)*(329+243*j)-1 := by
  let w := 329+243*j
  let n := 9+162*(k+1)
  have wp : 0 < w := by dsimp [w];omega
  have dy : 0 < (2:ℕ)^(94*k) := by positivity
  have wle : w ≤ 2^(94*k+10) := by dsimp [w];rw [pow_add];norm_num;omega
  have sh : Nat.size (w-1) ≤ 94*k+10 := Nat.size_le.mpr (by omega)
  have num : 2^(94*k+10)*2^(n+2) ≤ 3^(n+2) := calc
    2^(94*k+10)*2^(n+2) = 2^183*(2^256)^k := by
      rw [←pow_add,←pow_mul,←pow_add]
      congr 1; dsimp [n]; omega
    _ ≤ 3^173*(3^162)^k := Nat.mul_le_mul (by decide +kernel)
      (Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)^256 ≤ 3^162) k)
    _ = 3^(n+2) := by rw [←pow_mul,←pow_add];congr 1;dsimp [n];omega
  have top := (Nat.mul_le_mul_right (2^(n+2)) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) sh)).trans num
  have wallet := Nat.mul_le_mul_right w top
  have pos : 0 < (2:ℕ)^(Nat.size (w-1)) := by positivity
  change 2^(Nat.size (w-1))*(2^(n+2)*w-1) ≤ 3^(n+2)*w-1
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [Nat.mul_assoc] at wallet
  omega

/-- This many distinct physical parents occur on original row 6138 by the
stated cutoff, using arbitrary cofactors on the specified ternary ray. -/
theorem dyadic_count (k : ℕ) : 2^(94*k) ≤ (sites (2^(197+256*k))).card := by
  classical
  let n := 9+162*(k+1)
  let a := 2^(162*(k+1))
  have ap : 0 < a := by dsimp [a]; positivity
  obtain ⟨t,base⟩ := (SparseRow6138Meeting.cofactor329_iff n).mpr ⟨k+1,rfl⟩
  let b (j : ℕ) := parent row (t+a*j)
  have factor : 2^(16+n)=33554432*a := by
    rw [show 16+n=25+162*(k+1) by dsimp [n];omega,pow_add]
    rfl
  have eqn (j : ℕ) : 27*b j+7282=2^(16+n)*(329+243*j) := by
    change 27*(408866698+301989888*(t+a*j))+7282=_
    change 27*(408866698+301989888*t)+7282=_ at base
    rw [factor] at base ⊢
    nlinarith only [base]
  have each (j : ℕ) (jl : j < 2^(94*k)) : b j∈sites (2^(197+256*k)) := by
    have live : S (b j) := SparseRow6138Meeting.sparse_of_reserve (by omega : 0 < 329+243*j)
      (eqn j) (reserve jl)
    have dy : 0 < (2:ℕ)^(94*k) := by positivity
    have wle : 329+243*j ≤ 2^(94*k+10) := by rw [pow_add];norm_num;omega
    have cap := Nat.mul_le_mul_left (2^(16+n)) wle
    rw [←pow_add,show 16+n+(94*k+10)=197+256*k by dsimp [n];omega] at cap
    have eq := eqn j
    have pos : 0 < b j := by change 0 < 408866698+301989888*(t+a*j);omega
    simp only [sites,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨⟨pos,by omega⟩,live⟩
  rw [←Finset.card_range (2^(94*k))]
  apply Finset.card_le_card_of_injOn b
  · intro j hj
    exact each j (Finset.mem_range.mp hj)
  · intro j _ l _ eq
    change 408866698+301989888*(t+a*j)=408866698+301989888*(t+a*l) at eq
    exact Nat.eq_of_mul_eq_mul_left ap (by omega)

/-- An original-set lower count valid between successive dyadic cutoffs. -/
theorem physical_lower (Y : ℕ) (large : 2^197 ≤ Y) :
    2^(94*((Y.log2-197)/256)) ≤ (sites Y).card := by
  have yp : 0 < Y := (by positivity : 0 < (2:ℕ)^197).trans_le large
  have l := (Nat.le_log2 yp.ne').mpr large
  have h : 197+256*((Y.log2-197)/256) ≤ Y.log2 := by omega
  exact (dyadic_count _).trans (Finset.card_le_card (site_mono ((Nat.le_log2 yp.ne').mp h)))

/-- Every prescribed multiple of the logarithmic exception count is paid at every
cutoff past this explicit threshold. -/
theorem log_bound (K Y : ℕ) (large : 2^(197+256*(K+1)) ≤ Y) :
    K*(Y.log2+25) ≤ (sites Y).card := by
  let k := (Y.log2-197)/256
  have yp : 0 < Y := (by positivity : 0 < (2:ℕ)^(197+256*(K+1))).trans_le large
  have lh := (Nat.le_log2 yp.ne').mpr large
  have good : K+1 ≤ k := by dsimp [k];omega
  have sb : K ≤ 2^k := by have := (show k < 2^k from Nat.lt_two_pow_self);omega
  have lg : Y.log2+25 ≤ 512*2^k := calc
    _ ≤ 512*(k+1) := by dsimp [k];omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ((show k < 2^k from Nat.lt_two_pow_self)))
  have input : K*(Y.log2+25) ≤ 2^(94*k) := calc
    _ ≤ 2^k*(512*2^k) := Nat.mul_le_mul sb lg
    _ = 2^(k+k+9) := by rw [pow_add,pow_add];norm_num;ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have lo : 2^197 ≤ Y := (Nat.le_log2 yp.ne').mp (by omega)
  exact input.trans (physical_lower Y lo)

theorem dominates_log (K : ℕ) : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
    K*(Y.log2+25) ≤ (sites Y).card :=
  ⟨2^(197+256*(K+1)),fun Y h => log_bound K Y h⟩

#print axioms dyadic_count
#print axioms dominates_log
end CollatzConjecture.SparseOriginalCountGrowth

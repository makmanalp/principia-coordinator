import Collatz.Community.Ledger.FullHorizonClassShare
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
import Collatz.Community.Ledger.TriplingMersenneSupport

namespace CollatzConjecture.SparseRowZeroReverseLift
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy
open private drops_false_iff_stays from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-- Remaining above a floor forces a slope bound even when the tail starts
up to K times higher than the floor. -/
theorem slope_of_floor {i X y K : ℕ} (large : 2^i ≤ X) (cap : y ≤ K*X)
    (floor : X ≤ shortcutStep^[i] y) : 2^i < (K+1)*shortcutSlope i y := by
  let d := 2^i
  let u := y/d+1
  have dp : 0 < d := by dsimp [d]; positivity
  have ny : y < d*u := by
    have := Nat.mod_add_div y d
    have := Nat.mod_lt y dp
    dsimp [u]; rw [Nat.mul_add,Nat.mul_one]; omega
  have room : d*u ≤ (K+1)*X := by
    have := Nat.mod_add_div y d
    change d ≤ X at large
    dsimp [u]; rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul]; omega
  have orbit := (shortcutIterate_lt_slope_mul_iff i y u).mpr ny
  have strict : d*X < ((K+1)*shortcutSlope i y)*X := calc
    d*X < d*(shortcutSlope i y*u) := Nat.mul_lt_mul_of_pos_left (floor.trans_lt orbit) dp
    _ = shortcutSlope i y*(d*u) := by ring
    _ ≤ shortcutSlope i y*((K+1)*X) := Nat.mul_le_mul_left _ room
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right strict

/-- A seed and a tail class have a simultaneous lift on the physical
0th paper ray, at a scale that recovers the sum of their lengths. -/
structure Lift (p h r y X w : ℕ) : Prop where
  shell_lo : 9*2^(p+h) ≤ w
  shell_hi : w < 18*2^(p+h)
  seed : w ≡ r [MOD 2^p]
  tail : shortcutStep^[p] w ≡ y [MOD 2^h]
  row : w ≡ 39 [MOD 576]
  parent_eq : 4*((w+1)/4) = w+1
  parent_le : (w+1)/4 ≤ 9*X
  live : drops w (Nat.size w) w=false
  sparse : S ((w+1)/4)

/-- The physical source determines the total length of the seed and its copied tail. -/
theorem Lift.shell {p h r y X w : ℕ} (lift : Lift p h r y X w) : (w/9).log2 = p+h := by
  have lo : 2^(p+h) ≤ w/9 := (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr (by
    simpa only [Nat.mul_comm (2^(p+h))] using lift.shell_lo)
  have hi : w/9 < 2^(p+h+1) := (Nat.div_lt_iff_lt_mul (by decide : 0 < 9)).mpr (by
    rw [pow_succ]; convert lift.shell_hi using 1; ring)
  have pp : 0 < (2:ℕ)^(p+h) := by positivity
  have nz : w/9≠0 := by omega
  have := (Nat.le_log2 nz).mpr lo
  have := (Nat.log2_lt nz).mpr hi
  omega

/-- One copied tail address determines a positive terminal below its joint period. -/
theorem terminal_unique {Q h a t t' : ℕ} (odd : Q.Coprime 2)
    (tpos : 0 < t) (tpos' : 0 < t') (small : t < Q*2^h) (small' : t' < Q*2^h)
    (ter : t ≡ a [MOD Q]) (ter' : t' ≡ a [MOD Q]) (bin : t-1 ≡ t'-1 [MOD 2^h]) : t=t' := by
  have b : t ≡ t' [MOD 2^h] := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ t by omega),Nat.sub_add_cancel (show 1 ≤ t' by omega)]
      using bin.add_right 1
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (odd.pow_right h)).mp ⟨ter.trans ter'.symm,b⟩
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small'] using both

private theorem simultaneous {p h r y : ℕ} (six : 6 ≤ p) (seed : r ≡ 39 [MOD 64]) :
    ∃ w, 9*2^(p+h) ≤ w ∧ w < 18*2^(p+h) ∧ w ≡ r [MOD 2^p] ∧
      shortcutStep^[p] w ≡ y [MOD 2^h] ∧ w ≡ 39 [MOD 576] := by
  have co : Nat.Coprime (2^p) 9 := (by decide : Nat.Coprime 2 9).pow_left p
  let a := Nat.chineseRemainder co r 39
  have ah : a.val < 9*2^p := by
    have hh := Nat.chineseRemainder_lt_mul co r 39 (by positivity) (by decide)
    simpa only [Nat.mul_comm (2^p)] using hh
  obtain ⟨u,lo,hi,hit⟩ := FullHorizonShare.lift_exists a.val p 9 h y (by decide)
  let w := a.val+2^p*(9*u)
  have lo' := Nat.mul_le_mul_left (9*2^p) lo
  have hi' := Nat.mul_le_mul_left (9*2^p) (show u+1 ≤ 2*2^h by omega)
  have s : w ≡ r [MOD 2^p] := by
    have hh : w ≡ a.val [MOD 2^p] := Nat.add_mul_mod_self_left _ _ _
    exact hh.trans a.prop.1
  have n9 : w ≡ 39 [MOD 9] := by
    have hh : w ≡ a.val [MOD 9] := by
      dsimp [w]; rw [show 2^p*(9*u)=(2^p*u)*9 by ring]
      exact Nat.add_mul_mod_self_right _ _ _
    exact hh.trans a.prop.2
  have n64 : w ≡ 39 [MOD 64] := (s.of_dvd (pow_dvd_pow 2 six)).trans seed
  refine ⟨w,?_,?_,s,hit,(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 9)).mp ⟨n64,n9⟩⟩
  · dsimp [w]; rw [pow_add]; nlinarith only [lo']
  · dsimp [w]; rw [pow_add]; nlinarith only [hi',ah]

/-- The reserve from the prefix persists at every copied tail clock. -/
private theorem tail_reserve {p h w r y X : ℕ} (cap : y ≤ 65536*X) (space : 2^h ≤ X)
    (xs : ∀ i ≤ h, X ≤ shortcutStep^[i] y) (seed : w ≡ r [MOD 2^p])
    (gain : 2^(p+24) ≤ shortcutSlope p r) (matchTail : shortcutStep^[p] w ≡ y [MOD 2^h]) :
    ∀ i ≤ h, 128*w ≤ shortcutStep^[i] (shortcutStep^[p] w) := by
  have g : 2^24*w ≤ shortcutStep^[p] w := FullHorizonShare.reserve_gain seed
    (by simpa only [←shortcutSlope_eq_three_pow] using gain)
  intro i ih
  let z := shortcutStep^[p] w
  have modZ : z ≡ y [MOD 2^i] := matchTail.of_dvd (pow_dvd_pow 2 ih)
  have ge : 2^i ≤ X := (Nat.pow_le_pow_right (by decide) ih).trans space
  have s := slope_of_floor ge cap (xs i ih)
  have a : 2^i ≤ 131072*shortcutSlope i y := by omega
  have right := shortcutSlope_mul_le_shortcutIterate i z
  rw [slope_eq_of_modEq modZ] at right
  have bound : 2^i*(128*w) ≤ 2^i*shortcutStep^[i] z := calc
    _ ≤ (131072*shortcutSlope i y)*(128*w) := Nat.mul_le_mul_right _ a
    _ = shortcutSlope i y*(16777216*w) := by ring
    _ ≤ shortcutSlope i y*z := Nat.mul_le_mul_left _ g
    _ ≤ _ := right
  exact Nat.le_of_mul_le_mul_left bound (by positivity)

private abbrev rowZero : RequestRay := ⟨615,576,154,144⟩

private theorem rowZero_mem : rowZero ∈ paperRequests := by
  apply List.mem_append_left
  decide +kernel

private theorem physical {w : ℕ} (low : 576 ≤ w) (row : w ≡ 39 [MOD 576])
    (live : drops w (Nat.size w) w=false) : 4*((w+1)/4)=w+1 ∧ S ((w+1)/4) := by
  have md : w%576=39 := row
  let k := w/576-1
  have valu : source rowZero k=w := by
    have := Nat.mod_add_div w 576
    change 615+576*k=w
    dsimp [k]; omega
  have par : parent rowZero k=(w+1)/4 := by
    change 615+576*k=w at valu
    change 154+144*k=(w+1)/4
    omega
  have proof : S (parent rowZero k) := sparse_of_request rowZero_mem (by decide)
    (by change (154+144*k)%144=10;omega) (by rw [valu];exact live)
  change 615+576*k=w at valu
  exact ⟨by omega,par ▸ proof⟩

/-- Reverse-copy a complete original surviving tail to a live physical
row-zero source for every noncontracting, sufficiently funded prefix seed. -/
theorem reverse_lift {p h r y X : ℕ} (six : 6 ≤ p) (rowSeed : r ≡ 39 [MOD 64])
    (pre : ∀ i ≤ p, 2^i ≤ shortcutSlope i r) (gain : 2^(p+24) ≤ shortcutSlope p r)
    (clock : Nat.size X=p+h) (endpt : shortcutStep^[p] X=y) (cap : y ≤ 65536*X)
    (old : drops X (Nat.size X) X=false) : ∃ w, Lift p h r y X w := by
  obtain ⟨w,lo,hi,seed,tail,row⟩ := simultaneous (h:=h) (y:=y) six rowSeed
  have hs : h < Nat.size X := by omega
  have space : 2^h ≤ X := Nat.lt_size.mp hs
  have positive : 0 < X := (by positivity : 0 < (2:ℕ)^h).trans_le space
  have oldStay := (drops_false_iff_stays _ _ _ positive).mp old
  have xs : ∀ j ≤ h, X ≤ shortcutStep^[j] y := by
    intro j jh
    rw [←endpt,←iterate_add_apply]
    exact oldStay _ (by omega)
  have copied := tail_reserve cap space xs seed gain tail
  have wp : 0 < w := (by positivity : 0 < 9*(2:ℕ)^(p+h)).trans_le lo
  have size : Nat.size w ≤ p+h+5 := Nat.size_le.mpr (by
    rw [pow_add (2:ℕ) (p+h) 5]
    norm_num
    omega)
  have live : drops w (Nat.size w) w=false := by
    apply (drops_false_iff_stays _ _ _ wp).mpr
    intro i ih
    by_cases ip : i ≤ p
    · exact prefix_no_drop (seed.of_dvd (pow_dvd_pow 2 ip)) (pre i ip)
    · by_cases it : i ≤ p+h
      · have e : i=(i-p)+p := by omega
        rw [e,iterate_add_apply]
        have := copied (i-p) (by omega)
        omega
      · let j:=i-(p+h)
        have jh : j ≤ 5 := by dsimp [j];omega
        have e : j+(h+p)=i := by dsimp [j];omega
        have bound : (2:ℕ)^j ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) jh
        have spare := copied h (by omega)
        rw [←iterate_add_apply] at spare
        have last := FullHorizonShare.halving j (shortcutStep^[h+p] w)
        rw [←iterate_add_apply,e] at last
        have mulbound := Nat.mul_le_mul_right (shortcutStep^[i] w) bound
        omega
  have div : 576 ≤ w := by
    have s : 64 ≤ (2:ℕ)^(p+h) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 6 ≤ p+h)
    omega
  have phys := physical div row live
  have wid : 2^(p+h) ≤ 2*X := by
    obtain ⟨j,pj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p+h≠0)
    have jx : j < Nat.size X := by omega
    rw [pj,pow_succ]
    have := Nat.lt_size.mp jx
    omega
  exact ⟨w,lo,hi,seed,tail,row,phys.1,by omega,live,phys.2⟩

#print axioms reverse_lift
#print axioms terminal_unique
end CollatzConjecture.SparseRowZeroReverseLift

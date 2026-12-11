import Collatz.Community.Ledger.HeightThreeNormalForm
import Collatz.Community.Ledger.MixedBundleHeight
import Collatz.Community.Ledger.ThreeLow224FirstLower

/-!
# Both actual receipts on the nested CRT progression at every mixed grade

Formalizes findings note n-ee728bec14 (@rajagopalnagarajan). For the grade
`k = 73+6t` put `a = 11k+9`, `L = (k+9)/10+104`, `M = L+7k+101`, `F = 2^L`,
`G = 2^M`, `A = 3^(7k+7)`, `S = 3^(11k+5)`. For `r` with `A*r ≡ 49 mod F`,
`x₀ = T^[L](S*r-1)` and `d = S*shortcutSlope L (S*r-1)`, a residue `z₀ < 9G`
with `G ∣ x₀+d*z₀` and `r+F*z₀ ≡ 1 mod 9` exists, and for every
`v = r+F*(z₀+9G*i)`, `i ≥ 1`, the parent `B = 2^a*v-12` lies on the literal
row `B%576=244`, has a positive lower endpoint at clock `a+L+M` and a positive
upper endpoint `(A*v-49)/F` at clock `a+L`, both strictly inside the actual
budget `W B = 81000*B`, both clocks `≤ B.log2`; hence
`SeparateWalletCriterion.passes B = true` and `pay_pass` applies.
-/

namespace CollatzConjecture.NestedCRTBothReceipts
open Function TriplingNineStackedThree EvenCoverActualParent

def Lg (t : ℕ) := (MixedBundleHeight.grade t+9)/10+104
def Mg (t : ℕ) := Lg t+7*MixedBundleHeight.grade t+101
def Fg (t : ℕ) := 2^(Lg t)
def Gg (t : ℕ) := 2^(Mg t)
def Ag (t : ℕ) := 3^(7*MixedBundleHeight.grade t+7)
def Sg (t : ℕ) := 3^(11*MixedBundleHeight.grade t+5)
def x0 (t r : ℕ) := shortcutStep^[Lg t] (Sg t*r-1)
def dS (t r : ℕ) := Sg t*shortcutSlope (Lg t) (Sg t*r-1)
def Bt (t v : ℕ) := MixedBundleTrajectory.B (MixedBundleHeight.grade t) v
def ac (t : ℕ) := MixedBundleTrajectory.a (MixedBundleHeight.grade t)

theorem step_le (n : ℕ) : shortcutStep n ≤ 2*n := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · rw [Row224LowerOrbit.step_even' n h];omega
  · rw [Row224LowerOrbit.step_odd' n h];omega

theorem iter_le : ∀ j n : ℕ, shortcutStep^[j] n ≤ 2^j*n
  | 0, n => by simp
  | j+1, n => by
    rw [iterate_succ_apply]
    calc shortcutStep^[j] (shortcutStep n) ≤ 2^j*shortcutStep n := iter_le j _
      _ ≤ 2^j*(2*n) := Nat.mul_le_mul_left _ (step_le n)
      _ = 2^(j+1)*n := by rw [pow_succ];ring

theorem slope_odd : ∀ k n : ℕ, shortcutSlope k n % 2 = 1
  | 0, _ => rfl
  | k+1, n => by
    show ((if Even n then 1 else 3)*shortcutSlope k (shortcutStep n)) % 2 = 1
    have h:=slope_odd k (shortcutStep n)
    split_ifs <;> omega

/-- Linear congruences with a unit coefficient are solvable below the modulus. -/
theorem solve (x c n : ℕ) (hn : 0 < n) (h : Nat.Coprime c n) : ∃ z < n, (x+c*z) % n = 0 := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let u:=ZMod.unitOfCoprime c h
  refine ⟨((-(x:ZMod n))*((u⁻¹ : (ZMod n)ˣ) : ZMod n)).val,ZMod.val_lt _,?_⟩
  apply Nat.mod_eq_zero_of_dvd
  rw [←CharP.cast_eq_zero_iff (ZMod n) n,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  have hu : ((u : (ZMod n)ˣ) : ZMod n)=c := ZMod.coe_unitOfCoprime c h
  rw [←hu,mul_left_comm,Units.mul_inv];ring

theorem L_ge (t : ℕ) : 104 ≤ Lg t := by unfold Lg;omega

theorem F_big (t : ℕ) : 2^104 ≤ Fg t := Nat.pow_le_pow_right (by decide) (L_ge t)

theorem exists_r (t : ℕ) : ∃ r, 0 < r ∧ r < Fg t ∧ Ag t*r % Fg t=49 % Fg t := by
  have Fp : 0 < Fg t := Nat.two_pow_pos _
  have cop : Nat.Coprime (Ag t) (Fg t) := Nat.Coprime.pow _ _ (by decide)
  obtain ⟨r,lt,hz⟩:=solve (49*(Fg t-1)) (Ag t) (Fg t) Fp cop
  have e : Ag t*r+Fg t*49=(49*(Fg t-1)+Ag t*r)+49 := by omega
  have hA : Ag t*r % Fg t=49 % Fg t := by
    rw [←Nat.add_mul_mod_self_left (Ag t*r) (Fg t) 49,e,Nat.add_mod,hz,Nat.zero_add,Nat.mod_mod]
  refine ⟨r,?_,lt,hA⟩
  rcases Nat.eq_zero_or_pos r with h0|h0
  · have big:=F_big t
    have s : (49:ℕ) < 2^104 := by norm_num
    rw [h0,Nat.mul_zero,Nat.zero_mod,Nat.mod_eq_of_lt (show 49 < Fg t by omega)] at hA
    omega
  · exact h0

theorem d_odd (t r : ℕ) : dS t r % 2=1 := by
  have h1:=slope_odd (Lg t) (Sg t*r-1)
  have h2 : Sg t % 2=1 := by
    unfold Sg;rw [Nat.pow_mod];norm_num
  unfold dS;rw [Nat.mul_mod,h1,h2]

theorem exists_z (t r : ℕ) : ∃ z0 < 9*Gg t,
    (x0 t r+dS t r*z0) % Gg t=0 ∧ (r+Fg t*z0) % 9=1 := by
  have Gp : 0 < Gg t := Nat.two_pow_pos _
  have copG : Nat.Coprime (dS t r) (Gg t) := by
    have c2 : Nat.Coprime 2 (dS t r) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by have:=d_odd t r;omega)
    exact (Nat.Coprime.pow_left (Mg t) c2).symm
  obtain ⟨z1,lt1,h1⟩:=solve (x0 t r) (dS t r) (Gg t) Gp copG
  have cop9 : Nat.Coprime (Fg t*Gg t) 9 :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.pow_left (Lg t) (by decide : Nat.Coprime 2 9),
      Nat.Coprime.pow_left (Mg t) (by decide : Nat.Coprime 2 9)⟩
  obtain ⟨j,lt2,h2⟩:=solve (r+Fg t*z1+8) (Fg t*Gg t) 9 (by decide) cop9
  refine ⟨z1+Gg t*j,?_,?_,?_⟩
  · have:=Nat.mul_le_mul_left (Gg t) (show j ≤ 8 by omega)
    omega
  · rw [show x0 t r+dS t r*(z1+Gg t*j)=(x0 t r+dS t r*z1)+Gg t*(dS t r*j) by ring,
      Nat.add_mul_mod_self_left,h1]
  · rw [show r+Fg t*z1+8+Fg t*Gg t*j=(r+Fg t*(z1+Gg t*j))+8 by ring] at h2
    omega

theorem cost_lo : cost < 81000*2^101 := by decide +kernel
theorem cost_hi : cost*2187 < 81000*2^112 := by decide +kernel

theorem pow_S (k : ℕ) : 3^(11*k+5) ≤ 2^(18*k+8) := by
  rw [pow_add,pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) k) (by norm_num)

theorem pow_A (k c : ℕ) (h : k ≤ 10*c) : 2187^k ≤ 2^(c+11*k) := by
  have e : 2187^k*2048^(10*c-k) ≤ 2^(c+11*k)*2048^(10*c-k) :=
    calc 2187^k*2048^(10*c-k) ≤ 2187^k*2187^(10*c-k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = (2187^10)^c := by rw [←pow_add,Nat.add_sub_of_le h,pow_mul]
      _ ≤ (2^111)^c := Nat.pow_le_pow_left (by norm_num) c
      _ = 2^(c+11*k)*2048^(10*c-k) := by
          rw [show (2048:ℕ)=2^11 by norm_num,←pow_mul,←pow_mul,←pow_add]
          congr 1;omega
  exact Nat.le_of_mul_le_mul_right e (by positivity)

theorem two_step (U Y : ℕ) (key : 3*U+2=4*Y) : shortcutStep^[2] U=Y := by
  have h1 : U % 2=0 := by omega
  have h2 : (U/2) % 2=1 := by omega
  show shortcutStep (shortcutStep U)=Y
  rw [Row224LowerOrbit.step_even' U h1,Row224LowerOrbit.step_odd' (U/2) h2]
  omega

/-- The parent dominates half its leading power. -/
theorem half_le (t v : ℕ) (pv : 0 < v) :
    2^(11*MixedBundleHeight.grade t+8)*v ≤ Bt t v := by
  have e : 2^(MixedBundleTrajectory.a (MixedBundleHeight.grade t))*v
      =2*(2^(11*MixedBundleHeight.grade t+8)*v) := by
    unfold MixedBundleTrajectory.a
    rw [show 11*MixedBundleHeight.grade t+9=(11*MixedBundleHeight.grade t+8)+1 by omega,pow_succ];ring
  have p : 2^8 ≤ 2^(11*MixedBundleHeight.grade t+8)*v :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ pv)
  have s : (12:ℕ) ≤ 2^8 := by norm_num
  unfold Bt MixedBundleTrajectory.B;omega

/-- Both receipts for any CRT data `r, z` with `z ≥ 9G`. -/
theorem receipts (t r z : ℕ) (rpos : 0 < r) (hA : Ag t*r % Fg t=49 % Fg t)
    (hG : (x0 t r+dS t r*z) % Gg t=0) (h9 : (r+Fg t*z) % 9=1) (big : 9*Gg t ≤ z) :
    Bt t (r+Fg t*z) % 576=244 ∧
    ac t+Lg t+Mg t ≤ (Bt t (r+Fg t*z)).log2 ∧
    (0 < shortcutStep^[ac t+Lg t+Mg t] (Bt t (r+Fg t*z)) ∧
      cost*shortcutStep^[ac t+Lg t+Mg t] (Bt t (r+Fg t*z)) < W (Bt t (r+Fg t*z)) ∧
      Gg t*shortcutStep^[ac t+Lg t+Mg t] (Bt t (r+Fg t*z))=x0 t r+dS t r*z) ∧
    (0 < shortcutStep^[ac t+Lg t] (9*Bt t (r+Fg t*z)-1) ∧
      cost*shortcutStep^[ac t+Lg t] (9*Bt t (r+Fg t*z)-1) < W (Bt t (r+Fg t*z)) ∧
      Fg t*shortcutStep^[ac t+Lg t] (9*Bt t (r+Fg t*z)-1)=Ag t*(r+Fg t*z)-49) ∧
    SeparateWalletCriterion.passes (Bt t (r+Fg t*z))=true := by
  set k:=MixedBundleHeight.grade t with hk
  set v:=r+Fg t*z with hv
  set b:=Bt t v with hb
  have Fp : 0 < Fg t := Nat.two_pow_pos _
  have Gp : 0 < Gg t := Nat.two_pow_pos _
  have zp : 0 < z := by omega
  have Fz : Fg t*(9*Gg t) ≤ Fg t*z := Nat.mul_le_mul_left _ big
  have pv : 0 < v := by omega
  -- the literal row and the actual price
  have row : b % 576=244 := by
    have h:=MixedBundleHeight.row t (v/9)
    unfold MixedBundleHeight.parent at h
    rw [show 1+9*(v/9)=v by omega] at h
    exact h
  have price : W b=81000*b := by
    have h:=HeightThreeNormalForm.price (b/576)
    rw [show HeightThreeNormalForm.source (b/576)=b by unfold HeightThreeNormalForm.source;omega] at h
    exact h
  have half:=half_le t v pv
  -- clocks
  have clock : 2^(ac t+Lg t+Mg t) ≤ b := by
    have e : 2^(ac t)*(Fg t*(9*Gg t))=9*2^(ac t+Lg t+Mg t) := by
      unfold Fg Gg;ring
    have m:=Nat.mul_le_mul_left (2^(ac t)) Fz
    have m2:=Nat.mul_le_mul_left (2^(ac t)) (show Fg t*z ≤ v by omega)
    have one : 2 ≤ 2^(ac t+Lg t+Mg t) :=
      calc (2:ℕ)=2^1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have:=L_ge t;omega)
    have hbv : b=2^(ac t)*v-12 := rfl
    omega
  have bne : b ≠ 0 := by have:=Nat.one_le_two_pow (n:=ac t+Lg t+Mg t);omega
  have hlog : ac t+Lg t+Mg t ≤ b.log2 := (Nat.le_log2 bne).mpr clock
  obtain ⟨endLo,endHi⟩:=MixedBundleTrajectory.endpoints k v pv
  change shortcutStep^[ac t] b=Sg t*v-1 at endLo
  change shortcutStep^[ac t] (9*b-1)=3^(7*k+6)*v-17 at endHi
  -- lower arm
  have Sp : 0 < Sg t := by unfold Sg;positivity
  have Srp : 1 ≤ Sg t*r := Nat.mul_pos Sp rpos
  have hsplit : Sg t*v-1=(Sg t*r-1)+2^(Lg t)*(Sg t*z) := by
    have e : Sg t*v=Sg t*r+2^(Lg t)*(Sg t*z) := by rw [hv];unfold Fg;ring
    omega
  have hTL : shortcutStep^[Lg t] (Sg t*v-1)=x0 t r+dS t r*z := by
    rw [hsplit,shortcutIterate_add_pow];unfold x0 dS;ring
  obtain ⟨q,hq⟩:=Nat.dvd_of_mod_eq_zero hG
  have lowEq : shortcutStep^[ac t+Lg t+Mg t] b=q := by
    rw [show ac t+Lg t+Mg t=Mg t+(Lg t+ac t) by omega,iterate_add_apply,iterate_add_apply,
      endLo,hTL,hq]
    exact Row224LowerOrbit.halve_run _ q
  have dp : 0 < dS t r := by have:=d_odd t r;omega
  have qpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h|h
    · rw [h,Nat.mul_zero] at hq;have:=Nat.mul_pos dp zp;omega
    · exact h
  have lowBound : Gg t*q ≤ 2^(Lg t)*(2^(18*k+8)*v) := by
    rw [←hq,←hTL]
    refine (iter_le _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (pow_S k))
  have lowCost : cost*q < W b := by
    have c : Gg t*(cost*q) < Gg t*(81000*b) :=
      calc Gg t*(cost*q)=cost*(Gg t*q) := by ring
        _ ≤ cost*(2^(Lg t)*(2^(18*k+8)*v)) := Nat.mul_le_mul_left _ lowBound
        _ < 81000*2^101*(2^(Lg t)*(2^(18*k+8)*v)) :=
            Nat.mul_lt_mul_of_pos_right cost_lo
              (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) pv))
        _ = Gg t*(81000*(2^(11*k+8)*v)) := by unfold Gg Mg;rw [←hk];ring
        _ ≤ Gg t*(81000*b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ half)
    rw [price];exact Nat.lt_of_mul_lt_mul_left c
  -- upper arm
  have hAv : Ag t*v % Fg t=49 % Fg t := by
    rw [hv,show Ag t*(r+Fg t*z)=Ag t*r+Fg t*(Ag t*z) by ring,Nat.add_mul_mod_self_left,hA]
  set w:=3^(7*k+6)*v with hw
  have hAw : Ag t*v=3*w := by
    rw [hw];unfold Ag;rw [←hk,show 7*k+7=(7*k+6)+1 by omega,pow_succ];ring
  have w729 : 729 ≤ w := by
    have h1 : (3:ℕ)^6 ≤ 3^(7*k+6) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 3^(7*k+6) ≤ w := Nat.le_mul_of_pos_right _ pv
    have h3 : (3:ℕ)^6=729 := by norm_num
    omega
  obtain ⟨y,hy⟩:=Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hAv)
  obtain ⟨L',hL'⟩:=Nat.exists_eq_add_of_le (show 2 ≤ Lg t by have:=L_ge t;omega)
  have F4 : Fg t*y=4*(2^L'*y) := by unfold Fg;rw [hL',pow_add];ring
  have key : 3*(w-17)+2=4*(2^L'*y) := by omega
  have two : shortcutStep^[2] (w-17)=2^L'*y := two_step _ _ key
  have hiEq : shortcutStep^[ac t+Lg t] (9*b-1)=y := by
    rw [show ac t+Lg t=L'+(2+ac t) by omega,iterate_add_apply,iterate_add_apply,endHi,two]
    exact Row224LowerOrbit.halve_run _ y
  have ypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h|h
    · rw [h,Nat.mul_zero] at hy;omega
    · exact h
  have hiCost : cost*y < W b := by
    have hkc : k ≤ 10*((k+9)/10) := by omega
    have Ae : Ag t=2187*2187^k := by
      unfold Ag;rw [←hk,pow_add,pow_mul,show (3:ℕ)^7=2187 by norm_num];ring
    have c : Fg t*(cost*y) < Fg t*(81000*b) :=
      calc Fg t*(cost*y)=cost*(Fg t*y) := by ring
        _ ≤ cost*(Ag t*v) := Nat.mul_le_mul_left _ (by omega)
        _ = (cost*2187)*(2187^k*v) := by rw [Ae];ring
        _ < 81000*2^112*(2187^k*v) := Nat.mul_lt_mul_of_pos_right cost_hi (Nat.mul_pos (by positivity) pv)
        _ ≤ 81000*2^112*(2^((k+9)/10+11*k)*v) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pow_A k _ hkc))
        _ = Fg t*(81000*(2^(11*k+8)*v)) := by
            unfold Fg Lg;rw [←hk];ring
        _ ≤ Fg t*(81000*b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ half)
    rw [price];exact Nat.lt_of_mul_lt_mul_left c
  have hFy : Fg t*y=Ag t*v-49 := hy.symm
  -- both arms, hence the pass
  have armLo : SeparateWalletCriterion.arm b b=true :=
    (SeparateWalletCriterion.arm_iff _ _).mpr
      ⟨ac t+Lg t+Mg t,le_max_of_le_right hlog,by rw [lowEq];exact qpos,by rw [lowEq];exact lowCost.le⟩
  have armHi : SeparateWalletCriterion.arm b (9*b-1)=true :=
    (SeparateWalletCriterion.arm_iff _ _).mpr
      ⟨ac t+Lg t,le_max_of_le_right (by omega),by rw [hiEq];exact ypos,by rw [hiEq];exact hiCost.le⟩
  have pass : SeparateWalletCriterion.passes b=true := by
    unfold SeparateWalletCriterion.passes
    exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨armLo,armHi⟩))
  refine ⟨row,hlog,⟨by rw [lowEq];exact qpos,by rw [lowEq];exact lowCost,by rw [lowEq,hq]⟩,
    ⟨by rw [hiEq];exact ypos,by rw [hiEq];exact hiCost,by rw [hiEq,hFy]⟩,pass⟩

/-- The nested CRT progression at every grade: existence of `r` and `z₀`, and
both receipts plus the pass for every member `i ≥ 1`. -/
theorem both_receipts (t : ℕ) : ∃ r z0, 0 < r ∧ r < Fg t ∧ Ag t*r % Fg t=49 % Fg t ∧
    z0 < 9*Gg t ∧ (x0 t r+dS t r*z0) % Gg t=0 ∧ (r+Fg t*z0) % 9=1 ∧
    ∀ i, 1 ≤ i →
      Bt t (r+Fg t*(z0+9*Gg t*i)) % 576=244 ∧
      ac t+Lg t+Mg t ≤ (Bt t (r+Fg t*(z0+9*Gg t*i))).log2 ∧
      (0 < shortcutStep^[ac t+Lg t+Mg t] (Bt t (r+Fg t*(z0+9*Gg t*i))) ∧
        cost*shortcutStep^[ac t+Lg t+Mg t] (Bt t (r+Fg t*(z0+9*Gg t*i)))
          < W (Bt t (r+Fg t*(z0+9*Gg t*i)))) ∧
      (0 < shortcutStep^[ac t+Lg t] (9*Bt t (r+Fg t*(z0+9*Gg t*i))-1) ∧
        cost*shortcutStep^[ac t+Lg t] (9*Bt t (r+Fg t*(z0+9*Gg t*i))-1)
          < W (Bt t (r+Fg t*(z0+9*Gg t*i))) ∧
        Fg t*shortcutStep^[ac t+Lg t] (9*Bt t (r+Fg t*(z0+9*Gg t*i))-1)
          =Ag t*(r+Fg t*(z0+9*Gg t*i))-49) ∧
      SeparateWalletCriterion.passes (Bt t (r+Fg t*(z0+9*Gg t*i)))=true := by
  obtain ⟨r,rpos,rlt,hA⟩:=exists_r t
  obtain ⟨z0,zlt,hG,h9⟩:=exists_z t r
  refine ⟨r,z0,rpos,rlt,hA,zlt,hG,h9,fun i hi => ?_⟩
  have hG' : (x0 t r+dS t r*(z0+9*Gg t*i)) % Gg t=0 := by
    rw [show x0 t r+dS t r*(z0+9*Gg t*i)=(x0 t r+dS t r*z0)+Gg t*(9*dS t r*i) by ring,
      Nat.add_mul_mod_self_left,hG]
  have h9' : (r+Fg t*(z0+9*Gg t*i)) % 9=1 := by
    rw [show r+Fg t*(z0+9*Gg t*i)=(r+Fg t*z0)+9*(Fg t*Gg t*i) by ring,
      Nat.add_mul_mod_self_left,h9]
  have big : 9*Gg t ≤ z0+9*Gg t*i := by
    have:=Nat.mul_le_mul_left (9*Gg t) hi
    omega
  obtain ⟨a1,a2,⟨a3,a4,_⟩,a6,a7⟩:=receipts t r (z0+9*Gg t*i) rpos hA hG' h9' big
  exact ⟨a1,a2,⟨a3,a4⟩,a6,a7⟩

/-- The comparison on every member of the progression, through `pay_pass`. -/
theorem compare {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    ∃ r z0, 0 < r ∧ r < Fg t ∧ Ag t*r % Fg t=49 % Fg t ∧ z0 < 9*Gg t ∧
      ∀ i, 1 ≤ i →
        TriplingAgreementBelowWith W P (Bt t (r+Fg t*(z0+9*Gg t*i))) →
        (P (Bt t (r+Fg t*(z0+9*Gg t*i))) ↔ P (9*Bt t (r+Fg t*(z0+9*Gg t*i))-1)) := by
  obtain ⟨r,z0,rpos,rlt,hA,zlt,_,_,all⟩:=both_receipts t
  refine ⟨r,z0,rpos,rlt,hA,zlt,fun i hi below => ?_⟩
  obtain ⟨row,_,_,_,pass⟩:=all i hi
  exact SeparateWalletCriterion.pay_pass inv (Or.inl (by omega)) below pass

#print axioms receipts
#print axioms both_receipts
#print axioms compare
end CollatzConjecture.NestedCRTBothReceipts

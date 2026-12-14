import Collatz.Community.Ledger.Thin43Transport

set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

/-!
# Depth-uniform Shield chart near b = 82

One carry pencil for every depth `k ≥ 7` of the height-one Shield on `parent (2^k*_)`.
With `step = 36864 = 288*2^7` and `B t = 82 + 36864*t = Row314CommonRank.parent (2^7*t)`,
exactly 23 (caller, gate) pairs of `Row314CarrySix.Book` meet `82 mod 36864`: 7 `through` pairs
(present at every depth) and 16 `wide` pairs, each sitting at one exact depth `kappa`
(12, 10, 9, 8 or 7). Hence at depth 11 and every depth `≥ 13` a Shield point comes from a
`through` pair only (`shield_at_depth`).

Same proof shape as `Row314Depth14Shield.carry_pencil` and `PowerDepth12Origins.carry_pencil`.
Lists from Dingus60's generator (note n-f0648f066c, work/depth-law); file by Pandoro78.
-/

namespace CollatzConjecture.Row314DepthUniformShield

open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314ConditionalInterior (Transition)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314CommonRank (parent)

abbrev step : ℕ := 36864
abbrev B (t : ℕ) := 82+36864*t

theorem B_eq_parent (t : ℕ) : B t = parent (2^7*t) := by
  show 82+36864*t = 82+288*(2^7*t)
  ring

/-- A pair (caller `f0 + f1*u`, gate `g0 + g1*u`) present at every depth. -/
structure Through where
  f0 : ℕ
  f1 : ℕ
  g0 : ℕ
  g1 : ℕ
  deriving DecidableEq

/-- A pair present at exactly one depth `kappa` of `2^7*t`. -/
structure Wide where
  f0 : ℕ
  f1 : ℕ
  g0 : ℕ
  g1 : ℕ
  kappa : ℕ
  deriving DecidableEq

def through : List Through := [
  ⟨1526194,1119744,405541387090,297538935552⟩,
  ⟨5682610,3359232,18641790802,11019960576⟩,
  ⟨31114162,30233088,11341110610,11019960576⟩,
  ⟨2056114,1119744,15176431954,8264970432⟩,
  ⟨113164210,90699264,41248353106,33059881728⟩,
  ⟨143397298,90699264,52268313682,33059881728⟩,
  ⟨180348850,90699264,65737154386,33059881728⟩]

def wide : List Wide := [
  ⟨138918322,90699264,2023144685650,1320903770112,12⟩,
  ⟨93008818,90699264,1354539073618,1320903770112,12⟩,
  ⟨12336562,10077696,59888074834,48922361856,10⟩,
  ⟨737050546,272097792,13088342098,4831838208,9⟩,
  ⟨6383026,3359232,123946057810,65229815808,9⟩,
  ⟨143397298,90699264,151068754,95551488,8⟩,
  ⟨150115762,90699264,158146642,95551488,8⟩,
  ⟨180348850,90699264,189997138,95551488,8⟩,
  ⟨112431538,90699264,727734657106,587068342272,8⟩,
  ⟨113164210,90699264,119218258,95551488,8⟩,
  ⟨12534706,10077696,121699934290,97844723712,8⟩,
  ⟨40661938,30233088,148045602898,110075314176,8⟩,
  ⟨3576754,3359232,34726846546,32614907904,8⟩,
  ⟨108685234,90699264,723750994,603979776,7⟩,
  ⟨676584370,272097792,81098551378,32614907904,7⟩,
  ⟨585885106,272097792,23408971858,10871635968,7⟩]

private def throughMatches (p : Through) (f g : Form) : Prop :=
  f.constant=p.f0 ∧ f.slope=p.f1 ∧ g.constant=p.g0 ∧ g.slope=p.g1

private instance (p : Through) (f g : Form) : Decidable (throughMatches p f g) := by
  unfold throughMatches
  infer_instance

private def wideMatches (p : Wide) (f g : Form) : Prop :=
  f.constant=p.f0 ∧ f.slope=p.f1 ∧ g.constant=p.g0 ∧ g.slope=p.g1

private instance (p : Wide) (f g : Form) : Decidable (wideMatches p f g) := by
  unfold wideMatches
  infer_instance

private def carryClass (f : Form) (g : Gate) : Prop :=
  Avoids g.form.constant g.form.slope step 82 ∨
    through.any (fun p => decide (throughMatches p f g.form))=true ∨
    wide.any (fun p => decide (wideMatches p f g.form))=true

private instance (f : Form) (g : Gate) : Decidable (carryClass f g) := by
  unfold carryClass; infer_instance

private theorem carry_checked {f : Form} {gs : List Gate} (book : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (carryClass f g))=true := by cases book <;> decide +kernel

private def wideValid (p : Wide) : Prop :=
  82 ≤ p.g0 ∧ (p.g0-82)%step=0 ∧ p.g1%step=0 ∧
  (128*((p.g0-82)/step))%2^(p.kappa+1)=2^p.kappa ∧ (128*(p.g1/step))%2^(p.kappa+1)=0

private instance (p : Wide) : Decidable (wideValid p) := by unfold wideValid; infer_instance

private theorem all_wide_valid : wide.all (fun p => decide (wideValid p))=true := by decide +kernel

theorem carry_pencil {b t : ℕ} (edge : Row314CarrySix.Edge b (B t)) :
    (∃ p∈through, ∃ u, b=p.f0+p.f1*u ∧ B t=p.g0+p.g1*u) ∨
    (∃ p∈wide, ∃ u, b=p.f0+p.f1*u ∧ B t=p.g0+p.g1*u ∧ (2^7*t)%2^(p.kappa+1)=2^p.kappa) := by
  obtain ⟨f,gs,book,g,mem,u,rfl,endpoint⟩ := edge
  have on : value g.form u % step=82 := by
    rw [←endpoint]
    exact Nat.add_mul_mod_self_left _ _ _
  rcases of_decide_eq_true (List.all_eq_true.mp (carry_checked book) g mem) with avoid|found|found
  · exact (avoids_at avoid u on).elim
  · obtain ⟨p,has,good⟩ := List.any_eq_true.mp found
    obtain ⟨fb,fd,gb,gd⟩ : throughMatches p f g.form := of_decide_eq_true good
    refine Or.inl ⟨p,has,u,?_,?_⟩
    · unfold value
      rw [fb,fd]
    · refine endpoint.trans ?_
      unfold value
      rw [gb,gd]
  · obtain ⟨p,has,good⟩ := List.any_eq_true.mp found
    obtain ⟨fb,fd,gb,gd⟩ : wideMatches p f g.form := of_decide_eq_true good
    obtain ⟨le,h0,h1,d0,d1⟩ : wideValid p :=
      of_decide_eq_true (List.all_eq_true.mp all_wide_valid p has)
    have e0 : p.g0=82+step*((p.g0-82)/step) := by
      have := Nat.div_add_mod (p.g0-82) step
      rw [h0] at this
      omega
    have e1 : p.g1=step*(p.g1/step) := by
      have := Nat.div_add_mod p.g1 step
      rw [h1] at this
      omega
    generalize (p.g0-82)/step = q0 at e0 d0
    generalize p.g1/step = q1 at e1 d1
    have eG : B t=p.g0+p.g1*u := by
      refine endpoint.trans ?_
      unfold value
      rw [gb,gd]
    have tEq : t=q0+q1*u := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<step)
      have grouped : 82+step*t=82+step*(q0+q1*u) := by
        refine eG.trans ?_
        rw [e0,e1]
        ring
      exact Nat.add_left_cancel grouped
    refine Or.inr ⟨p,has,u,?_,eG,?_⟩
    · unfold value
      rw [fb,fd]
    · rw [tEq, show 2^7*(q0+q1*u)=128*q0+(128*q1)*u by ring, Nat.add_mod,
        Nat.mul_mod (128*q1) u, d1, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, d0]

private theorem interior_checked {f : Form} {rs : List Row314FootInterior.Receipt}
    (hit : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => decide (Avoids r.gate.form.constant r.gate.form.slope step 82))=true := by
  cases hit <;> decide +kernel

theorem no_interior {b t : ℕ} : ¬Transition b (B t) := by
  rintro ⟨_,f,rs,reg,r,mem,u,_,endpoint⟩
  have avoid := of_decide_eq_true (List.all_eq_true.mp (interior_checked reg) r mem)
  apply avoids_at avoid u
  change value r.gate.form u % step=82
  rw [←endpoint]
  exact Nat.add_mul_mod_self_left _ _ _

theorem no_direct {t : ℕ} : ¬Row314RepriceLower.DirectImages (B t) := by
  have away {c : ℕ} (res : c%step=82) (hit : Row314RepriceLower.DirectImages c) : False := by
    cases hit <;> exact avoids_at (by decide +kernel) _ res
  exact away (Nat.add_mul_mod_self_left _ _ _)

theorem shield_chart {t : ℕ} (hit : Shield (B t)) :
    ∃ b, CheapSix b ∧
      ((∃ p∈through, ∃ u, b=p.f0+p.f1*u ∧ B t=p.g0+p.g1*u) ∨
       (∃ p∈wide, ∃ u, b=p.f0+p.f1*u ∧ B t=p.g0+p.g1*u ∧ (2^7*t)%2^(p.kappa+1)=2^p.kappa)) := by
  cases hit with
  | seed _ start =>
    rcases start with direct|⟨b,cheap,edge⟩
    · exact (no_direct direct).elim
    · exact ⟨b,cheap,carry_pencil edge⟩
  | next _ transition => exact (no_interior transition).elim

private theorem wide_kappas :
    wide.all (fun p => decide (p.kappa=12 ∨ p.kappa ≤ 10))=true := by decide +kernel

/-- (5) At depth 11 and at every depth `≥ 13`, no wide gate enters: a Shield point on
`parent (2^k*(2*t+1))` comes from a `through` pair. -/
theorem shield_at_depth {k t : ℕ} (hk : k=11 ∨ 13 ≤ k)
    (hit : Shield (parent (2^k*(2*t+1)))) :
    ∃ b, CheapSix b ∧ ∃ p∈through, ∃ u, b=p.f0+p.f1*u ∧ parent (2^k*(2*t+1))=p.g0+p.g1*u := by
  have k7 : 7 ≤ k := by omega
  have split : (2:ℕ)^k=2^7*2^(k-7) := by rw [←pow_add, Nat.add_sub_cancel' k7]
  have hB : parent (2^k*(2*t+1))=B (2^(k-7)*(2*t+1)) := by
    show 82+288*(2^k*(2*t+1))=82+36864*(2^(k-7)*(2*t+1))
    rw [split]
    ring
  rw [hB] at hit ⊢
  obtain ⟨b,cheap,chart⟩ := shield_chart hit
  rcases chart with th|⟨p,has,u,_,_,depth⟩
  · exact ⟨b,cheap,th⟩
  · exfalso
    rw [←mul_assoc, ←split] at depth
    have kap := of_decide_eq_true (List.all_eq_true.mp wide_kappas p has)
    have zero : ∀ {j : ℕ}, p.kappa+1 ≤ j → (2^j*(2*t+1))%2^(p.kappa+1)=2^p.kappa → False := by
      intro j hj hd
      have dv : 2^(p.kappa+1) ∣ 2^j*(2*t+1) := dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) _
      rw [Nat.mod_eq_zero_of_dvd dv] at hd
      exact (pow_pos (by norm_num : (0:ℕ)<2) _).ne' hd.symm
    rcases hk with rfl|hk
    · rcases kap with h|h
      · rw [h, show (2:ℕ)^11=2048 by norm_num, show (2:ℕ)^(12+1)=8192 by norm_num,
          show (2:ℕ)^12=4096 by norm_num] at depth
        omega
      · exact zero (by omega) depth
    · exact zero (by omega) depth

end CollatzConjecture.Row314DepthUniformShield

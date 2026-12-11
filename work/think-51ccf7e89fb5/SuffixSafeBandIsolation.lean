import Collatz.Community.Ledger.SuffixSafeBandGate
import Collatz.Community.Ledger.TriplingSparseFirstContact
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.TrivialCycleLadder
import Collatz.Community.Ledger.OriginalWalletCappedContact

/-! Actual band-entry examples for which the upper gate endpoint cannot be
rejoined by a uniformly short walk at the smaller price limit. This excludes
a direct bounded replacement of the gate. It does not require the expensive
walk to minimize the suffix-safe distance. -/

namespace CollatzConjecture.SuffixSafeWallet.BandIsolation

open Function TriplingSparseSignedPrefix TriplingSparseWitness
open OriginalWalletCappedContact (CappedMeet)
open TriplingOneFamilySparseRequests (drops sparse_profile)

set_option maxRecDepth 5000
set_option maxHeartbeats 950000
attribute [local irreducible] TriplingMersenneSupport.paperRequests

private theorem drops_false (n f x : ℕ)
    (h : ∀ j ≤ f, n ≤ shortcutStep^[j] x) : drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have hx : n ≤ x := h 0 (by omega)
    simp [drops, not_lt_of_ge hx]
  | succ f ih =>
    have hx : n ≤ x := h 0 (by omega)
    have hn (j : ℕ) (hj : j ≤ f) : n ≤ shortcutStep^[j] (shortcutStep x) := by
      rw [← iterate_succ_apply]
      exact h (j+1) (by omega)
    simp [drops, not_lt_of_ge hx, ih _ hn]

/-- Use the exact witness of sparse_first_contact, retaining the dyadic
precision needed to follow the other endpoint down into the band. -/
private theorem seeded_contact (H : ℕ) :
    ∃ B t : ℕ, 0 < B ∧ TriplingMersenneSupport.S B ∧
      2 ^ 83 ∣ t ∧ 2 ^ (4*H+100) ≤ t ∧ 27*B+2=16*t ∧
      (∀ y i g : ℕ, i ≤ H → g ≤ H → 6*y ≤ B →
        shortcutStep^[i] (shortcutStep^[3] (9*B-1)) ≠ shortcutStep^[g] y) ∧
      (∀ c y i g : ℕ, 0 < c → c ≤ B → c%9=1 → (y=c ∨ y=9*c-1) →
        i ≤ H → g ≤ H → shortcutStep^[i] (shortcutStep^[3] (9*B-1))=shortcutStep^[g] y →
        c=B ∧ y=9*B-1) := by
  let L := 4*H+100
  obtain ⟨r,div,lo,hi⟩ := crt H
  let k := 3^H*r
  let t := 17+3^(H+5)*r
  let B := 10+144*k
  change 2^L ∣ t at div
  change 2^L ≤ t at lo
  have ht : t=17+243*k := by dsimp [t,k]; rw [pow_add]; ring
  have pH : 2^(H+2) ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
  rw [pow_add] at pH
  have hp : 0 < (2:ℕ)^H := by positivity
  have large : 2*2^H < t := by omega
  have strong : 1024 ≤ t := by
    have enough : 10 ≤ L := by dsimp [L]; omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) enough).trans lo
  have hk : 1 ≤ k := by omega
  have hB : 27*B+2=16*t := by dsimp [B]; omega
  have Bpos : 0 < B := by dsimp [B]; omega
  have parentInt : (27:ℤ)*B=16*(t:ℤ)-2 := by
    have e : (27:ℤ)*B+2=16*(t:ℤ) := by exact_mod_cast hB
    clear * - e
    omega
  have hR : (t:ℤ)=17+3^(H+5)*(r:ℤ) := by exact_mod_cast (rfl : t=17+3^(H+5)*r)
  have early : shortcutStep^[3] (9*B-1)=6*t-1 := by
    have e := shortcutIterate_add_pow 3 89 (162*k)
    rw [show 9*B-1=89+2^3*(162*k) by dsimp [B]; omega,e,
        show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide]
    omega
  have surv := survives H k t ht div hi
  have sparse : TriplingMersenneSupport.S B := by
    apply TriplingMersenneSupport.sparse_of_row_zero B (by dsimp [B]; omega) (by dsimp [B]; omega)
    rw [show 4*B-1=39+576*k by dsimp [B]; omega]
    exact drops_false _ _ _ surv
  have target (i g y : ℕ) (ih : i ≤ H)
      (meet : shortcutStep^[i] (shortcutStep^[3] (9*B-1))=shortcutStep^[g] y) :
      (2:ℤ)^i*(step^[g] (y:ℤ)+1)=6*(t:ℤ)*3^i := by
    obtain ⟨u,eu⟩ := div
    have hL : i ≤ L := by dsimp [L]; omega
    have hu : 0 < u := by by_contra! h; rw [show u=0 by omega,mul_zero] at eu; omega
    rw [early,show 6*t-1=2^L*(6*u)-1 by rw [eu]; ring_nf,
      tower_prefix _ _ _ hL (by omega)] at meet
    rw [cast_iter,←meet]
    have pos : 0 < 3^i*(2^(L-i)*(6*u)) := by positivity
    have eq : 2^i*(3^i*(2^(L-i)*(6*u))-1+1)=6*t*3^i := by
      rw [Nat.sub_add_cancel pos]
      calc
        _ = 6*(2^(i+(L-i))*u)*3^i := by rw [pow_add]; ring
        _ = _ := by rw [show i+(L-i)=L by omega,←eu]
    exact_mod_cast eq
  have div83 : 2^83 ∣ t :=
    (pow_dvd_pow 2 (show 83 ≤ L by dsimp [L]; omega)).trans div
  refine ⟨B,t,Bpos,sparse,div83,lo,hB,?_,?_⟩
  · intro y i g ih gh cheap meet
    have w := signed_contact H i g gh B 0 t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) hR parentInt
      (Or.inl (by exact_mod_cast cheap)) (target i g y ih meet)
    have impossible : B=0 := by exact_mod_cast w.1.symm
    exact (Nat.ne_of_gt Bpos) impossible
  · intro c y i g hc cb hr arm ih gh meet
    have hg : (y:ℤ)=c ∨ (y:ℤ)=9*c-1 := by
      rcases arm with rfl | eq
      · exact Or.inl rfl
      · right
        clear * - eq hc
        omega
    have w := signed_contact H i g gh B c t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) hR parentInt
      (Or.inr ⟨by exact_mod_cast cb,by exact_mod_cast hr,hg⟩) (target i g y ih meet)
    refine ⟨?_,?_⟩
    · exact_mod_cast w.1
    · have e := w.2.1
      clear * - e Bpos
      omega

private theorem band_drop (B t : ℕ) (big : 2^100 ≤ t)
    (div : 2^83 ∣ t) (form : 27*B+2=16*t) :
    cutoff (shortcutStep^[87] B) ≤ B := by
  obtain ⟨a,ha⟩ := div
  have modu : B % 128 = 90 := by
    have t128 : 128 ∣ t := (pow_dvd_pow 2 (by decide : 7 ≤ 83)).trans ⟨a,ha⟩
    obtain ⟨u,hu⟩ := t128
    have sumMod : 27*B+2 ≡ 27*90+2 [MOD 128] := by
      change (27*B+2)%128=(27*90+2)%128
      rw [form,hu,show 16*(128*u)=128*(16*u) by ring,Nat.mul_mod_right]
    clear * - sumMod
    have smallMod : 27*B ≡ 27*90 [MOD 128] := Nat.ModEq.add_right_cancel' 2 sumMod
    have finalMod := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 128 27) smallMod
    exact finalMod
  let q := B / 128
  have qe : 128*q+90=B := by
    have e := Nat.div_add_mod B 128
    rwa [modu] at e
  have Bform : B=90+2^7*q := qe.symm.trans (Nat.add_comm _ _)
  have initial : shortcutStep^[7] B=1+4^40*a := by
    have e := shortcutIterate_add_pow 7 90 q
    rw [← Bform,show shortcutStep^[7] 90=20 by decide,show shortcutSlope 7 90=27 by decide] at e
    rw [e]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 128)
    calc
      128*(20+27*q) = (27*(128*q+90)+2)+128 := by ring
      _ = (16*(2^83*a))+128 := by rw [qe,form,ha]
      _ = 128*(1+4^40*a) := by ring
  rw [show 87=2*40+7 by decide,iterate_add_apply,initial,TrivialCycleLadder.ladder]
  change 196609*(1+3^40*a) ≤ B
  have ap : 0 < a := by
    by_contra h
    have az : a=0 := Nat.eq_zero_of_not_pos h
    rw [az,mul_zero] at ha
    rw [ha] at big
    exact (by decide : ¬ (2:ℕ)^100 ≤ 0) big
  have constant : 27*196609+2 ≤ (8*2^83)*a :=
    (by decide +kernel : 27*196609+2 ≤ 8*2^83).trans (Nat.le_mul_of_pos_right _ ap)
  have linear : (27*196609*3^40)*a ≤ (8*2^83)*a :=
    Nat.mul_le_mul_right _ (by decide +kernel)
  have scaled : 27*(196609*(1+3^40*a))+2 ≤ 27*B+2 := calc
    _ = (27*196609+2)+(27*196609*3^40)*a := by ring
    _ ≤ (8*2^83)*a+(8*2^83)*a := Nat.add_le_add constant linear
    _ = 16*t := by rw [ha]; ring
    _ = _ := form.symm
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right scaled) (by decide)

private theorem ordinary_iterate_pos (B : ℕ) (pos : 0 < B) (j : ℕ) :
    0 < shortcutStep^[j] B := by
  induction j with
  | zero => exact pos
  | succ j ih =>
      rw [iterate_succ_apply']
      exact (Column.ordinary _ ih).output_pos

private theorem reverse_prefix (B m j : ℕ) (pos : 0 < B) (mp : 0 < m)
    (above : ∀ i ≤ j, m < shortcutStep^[i] B) :
    ∃ p : Walk (shortcutStep^[j] B) B, p.length=j ∧
      p.allBelow (cutoff m) ∧ BandGate.verticesAbove m p := by
  induction j with
  | zero => exact ⟨.nil B,rfl,trivial,above 0 le_rfl⟩
  | succ j ih =>
      obtain ⟨tail,len,below,habove⟩ := ih (fun i hi => above i (hi.trans (Nat.le_succ _)))
      have current := above (j+1) le_rfl
      rw [iterate_succ_apply'] at current ⊢
      let c := Column.ordinary (shortcutStep^[j] B) (ordinary_iterate_pos B pos j)
      refine ⟨.cons (.backward c) tail, ?_, ⟨?_,below⟩, ⟨current,habove⟩⟩
      · change tail.length+1=j+1
        rw [len]
      · change 0 < 196609*m
        omega

private theorem band_entry (B : ℕ) (pos : 0 < B) (drops : cutoff (shortcutStep^[87] B) ≤ B) :
    ∃ m, 0 < m ∧ cutoff m ≤ B ∧ B < cutoff (2*m) ∧
      ∃ p : Walk (2*m) B, p.length ≤ 86 ∧
        p.allBelow (cutoff m) ∧ BandGate.verticesAbove m p := by
  let ok := fun j : ℕ => cutoff (shortcutStep^[j] B) ≤ B
  have ex : ∃ j, ok j := ⟨87,drops⟩
  let j := Nat.find ex
  have atHit : ok j := Nat.find_spec ex
  have bound : j ≤ 87 := Nat.find_min' ex drops
  have jpos : j ≠ 0 := by
    intro zero
    have impossible : cutoff B ≤ B := by simpa [ok,zero] using atHit
    change 196609*B ≤ B at impossible
    omega
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero jpos
  change j=n+1 at eq
  let m := shortcutStep^[j] B
  let x := shortcutStep^[n] B
  have mp : 0 < m := ordinary_iterate_pos B pos _
  have below : cutoff m ≤ B := atHit
  have earlier (i : ℕ) (hi : i ≤ n) : B < cutoff (shortcutStep^[i] B) := by
    have bad := Nat.find_min ex (show i < j by omega)
    exact Nat.lt_of_not_ge bad
  have prior : B < cutoff x := earlier n le_rfl
  have move : shortcutStep x=m := by dsimp [x,m]; rw [eq,iterate_succ_apply']
  have falls : m < x := by
    change 196609*m ≤ B at below
    change B < 196609*x at prior
    omega
  have even : Even x := by
    by_contra no
    rw [shortcutStep, ite_eq_right no] at move
    omega
  have twice : x=2*m := by
    rw [shortcutStep, ite_eq_left even] at move
    rw [Nat.even_iff] at even
    omega
  have up (i : ℕ) (hi : i ≤ n) : m < shortcutStep^[i] B := by
    have large := earlier i hi
    change 196609*m ≤ B at below
    change B < 196609*(shortcutStep^[i] B) at large
    omega
  have paths := reverse_prefix B m n pos mp up
  have same := congrArg (fun start =>
    ∃ p : Walk start B, p.length=n ∧ p.allBelow (cutoff m) ∧ BandGate.verticesAbove m p) twice
  rw [twice] at prior
  obtain ⟨p,plen,pbelow,pabove⟩ := same.mp paths
  exact ⟨m,mp,below,prior,p,by omega,pbelow,pabove⟩

private theorem shift_three {H x y : ℕ} (p : CappedMeet H x y) :
    CappedMeet (H+3) (shortcutStep^[3] x) y := by
  obtain ⟨i,hi,j,hj,eq⟩ := p
  by_cases late : 3 ≤ i
  · refine ⟨i-3,by omega,j,by omega,?_⟩
    rwa [←iterate_add_apply,Nat.sub_add_cancel late]
  · refine ⟨0,by omega,(3-i)+j,by omega,?_⟩
    simp only [iterate_zero,id_eq]
    rw [iterate_add_apply,←eq,←iterate_add_apply,show 3-i+i=3 by omega]

private theorem cheap_walk_meets {H L U x y : ℕ}
    (reject : ∀ c z : ℕ, 0 < c → c < L → TriplingMersenneSupport.S c →
      (z=c ∨ z=9*c-1) → ¬ CappedMeet H U z)
    (p : Walk x y) (prices : p.allBelow L) {j : ℕ}
    (budget : j+p.length ≤ H) (entry : CappedMeet j U x) : CappedMeet H U y := by
  induction p generalizing j with
  | nil x =>
    obtain ⟨a,ah,b,bh,e⟩ := entry
    change j+0 ≤ H at budget
    exact ⟨a,by omega,b,by omega,e⟩
  | @cons x z y d tail ih =>
    have remaining : j+1+tail.length ≤ H := by
      change j+(tail.length+1) ≤ H at budget
      omega
    apply ih prices.2 remaining
    cases d with
    | forward c =>
        cases c with
        | ordinary n hn =>
            obtain ⟨a,ah,b,bh,e⟩ := entry
            refine ⟨a+1,by omega,b,by omega,?_⟩
            change shortcutStep^[a+1] U=shortcutStep^[b] (shortcutStep n)
            change shortcutStep^[a] U=shortcutStep^[b] n at e
            calc
              shortcutStep^[a+1] U = shortcutStep (shortcutStep^[a] U) := iterate_succ_apply' _ _ _
              _ = shortcutStep (shortcutStep^[b] n) := congrArg shortcutStep e
              _ = shortcutStep^[b+1] n := (iterate_succ_apply' _ _ _).symm
              _ = shortcutStep^[b] (shortcutStep n) := iterate_succ_apply _ _ _
        | gate b pos sparse =>
            have existsContact : CappedMeet H U b := by
              obtain ⟨a,ah,c,ch,e⟩ := entry
              exact ⟨a,by omega,c,by omega,e⟩
            exact (reject b b pos prices.1 sparse (Or.inl rfl) existsContact).elim
    | backward c =>
        cases c with
        | ordinary n hn =>
            obtain ⟨a,ah,b,bh,e⟩ := entry
            change shortcutStep^[a] U=shortcutStep^[b] (shortcutStep n) at e
            refine ⟨a,by omega,b+1,by omega,?_⟩
            change shortcutStep^[a] U=shortcutStep^[b+1] n
            rwa [iterate_succ_apply]
        | gate b pos sparse =>
            have existsContact : CappedMeet H U (9*b-1) := by
              obtain ⟨a,ah,c,ch,e⟩ := entry
              exact ⟨a,by omega,c,by omega,e⟩
            exact (reject b (9*b-1) pos prices.1 sparse (Or.inr rfl) existsContact).elim

private theorem safe_of_above {x y m : ℕ} (p : Walk x y)
    (priced : p.allBelow (cutoff m)) (above : BandGate.verticesAbove m p) : p.safe := by
  induction p with
  | nil x => trivial
  | cons d tail ih =>
      have cap : cutoff m ≤ cutoff _ := Nat.mul_le_mul_left _ above.1.le
      exact ⟨priced.1.trans_le cap, tail.allBelow_mono cap priced.2, ih priced.2 above.2⟩

private theorem physical_mod9 {z : ℕ} (h : z%144=10) : z%9=1 := by omega

/-- For every clock cap, there is an actual sparse band gate reached by an
ordinary prefix of length at most 86 above the smaller starting point.
At the smaller cutoff no walk within that clock can join the upper
endpoint to the lower gate endpoint or to any vertex of size at most B/6. -/
theorem unbounded_direct_band_replacement (H Z : ℕ) :
    ∃ B m, Z ≤ B ∧ TriplingMersenneSupport.S B ∧ 0 < m ∧ cutoff m ≤ B ∧ B < cutoff (2*m) ∧
      (∃ p : Walk (2*m) B, p.length ≤ 86 ∧ p.safe ∧
        p.allBelow (cutoff m) ∧ BandGate.verticesAbove m p) ∧
      ∀ y, (y=B ∨ 6*y ≤ B) → ∀ q : Walk (9*B-1) y,
        q.allBelow (cutoff m) → H < q.length := by
  obtain ⟨B,t,Bpos,sparse,div,huge,form,noCheap,onlySelf⟩ := seeded_contact (H+3+Z)
  have big : (2:ℕ)^100 ≤ t := by
    have exponent : 100 ≤ 4*(H+3+Z)+100 := by clear * - H Z; omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) exponent).trans huge
  have largeB : Z ≤ B := by
    have exponent : Z+2 ≤ 4*(H+3+Z)+100 := by clear * - H Z; omega
    have grow : (2:ℕ)^(Z+2) ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2) exponent).trans huge
    have exp : Z < (2:ℕ)^Z := Nat.lt_two_pow_self
    rw [pow_add] at grow
    clear * - grow exp form
    omega
  obtain ⟨m,mp,low,high,p,plen,pp,pa⟩ := band_entry B Bpos (band_drop B t big div form)
  refine ⟨B,m,largeB,sparse,mp,low,high,⟨p,plen,safe_of_above p pp pa,pp,pa⟩,?_⟩
  intro y endOK q priced
  by_contra contrary
  have tooShort : q.length ≤ H := Nat.le_of_not_gt contrary
  have reject (c z : ℕ) (pos : 0 < c) (cheap : c < cutoff m)
      (sc : TriplingMersenneSupport.S c) (arm : z=c ∨ z=9*c-1) :
      ¬ CappedMeet H (9*B-1) z := by
    intro contact
    have profile : c%144=10 := sparse_profile sc
    obtain ⟨i,ih,g,gh,e⟩ := shift_three contact
    have only := onlySelf c z i g pos (cheap.le.trans low) (physical_mod9 profile) arm (ih.trans (Nat.le_add_right _ _)) (gh.trans (Nat.le_add_right _ _)) e
    exact (Nat.ne_of_lt (cheap.trans_le low)) only.1
  have start : CappedMeet 0 (9*B-1) (9*B-1) := ⟨0,le_rfl,0,le_rfl,rfl⟩
  have budget : 0+q.length ≤ H := by simpa only [zero_add] using tooShort
  have meet : CappedMeet H (9*B-1) y := cheap_walk_meets reject q priced budget start
  obtain ⟨i,ih,g,gh,e⟩ := shift_three meet
  rcases endOK with lower | fee
  · subst y
    have profile : B%144=10 := sparse_profile sparse
    have only := onlySelf B B i g Bpos le_rfl (physical_mod9 profile) (Or.inl rfl) (ih.trans (Nat.le_add_right _ _)) (gh.trans (Nat.le_add_right _ _)) e
    have e := only.2
    clear * - e Bpos
    omega
  · exact noCheap y i g (ih.trans (Nat.le_add_right _ _)) (gh.trans (Nat.le_add_right _ _)) fee e

#print axioms unbounded_direct_band_replacement

end CollatzConjecture.SuffixSafeWallet.BandIsolation

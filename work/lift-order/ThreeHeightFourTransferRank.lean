import Collatz.Community.Ledger.ThreeSharedEndpointRank

/-! Mali/Dingus8's specified height4-to-height5 ray, funded under one rank.
The new strict-price factor57 preserves every Shared Endpoint paid case.
The whole height4 family and all remaining callbacks stay open. -/
namespace CollatzConjecture.ThreeHeightFourTransferRank
open TriplingNineStackedThree ThreeSourceNormalForms ThreeOriginalPrices
open private cap off_bottom q224_high q224_height19 q224_height21 source224Full
  original_at_full q303_all21 q314_all20 companion_paid seed_paid odd_exact
  from Collatz.Community.Ledger.ThreeSharedEndpointRank

def W (b : ℕ) : ℕ :=
  if b % 144 = 91 ∧ ¬2^21 ∣ 3*b-1 ∧ b % 82944 ≠ 11035 then
    ThreeSharedEndpointRank.W b
  else 57 * ThreeSharedEndpointRank.W b

private theorem scale_bound (b : ℕ) : W b ≤ 57*ThreeSharedEndpointRank.W b := by
  change (if _ then _ else _) ≤ _
  split
  · omega
  · exact le_rfl

private theorem rank_cap (b : ℕ) : W b ≤ 119537664*rank b := by
  calc
    W b ≤ 57*ThreeSharedEndpointRank.W b := scale_bound b
    _ ≤ 57*(2097152*rank b) := Nat.mul_le_mul_left _ (cap b)
    _ = 119537664*rank b := by ring

private theorem rank_off_bottom (b : ℕ) (off : ¬Bottom b) :
    W b=119537664*rank b := by
  have no303 : b%144≠91 := fun h=>off (Or.inr (Or.inl h))
  change (if _ then _ else _) = _
  rw [ite_eq_right (by rintro ⟨h,_,_⟩; exact no303 h),off_bottom b off]
  ring

private theorem original_below {P : ℕ→Prop} {b : ℕ}
    (full : W b=57*ThreeSharedEndpointRank.W b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeSharedEndpointRank.W P b := by
  intro c pc rc smaller
  apply below c pc rc
  calc
    W c ≤ 57*ThreeSharedEndpointRank.W c := scale_bound c
    _ < 57*ThreeSharedEndpointRank.W b := Nat.mul_lt_mul_of_pos_left smaller (by decide)
    _ = W b := full.symm

private theorem scale224 (k : ℕ) :
    W (244+288*k)=57*ThreeSharedEndpointRank.W (244+288*k) := by
  change (if _ then _ else _) = _
  exact ite_eq_right (by rintro ⟨h,_,_⟩; omega)

private theorem scale314 (h : ℕ) :
    W (82+288*h)=57*ThreeSharedEndpointRank.W (82+288*h) := by
  change (if _ then _ else _) = _
  exact ite_eq_right (by rintro ⟨h,_,_⟩; omega)

private theorem scale303 (i : ℕ) (high : 2^21∣272+432*i) :
    W (91+144*i)=57*ThreeSharedEndpointRank.W (91+144*i) := by
  change (if _ then _ else _) = _
  have e : 3*(91+144*i)-1=272+432*i := by omega
  exact ite_eq_right (by rintro ⟨_,bad,_⟩; exact bad (e.symm ▸ high))

private theorem low303 (i : ℕ) (low : ¬2^21∣272+432*i) :
    ThreeSharedEndpointRank.W (91+144*i)=residueRank (91+144*i) := by
  have bot : Bottom (91+144*i) := Or.inr (Or.inl (by omega))
  have e : 3*(91+144*i)-1=272+432*i := by omega
  change (if _ then _ else if _ then _ else _) = _
  rw [ite_eq_right (by
    rintro (off|a|a|a)
    · exact off bot
    · omega
    · exact low (e ▸ a.2)
    · omega)]
  exact ite_eq_right (by rintro ⟨bad,_,_⟩; omega)

private theorem price_caller (u : ℕ) :
    W (11035+82944*u)=57*81*(11035+82944*u) := by
  have form : 11035+82944*u=91+144*(76+576*u) := by ring
  have low : ¬2^21∣272+432*(76+576*u) := by
    intro h
    have small := (by decide : (32:ℕ)∣2^21).trans h
    omega
  have full : W (11035+82944*u)=57*ThreeSharedEndpointRank.W (11035+82944*u) := by
    change (if _ then _ else _) = _
    exact ite_eq_right (by rintro ⟨_,_,bad⟩; apply bad; omega)
  rw [full,form,low303 _ low,residueRank_303,ite_eq_right (by omega)]
  ring

private theorem price_helper (u : ℕ) :
    W (627787+4718592*u)=81*(627787+4718592*u) := by
  have form : 627787+4718592*u=91+144*(4359+32768*u) := by ring
  have low : ¬2^21∣272+432*(4359+32768*u) := by
    intro h
    have small := (by decide : (64:ℕ)∣2^21).trans h
    omega
  have unscaled : W (627787+4718592*u)=ThreeSharedEndpointRank.W (627787+4718592*u) := by
    change (if _ then _ else _) = _
    apply ite_eq_left
    refine ⟨by omega,?_,by omega⟩
    have e : 3*(627787+4718592*u)-1=272+432*(4359+32768*u) := by omega
    exact e.symm ▸ low
  rw [unscaled,form,low303 _ low,residueRank_303,ite_eq_right (by omega)]

private theorem strict_price (u : ℕ) :
    W (627787+4718592*u) < W (11035+82944*u) := by
  rw [price_helper,price_caller]
  omega

private theorem lower_helper {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (u : ℕ) : P (627787+4718592*u) ↔ P (16553+124416*u) := by
  have run : shortcutStep^[10] 627787=16553 ∧ ThreeGradeLadder.oddc 10 627787=3 := by decide +kernel
  have h := ThreeGradeLadder.affine_run hp 10 627787 (4608*u)
  rw [run.1,run.2] at h
  have input : 627787+4718592*u=627787+2^10*(4608*u) := by norm_num; omega
  have output : 16553+3^3*(4608*u)=16553+124416*u := by norm_num; omega
  rw [input,←output]
  exact h

private theorem lower_caller {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (u : ℕ) : P (11035+82944*u) ↔ P (16553+124416*u) := by
  have run : shortcutStep^[1] 11035=16553 ∧ ThreeGradeLadder.oddc 1 11035=1 := by decide +kernel
  have h := ThreeGradeLadder.affine_run hp 1 11035 (41472*u)
  rw [run.1,run.2] at h
  have input : 11035+82944*u=11035+2^1*(41472*u) := by norm_num; omega
  have output : 16553+3^1*(41472*u)=16553+124416*u := by norm_num; omega
  rw [input,←output]
  exact h

private theorem upper_helper {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (u : ℕ) : P (9*(627787+4718592*u)-1) ↔ P (70706+531441*u) := by
  have run : shortcutStep^[19] 5650082=70706 ∧ ThreeGradeLadder.oddc 19 5650082=8 := by decide +kernel
  have h := ThreeGradeLadder.affine_run hp 19 5650082 (81*u)
  rw [run.1,run.2] at h
  have input : 9*(627787+4718592*u)-1=5650082+2^19*(81*u) := by norm_num; omega
  have output : 70706+3^8*(81*u)=70706+531441*u := by norm_num; omega
  rw [input,←output]
  exact h

private theorem upper_caller {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (u : ℕ) : P (9*(11035+82944*u)-1) ↔ P (70706+531441*u) := by
  have run : shortcutStep^[10] 99314=70706 ∧ ThreeGradeLadder.oddc 10 99314=6 := by decide +kernel
  have h := ThreeGradeLadder.affine_run hp 10 99314 (729*u)
  rw [run.1,run.2] at h
  have input : 9*(11035+82944*u)-1=99314+2^10*(729*u) := by norm_num; omega
  have output : 70706+3^6*(729*u)=70706+531441*u := by norm_num; omega
  rw [input,←output]
  exact h

private theorem selected_paid {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (u : ℕ) (below : TriplingAgreementBelowWith W P (11035+82944*u)) :
    P (11035+82944*u)↔P (9*(11035+82944*u)-1) := by
  have paid := below (627787+4718592*u) (by omega) (by omega) (strict_price u)
  exact (lower_caller hp u).trans ((lower_helper hp u).symm.trans
    (paid.trans ((upper_helper hp u).trans (upper_caller hp u).symm)))

theorem residue_agreement_iff_remaining
    {P : ℕ→Prop} (hp : ∀n : ℕ,P n↔P (shortcutStep n)) :
    (∀n : ℕ,0<n→n%9=1→(P n↔P (9*n-1))) ↔
    ((∀k : ℕ,¬2^19 ∣ 56+72*k →
        TriplingAgreementBelowWith W P (244+288*k) →
        (P (244+288*k)↔P (9*(244+288*k)-1))) ∧
     (∀i : ℕ,¬2^21 ∣ 272+432*i → i%576≠76 →
        TriplingAgreementBelowWith W P (91+144*i) →
        (P (91+144*i)↔P (9*(91+144*i)-1))) ∧
     (∀h : ℕ,¬((2^20 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
          (∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
        TriplingAgreementBelowWith W P (82+288*h) →
        (P (82+288*h)↔P (9*(82+288*h)-1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _=>all _ (by omega) (by omega),
      fun i _ _ _=>all _ (by omega) (by omega),
      fun h _ _=>all _ (by omega) (by omega)⟩
  · rintro ⟨row224,row303,row314⟩ n positive unit
    apply agreement_of_rank_change hp (W:=W) (M:=119537664) (by decide)
      (fun c _ _=>rank_cap c) (fun b _ _ off=>rank_off_bottom b off) ?_ positive unit
    intro b _ _ _ bottom below
    rcases bottom with row | row | row
    · obtain ⟨k,rfl⟩ : ∃k,b=244+288*k := ⟨b/288,by omega⟩
      have oldBelow := original_below (scale224 k) below
      by_cases hi27 : 2^27 ∣ 56+72*k
      · obtain ⟨m,eqn⟩ := hi27
        exact q224_high hp k 27 m (by decide) eqn oldBelow
      by_cases hi22 : 2^22 ∣ 56+72*k
      · have lo19 := (by decide : (2:ℕ)^19 ∣ 2^22).trans hi22
        have original := original_at_full (source224Full k lo19 hi27) oldBelow
        obtain ⟨m,eqn⟩ := hi22
        exact ThreeRow224From22.q224_from22 hp k m eqn original
      by_cases at20 : (2^20 ∣ 56+72*k) ∧ ¬2^21 ∣ 56+72*k
      · have lo19 := (by decide : (2:ℕ)^19 ∣ 2^20).trans at20.1
        have original := original_at_full (source224Full k lo19 hi27) oldBelow
        obtain ⟨m,eqn⟩ := at20.1
        exact ThreeRow224Height20.q224_height20 hp k m (odd_exact 20 _ m eqn at20.2) eqn original
      by_cases hi21 : 2^21 ∣ 56+72*k
      · obtain ⟨m,eqn⟩ := hi21
        exact q224_height21 hp k m (odd_exact 21 _ m eqn hi22) eqn oldBelow
      have hi20 : ¬2^20 ∣ 56+72*k := fun h=>at20 ⟨h,hi21⟩
      by_cases hi19 : 2^19 ∣ 56+72*k
      · obtain ⟨m,eqn⟩ := hi19
        exact q224_height19 hp k m (odd_exact 19 _ m eqn hi20) eqn oldBelow
      exact row224 k hi19 below
    · obtain ⟨i,rfl⟩ : ∃i,b=91+144*i := ⟨b/144,by omega⟩
      by_cases high : 2^21 ∣ 272+432*i
      · have oldBelow := original_below (scale303 i high) below
        obtain ⟨m,eqn⟩ := high
        exact q303_all21 hp i 21 m (by decide) eqn oldBelow
      by_cases mark : i%576=76
      · obtain ⟨u,hu⟩ : ∃u,i=76+576*u := ⟨i/576,by omega⟩
        have hb : 91+144*i=11035+82944*u := by omega
        rw [hb] at below ⊢
        exact selected_paid hp u below
      exact row303 i high mark below
    · obtain ⟨h,rfl⟩ : ∃h,b=82+288*h := ⟨b/288,by omega⟩
      have oldBelow := original_below (scale314 h) below
      by_cases high : 2^20 ∣ 46+162*h
      · obtain ⟨m,eqn⟩ := high
        exact q314_all20 hp h 20 m (by decide) eqn oldBelow
      by_cases aligned : 2^61 ∣ 56+216*h
      · obtain ⟨m,eqn⟩ := aligned
        exact companion_paid hp h 61 m (by decide) eqn oldBelow
      by_cases seed : ∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19
      · obtain ⟨g,w,eqn,phase⟩ := seed
        exact seed_paid hp h g w eqn phase oldBelow
      exact row314 h (by rintro (a|a|a); exact high a; exact aligned a; exact seed a) below

end CollatzConjecture.ThreeHeightFourTransferRank

#print axioms CollatzConjecture.ThreeHeightFourTransferRank.W
#print axioms CollatzConjecture.ThreeHeightFourTransferRank.residue_agreement_iff_remaining

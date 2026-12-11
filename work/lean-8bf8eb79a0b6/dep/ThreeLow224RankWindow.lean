import Collatz.Community.Ledger.ThreeExtendedSkipRank
import Collatz.Community.Ledger.ThreeRow224Height27

set_option maxHeartbeats 200000

namespace CollatzConjecture.ThreeLow224RankWindow
open TriplingNineStackedThree
open private cap off_bottom floor224 low224 original_at_full source224Full
  q224_high q224_height19 q224_height21 odd_exact q303_all23 q314_all22
  seed_paid companion_paid from Collatz.Community.Ledger.ThreeExtendedSkipRank

private abbrev Special (b : ℕ) := b % 288 = 244 ∧ 2^39 ∣ 56 + 72*(b/288)
private abbrev Unscaled (b : ℕ) :=
  (b % 144 = 91 ∧ ¬2^23 ∣ 3*b-1) ∨
  (b % 288 = 82 ∧ ¬2^22 ∣ 46+162*(b/288) ∧ (b/288)%4 ≠ 3)

def W (L b : ℕ) : ℕ :=
  if b % 288 = 244 ∧ 2^39 ∣ 56 + 72 * (b / 288) then
    60831 * b
  else if (b % 144 = 91 ∧ ¬2^23 ∣ 3 * b - 1) ∨
      (b % 288 = 82 ∧ ¬2^22 ∣ 46 + 162 * (b / 288) ∧ (b / 288) % 4 ≠ 3) then
    1000 * ThreeExtendedSkipRank.W b
  else 1000 * L * ThreeExtendedSkipRank.W b


private theorem scale_bound (L b : ℕ) (hL : 1 ≤ L) :
    W L b ≤ 1000*L*ThreeExtendedSkipRank.W b := by
  change (if Special b then 60831*b else if Unscaled b then
    1000*ThreeExtendedSkipRank.W b else 1000*L*ThreeExtendedSkipRank.W b) ≤ _
  split
  · rename_i sp
    have row := sp.1
    obtain ⟨k,rfl⟩ : ∃k,b=244+288*k := ⟨b/288,by clear sp; omega⟩
    clear sp
    have floor := floor224 k
    have scaled := Nat.mul_le_mul_right (ThreeExtendedSkipRank.W (244+288*k))
      (show 1000 ≤ 1000*L by omega)
    omega
  · split
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact le_rfl

private theorem cap_rank (L b : ℕ) (hL : 1 ≤ L) :
    W L b ≤ (2097152000*L)*rank b := by
  calc
    W L b ≤ 1000*L*ThreeExtendedSkipRank.W b := scale_bound L b hL
    _ ≤ 1000*L*(2097152*rank b) :=
      Nat.mul_le_mul_left _ (cap b)
    _ = _ := by ring

private theorem scaled (L b : ℕ) (sp : ¬Special b) (un : ¬Unscaled b) :
    W L b=1000*L*ThreeExtendedSkipRank.W b := by
  exact (ite_eq_right sp).trans (ite_eq_right un)

private theorem off_rank (L b : ℕ) (off : ¬Bottom b) :
    W L b=(2097152000*L)*rank b := by
  have sp : ¬Special b := fun h=>off (Or.inl h.1)
  have un : ¬Unscaled b := by
    rintro (h|h)
    · exact off (Or.inr (Or.inl h.1))
    · exact off (Or.inr (Or.inr h.1))
  rw [scaled L b sp un,off_bottom b off]
  ring

private theorem old_below (L b : ℕ) (hL : 1 ≤ L) {P : ℕ→Prop}
    (eqn : W L b=1000*L*ThreeExtendedSkipRank.W b)
    (below : TriplingAgreementBelowWith (W L) P b) :
    TriplingAgreementBelowWith ThreeExtendedSkipRank.W P b := by
  intro c pos unit smaller
  exact below c pos unit (calc
    W L c ≤ 1000*L*ThreeExtendedSkipRank.W c := scale_bound L c hL
    _ < 1000*L*ThreeExtendedSkipRank.W b :=
      Nat.mul_lt_mul_of_pos_left smaller (by omega)
    _ = W L b := eqn.symm)

private theorem scaled224 (L k : ℕ) (no39 : ¬2^39 ∣ 56+72*k) :
    W L (244+288*k)=1000*L*ThreeExtendedSkipRank.W (244+288*k) := by
  have quot : (244+288*k)/288=k := by clear no39; omega
  apply scaled
  · intro sp
    exact no39 (by simpa only [quot] using sp.2)
  · rintro (sp|sp) <;> omega

private theorem scaled303 (L i : ℕ) (high : 2^23 ∣ 272+432*i) :
    W L (91+144*i)=1000*L*ThreeExtendedSkipRank.W (91+144*i) := by
  apply scaled
  · rintro ⟨bad,_⟩; omega
  · rintro (⟨_,bad⟩|⟨bad,_,_⟩)
    · exact bad (by convert high using 1; omega)
    · omega

private theorem scaled314 (L h : ℕ) (paid : 2^22 ∣ 46+162*h ∨ h%4=3) :
    W L (82+288*h)=1000*L*ThreeExtendedSkipRank.W (82+288*h) := by
  have quot : (82+288*h)/288=h := by omega
  apply scaled
  · rintro ⟨bad,_⟩; omega
  · rintro (⟨bad,_⟩|⟨_,bad,phase⟩)
    · omega
    · rw [quot] at bad phase
      rcases paid with p|p
      · exact bad p
      · exact phase p

private theorem child_fee (L v : ℕ) :
    W L (667+3456*v)=81000*(667+3456*v) := by
  have index : 667+3456*v=91+144*(4+24*v) := by ring
  have low : ¬2^23 ∣ 3*(667+3456*v)-1 := by
    rintro ⟨q,hq⟩
    norm_num at hq
    omega
  have sp : ¬Special (667+3456*v) := by rintro ⟨bad,_⟩; omega
  have un : Unscaled (667+3456*v) := Or.inl ⟨by omega,low⟩
  have old : ThreeExtendedSkipRank.W (667+3456*v)=81*(667+3456*v) := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨_,bad⟩|⟨bad,_⟩)
      · exact off (Or.inr (Or.inl (by omega)))
      · omega
      · exact low bad
      · omega),ite_eq_right (by rintro ⟨bad,_,_⟩; omega),index,residueRank_303,
      ite_eq_right (by omega)]
  change (if Special _ then _ else if Unscaled _ then _ else _)=_
  rw [ite_eq_right sp,ite_eq_left un,old]
  ring

private theorem special_value (L k : ℕ) (high : 2^39 ∣ 56+72*k) :
    W L (244+288*k)=60831*(244+288*k) := by
  have quot : (244+288*k)/288=k := by clear high; omega
  have hs : (244+288*k)%288=244 ∧ 2^39 ∣ 56+72*((244+288*k)/288) :=
    ⟨by clear high; omega,
      Eq.mpr (congrArg (fun t : ℕ => (2:ℕ)^39 ∣ 56+72*t) quot) high⟩
  unfold W
  split
  · rfl
  · rename_i bad
    exact (bad hs).elim

private theorem special_paid {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (L k : ℕ) (high : 2^39 ∣ 56+72*k)
    (below : TriplingAgreementBelowWith (W L) P (244+288*k)) :
    P (244+288*k)↔P (9*(244+288*k)-1) := by
  obtain ⟨n,eqn⟩ := high
  have pos : 0<n := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at eqn
    omega
  have div128 : 128 ∣ 56+72*k := (by decide : (128:ℕ) ∣ 2^39).trans ⟨n,eqn⟩
  obtain ⟨v,hk⟩ : ∃v,k=1+16*v := ⟨k/16,by clear eqn; omega⟩
  have lower : 131072 ≤ 56+72*k := by
    calc
      131072 = (2:ℕ)^17 := by norm_num
      _ ≤ 2^39 := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2^39*n := Nat.le_mul_of_pos_right _ pos
      _ = 56+72*k := eqn.symm
  have large : 268000<244+288*k := by clear eqn; omega
  have buy : P (451+216*k)↔P (9*(451+216*k)-1) := by
    apply below _ (by clear eqn; omega) (by clear eqn; omega)
    rw [special_value L k ⟨n,eqn⟩,show 451+216*k=667+3456*v by clear eqn; omega,child_fee]
    clear eqn
    omega
  exact (ThreeRow224Height27.q224_iff_q303 hp k 39 n (by decide) eqn).mpr buy

private theorem old224_paid {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (k : ℕ) (hi19 : 2^19 ∣ 56+72*k)
    (below : TriplingAgreementBelowWith ThreeExtendedSkipRank.W P (244+288*k)) :
    P (244+288*k)↔P (9*(244+288*k)-1) := by
  by_cases hi27 : 2^27 ∣ 56+72*k
  · obtain ⟨m,eqn⟩ := hi27
    exact q224_high hp k 27 m (by decide) eqn below
  by_cases hi22 : 2^22 ∣ 56+72*k
  · have original := original_at_full (source224Full k hi19 hi27) below
    obtain ⟨m,eqn⟩ := hi22
    exact ThreeRow224From22.q224_from22 hp k m eqn original
  by_cases at20 : (2^20 ∣ 56+72*k) ∧ ¬2^21 ∣ 56+72*k
  · have original := original_at_full (source224Full k hi19 hi27) below
    obtain ⟨m,eqn⟩ := at20.1
    exact ThreeRow224Height20.q224_height20 hp k m (odd_exact 20 _ m eqn at20.2) eqn original
  by_cases hi21 : 2^21 ∣ 56+72*k
  · obtain ⟨m,eqn⟩ := hi21
    exact q224_height21 hp k m (odd_exact 21 _ m eqn hi22) eqn below
  have hi20 : ¬2^20 ∣ 56+72*k := fun h=>at20 ⟨h,hi21⟩
  obtain ⟨m,eqn⟩ := hi19
  exact q224_height19 hp k m (odd_exact 19 _ m eqn hi20) eqn below

private theorem companion_phase (h : ℕ) (aligned : 2^61 ∣ 56+216*h) : h%4=3 := by
  have low : 32 ∣ 56+216*h := (by decide : (32:ℕ) ∣ 2^61).trans aligned
  clear aligned
  omega

private theorem seed_phase (h g w : ℕ)
    (eqn : 3*(82+288*h)=278+4^(g+11)*w) : h%4=3 := by
  have e : 4^(g+11)*w=4194304*(4^g*w) := by ring
  rw [e] at eqn
  omega


theorem residue_agreement_iff_remaining
    (L : ℕ) (hL : 1 ≤ L)
    {P : ℕ→Prop} (hp : ∀n : ℕ,P n↔P (shortcutStep n)) :
    (∀n : ℕ,0<n→n%9=1→(P n↔P (9*n-1))) ↔
    ((∀k : ℕ,¬2^19 ∣ 56+72*k →
        TriplingAgreementBelowWith (W L) P (244+288*k) →
        (P (244+288*k)↔P (9*(244+288*k)-1))) ∧
     (∀i : ℕ,¬2^23 ∣ 272+432*i →
        TriplingAgreementBelowWith (W L) P (91+144*i) →
        (P (91+144*i)↔P (9*(91+144*i)-1))) ∧
     (∀h : ℕ,¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
          (∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
        TriplingAgreementBelowWith (W L) P (82+288*h) →
        (P (82+288*h)↔P (9*(82+288*h)-1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _=>all _ (by omega) (by omega),
      fun i _ _=>all _ (by omega) (by omega),
      fun h _ _=>all _ (by omega) (by omega)⟩
  · rintro ⟨row224,row303,row314⟩ n positive unit
    apply agreement_of_rank_change hp (W:=W L) (M:=2097152000*L) (by omega)
      (fun c _ _=>cap_rank L c hL) (fun b _ _ off=>off_rank L b off) ?_ positive unit
    intro b _ _ _ bottom below
    rcases bottom with row | row | row
    · obtain ⟨k,rfl⟩ : ∃k,b=244+288*k := ⟨b/288,by omega⟩
      by_cases high39 : 2^39 ∣ 56+72*k
      · exact special_paid hp L k high39 below
      by_cases high19 : 2^19 ∣ 56+72*k
      · exact old224_paid hp k high19
          (old_below L _ hL (scaled224 L k high39) below)
      exact row224 k high19 below
    · obtain ⟨i,rfl⟩ : ∃i,b=91+144*i := ⟨b/144,by omega⟩
      by_cases high : 2^23 ∣ 272+432*i
      · have old := old_below L _ hL (scaled303 L i high) below
        obtain ⟨m,eqn⟩ := high
        exact q303_all23 hp i 23 m (by decide) eqn old
      exact row303 i high below
    · obtain ⟨h,rfl⟩ : ∃h,b=82+288*h := ⟨b/288,by omega⟩
      by_cases high : 2^22 ∣ 46+162*h
      · have old := old_below L _ hL (scaled314 L h (Or.inl high)) below
        obtain ⟨m,eqn⟩ := high
        exact q314_all22 hp h 22 m (by decide) eqn old
      by_cases aligned : 2^61 ∣ 56+216*h
      · have old := old_below L _ hL
          (scaled314 L h (Or.inr (companion_phase h aligned))) below
        obtain ⟨m,eqn⟩ := aligned
        exact companion_paid hp h 61 m (by decide) eqn old
      by_cases seed : ∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19
      · obtain ⟨g,w,eqn,phase⟩ := seed
        have old := old_below L _ hL
          (scaled314 L h (Or.inr (seed_phase h g w eqn))) below
        exact seed_paid hp h g w eqn phase old
      exact row314 h (by rintro (a|a|a); exact high a; exact aligned a; exact seed a) below

theorem paid_class_window (L k c : ℕ)
    (low : ¬2^19 ∣ 56 + 72*k) (high : 2^39 ∣ 56 + 72*c)
    (price : 751*(244+288*c) < 1000*L*(244+288*k)) :
    W L (244+288*c) < W L (244+288*k) := by
  have no39 : ¬2^39 ∣ 56+72*k := fun h=>low ((by decide : (2:ℕ)^19 ∣ 2^39).trans h)
  rw [special_value L c high,scaled224 L k no39]
  have floor := floor224 k
  have bound := Nat.mul_le_mul_left (1000*L) floor
  have strict := Nat.mul_lt_mul_of_pos_left price (by decide : 0<(81:ℕ))
  nlinarith only [bound,strict]

end CollatzConjecture.ThreeLow224RankWindow

#print axioms CollatzConjecture.ThreeLow224RankWindow.W
#print axioms CollatzConjecture.ThreeLow224RankWindow.residue_agreement_iff_remaining
#print axioms CollatzConjecture.ThreeLow224RankWindow.paid_class_window

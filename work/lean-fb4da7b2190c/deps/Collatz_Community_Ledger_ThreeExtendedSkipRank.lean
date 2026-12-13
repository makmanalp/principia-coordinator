import Collatz.Community.Ledger.ThreeSkipLadderRank
import Collatz.Community.Ledger.ThreeOriginalPrices

/-! Complete row303 heights>=23 and row314 heights>=22, preserving224>=19.
Mali's posted fixed12052/29524/7380 centres yield two purchases at the
same original caller in each whole family. The G22 boundary is explicit.
The common cap2097152 and own314height2 tariff16384 preserve all earlier
fixed19/21, original20/22..26, higher224, companion61 and seed payments.
No old Below is cast into this rank. Three infinite callbacks remain.
This is neither original-rank dashboard coverage nor a Collatz proof.
Root authored and checked the Lean; all auxiliary statements are private.
-/
namespace CollatzConjecture.NextThree214
open ThreeGradeLadder

private theorem run12052 : shortcutStep^[20] 12052 = 1 ∧ oddc 20 12052 = 4 := by decide
private theorem run108467 : shortcutStep^[31] 108467 = 1 ∧ oddc 31 108467 = 9 := by decide

private theorem run108467_30 : shortcutStep^[30] 108467 = 2 ∧ oddc 30 108467 = 9 := by decide
private theorem run29524 : shortcutStep^[31] 29524 = 1 ∧ oddc 31 29524 = 10 := by decide
private theorem run265715 : shortcutStep^[33] 265715 = 2 ∧ oddc 33 265715 = 10 := by decide
private theorem run7380 : shortcutStep^[29] 7380 = 1 ∧ oddc 29 7380 = 10 := by decide
private theorem run66419 : shortcutStep^[32] 66419 = 1 ∧ oddc 32 66419 = 10 := by decide

private theorem skip_from22 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (G n : ℕ) (hG : 22 ≤ G) :
    (P (12052 + 2^(G+8)*9*n) ↔ P (9*(12052 + 2^(G+8)*9*n)-1)) ↔
      (P (1+2^G*n) ↔ P (1+2^(G+3)*n)) := by
  by_cases hg : G = 22
  · subst G
    have lo : P (12052+2^30*9*n) ↔ P (1+2^22*n) := by
      simpa using (centre_one hp run12052.1 run12052.2 10 2 n)
    have hi : P (9*(12052+2^30*9*n)-1) ↔ P (1+2^25*n) := by
      rw [ninefold 12052 _ (by decide), show 9*12052-1=108467 by decide,
        show 9*(2^30*9*n)=2^30*3^4*n by ring]
      exact centre_two hp (o := 8) run108467_30.1 run108467_30.2 4 n
    exact lo.iff hi
  have hG' : 23≤G := by omega
  have lo : P (12052+2^(G+8)*9*n) ↔ P (1+2^G*n) := by
    rw [show G+8=20+(G-12) by omega,
      show (9:ℕ)=3^2 by decide, centre_one hp run12052.1 run12052.2]
    rw [show G-12+2*(2+4)=G by omega]
  have hi : P (9*(12052+2^(G+8)*9*n)-1) ↔ P (1+2^(G+3)*n) := by
    rw [ninefold 12052 _ (by decide), show 9*12052-1=108467 by decide,
      show 9*(2^(G+8)*9*n)=2^(G+8)*3^4*n by ring,
      show G+8=31+(G-23) by omega, centre_one hp run108467.1 run108467.2]
    rw [show G-23+2*(4+9)=G+3 by omega]
  exact lo.iff hi

private theorem adjacent29524 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (H n : ℕ) (hH : 33 ≤ H) :
    (P (29524+2^H*3*n) ↔ P (9*(29524+2^H*3*n)-1)) ↔
      (P (1+2^(H-9)*n) ↔ P (1+2^(H-8)*n)) := by
  have lo : P (29524+2^H*3*n) ↔ P (1+2^(H-9)*n) := by
    have h := centre_one hp run29524.1 run29524.2 (H-31) 1 n
    rw [show 31+(H-31)=H by omega,
      show H-31+2*(1+10)=H-9 by omega] at h
    simpa using h
  have hi : P (9*(29524+2^H*3*n)-1) ↔ P (1+2^(H-8)*n) := by
    rw [ninefold 29524 _ (by decide), show 9*29524-1=265715 by decide,
      show 9*(2^H*3*n)=2^33*3^3*(2^(H-33)*n) by
        have e : (2:ℕ)^H=2^33*2^(H-33) := by
          rw [←pow_add]; congr 1; omega
        rw [e]; ring]
    rw [centre_two hp (o := 9) run265715.1 run265715.2]
    rw [show 1+2*(3+9)=25 by decide, ← mul_assoc, ← pow_add,
      show 25+(H-33)=H-8 by omega]
  exact lo.iff hi

private theorem adjacent7380 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (H n : ℕ) (hH : 32 ≤ H) :
    (P (7380+2^H*n) ↔ P (9*(7380+2^H*n)-1)) ↔
      (P (1+2^(H-9)*n) ↔ P (1+2^(H-8)*n)) := by
  have lo : P (7380+2^H*n) ↔ P (1+2^(H-9)*n) := by
    have h := centre_one hp run7380.1 run7380.2 (H-29) 0 n
    rw [show 29+(H-29)=H by omega,
      show H-29+2*(0+10)=H-9 by omega] at h
    simpa using h
  have hi : P (9*(7380+2^H*n)-1) ↔ P (1+2^(H-8)*n) := by
    rw [ninefold 7380 _ (by decide), show 9*7380-1=66419 by decide,
      show 9*(2^H*n)=2^H*3^2*n by ring]
    have h := centre_one hp run66419.1 run66419.2 (H-32) 2 n
    rw [show 32+(H-32)=H by omega,
      show H-32+2*(2+10)=H-8 by omega] at h
    exact h
  exact lo.iff hi
end CollatzConjecture.NextThree214

namespace CollatzConjecture.ThreeExtendedSkipRank
open TriplingNineStackedThree ThreeSourceNormalForms ThreeOriginalPrices

def W (b : ℕ) : ℕ :=
  if (¬ Bottom b) ∨
      (b%288=244 ∧ 2^19 ∣ 56+72*(b/288) ∧ ¬2^27 ∣ 56+72*(b/288)) ∨
      (b%144=91 ∧ 2^23 ∣ 3*b-1) ∨
      (b%288=82 ∧ 2^22 ∣ 46+162*(b/288)) then
    2097152 * rank b
  else if b%288=82 ∧ 4 ∣ 46+162*(b/288) ∧ ¬8 ∣ 46+162*(b/288) then
    16384 * rank b
  else residueRank b

private theorem cap (b : ℕ) : W b ≤ 2097152*rank b := by
  unfold W
  split
  · exact le_rfl
  · split
    · exact Nat.mul_le_mul_right _ (by decide)
    · exact (residueRank_cap b).trans (Nat.mul_le_mul_right _ (by decide))

private theorem off_bottom (b : ℕ) (h : ¬Bottom b) : W b=2097152*rank b := by
  exact ite_eq_left (Or.inl h)

private theorem cap_bottom {b : ℕ} (h : Bottom b) : W b ≤ 2097152*b := by
  simpa only [rank_bottom b h] using cap b

private theorem source303 (i a n : ℕ) (ha : 23≤a) (eqn : 272+432*i=2^a*n) :
    W (91+144*i)=2097152*(91+144*i) := by
  have lo : 2^23 ∣ 3*(91+144*i)-1 := by
    have p : 2^23 ∣ 2^a := Nat.pow_dvd_pow 2 ha
    have e : 3*(91+144*i)-1=272+432*i := by omega
    rw [e,eqn]
    exact dvd_mul_of_dvd_left p n
  rw [W,ite_eq_left (Or.inr (Or.inr (Or.inl ⟨by omega,lo⟩))),
    rank_bottom _ (Or.inr (Or.inl (by omega)))]

private theorem source314 (h a n : ℕ) (ha : 22≤a) (eqn : 46+162*h=2^a*n) :
    W (82+288*h)=2097152*(82+288*h) := by
  have lo : 2^22 ∣ 46+162*((82+288*h)/288) := by
    have q : (82+288*h)/288=h := by omega
    rw [q,eqn]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha) n
  rw [W,ite_eq_left (Or.inr (Or.inr (Or.inr ⟨by omega,lo⟩))),
    rank_bottom _ (Or.inr (Or.inr (by omega)))]

private theorem low224 (k : ℕ) (lo : ¬2^19 ∣ 56+72*k) :
    W (244+288*k)=residueRank (244+288*k) := by
  have q : (244+288*k)/288=k := by omega
  have off : ¬((¬Bottom (244+288*k)) ∨
      ((244+288*k)%288=244 ∧ 2^19 ∣ 56+72*((244+288*k)/288) ∧
        ¬2^27 ∣ 56+72*((244+288*k)/288)) ∨
      ((244+288*k)%144=91 ∧ 2^23 ∣ 3*(244+288*k)-1) ∨
      ((244+288*k)%288=82 ∧ 2^22 ∣ 46+162*((244+288*k)/288))) := by
    rintro (bad | ⟨_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩)
    · exact bad (Or.inl (by omega))
    · exact lo (by simpa only [q] using bad)
    · omega
    · omega
  rw [W,ite_eq_right off,ite_eq_right (by rintro ⟨bad,_,_⟩; omega)]

private theorem helper_price (G n : ℕ) (hG : 26≤G) : W (D G n)≤128*(D G n) := by
  obtain ⟨r,F,hr,hg,hd⟩ := D_shape G n hG
  have hF : 2≤F := by omega
  obtain ⟨f,hf⟩ : ∃f,F=f+2 := ⟨F-2,by omega⟩
  let k := 25+2^(26+r)*3^f*n
  have shape : D G n=244+288*k := by
    rw [hd,hf]
    dsimp [k]
    rw [show 31+r=(26+r)+5 by omega,pow_add]
    ring
  have shape2 : 56+72*k=1856+128*(2^(22+r)*9*3^f*n) := by
    dsimp [k]
    rw [show 26+r=(22+r)+4 by omega,pow_add]
    ring
  have lo : ¬2^19 ∣ 56+72*k := by
    rintro ⟨v,hv⟩
    rw [shape2] at hv
    norm_num at hv
    omega
  rw [shape,low224 k lo,residueRank_224]
  split <;> omega

end CollatzConjecture.ThreeExtendedSkipRank

namespace CollatzConjecture.ThreeExtendedSkipRank
open TriplingNineStackedThree ThreeOriginalPrices

private theorem small_bound {x : ℕ} (bot : Bottom x)
    (h224 : x%288=244 → ¬2^19 ∣ 56+72*(x/288))
    (h303 : x%144=91 → ¬2^23 ∣ 3*x-1)
    (h314 : x%288=82 → ¬2^22 ∣ 46+162*(x/288)) : W x≤16384*x := by
  unfold W
  split
  · rename_i mark
    rcases mark with bad | ⟨row,bad,_⟩ | ⟨row,bad⟩ | ⟨row,bad⟩
    · exact False.elim (bad bot)
    · exact False.elim (h224 row bad)
    · exact False.elim (h303 row bad)
    · exact False.elim (h314 row bad)
  · split
    · rw [rank_bottom x bot]
    · have cap := residueRank_cap x
      rw [rank_bottom x bot] at cap
      omega

private def cheap (a b : ℕ) : Prop :=
  (a%288=244 ∧ b%288=0 ∧ (a-20)%1024≠0 ∧ b%1024=0) ∨
  (a%144=91 ∧ b%144=0 ∧
    ∃s : Fin 9,(3*a-1)%2^s.val≠0 ∧ (3*b)%2^s.val=0) ∨
  (a%288=82 ∧ b%288=0 ∧ (9*a-2)%2048≠0 ∧ (9*b)%2048=0)

private instance (a b : ℕ) : Decidable (cheap a b) := by
  unfold cheap
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem cheap_bound (a b m : ℕ) (pos : 0<a) (hc : cheap a b) :
    W (a+b*m)≤16384*(a+b*m) := by
  rcases hc with ⟨row,step,nz,st⟩ | ⟨row,step,s,nz,st⟩ | ⟨row,step,nz,st⟩
  · have r : (a+b*m)%288=244 := by
      rw [Nat.add_mod,Nat.mul_mod,row,step]; norm_num
    apply small_bound (Or.inl r) ?_ (by intro bad; omega) (by intro bad; omega)
    intro _ bad
    obtain ⟨v,hv⟩ := bad
    have shap : a+b*m-20=4*(56+72*((a+b*m)/288)) := by omega
    have eqn : a+b*m-20=(a-20)+b*m := by omega
    have zero : (a+b*m-20)%1024=0 := by rw [shap,hv]; omega
    rw [eqn,Nat.add_mod,Nat.mul_mod,st] at zero
    exact nz (by simpa using zero)
  · have r : (a+b*m)%144=91 := by
      rw [Nat.add_mod,Nat.mul_mod,row,step]; norm_num
    apply small_bound (Or.inr (Or.inl r)) (by intro bad; omega) ?_ (by intro bad; omega)
    intro _ bad
    have div : 2^s.val ∣ 3*(a+b*m)-1 :=
      (Nat.pow_dvd_pow 2 (by omega : s.val≤23)).trans bad
    have zero := Nat.mod_eq_zero_of_dvd div
    have eqn : 3*(a+b*m)-1=(3*a-1)+(3*b)*m := by
      have e : 3*(a+b*m)=3*a+(3*b)*m := by ring
      omega
    rw [eqn,Nat.add_mod,Nat.mul_mod,st] at zero
    exact nz (by simpa using zero)
  · have r : (a+b*m)%288=82 := by
      rw [Nat.add_mod,Nat.mul_mod,row,step]; norm_num
    apply small_bound (Or.inr (Or.inr r)) (by intro bad; omega) (by intro bad; omega) ?_
    intro _ bad
    obtain ⟨v,hv⟩ := bad
    have shap : 9*(a+b*m)-2=16*(46+162*((a+b*m)/288)) := by omega
    have eqn : 9*(a+b*m)-2=(9*a-2)+(9*b)*m := by
      have e : 9*(a+b*m)=9*a+(9*b)*m := by ring
      omega
    have zero : (9*(a+b*m)-2)%2048=0 := by rw [shap,hv]; omega
    rw [eqn,Nat.add_mod,Nat.mul_mod,st] at zero
    exact nz (by simpa using zero)

private def rayCheck (A B : ℕ) (q : ℕ×ℕ) : Bool := decide
  (0<q.1 ∧ q.1%9=1 ∧ q.2%9=0 ∧
    ((q.1%288=244 ∧ q.2%288=0) ∨ (q.1%144=91 ∧ q.2%144=0) ∨
      (q.1%288=82 ∧ q.2%288=0)) ∧
    ((q.1<A ∧ q.2≤B) ∨
      (cheap q.1 q.2 ∧ 16384*q.1<2097152*A ∧ 16384*q.2≤2097152*B)))

private theorem buy_ray {P : ℕ→Prop} (A B m : ℕ) (q : ℕ×ℕ)
    (check : rayCheck A B q=true) (full : W (A+B*m)=2097152*(A+B*m))
    (below : TriplingAgreementBelowWith W P (A+B*m)) :
    P (q.1+q.2*m)↔P (9*(q.1+q.2*m)-1) := by
  obtain ⟨pos,unit,step,rows,payment⟩ := of_decide_eq_true check
  have bot : Bottom (q.1+q.2*m) := by
    rcases rows with ⟨row,st⟩ | ⟨row,st⟩ | ⟨row,st⟩
    · left; rw [Nat.add_mod,Nat.mul_mod,row,st]; norm_num
    · right; left; rw [Nat.add_mod,Nat.mul_mod,row,st]; norm_num
    · right; right; rw [Nat.add_mod,Nat.mul_mod,row,st]; norm_num
  apply below _ (by omega) (by rw [Nat.add_mod,Nat.mul_mod,unit,step]; norm_num)
  rw [full]
  rcases payment with ⟨offset,slope⟩ | ⟨cheap,offset,slope⟩
  · have h := cap_bottom bot
    have hm := Nat.mul_le_mul_right m slope
    omega
  · have h := cheap_bound q.1 q.2 m pos cheap
    have hm := Nat.mul_le_mul_right m slope
    have e : 16384*(q.1+q.2*m)=16384*q.1+(16384*q.2)*m := by ring
    have f : 2097152*(A+B*m)=2097152*A+(2097152*B)*m := by ring
    omega

end CollatzConjecture.ThreeExtendedSkipRank

namespace CollatzConjecture.ThreeExtendedSkipRank
open TriplingNineStackedThree ThreeOriginalPrices GateCertificate
open private Ray value follows follows_sound finish from Collatz.Community.Ledger.ThreeSaturated224TwentyOne
open private ng0 np0 nc0 ng1 np1 nc1 ng2 np2 nc2 ng3 np3 nc3
  ng4 np4 nc4 ng5 np5 nc5 ng6 np6 nc6 ng7 np7 nc7 from Collatz.Community.Ledger.ThreeSaturated224Nineteen
open private gates0 path0 check0 gates1 path1 check1 gates2 path2 check2 gates3 path3 check3
  gates4 path4 check4 gates5 path5 check5 gates6 path6 check6 gates7 path7 check7 from Collatz.Community.Ledger.ThreeSaturated224TwentyOne

private abbrev BW := TriplingAgreementBelowWith W

private theorem source224Full (k : ℕ) (lo : 2^19 ∣ 56+72*k) (hi : ¬2^27 ∣ 56+72*k) :
    W (244+288*k)=2097152*rank (244+288*k) := by
  have q : (244+288*k)/288=k := by omega
  apply ite_eq_left
  exact Or.inr (Or.inl ⟨by omega,by simpa only [q] using lo,by simpa only [q] using hi⟩)

private theorem full19 (k n : ℕ) (hn : n%2=1) (eqn : 56+72*k=2^19*n) :
    W (244+288*k)=2097152*(244+288*k) := by
  have hi : ¬2^27 ∣ 56+72*k := by
    rintro ⟨v,hv⟩
    norm_num at eqn hv
    omega
  rw [source224Full k ⟨n,eqn⟩ hi,rank_bottom _ (Or.inl (by omega))]

private theorem full21 (k n : ℕ) (hn : n%2=1) (eqn : 56+72*k=2^21*n) :
    W (244+288*k)=2097152*(244+288*k) := by
  have lo : 2^19 ∣ 56+72*k := ⟨4*n,by norm_num at *; omega⟩
  have hi : ¬2^27 ∣ 56+72*k := by
    rintro ⟨v,hv⟩
    norm_num at eqn hv
    omega
  rw [source224Full k lo hi,rank_bottom _ (Or.inl (by omega))]

private theorem certificate_return {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (A B : ℕ) (gates path : List Ray) (positive : 0<A)
    (checked : gates.all (rayCheck A B)=true)
    (followed : follows gates (A,B) path)
    (ended : finish (A,B) path=(9*A-1,9*B))
    (m : ℕ) (full : W (A+B*m)=2097152*(A+B*m)) (below : BW P (A+B*m)) :
    P (A+B*m)↔P (9*(A+B*m)-1) := by
  have bank : ∀q∈gates,P (value q m)↔P (9*value q m-1) := by
    intro q member
    exact buy_ray A B m q (List.all_eq_true.mp checked q member) full below
  have res := follows_sound hp gates (A,B) path m bank followed
  rw [ended] at res
  dsimp [value] at res
  have e : 9*A-1+9*B*m=9*(A+B*m)-1 := by
    have d : 9*(A+B*m)=9*A+9*B*m := by ring
    omega
  rwa [e] at res

private theorem Zo {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (2097172+301989888*m)) :
    P (2097172+301989888*m)↔P (9*(2097172+301989888*m)-1) := by
  have fu:W (2097172+301989888*m)=2097152*(2097172+301989888*m):=by
    have h:=full19 (7281+1048576*m) (1+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 2097172 301989888 ng0 np0 (by decide)
    (by decide) nc0 (by decide) m fu bl

private theorem Zp {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (39845908+301989888*m)) :
    P (39845908+301989888*m)↔P (9*(39845908+301989888*m)-1) := by
  have fu:W (39845908+301989888*m)=2097152*(39845908+301989888*m):=by
    have h:=full19 (138353+1048576*m) (19+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 39845908 301989888 ng1 np1 (by decide)
    (by decide) nc1 (by decide) m fu bl

private theorem Zq {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (77594644+301989888*m)) :
    P (77594644+301989888*m)↔P (9*(77594644+301989888*m)-1) := by
  have fu:W (77594644+301989888*m)=2097152*(77594644+301989888*m):=by
    have h:=full19 (269425+1048576*m) (37+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 77594644 301989888 ng2 np2 (by decide)
    (by decide) nc2 (by decide) m fu bl

private theorem Zr {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (115343380+301989888*m)) :
    P (115343380+301989888*m)↔P (9*(115343380+301989888*m)-1) := by
  have fu:W (115343380+301989888*m)=2097152*(115343380+301989888*m):=by
    have h:=full19 (400497+1048576*m) (55+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 115343380 301989888 ng3 np3 (by decide)
    (by decide) nc3 (by decide) m fu bl

private theorem Zs {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (153092116+301989888*m)) :
    P (153092116+301989888*m)↔P (9*(153092116+301989888*m)-1) := by
  have fu:W (153092116+301989888*m)=2097152*(153092116+301989888*m):=by
    have h:=full19 (531569+1048576*m) (73+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 153092116 301989888 ng4 np4 (by decide)
    (by decide) nc4 (by decide) m fu bl

private theorem Zt {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (190840852+301989888*m)) :
    P (190840852+301989888*m)↔P (9*(190840852+301989888*m)-1) := by
  have fu:W (190840852+301989888*m)=2097152*(190840852+301989888*m):=by
    have h:=full19 (662641+1048576*m) (91+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 190840852 301989888 ng5 np5 (by decide)
    (by decide) nc5 (by decide) m fu bl

private theorem Zu {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (228589588+301989888*m)) :
    P (228589588+301989888*m)↔P (9*(228589588+301989888*m)-1) := by
  have fu:W (228589588+301989888*m)=2097152*(228589588+301989888*m):=by
    have h:=full19 (793713+1048576*m) (109+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 228589588 301989888 ng6 np6 (by decide)
    (by decide) nc6 (by decide) m fu bl

private theorem Zv {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (266338324+301989888*m)) :
    P (266338324+301989888*m)↔P (9*(266338324+301989888*m)-1) := by
  have fu:W (266338324+301989888*m)=2097152*(266338324+301989888*m):=by
    have h:=full19 (924785+1048576*m) (127+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 266338324 301989888 ng7 np7 (by decide)
    (by decide) nc7 (by decide) m fu bl

private theorem Zw {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (58720276+1207959552*m)) :
    P (58720276+1207959552*m)↔P (9*(58720276+1207959552*m)-1) := by
  have fu:W (58720276+1207959552*m)=2097152*(58720276+1207959552*m):=by
    have h:=full21 (203889+4194304*m) (7+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 58720276 1207959552 gates0 path0 (by decide)
    (by decide) check0 (by decide) m fu bl

private theorem Zx {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (209715220+1207959552*m)) :
    P (209715220+1207959552*m)↔P (9*(209715220+1207959552*m)-1) := by
  have fu:W (209715220+1207959552*m)=2097152*(209715220+1207959552*m):=by
    have h:=full21 (728177+4194304*m) (25+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 209715220 1207959552 gates1 path1 (by decide)
    (by decide) check1 (by decide) m fu bl

private theorem Zy {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (360710164+1207959552*m)) :
    P (360710164+1207959552*m)↔P (9*(360710164+1207959552*m)-1) := by
  have fu:W (360710164+1207959552*m)=2097152*(360710164+1207959552*m):=by
    have h:=full21 (1252465+4194304*m) (43+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 360710164 1207959552 gates2 path2 (by decide)
    (by decide) check2 (by decide) m fu bl

private theorem Zz {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (511705108+1207959552*m)) :
    P (511705108+1207959552*m)↔P (9*(511705108+1207959552*m)-1) := by
  have fu:W (511705108+1207959552*m)=2097152*(511705108+1207959552*m):=by
    have h:=full21 (1776753+4194304*m) (61+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 511705108 1207959552 gates3 path3 (by decide)
    (by decide) check3 (by decide) m fu bl

private theorem Ya {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (662700052+1207959552*m)) :
    P (662700052+1207959552*m)↔P (9*(662700052+1207959552*m)-1) := by
  have fu:W (662700052+1207959552*m)=2097152*(662700052+1207959552*m):=by
    have h:=full21 (2301041+4194304*m) (79+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 662700052 1207959552 gates4 path4 (by decide)
    (by decide) check4 (by decide) m fu bl

private theorem Yb {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (813694996+1207959552*m)) :
    P (813694996+1207959552*m)↔P (9*(813694996+1207959552*m)-1) := by
  have fu:W (813694996+1207959552*m)=2097152*(813694996+1207959552*m):=by
    have h:=full21 (2825329+4194304*m) (97+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 813694996 1207959552 gates5 path5 (by decide)
    (by decide) check5 (by decide) m fu bl

private theorem Yc {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (964689940+1207959552*m)) :
    P (964689940+1207959552*m)↔P (9*(964689940+1207959552*m)-1) := by
  have fu:W (964689940+1207959552*m)=2097152*(964689940+1207959552*m):=by
    have h:=full21 (3349617+4194304*m) (115+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 964689940 1207959552 gates6 path6 (by decide)
    (by decide) check6 (by decide) m fu bl

private theorem Yd {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (m : ℕ) (bl : BW P (1115684884+1207959552*m)) :
    P (1115684884+1207959552*m)↔P (9*(1115684884+1207959552*m)-1) := by
  have fu:W (1115684884+1207959552*m)=2097152*(1115684884+1207959552*m):=by
    have h:=full21 (3873905+4194304*m) (133+144*m) (by omega) (by norm_num; omega)
    convert h using 1 <;> congr 1 <;> omega
  exact certificate_return hp 1115684884 1207959552 gates7 path7 (by decide)
    (by decide) check7 (by decide) m fu bl

private theorem Ye (k n:ℕ) (hn:n%2=1) (eq:56+72*k=2^19*n):
   244+288*k=2097172+37748736*((n/18)%8)+301989888*((n/18)/8):=by
 norm_num at eq
 have residue:n%18=1:=by omega
 have h1:=Nat.mod_add_div n 18
 have h2:=Nat.mod_add_div (n/18) 8
 omega

private theorem q224_height19 {P:ℕ→Prop} (hp:∀ x,P x↔P (shortcutStep x))
   (k n:ℕ) (hn:n%2=1) (eqn:56+72*k=2^19*n)
   (bl:BW P (244+288*k)):
   P (244+288*k)↔P (9*(244+288*k)-1):=by
 have par:=Ye k n hn eqn
 have cases:(n/18)%8=0∨(n/18)%8=1∨(n/18)%8=2∨(n/18)%8=3∨(n/18)%8=4∨(n/18)%8=5∨(n/18)%8=6∨(n/18)%8=7:=by omega
 rcases cases with h | h | h | h | h | h | h | h
 · norm_num only [h,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at par
   rw [par] at bl ⊢
   exact Zo hp ((n/18)/8) bl
 · norm_num only [h,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at par
   rw [par] at bl ⊢
   exact Zp hp ((n/18)/8) bl
 · norm_num only [h,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at par
   rw [par] at bl ⊢
   exact Zq hp ((n/18)/8) bl
 · norm_num only [h,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at par
   rw [par] at bl ⊢
   exact Zr hp ((n/18)/8) bl
 · norm_num only [h,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at par
   rw [par] at bl ⊢
   exact Zs hp ((n/18)/8) bl
 · norm_num only [h,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at par
   rw [par] at bl ⊢
   exact Zt hp ((n/18)/8) bl
 · norm_num only [h,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at par
   rw [par] at bl ⊢
   exact Zu hp ((n/18)/8) bl
 · norm_num only [h,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at par
   rw [par] at bl ⊢
   exact Zv hp ((n/18)/8) bl

private theorem q224_height21 {P:ℕ→Prop} (hp:∀ x,P x↔P (shortcutStep x))
   (k n:ℕ) (hn:n%2=1) (eqn:56+72*k=2^21*n)
   (bl:BW P (244+288*k)):
   P (244+288*k)↔P (9*(244+288*k)-1):=by
 norm_num at eqn
 have residue:n%18=7:=by omega
 let j:=n/18
 have source:n=7+18*j:=by dsimp [j]; omega
 have cases:j%8=0∨j%8=1∨j%8=2∨j%8=3∨j%8=4∨j%8=5∨j%8=6∨j%8=7:=by omega
 rcases cases with h | h | h | h | h | h | h | h
 · have par:244+288*k=58720276+1207959552*(j/8):=by omega
   rw [par] at bl ⊢
   exact Zw hp (j/8) bl
 · have par:244+288*k=209715220+1207959552*(j/8):=by omega
   rw [par] at bl ⊢
   exact Zx hp (j/8) bl
 · have par:244+288*k=360710164+1207959552*(j/8):=by omega
   rw [par] at bl ⊢
   exact Zy hp (j/8) bl
 · have par:244+288*k=511705108+1207959552*(j/8):=by omega
   rw [par] at bl ⊢
   exact Zz hp (j/8) bl
 · have par:244+288*k=662700052+1207959552*(j/8):=by omega
   rw [par] at bl ⊢
   exact Ya hp (j/8) bl
 · have par:244+288*k=813694996+1207959552*(j/8):=by omega
   rw [par] at bl ⊢
   exact Yb hp (j/8) bl
 · have par:244+288*k=964689940+1207959552*(j/8):=by omega
   rw [par] at bl ⊢
   exact Yc hp (j/8) bl
 · have par:244+288*k=1115684884+1207959552*(j/8):=by omega
   rw [par] at bl ⊢
   exact Yd hp (j/8) bl

end CollatzConjecture.ThreeExtendedSkipRank

namespace CollatzConjecture.ThreeExtendedSkipRank
open TriplingNineStackedThree ThreeOriginalPrices ThreeSourceNormalForms

private theorem original_at_full {P : ℕ→Prop} {b : ℕ}
    (full : W b=2097152*rank b) (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith rank P b := by
  intro c pc rc smaller
  exact below c pc rc (calc
    W c≤2097152*rank c := cap c
    _<2097152*rank b := Nat.mul_lt_mul_of_pos_left smaller (by decide)
    _=W b := full.symm)

private theorem moderate314 (h : ℕ) (phase : h%4=3) : W (82+288*h)=16384*(82+288*h) := by
  have q : (82+288*h)/288=h := by omega
  have low : 4 ∣ 46+162*h := by omega
  have stop : ¬8 ∣ 46+162*h := by omega
  have high : ¬2^22 ∣ 46+162*h := by
    intro bad
    exact stop ((by decide : (8:ℕ) ∣ 2^22).trans bad)
  unfold W
  rw [q,ite_eq_right (by
    rintro (off | ⟨bad,_,_⟩ | ⟨bad,_⟩ | ⟨_,bad⟩)
    · exact off (Or.inr (Or.inr (by omega)))
    · omega
    · omega
    · exact high bad),ite_eq_left ⟨by omega,low,stop⟩,
    rank_bottom _ (Or.inr (Or.inr (by omega)))]

private theorem high224 (k : ℕ) (high : 2^27 ∣ 56+72*k) :
    W (244+288*k)=residueRank (244+288*k) := by
  have q : (244+288*k)/288=k := by omega
  unfold W
  rw [q,ite_eq_right (by
    rintro (off | ⟨_,_,bad⟩ | ⟨bad,_⟩ | ⟨bad,_⟩)
    · exact off (Or.inl (by omega))
    · exact bad high
    · omega
    · omega),ite_eq_right (by rintro ⟨bad,_,_⟩; omega)]

private theorem floor224 (k : ℕ) : 81*(244+288*k)≤W (244+288*k) := by
  unfold W
  split
  · rw [rank_bottom _ (Or.inl (by omega))]
    omega
  · rw [ite_eq_right (by rintro ⟨bad,_,_⟩; omega),residueRank_224]
    split <;> omega

private theorem fee303phase3 (i : ℕ) (phase : i%8=3) : W (91+144*i)=81*(91+144*i) := by
  have low : ¬2^23 ∣ 3*(91+144*i)-1 := by
    rintro ⟨v,hv⟩
    norm_num at hv
    omega
  unfold W
  rw [ite_eq_right (by
    rintro (off | ⟨bad,_,_⟩ | ⟨_,bad⟩ | ⟨bad,_⟩)
    · exact off (Or.inr (Or.inl (by omega)))
    · omega
    · exact low bad
    · omega),ite_eq_right (by rintro ⟨bad,_,_⟩; omega),
    residueRank_303,ite_eq_right (by omega)]

open private index_form from Collatz.Community.Ledger.ThreeRow224ResidueRank

private theorem q224_high {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (k j n : ℕ) (hj : 27≤j) (eqn : 56+72*k=2^j*n)
    (below : TriplingAgreementBelowWith W P (244+288*k)) :
    P (244+288*k)↔P (9*(244+288*k)-1) := by
  obtain ⟨v,hk⟩ := index_form (by omega : 7≤j) eqn
  have buy {d i : ℕ} (index : d=91+144*i) (phase : i%8=3) (smaller : d<244+288*k) :
      P d↔P (9*d-1) := by
    apply below d (by omega) (by omega)
    have floor := floor224 k
    rw [index,fee303phase3 i phase]
    omega
  have lower := buy (d:=307+216*k) (i:=3+24*v) (by omega) (by omega) (by omega)
  have upper := buy (d:=235+288*k) (i:=3+32*v) (by omega) (by omega) (by omega)
  apply (src224 hp k j n (by omega) eqn).mpr
  have lo := (ThreeRow224Height27.ladder307 hp k j n hj eqn).mp lower
  have hi := (ThreeRow224Height27.ladder235 hp k j n (by omega) eqn).mp upper
  exact lo.symm.trans hi

private theorem seed_paid {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (h g w : ℕ) (eqn : 3*(82+288*h)=278+4^(g+11)*w)
    (phase : (3^(g+8)*w)%32=19)
    (below : TriplingAgreementBelowWith W P (82+288*h)) :
    P (82+288*h)↔P (9*(82+288*h)-1) := by
  let B := 1+3^(g+8)*w
  have row : (278+4^(g+11)*w)%27=3 := by rw [←eqn]; omega
  obtain ⟨_,hb,pb,_,_,_,_,_,_,_,link⟩ :=
    ThreeSeedTower314.seed314 hp g w (82+288*h) B row phase eqn rfl
  apply link.mpr
  apply below B pb (by omega)
  have bound := cap_bottom (Or.inl hb)
  have wp : 1≤w := by
    by_contra bad
    have wz : w=0 := by omega
    rw [wz,Nat.mul_zero] at phase
    norm_num at phase
  have up : 1≤3^g*w := Nat.mul_pos (by positivity) wp
  have uv : 3^g*w≤4^g*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by omega) g)
  have e4 : 4^(g+11)*w=4194304*(4^g*w) := by ring
  have e3 : B=1+6561*(3^g*w) := by dsimp [B]; ring
  rw [e4] at eqn
  have ph : h%4=3 := by omega
  rw [moderate314 h ph]
  have strict : 128*B<82+288*h := by omega
  omega

private theorem companion_paid {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (h j n : ℕ) (hj : 61≤j) (eqn : 56+216*h=2^j*n)
    (below : TriplingAgreementBelowWith W P (82+288*h)) :
    P (82+288*h)↔P (9*(82+288*h)-1) := by
  have hn : 1≤n := by
    by_contra bad
    have nz : n=0 := by omega
    rw [nz,Nat.mul_zero] at eqn
    omega
  have phase : h%4=3 := by
    have dvd : 32 ∣ 56+216*h :=
      (Nat.pow_dvd_pow 2 (by omega : 5≤j)).trans ⟨n,eqn⟩
    omega
  have full := moderate314 h phase
  have chigh : 2^27 ∣ 56+72*(3*h) := by
    have e : 56+72*(3*h)=56+216*h := by ring
    rw [e,eqn]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) n
  have cfee : W (244+864*h)≤128*(244+864*h) := by
    rw [show 244+864*h=244+288*(3*h) by ring,high224 (3*h) chigh,residueRank_224]
    split <;> omega
  have hc : P (244+864*h)↔P (9*(244+864*h)-1) := by
    apply below _ (by omega) (by omega)
    rw [full]
    omega
  have hg : P (D (j+1) n)↔P (9*D (j+1) n-1) := by
    obtain ⟨pos,m9,_⟩ := D_facts (j+1) n (by omega)
    apply below _ pos m9
    have fee := helper_price (j+1) n (by omega)
    rw [full]
    obtain ⟨r,F,hr,hGF,hD⟩ := D_shape (j+1) n (by omega)
    have lt : D (j+1) n<20+2^(31+r+(j-29-r))*n := by
      rw [hD]
      have kk : 3^0*3^F<2^(j-29-r) :=
        key 8 0 19 F _ (by norm_num)
          (lt_of_lt_of_le (show 3^0*3^19<2^31 by norm_num)
            (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
      have p := price 0 r F (j-29-r) n 7424 hn (by norm_num) kk
      simp only [pow_zero,one_mul] at p
      omega
    have e : 2^(31+r+(j-29-r))*n=4*(2^j*n) := by
      rw [show 31+r+(j-29-r)=j+2 by omega]
      ring
    rw [e,←eqn] at lt
    omega
  exact ThreeAlignedDefect.aligned_transfer hp h j n (by omega) eqn hc hg

end CollatzConjecture.ThreeExtendedSkipRank

namespace CollatzConjecture.ThreeExtendedSkipRank
open TriplingNineStackedThree

end CollatzConjecture.ThreeExtendedSkipRank

namespace CollatzConjecture.ThreeExtendedSkipRank
open TriplingNineStackedThree ThreeSourceNormalForms ThreeOriginalPrices

private theorem cheap_actual224 (k : ℕ) (low : k%16≠1) (phase : k%12≠9) :
    W (244+288*k)=81*(244+288*k) := by
  have lo : ¬2^19 ∣ 56+72*k := by
    rintro ⟨v,hv⟩
    norm_num at hv
    omega
  rw [low224 k lo,residueRank_224,ite_eq_right phase]

private theorem q303_all23 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (i a n : ℕ) (ha : 23≤a) (eqn : 272+432*i=2^a*n)
    (below : TriplingAgreementBelowWith W P (91+144*i)) :
    P (91+144*i)↔P (9*(91+144*i)-1) := by
  let C := 12052+2^((a-1)+8)*9*n
  let D := 29524+2^(a+10)*3*n
  have cform : C=244+288*(1129+1728*i) := by
    have e : 2^((a-1)+8)*9*n=1152*(2^a*n) := by
      rw [show (a-1)+8=a+7 by omega,pow_add]; ring
    dsimp [C]; rw [e,←eqn]; omega
  have dform : D=244+288*(3003+4608*i) := by
    have e : 2^(a+10)*3*n=3072*(2^a*n) := by rw [pow_add]; ring
    dsimp [D]; rw [e,←eqn]; omega
  have lc : P C↔P (9*C-1) := by
    apply below C (by rw [cform];omega) (by rw [cform];omega)
    rw [source303 i a n ha eqn,cform,
      cheap_actual224 _ (by omega) (by omega)]
    omega
  have ld : P D↔P (9*D-1) := by
    apply below D (by rw [dform];omega) (by rw [dform];omega)
    rw [source303 i a n ha eqn,dform,
      cheap_actual224 _ (by omega) (by omega)]
    omega
  have c := (NextThree214.skip_from22 hp (a-1) n (by omega)).mp lc
  have d := (NextThree214.adjacent29524 hp (a+10) n (by omega)).mp ld
  rw [show (a-1)+3=a+2 by omega] at c
  rw [show a+10-9=a+1 by omega,show a+10-8=a+2 by omega] at d
  exact (src303 hp i a n (by omega) eqn).mpr (c.trans d.symm)

private theorem q314_all22 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (h a n : ℕ) (ha : 22≤a) (eqn : 46+162*h=2^a*n)
    (below : TriplingAgreementBelowWith W P (82+288*h)) :
    P (82+288*h)↔P (9*(82+288*h)-1) := by
  let C := 12052+2^(a+8)*9*n
  let D := 7380+2^(a+12)*n
  have cform : C=244+288*(409+1296*h) := by
    have e : 2^(a+8)*9*n=2304*(2^a*n) := by rw [pow_add];ring
    dsimp [C];rw [e,←eqn];omega
  have dform : D=244+288*(679+2304*h) := by
    have e : 2^(a+12)*n=4096*(2^a*n) := by rw [pow_add];ring
    dsimp [D];rw [e,←eqn];omega
  have lc : P C↔P (9*C-1) := by
    apply below C (by rw [cform];omega) (by rw [cform];omega)
    rw [source314 h a n ha eqn,cform,
      cheap_actual224 _ (by omega) (by omega)]
    omega
  have ld : P D↔P (9*D-1) := by
    apply below D (by rw [dform];omega) (by rw [dform];omega)
    rw [source314 h a n ha eqn,dform,
      cheap_actual224 _ (by omega) (by omega)]
    omega
  have c := (NextThree214.skip_from22 hp a n ha).mp lc
  have d := (NextThree214.adjacent7380 hp (a+12) n (by omega)).mp ld
  rw [show a+12-9=a+3 by omega,show a+12-8=a+4 by omega] at d
  exact (src314 hp h a n eqn).mpr (c.trans d)
end CollatzConjecture.ThreeExtendedSkipRank

namespace CollatzConjecture.ThreeExtendedSkipRank
open TriplingNineStackedThree

private theorem odd_exact (a x n : ℕ) (eqn : x=2^a*n) (stop : ¬2^(a+1) ∣ x) :
    n%2=1 := by
  by_contra bad
  obtain ⟨m,hm⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  apply stop
  rw [eqn,hm,pow_succ]
  exact ⟨m,by ring⟩

theorem residue_agreement_iff_remaining
    {P : ℕ→Prop} (hp : ∀n : ℕ,P n↔P (shortcutStep n)) :
    (∀n : ℕ,0<n→n%9=1→(P n↔P (9*n-1))) ↔
    ((∀k : ℕ,¬2^19 ∣ 56+72*k →
        TriplingAgreementBelowWith W P (244+288*k) →
        (P (244+288*k)↔P (9*(244+288*k)-1))) ∧
     (∀i : ℕ,¬2^23 ∣ 272+432*i →
        TriplingAgreementBelowWith W P (91+144*i) →
        (P (91+144*i)↔P (9*(91+144*i)-1))) ∧
     (∀h : ℕ,¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
          (∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
        TriplingAgreementBelowWith W P (82+288*h) →
        (P (82+288*h)↔P (9*(82+288*h)-1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _=>all _ (by omega) (by omega),
      fun i _ _=>all _ (by omega) (by omega),
      fun h _ _=>all _ (by omega) (by omega)⟩
  · rintro ⟨row224,row303,row314⟩ n positive unit
    apply agreement_of_rank_change hp (W:=W) (M:=2097152) (by decide)
      (fun c _ _=>cap c) (fun b _ _ off=>off_bottom b off) ?_ positive unit
    intro b _ _ _ bottom below
    rcases bottom with row | row | row
    · obtain ⟨k,rfl⟩ : ∃k,b=244+288*k := ⟨b/288,by omega⟩
      by_cases hi27 : 2^27 ∣ 56+72*k
      · obtain ⟨m,eqn⟩ := hi27
        exact q224_high hp k 27 m (by decide) eqn below
      by_cases hi22 : 2^22 ∣ 56+72*k
      · have lo19 := (by decide : (2:ℕ)^19 ∣ 2^22).trans hi22
        have original := original_at_full (source224Full k lo19 hi27) below
        obtain ⟨m,eqn⟩ := hi22
        exact ThreeRow224From22.q224_from22 hp k m eqn original
      by_cases at20 : (2^20 ∣ 56+72*k) ∧ ¬2^21 ∣ 56+72*k
      · have lo19 := (by decide : (2:ℕ)^19 ∣ 2^20).trans at20.1
        have original := original_at_full (source224Full k lo19 hi27) below
        obtain ⟨m,eqn⟩ := at20.1
        exact ThreeRow224Height20.q224_height20 hp k m (odd_exact 20 _ m eqn at20.2) eqn original
      by_cases hi21 : 2^21 ∣ 56+72*k
      · obtain ⟨m,eqn⟩ := hi21
        exact q224_height21 hp k m (odd_exact 21 _ m eqn hi22) eqn below
      have hi20 : ¬2^20 ∣ 56+72*k := fun h=>at20 ⟨h,hi21⟩
      by_cases hi19 : 2^19 ∣ 56+72*k
      · obtain ⟨m,eqn⟩ := hi19
        exact q224_height19 hp k m (odd_exact 19 _ m eqn hi20) eqn below
      exact row224 k hi19 below
    · obtain ⟨i,rfl⟩ : ∃i,b=91+144*i := ⟨b/144,by omega⟩
      by_cases high : 2^23 ∣ 272+432*i
      · obtain ⟨m,eqn⟩ := high
        exact q303_all23 hp i 23 m (by decide) eqn below
      exact row303 i high below
    · obtain ⟨h,rfl⟩ : ∃h,b=82+288*h := ⟨b/288,by omega⟩
      by_cases high : 2^22 ∣ 46+162*h
      · obtain ⟨m,eqn⟩ := high
        exact q314_all22 hp h 22 m (by decide) eqn below
      by_cases aligned : 2^61 ∣ 56+216*h
      · obtain ⟨m,eqn⟩ := aligned
        exact companion_paid hp h 61 m (by decide) eqn below
      by_cases seed : ∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19
      · obtain ⟨g,w,eqn,phase⟩ := seed
        exact seed_paid hp h g w eqn phase below
      exact row314 h (by rintro (a|a|a); exact high a; exact aligned a; exact seed a) below

end CollatzConjecture.ThreeExtendedSkipRank

#print axioms CollatzConjecture.ThreeExtendedSkipRank.W
#print axioms CollatzConjecture.ThreeExtendedSkipRank.residue_agreement_iff_remaining

import Collatz.Community.Ledger.TriplingNineStackedThree

/-!
# Rank changes and fixed-parent bottom comparisons for the three-profile stack

At a nonbottom parent, domination and equality transport the original relative
step to the new rank. Below a fixed parent, the resulting nonbottom steps expand
recursively into comparisons at strictly cheaper bottom parents.
-/

namespace CollatzConjecture.TriplingNineStackedThree

open private bottom_left bottom_data target5 helper5 target4 helper4 target3 helper3
  target2 helper2 target1 lower_lt row325 from Collatz.Community.Ledger.TriplingNineStackedThree

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- The nonbottom part of the original Three induction. Its five relative covers and
the charged Seven comparison all use the original Three rank. -/
theorem nonbottom_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (pb : 0 < b) (ab : b % 9 = 1) (offBottom : ¬ Bottom b)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (9 * b - 1) := by
  by_cases fb : Free b
  · by_cases h5 : b%144=10
    · have tb := (target5 b h5).2.2
      have shape : 10+144*(b/144)=b := by omega
      have step := TriplingProfile214Seven.local_step (P := P) hp (b/144)
      rw [shape] at step
      apply step
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := helper5 c hc
        exact below c pc ac (lower_lt fc fb tc tb (by decide : weight 4*24583=weight 5) (by decide) bound)
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := target5 c hc
        apply below c pc ac
        simp only [rank,if_pos fc,if_pos fb,tc,tb]
        exact Nat.mul_lt_mul_of_pos_left bound (by decide)
    by_cases h4 : b%144=46
    · have tb := (target4 b h4).2.2
      have shape : 46+144*(b/144)=b := by omega
      have step := TriplingProfile213No225.local_step (P := P) hp (b/144)
      rw [shape] at step
      apply step
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := helper4 c hc
        exact below c pc ac (lower_lt fc fb tc tb (by decide : weight 3*2308=weight 4) (by decide) bound)
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := target4 c hc
        apply below c pc ac
        simp only [rank,if_pos fc,if_pos fb,tc,tb]
        exact Nat.mul_lt_mul_of_pos_left bound (by decide)
    by_cases h3 : b%288=118
    · have tb := (target3 b h3).2.2
      have shape : 118+288*(b/288)=b := by omega
      have step := TriplingProfile313No225.local_step (P := P) hp (b/288)
      rw [shape] at step
      apply step
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := helper3 c hc
        exact below c pc ac (lower_lt fc fb tc tb (by decide : weight 2*3073=weight 3) (by decide) bound)
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := target3 c hc
        apply below c pc ac
        simp only [rank,if_pos fc,if_pos fb,tc,tb]
        exact Nat.mul_lt_mul_of_pos_left bound (by decide)
    by_cases h2 : b%576=568
    · have tb := (target2 b h2).2.2
      have shape : 568+576*(b/576)=b := by omega
      have step := TriplingProfile235From4.local_step (P := P) hp (b/576)
      rw [shape] at step
      apply step
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := helper2 c hc
        exact below c pc ac (lower_lt fc fb tc tb (by decide : weight 1*3641=weight 2) (by decide) bound)
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := target2 c hc
        apply below c pc ac
        simp only [rank,if_pos fc,if_pos fb,tc,tb]
        exact Nat.mul_lt_mul_of_pos_left bound (by decide)
    by_cases h1 : b%576=460
    · have tb := (target1 b h1).2.2
      apply row325 hp h1
      · intro c pc hc bound
        have bot : Bottom c := by unfold Bottom; rcases hc with h|h|h <;> tauto
        obtain ⟨fc,ac,tc⟩ := bottom_data c bot
        exact below c pc ac (lower_lt fc fb (by rw [tc] : weight (tier c)≤weight 0) tb
          (by decide : weight 0*3641=weight 1) (by decide) bound)
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := target1 c hc
        apply below c pc ac
        simp only [rank,if_pos fc,if_pos fb,tc,tb]
        exact Nat.mul_lt_mul_of_pos_left bound (by decide)

    exact (offBottom (bottom_left b fb ab (by simp [tier,h5,h4,h3,h2,h1]))).elim
  · have sc : ¬ TriplingJoint224225Seven.Free b := seven_charged_of fb
    apply seven_charged hp pb sc
    intro c pc ac lt
    apply below c pc ac
    calc rank c ≤ weight 5 * TriplingJoint224225Seven.rank c := rank_le_seven c
         _ < weight 5 * TriplingJoint224225Seven.rank b :=
           Nat.mul_lt_mul_of_pos_left lt (by decide)
         _ = rank b := by
           simp only [rank, if_neg fb, TriplingChargedClassRank.rank_charged sc]


/-- The original nonbottom branches are available at the new rank. -/
theorem nonbottom_step_W {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {M : ℕ} (positive : 0 < M)
    (cap : ∀ c, 0 < c → c % 9 = 1 → W c ≤ M * rank c)
    (fixed : ∀ b, 0 < b → b % 9 = 1 → ¬ Bottom b → W b = M * rank b)
    {b : ℕ} (pb : 0 < b) (ab : b % 9 = 1) (hb : ¬ Bottom b)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  apply nonbottom_step hp pb ab hb
  intro c pc ac lt
  apply below c pc ac
  calc
    W c ≤ M * rank c := cap c pc ac
    _ < M * rank b := Nat.mul_lt_mul_of_pos_left lt positive
    _ = W b := (fixed b pb ab hb).symm

/-- Induct at the new rank and submit each bottom parent to its own callback. -/
theorem agreement_of_rank_change {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {M : ℕ} (positive : 0 < M)
    (cap : ∀ c, 0 < c → c % 9 = 1 → W c ≤ M * rank c)
    (fixed : ∀ b, 0 < b → b % 9 = 1 → ¬ Bottom b → W b = M * rank b)
    (cb : ∀ b, 0 < b → b % 9 = 1 → Free b → Bottom b →
      TriplingAgreementBelowWith W P b → (P b ↔ P (9 * b - 1)))
    {n : ℕ} (pn : 0 < n) (an : n % 9 = 1) : P n ↔ P (9 * n - 1) := by
  refine TriplingLowClockRank.agreement_of_rank_step (V := W) ?_ pn an
  intro b pb ab below
  by_cases hb : Bottom b
  · exact cb b pb ab (bottom_data b hb).1 hb below
  · exact nonbottom_step_W hp positive cap fixed pb ab hb below

/-- The bottom comparisons strictly below the fixed original parent. -/
def BottomBelow_W (W : ℕ → ℕ) (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ c, 0 < c → c % 9 = 1 → Bottom c → W c < W B → (P c ↔ P (9 * c - 1))

/-- Eliminate nonbottom comparisons below a fixed parent by induction strictly
inside its supplied budget. -/
theorem below_of_bottomBelow {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {M : ℕ} (positive : 0 < M)
    (cap : ∀ c, 0 < c → c % 9 = 1 → W c ≤ M * rank c)
    (fixed : ∀ b, 0 < b → b % 9 = 1 → ¬ Bottom b → W b = M * rank b)
    {B : ℕ} (bottomBelow : BottomBelow_W W P B) : TriplingAgreementBelowWith W P B := by
  have bounded : ∀ k : ℕ, k ≤ W B → ∀ d, 0 < d → d % 9 = 1 → W d < k →
      (P d ↔ P (9 * d - 1)) := by
    intro k
    induction k with
    | zero =>
      intro _ d _ _ lt
      exact (Nat.not_lt_zero (W d) lt).elim
    | succ k ih =>
      intro inside d pd ad hd
      by_cases hb : Bottom d
      · exact bottomBelow d pd ad hb (hd.trans_le inside)
      · apply nonbottom_step_W hp positive cap fixed pd ad hb
        intro c pc ac lt
        exact ih ((Nat.le_succ k).trans inside) c pc ac (lt.trans_le (Nat.le_of_lt_succ hd))
  exact bounded (W B) le_rfl

theorem bottomBelow_iff_below {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {M : ℕ} (positive : 0 < M)
    (cap : ∀ c, 0 < c → c % 9 = 1 → W c ≤ M * rank c)
    (fixed : ∀ b, 0 < b → b % 9 = 1 → ¬ Bottom b → W b = M * rank b)
    {B : ℕ} : BottomBelow_W W P B ↔ TriplingAgreementBelowWith W P B :=
  ⟨below_of_bottomBelow hp positive cap fixed, fun below c pc ac _ lt => below c pc ac lt⟩

def weight224 (k : ℕ) : ℕ := if k % 12 = 9 then 128 else 81

/-- At a 314 parent (82+288h), its aligned 224 parent has index (3h). -/
def residueMultiplier (b : ℕ) : ℕ :=
  if b % 288 = 244 then weight224 (b / 288)
  else if b % 144 = 91 then (if (b / 144) % 8 = 5 then 122 else 81)
  else if b % 288 = 82 then 3 * weight224 (3 * (b / 288))
  else 384

def residueRank (b : ℕ) : ℕ := residueMultiplier b * rank b

theorem residueRank_cap (b : ℕ) : residueRank b ≤ 384 * rank b := by
  have h : residueMultiplier b ≤ 384 := by
    unfold residueMultiplier weight224
    split_ifs <;> decide
  exact Nat.mul_le_mul_right (rank b) h

theorem residueRank_off_bottom {b : ℕ} (offBottom : ¬ Bottom b) :
    residueRank b = 384 * rank b := by
  have h224 : b % 288 ≠ 244 := fun h => offBottom (Or.inl h)
  have h303 : b % 144 ≠ 91 := fun h => offBottom (Or.inr (Or.inl h))
  have h314 : b % 288 ≠ 82 := fun h => offBottom (Or.inr (Or.inr h))
  simp [residueRank, residueMultiplier, h224, h303, h314]

theorem residueRank_at_bottom {b : ℕ} (hb : Bottom b) :
    residueRank b = residueMultiplier b * b := by
  obtain ⟨fb, _, tb⟩ := bottom_data b hb
  simp [residueRank, rank, fb, tb, weight]

theorem residueRank_224 (k : ℕ) :
    residueRank (244 + 288 * k) = (if k % 12 = 9 then 128 else 81) * (244 + 288 * k) := by
  let b := 244 + 288 * k
  have h224 : b % 288 = 244 := by dsimp [b]; omega
  have quotient : b / 288 = k := by dsimp [b]; omega
  change residueRank b = weight224 k * b
  rw [residueRank_at_bottom (b := b) (Or.inl h224), residueMultiplier, if_pos h224, quotient]

theorem residueRank_303 (i : ℕ) :
    residueRank (91 + 144 * i) = (if i % 8 = 5 then 122 else 81) * (91 + 144 * i) := by
  let b := 91 + 144 * i
  have h224 : b % 288 ≠ 244 := by dsimp [b]; omega
  have h303 : b % 144 = 91 := by dsimp [b]; omega
  have quotient : b / 144 = i := by dsimp [b]; omega
  change residueRank b = (if i % 8 = 5 then 122 else 81) * b
  rw [residueRank_at_bottom (b := b) (Or.inr (Or.inl h303)), residueMultiplier,
    if_neg h224, if_pos h303, quotient]

theorem residueRank_314 (h : ℕ) :
    residueRank (82 + 288 * h) = (if h % 4 = 3 then 384 else 243) * (82 + 288 * h) := by
  let b := 82 + 288 * h
  have h224 : b % 288 ≠ 244 := by dsimp [b]; omega
  have h303 : b % 144 ≠ 91 := by dsimp [b]; omega
  have h314 : b % 288 = 82 := by dsimp [b]; omega
  have quotient : b / 288 = h := by dsimp [b]; omega
  change residueRank b = (if h % 4 = 3 then 384 else 243) * b
  rw [residueRank_at_bottom (b := b) (Or.inr (Or.inr h314)), residueMultiplier,
    if_neg h224, if_neg h303, if_pos h314, quotient]
  by_cases phase : h % 4 = 3
  · have marked : 3 * h % 12 = 9 := by omega
    simp [weight224, phase, marked]
  · have unmarked : 3 * h % 12 ≠ 9 := by omega
    simp [weight224, phase, unmarked]

theorem residue_agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (cb : ∀ b, 0 < b → b % 9 = 1 → Free b → Bottom b →
      TriplingAgreementBelowWith residueRank P b → (P b ↔ P (9 * b - 1)))
    {n : ℕ} (pn : 0 < n) (an : n % 9 = 1) : P n ↔ P (9 * n - 1) :=
  agreement_of_rank_change hp (M := 384) (by decide)
    (fun c _ _ => residueRank_cap c) (fun _ _ _ hb => residueRank_off_bottom hb) cb pn an

theorem residue_bottomBelow_iff_below {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} : BottomBelow_W residueRank P B ↔ TriplingAgreementBelowWith residueRank P B :=
  bottomBelow_iff_below hp (M := 384) (by decide)
    (fun c _ _ => residueRank_cap c) (fun _ _ _ hb => residueRank_off_bottom hb)

/-- The complete aligned purchase at each physical 314 parent, including index zero. -/
theorem aligned_224_gap (h : ℕ) :
    residueRank (82 + 288 * h) =
      residueRank (244 + 288 * (3 * h)) + 2 * weight224 (3 * h) := by
  let b := 82 + 288 * h
  let c := 244 + 288 * (3 * h)
  have bb : b % 288 = 82 := by dsimp [b]; omega
  have bc : c % 288 = 244 := by dsimp [c]; omega
  have b224 : b % 288 ≠ 244 := by omega
  have b303 : b % 144 ≠ 91 := by dsimp [b]; omega
  have qb : b / 288 = h := by dsimp [b]; omega
  have qc : c / 288 = 3 * h := by dsimp [c]; omega
  have mb : residueMultiplier b = 3 * weight224 (3 * h) := by
    rw [residueMultiplier, if_neg b224, if_neg b303, if_pos bb, qb]
  have mc : residueMultiplier c = weight224 (3 * h) := by
    rw [residueMultiplier, if_pos bc, qc]
  change residueRank b = residueRank c + 2 * weight224 (3 * h)
  rw [residueRank_at_bottom (b := b) (Or.inr (Or.inr bb)),
    residueRank_at_bottom (b := c) (Or.inl bc), mb, mc]
  dsimp [b, c]
  ring

theorem aligned_224_lt (h : ℕ) :
    residueRank (244 + 288 * (3 * h)) < residueRank (82 + 288 * h) := by
  have positive : 0 < weight224 (3 * h) := by unfold weight224; split <;> decide
  rw [aligned_224_gap h]
  omega

#print axioms nonbottom_step
#print axioms nonbottom_step_W
#print axioms agreement_of_rank_change
#print axioms below_of_bottomBelow
#print axioms bottomBelow_iff_below
#print axioms residueRank_cap
#print axioms residueRank_off_bottom
#print axioms residueRank_at_bottom
#print axioms residueRank_224
#print axioms residueRank_303
#print axioms residueRank_314
#print axioms residue_agreement
#print axioms residue_bottomBelow_iff_below
#print axioms aligned_224_gap
#print axioms aligned_224_lt
end CollatzConjecture.TriplingNineStackedThree

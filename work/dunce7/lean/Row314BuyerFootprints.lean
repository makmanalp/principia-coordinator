import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314SixWithoutFiveMore
import Collatz.Community.Ledger.Row314ChooseSixExtra
import Collatz.Community.Ledger.Row314CarryOne

namespace CollatzConjecture.Row314BuyerFootprints
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TariffBottom (parent)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048


abbrev Selected (v : ℕ) := Row314SixWithoutFive.Selected v ∨ Row314SixWithoutFiveMore.Selected v

def SixDonor (c : ℕ) : Prop :=
  ∃ b, Row314ChooseSixExtra.Earlier CheapSix Selected b ∧ Row314CarrySix.Edge b c

/-- Test every ticket at its physical buyer, using the maximum possible price at the donor. -/
def OneNeeds (L c : ℕ) : Prop :=
  ∃ b, Row314CarryOne.Edge b c ∧ Live b ∧ Live c ∧
    Row314MiddleFootprints.weight L c < Row314MiddleFootprints.weight L b ∧
    Row314MiddleFootprints.weight L b ≤ Row314MiddleRaise.weight (fun _ => True) L c

/-- A receipt uses either no helpers, one helper, or the physically smaller live row. -/
def Shape (b : ℕ) (S : ℕ → Prop) : Prop :=
  S=(fun _ => False) ∨ (∃ c, S=(fun n => n=c)) ∨ S=(fun n => Live n ∧ n%288=82 ∧ n<b)

noncomputable def mask (V : ℕ → ℕ) (b : ℕ) (S : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact if S n then V n else V b

private theorem masked_lt {V : ℕ → ℕ} {S : ℕ → Prop} {b c : ℕ} :
    mask V b S c < mask V b S b ↔ S c ∧ V c<V b := by
  classical
  by_cases sc : S c <;> by_cases sb : S b <;> simp [mask,sc,sb]

def Receipt (V : ℕ → ℕ) (h : ℕ) (S : ℕ → Prop) : Prop :=
  Shape (parent h) S ∧ Row314CommonRank.Paid (mask V (parent h) S) h

theorem exists_receipt {V h} (p : Row314CommonRank.Paid V h) : ∃ S, Receipt V h S := by
  rcases p with m|⟨a,j,k,o,t,eq,left,right,lt⟩|⟨c,pos,row,lt,left,right⟩|⟨cert,less⟩
  · exact ⟨fun _ => False,Or.inl rfl,Or.inl m⟩
  · let c := parent (a+2^j*(3^o*t))
    exact ⟨fun n => n=c,Or.inr (Or.inl ⟨c,rfl⟩),
      Or.inr (Or.inl ⟨a,j,k,o,t,eq,left,right,masked_lt.mpr ⟨rfl,lt⟩⟩)⟩
  · exact ⟨fun n => n=c,Or.inr (Or.inl ⟨c,rfl⟩),
      Or.inr (Or.inr (Or.inl ⟨c,pos,row,masked_lt.mpr ⟨rfl,lt⟩,left,right⟩))⟩
  exact ⟨fun n => Live n ∧ n%288=82 ∧ n<parent h,Or.inr (Or.inr rfl),
    Or.inr (Or.inr (Or.inr ⟨cert,fun c live row small =>
      masked_lt.mpr ⟨⟨live,row,small⟩,less c live row small⟩⟩))⟩

/-- Prefer the cheapest receipt shape before fixing a witness at the old caller. -/
noncomputable def support (V : ℕ → ℕ) (h : ℕ) : ℕ → Prop := by
  classical
  exact if Receipt V h (fun _ => False) then fun _ => False
    else if single : ∃ c, Receipt V h (fun n => n=c) then fun n => n=single.choose
    else fun n => Live n ∧ n%288=82 ∧ n<parent h

private theorem receipt_at {V h} (fund : Row314CommonRank.Paid V h) : Receipt V h (support V h) := by
  classical
  unfold support
  split_ifs with empty single
  · exact empty
  · exact single.choose_spec
  obtain ⟨S,Sshape,paid⟩ := exists_receipt fund
  rcases Sshape with rfl|⟨c,rfl⟩|rfl
  · exact (empty ⟨Or.inl rfl,paid⟩).elim
  · exact (single ⟨c,Or.inr (Or.inl ⟨c,rfl⟩),paid⟩).elim
  exact ⟨Or.inr (Or.inr rfl),paid⟩

def OldNeeds (L c : ℕ) : Prop := ∃ h, Row314MiddleFootprints.Explicit h ∧
  Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h ∧ support (Row314MiddleFootprints.weight L) h c ∧
  Row314MiddleFootprints.weight L c < Row314MiddleFootprints.weight L (parent h) ∧
  Row314MiddleFootprints.weight L (parent h) ≤ Row314MiddleRaise.weight (fun _ => True) L c

def Blocked (L c : ℕ) : Prop := SixDonor c ∨ (OneNeeds L c ∨ OldNeeds L c) ∨
  Row314RaisedFiveLower.MiddleImages c ∨ Row314MiddleLegacy.Legacy c

def Allowed (L c : ℕ) : Prop := Row314MiddleFootprints.Allowed c ∨ ¬Blocked L c
abbrev Promoted (L : ℕ) := Row314MiddleRaise.Promoted (Allowed L)
def Kept (L b : ℕ) : Prop := Row314StratifiedPrice.Keep LowDonors Donors b ∧ ¬Promoted L b
noncomputable abbrev weight (L : ℕ) := Row314MiddleRaise.weight (Allowed L) L
abbrev Remaining (L : ℕ) (P : ℕ → Prop) := Row314TariffBottom.Sparse (weight L) Shield (Kept L) Checked P

theorem weight_mono {E F : ℕ → Prop} (rel : ∀ b, E b → F b) (L b : ℕ) :
    Row314MiddleRaise.weight E L b ≤ Row314MiddleRaise.weight F L b := by
  by_cases hit : Row314MiddleRaise.Promoted E b
  · have hF : Row314MiddleRaise.Promoted F b :=
      ⟨hit.1, hit.2.1, hit.2.2.1, hit.2.2.2.1, rel _ hit.2.2.2.2⟩
    by_cases live : Live b ∧ b%288=82
    · simp only [Row314MiddleRaise.weight, Row314TariffBottom.weight,
        ThreeRow314Price.at_open314 live.1 live.2,Row314MiddleRaise.on hit,Row314MiddleRaise.on hF,le_refl]
    simp only [Row314MiddleRaise.weight,Row314TariffBottom.weight,ThreeRow314Price.at_protected live,le_refl]
  rw [Row314MiddleRaise.weight_eq hit]
  exact Row314MiddleRaise.weight_le F L b

private theorem keep_old {L b : ℕ} (k : Kept L b) : Row314MiddleFootprints.Kept b := by
  refine ⟨k.1, fun p => k.2 ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,Or.inl p.2.2.2.2⟩⟩

private theorem old_six {c : ℕ} (hit : SixDonor c) : Row314MiddleFootprints.SixDonor c := by
  obtain ⟨b,early,edge⟩ := hit
  refine ⟨b,?_,edge⟩
  rcases early with cheap|miss
  · exact Or.inl cheap
  exact Or.inr (fun selected => miss (Or.inl selected))

private theorem fixed {L b : ℕ} (old : ¬Row314MiddleFootprints.Allowed b)
    (hit : Blocked L b) : ¬Promoted L b := fun p => p.2.2.2.2.elim old (fun free => free hit)

private theorem six {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (family : h%16=3) (live : Live (parent h)) (below : TriplingAgreementBelowWith (weight L) P (parent h)) : Q P (parent h) := by
  apply Row314ChooseSixExtra.paid (R:=CheapSix) (X:=Donors) (H:=Selected) (L:=L) _ _ inv family live below
  · intro b c edge alive earliest less
    have old := Row314CarrySixShield.order (R:=CheapSix) (X:=Donors) (L:=L)
      (fun a _ e res => Or.inr (Or.inl ⟨res,a,e⟩)) b c edge alive less
    have kept : SixDonor c := ⟨b,earliest,edge⟩
    change Row314MiddleRaise.weight (Allowed L) L c < Row314MiddleRaise.weight (Allowed L) L b
    rw [Row314MiddleRaise.weight_eq (fixed (L:=L) (fun free => free (Or.inl (old_six kept))) (Or.inl kept)) L]
    exact old.trans_le (Row314MiddleRaise.weight_le (Allowed L) L b)
  · intro v sel off active lt
    have amount := Row314MiddleMenus.expensive (E:=Allowed L) (b:=946+4608*v) (by omega) off
    rcases sel with a|a
    · exact Row314SixWithoutFive.paid (Row314MiddleMenus.no_five (Allowed L)) inv a active amount lt
    exact Row314SixWithoutFiveMore.paid (Row314MiddleMenus.no_five (Allowed L)) inv a active amount lt

private theorem weight_fixed {L c} (blocked : Blocked L c) :
    weight L c = Row314MiddleFootprints.weight L c := by
  classical
  have hiff : Row314MiddleRaise.Promoted (Allowed L) c ↔ Row314MiddleFootprints.Promoted c := by
    constructor
    · intro t
      exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.elim id (fun no => (no blocked).elim)⟩
    intro t
    exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,Or.inl t.2.2.2.2⟩
  by_cases liveRow : Live c ∧ c%288=82
  · simp only [weight,Row314MiddleFootprints.weight,Row314MiddleRaise.weight,Row314TariffBottom.weight,
      ThreeRow314Price.at_open314 liveRow.1 liveRow.2,Row314MiddleRaise.price]
    change (if Row314MiddleRaise.Promoted (Allowed L) c then _ else _) * c =
      (if Row314MiddleFootprints.Promoted c then _ else _) * c
    rw [propext hiff]
  simp only [weight,Row314MiddleFootprints.weight,Row314MiddleRaise.weight,Row314TariffBottom.weight,
    ThreeRow314Price.at_protected liveRow]

private theorem own {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (family : h%2=0) (outside : ¬Shield (parent h)) (live : Live (parent h))
    (below : TriplingAgreementBelowWith (weight L) P (parent h)) : Q P (parent h) := by
  classical
  apply Row314CarryOne.paid (L:=L) _ inv family outside live below
  intro b c edge lb lc lt
  have up : Row314MiddleFootprints.weight L b ≤ weight L b := weight_mono (fun _ a => Or.inl a) L b
  by_cases need : Row314MiddleFootprints.weight L b ≤ Row314MiddleRaise.weight (fun _ => True) L c
  · have blocked : Blocked L c := Or.inr (Or.inl (Or.inl ⟨b,edge,lb,lc,lt,need⟩))
    exact (weight_fixed blocked).trans_lt (lt.trans_le up)
  exact (weight_mono (F:=fun _ => True) (E:=Allowed L) (fun _ _ => trivial) L c).trans_lt ((Nat.lt_of_not_ge need).trans_le up)
private theorem purchases {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Purchases (weight L) Shield (Kept L) Checked P := by
  constructor
  · exact six inv
  · exact own inv
  · intro h family _ outside live below
    exact Row314MiddleRaise.comp_five inv family outside live below
  · intro h tight named _
    apply Row314MiddleLegacy.paid (E:=Allowed L) inv (fun _ h => fixed (fun e => e (Or.inr (Or.inr (Or.inr h)))) (Or.inr (Or.inr (Or.inr h)))) _ named
    rcases tight with one|⟨five,kept⟩
    · exact Or.inl one
    exact Or.inr ⟨five,kept.1⟩
  intro h named live below
  rcases named with cheap|splice|inside|⟨v,rfl,direct|virtual⟩
  · by_cases held : Shield (parent h)
    · exact Row314CheapFlex.cheap_paid inv (Row314MiddleMenus.cheap (Allowed L) L) cheap
        (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset held)) live below
    exact own inv h (cheap_even cheap) held live below
  · by_cases held : Shield (parent h)
    · exact Row314CheapFlex.splice_paid inv (Row314MiddleMenus.cheap (Allowed L) L) splice
        (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset held)) live below
    exact own inv h (splice_even splice) held live below
  · by_cases held : Shield (parent h)
    · exact Row314ConditionalInterior.paid (Row314MiddleMenus.interior (Allowed L) L) inv inside held live below
    exact own inv h (interior_even inside) held live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    exact Row314RaisedFiveDirectPlus.covered inv (Row314MiddleDirectMenu.menu (E:=Allowed L) (fun _ h => fixed (fun e => e (Or.inr (Or.inr (Or.inl h)))) (Or.inr (Or.inr (Or.inl h)))))
      (fun _ h => Or.inr (Or.inr (Or.inl h))) direct live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    exact Row314MiddleMenus.virtual inv virtual live below

def Explicit (L h : ℕ) : Prop := Row314TariffBottom.Tight Shield (Kept L) h ∧
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h

theorem explicit_subset {L h : ℕ} (hit : Explicit L h) : Row314MiddleFootprints.Explicit h := by
  obtain ⟨tight,sp,six,extra⟩ := hit
  refine ⟨?_,sp,six,extra⟩
  rcases tight with one|⟨five,kept⟩
  · exact Or.inl one
  exact Or.inr ⟨five,keep_old kept⟩

theorem paid_at_caller {L h} (caller : Row314MiddleFootprints.Explicit h)
    (oldPaid : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h) :
    Row314CommonRank.Paid (weight L) h := by
  apply Row314GradedTransport.paid_of_order _ (receipt_at oldPaid).2
  intro c cheap
  obtain ⟨used,lt⟩ := masked_lt.mp cheap
  have up : Row314MiddleFootprints.weight L (parent h) ≤ weight L (parent h) :=
    weight_mono (fun _ a => Or.inl a) L _
  by_cases need : Row314MiddleFootprints.weight L (parent h) ≤ Row314MiddleRaise.weight (fun _ => True) L c
  · have protect : OldNeeds L c := ⟨h,caller,oldPaid,used,lt,need⟩
    rw [weight_fixed (Or.inr (Or.inl (Or.inr protect)) : Blocked L c)]
    exact lt.trans_le up
  exact (weight_mono (E:=Allowed L) (F:=fun _ => True) (fun _ _ => trivial) L c).trans_lt
    ((Nat.lt_of_not_ge need).trans_le up)

theorem unpaid_subset {L h} (hit : Explicit L h ∧ ¬ Row314CommonRank.Paid (weight L) h) :
    Row314MiddleFootprints.Explicit h ∧ ¬ Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h :=
  ⟨explicit_subset hit.1,fun p => hit.2 (paid_at_caller (explicit_subset hit.1) p)⟩

/-- The ordinary companion-five survivors can only belong to the floor or to a documented helper purchase. -/
theorem kept_reason {L h : ℕ} (five : h%8=7) (notSpecial : h%32768≠20871) (keep : Kept L (parent h)) :
    Row314StratifiedPrice.Floor LowDonors (parent h) ∨
    (Row314StratifiedPrice.Middle (parent h) ∧ Blocked L (parent h)) := by
  classical
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep.1 with low|mid
  · exact Or.inl low
  by_cases floor : Row314StratifiedPrice.Floor LowDonors (parent h)
  · exact Or.inl floor
  refine Or.inr ⟨mid,?_⟩
  by_contra free
  apply keep.2
  refine ⟨by unfold parent; omega,?_,mid,floor,Or.inr free⟩
  unfold Row314OwnThreeFourFive.Raised parent
  omega

theorem collatz_iff_remaining {L : ℕ} (big : 2^77<L) : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  Row314TariffBottom.collatz_iff_sparse big (Row314MiddleRaise.protected_tariff (Allowed L)) (purchases invariant)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (Row314MiddleRaise.protected_tariff (Allowed L)) (purchases invariant)

#print axioms kept_reason
#print axioms paid_at_caller
#print axioms unpaid_subset
#print axioms explicit_subset
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314BuyerFootprints

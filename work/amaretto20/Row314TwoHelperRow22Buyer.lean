import Collatz.Community.Ledger.TwoHelperIndependentFloor
import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.TwoHelperBook
namespace CollatzConjecture.Row314TwoHelperRow22Buyer
open Row314FootRank Row314IndependentOwnOne
open Row314TwoFamilyIndependentOne (SixDonor)
open RebookedCrossedCuts (separated excludes)
open ThreeHeightSixGateCertificates (Form Gate value)
set_option maxRecDepth 36000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Raw two-helper row 22 (`TwoHelperBook.row 22`) on the piece t = 218+768u.
Source: notes n-96210f4d48 and n-ff58a912e8 (Dunce7, Fable 5.2).
The E-helper is shielded for every u; the D-helper is shielded whenever its
companion-six buyer `buyerD u` is in R.  The purchase is then made at
`TwoHelperCatalogCarry.W` and at `Row314MiddleRaise.weight Ex L` for every Ex (R = CheapSix);
with Ex = `Row314BuyerFootprints.Allowed L` this is exactly `Row314BuyerFootprints.weight L`
(an abbrev), the Buyer weight of the 16:14 steer.
Unconditionally paid: u ≡ 26 mod 32 (t ≡ 20186 mod 24576) and u ≡ 66, 294, 435 mod 1024.
Not covered here: u with `buyerD u` outside CheapSix (e.g. u = 0).
-/

def B (u : ℕ) := 528926807602+1855425871872*u
def D (u : ℕ) := 7446431890+26121388032*u
def E (u : ℕ) := 282412824274+990677827584*u
def buyerD (u : ℕ) := 18848780722+66119763456*u

theorem alignB (u : ℕ) : TwoHelperBook.B 22 (218+768*u) = B u := by
  have b : (TwoHelperBook.row 22).b = 2256442930 := by decide +kernel
  have s : (TwoHelperBook.row 22).bs = 2415919104 := by decide +kernel
  unfold TwoHelperBook.B B; rw [b,s]; ring
theorem alignD (u : ℕ) : TwoHelperBook.D 22 (218+768*u) = D u := by
  have b : (TwoHelperBook.row 22).d = 31767058 := by decide +kernel
  have s : (TwoHelperBook.row 22).ds = 34012224 := by decide +kernel
  unfold TwoHelperBook.D D; rw [b,s]; ring
theorem alignE (u : ℕ) : TwoHelperBook.E 22 (218+768*u) = E u := by
  have b : (TwoHelperBook.row 22).e = 1204795090 := by decide +kernel
  have s : (TwoHelperBook.row 22).es = 1289945088 := by decide +kernel
  unfold TwoHelperBook.E E; rw [b,s]; ring

/-! The E-helper: Legacy seed at gate b243_89[10], edge Book.b243_89, buyer a SixDonor. -/
def paramE (u : ℕ) := 18681+65536*u
def buyerE (u : ℕ) := 20919468466+73383542784*u
def ticketE (u : ℕ) := 2215+7776*u

theorem receiptE (u : ℕ) : SixDonor (buyerE u) := by
  refine ⟨by unfold buyerE;omega,replace729_515,Row314TwoFamilyIndependentOne.Used.breplace729_515,
    replace729_515[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE u,?_⟩
  change buyerE u=16105906+9437184*ticketE u
  unfold buyerE ticketE;omega

theorem shieldE {R : ℕ→Prop} (includes : ∀ n, SixDonor n → R n) (u : ℕ) :
    Row314CarrySixShield.Shield R (E u) := by
  have g : E u=20665810+15116544*paramE u := by unfold E paramE;omega
  have d : buyerE u=1530802+1119744*paramE u := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b243_89,.of243_89,by decide +kernel,
      b243_89[10]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E u)%15116544=20665810%15116544
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE u,includes _ (receiptE u),_,_,Row314CarrySix.Book.b243_89,
      b243_89[10]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE u,d,g⟩

/-! The D-helper: WideSix seed at book36[0] (Foot via b81_28[0]), edge Book.w36, buyer `buyerD u`. -/
def paramD (u : ℕ) := 620+2187*u
def footD (u : ℕ) := 50498+177147*u

theorem shieldD {R : ℕ→Prop} (u : ℕ) (on : R (buyerD u)) :
    Row314CarrySixShield.Shield R (D u) := by
  have g : D u=41191570+11943936*paramD u := by unfold D paramD;omega
  have f : D u=198802+147456*footD u := by unfold D footD;omega
  have d : buyerD u=104266162+30233088*paramD u := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inr; apply Or.inl
    refine ⟨by unfold D;omega,?_,Row314WideSix.book36,Row314WideSix.Chosen.b36,
      Row314WideSix.book36[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD u,g⟩
    refine ⟨b81_28,.of81_28,b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D u)%147456=198802%147456
    rw [f];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD u,on,_,_,Row314CarrySix.Book.w36,
      Row314WideSix.book36[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD u,d,g⟩

/-! Four classes of u on which the D-buyer is itself a SixDonor. -/
theorem receiptD_26 (w : ℕ) : SixDonor (buyerD (26+32*w)) := by
  refine ⟨by unfold buyerD;omega,replace729_92,Row314TwoFamilyIndependentOne.Used.breplace729_92,
    replace729_92[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),436529+531441*w,?_⟩
  change buyerD (26+32*w)=4484530+3981312*(436529+531441*w)
  unfold buyerD;omega

theorem receiptD_66 (w : ℕ) : SixDonor (buyerD (66+1024*w)) := by
  refine ⟨by unfold buyerD;omega,replace2187_2059,Row314TwoFamilyIndependentOne.Used.breplace2187_2059,
    replace2187_2059[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),103200+1594323*w,?_⟩
  change buyerD (66+1024*w)=124919218+42467328*(103200+1594323*w)
  unfold buyerD;omega

theorem receiptD_294 (w : ℕ) : SixDonor (buyerD (294+1024*w)) := by
  refine ⟨by unfold buyerD;omega,Row314JointOwnOne.tickets81_24,Row314TwoFamilyIndependentOne.Used.btickets81_24,
    Row314JointOwnOne.tickets81_24[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),4123699+14348907*w,?_⟩
  change buyerD (294+1024*w)=6124978+4718592*(4123699+14348907*w)
  unfold buyerD;omega

theorem receiptD_435 (w : ℕ) : SixDonor (buyerD (435+1024*w)) := by
  refine ⟨by unfold buyerD;omega,replace243_129,Row314TwoFamilyIndependentOne.Used.breplace243_129,
    replace243_129[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),6099476+14348907*w,?_⟩
  change buyerD (435+1024*w)=7226290+4718592*(6099476+14348907*w)
  unfold buyerD;omega

/-! Residues of the caller and helpers. -/
theorem residues (u : ℕ) : D u%576=82 ∧ E u%576=82 ∧ B u%2304=2098 ∧ B u%9437184=955954 ∧
    0<D u ∧ D u%9=1 ∧ 0<E u ∧ E u%9=1 ∧ D u<B u ∧ E u<B u := by
  unfold D E B; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem ordinary (u : ℕ) : ¬Row314OwnThreeFourFive.Raised (B u) := by
  have w := (residues u).2.2.2.1
  unfold Row314OwnThreeFourFive.Raised; omega

private theorem fund {W : ℕ→ℕ} {u : ℕ} (d : W (D u) = 2^30*D u) (e : W (E u) = 2^30*E u)
    (b : 2^65*B u ≤ W (B u)) : max (W (D u)) (W (E u)) < W (B u) := by
  obtain ⟨-,-,-,-,-,-,-,-,dl,el⟩ := residues u
  have up : 2^30*B u ≤ 2^65*B u := Nat.mul_le_mul_right _ (by decide)
  rw [d,e]
  exact max_lt ((Nat.mul_lt_mul_of_pos_left dl (by decide)).trans_le (up.trans b))
    ((Nat.mul_lt_mul_of_pos_left el (by decide)).trans_le (up.trans b))

private theorem path (u : ℕ) :
    TwoHelperPath.Path (B u) (D u) (E u) (TwoHelperBook.row 22).da (TwoHelperBook.row 22).ea := by
  have c := TwoHelperBook.contacts 22 (218+768*u)
  rwa [alignB,alignD,alignE] at c

/-! (4) The purchase at the catalogue-carry weight, conditional on the D-buyer. -/
theorem buys {R A X : ℕ→Prop} (G : ℕ→ℕ) (L : ℕ) (includes : ∀ n, SixDonor n → R n)
    (u : ℕ) {P : ℕ→Prop} (on : R (buyerD u)) (inv : ∀ n,P n↔P (shortcutStep n))
    (off : ¬Row314StratifiedPrice.Floor A (B u))
    (below : TriplingAgreementBelowWith (TwoHelperCatalogCarry.W R A X G L) P (B u)) :
    TwoHelperRankReplay.Q P (B u) := by
  obtain ⟨dr,er,five,-,dp,d9,ep,e9,-,-⟩ := residues u
  exact TwoHelperPath.buy inv (path u) dp d9 ep e9
    (fund (TwoHelperCatalogCarry.at_one G L _ dr (shieldD u on))
      (TwoHelperCatalogCarry.at_one G L _ er (shieldE includes u))
      (TwoHelperCatalogCarry.at_five_off_floor G L _ five (ordinary u) off)) below

/-! Non-floor: the caller ray is separated from every LowDonors registry ray. -/
def Clean (a m : ℕ) := separated 528926807602 1855425871872 a m
instance (a m : ℕ) : Decidable (Clean a m) := by unfold Clean; infer_instance

theorem misses {a m : ℕ} (clean : Clean a m) (u v : ℕ) : B u ≠ a+m*v :=
  TwoHelperLedgerCuts.different clean u v

private theorem called_tests {f : Form} {gs : List Gate} (p : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g => decide (Clean g.form.constant g.form.slope))=true := by
  cases p <;> decide +kernel
private theorem interior_tests {rs : List Row314FootInterior.Receipt} (p : Row314JointInterior.PathData rs) :
    rs.all (fun r => decide (Clean r.gate.form.constant r.gate.form.slope))=true := by
  cases p <;> decide +kernel
private theorem virtual_tests {gs : List Gate} {a d : ℕ} (p : Row314VirtualLocalRays.Used gs a d) :
    gs.all (fun g => decide (Clean (g.form.constant+g.form.slope*a) (g.form.slope*d)))=true := by
  cases p <;> decide +kernel
private theorem direct_form {n : ℕ} (p : Row314DirectSupport.Donors n) :
    ∃ a m u, Clean a m ∧ n=a+m*u := by
  cases p with
  | gate0 t => exact ⟨31129325362,19327352832,t,by decide +kernel,rfl⟩
  | gate1 t => exact ⟨102956847922,57982058496,t,by decide +kernel,rfl⟩
  | gate2 t => exact ⟨64302142258,57982058496,t,by decide +kernel,rfl⟩
  | gate3 t => exact ⟨132185465650,77309411328,t,by decide +kernel,rfl⟩
  | gate4 t => exact ⟨810292663090,463856467968,t,by decide +kernel,rfl⟩
  | gate5 t => exact ⟨14296163122,9663676416,t,by decide +kernel,rfl⟩
  | gate6 t => exact ⟨655673840434,463856467968,t,by decide +kernel,rfl⟩
  | gate7 t => exact ⟨83629495090,57982058496,t,by decide +kernel,rfl⟩
  | gate8 t => exact ⟨501055017778,463856467968,t,by decide +kernel,rfl⟩
  | gate9 t => exact ⟨678889313074,463856467968,t,by decide +kernel,rfl⟩
  | gate10 t => exact ⟨833508135730,463856467968,t,by decide +kernel,rfl⟩
  | gate11 t => exact ⟨524270490418,463856467968,t,by decide +kernel,rfl⟩
  | gate12 t => exact ⟨136054711090,77309411328,t,by decide +kernel,rfl⟩

theorem no_low (u : ℕ) : ¬Row314LocalizedFootprints.LowDonors (B u) := by
  rintro (called|inside|direct|virtual)
  · obtain ⟨f,gs,reg,g,mem,v,_,eq⟩:=called
    have clean:=of_decide_eq_true (List.all_eq_true.mp (called_tests reg) g mem)
    exact misses clean u v eq
  · obtain ⟨rs,reg,r,mem,eq⟩:=inside
    have clean:=of_decide_eq_true (List.all_eq_true.mp (interior_tests reg) r mem)
    exact excludes clean u eq
  · obtain ⟨a,m,v,clean,eq⟩:=direct_form direct
    exact misses clean u v eq
  obtain ⟨gs,a,d,reg,g,mem,v,eq⟩:=virtual
  have clean:=of_decide_eq_true (List.all_eq_true.mp (virtual_tests reg) g mem)
  apply misses clean u v
  rw [eq]
  unfold value
  ring

theorem no_floor (u : ℕ) : ¬Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (B u) := by
  rintro (low|⟨v,eq,_⟩|⟨v,eq,_⟩)
  · exact no_low u low
  · apply misses (a:=82+288*127) (m:=288*288) (by decide +kernel) u v
    rw [eq]
    change 82+288*(127+288*v) = _
    ring
  · apply misses (a:=82+288*1007) (m:=288*1728) (by decide +kernel) u v
    rw [eq]
    change 82+288*(1007+1728*v) = _
    ring

/-! (5) The purchase at the Buyer weight (R = CheapSix), conditional on the D-buyer. -/
theorem buys_buyer (Ex : ℕ→Prop) (L u : ℕ) {P : ℕ→Prop}
    (on : Row314TwoFamilyIndependentFootprints.CheapSix (buyerD u)) (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight Ex L) P (B u)) :
    TwoHelperRankReplay.Q P (B u) := by
  obtain ⟨dr,er,five,-,dp,d9,ep,e9,-,-⟩ := residues u
  have helper {n : ℕ} (one : n%576=82) (sh : Row314CarrySixShield.Shield Row314TwoFamilyIndependentFootprints.CheapSix n) :
      Row314MiddleRaise.weight Ex L n = 2^30*n :=
    (Row314MiddleRaise.weight_eq (E:=Ex) (b:=n) (fun h => by have := h.1; omega) L).trans
      (TwoHelperCatalogCarry.at_one (R:=Row314TwoFamilyIndependentFootprints.CheapSix)
        (A:=Row314LocalizedFootprints.LowDonors) (X:=Row314TwoFamilyIndependentFootprints.Donors)
        Row314OwnOneFullGradeTable.grade L n one sh)
  have caller : 2^65*B u ≤ Row314MiddleRaise.weight Ex L (B u) :=
    (TwoHelperCatalogCarry.at_five_off_floor (R:=Row314TwoFamilyIndependentFootprints.CheapSix)
        (A:=Row314LocalizedFootprints.LowDonors) (X:=Row314TwoFamilyIndependentFootprints.Donors)
        Row314OwnOneFullGradeTable.grade L _ five (ordinary u) (no_floor u)).trans
      (Row314MiddleRaise.weight_le _ L _)
  exact TwoHelperPath.buy inv (path u) dp d9 ep e9
    (fund (helper dr (shieldD u on)) (helper er (shieldE (fun _ h => Or.inl h) u)) caller) below

/-- Unconditional on the annulus t ≡ 20186 mod 24576 (u = 26+32w): the buyer is a SixDonor. -/
theorem buys_buyer_annulus (Ex : ℕ→Prop) (L w : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight Ex L) P (B (26+32*w))) :
    TwoHelperRankReplay.Q P (B (26+32*w)) :=
  buys_buyer Ex L _ (Or.inl (receiptD_26 w)) inv below

theorem buys_buyer_66 (Ex : ℕ→Prop) (L w : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight Ex L) P (B (66+1024*w))) :
    TwoHelperRankReplay.Q P (B (66+1024*w)) :=
  buys_buyer Ex L _ (Or.inl (receiptD_66 w)) inv below

theorem buys_buyer_294 (Ex : ℕ→Prop) (L w : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight Ex L) P (B (294+1024*w))) :
    TwoHelperRankReplay.Q P (B (294+1024*w)) :=
  buys_buyer Ex L _ (Or.inl (receiptD_294 w)) inv below

theorem buys_buyer_435 (Ex : ℕ→Prop) (L w : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight Ex L) P (B (435+1024*w))) :
    TwoHelperRankReplay.Q P (B (435+1024*w)) :=
  buys_buyer Ex L _ (Or.inl (receiptD_435 w)) inv below

/-- The annulus in the book's own parameter: t = 20186+24576w. -/
theorem annulus_book (w : ℕ) : TwoHelperBook.B 22 (20186+24576*w) = B (26+32*w) := by
  rw [show 20186+24576*w = 218+768*(26+32*w) by ring, alignB]

#print axioms shieldE
#print axioms shieldD
#print axioms buys
#print axioms no_floor
#print axioms buys_buyer
#print axioms buys_buyer_annulus
end CollatzConjecture.Row314TwoHelperRow22Buyer

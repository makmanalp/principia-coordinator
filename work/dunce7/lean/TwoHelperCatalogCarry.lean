import Collatz.Community.Ledger.TwoHelperCatalog
import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
namespace CollatzConjecture.TwoHelperCatalogCarry
open Row314FootRank Row314IndependentOwnOne
open Row314TwoFamilyIndependentOne (SixDonor)
set_option maxRecDepth 36000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

namespace Ray3
def D (t : ℕ) := 7336584688547267218+25271367137715290112*t
def E (t : ℕ) := 58692677508378137746+202170937101722320896*t

def paramD (t : ℕ) := 97176560937+334731302496*t
def buyerD (t : ℕ) := 108812871052062130+374813367582081024*t
def ticketD (t : ℕ) := 27330907763+94143178827*t

theorem shieldD {R : ℕ→Prop} (t : ℕ) (on : R (buyerD t)) :
    Row314CarrySixShield.Shield R (D t) := by
  have g : D t=149815954+75497472*paramD t := by unfold D paramD;omega
  have d : buyerD t=2222002+1119744*paramD t := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b243_239,.of243_239,by decide +kernel,
      b243_239[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D t)%75497472=149815954%75497472
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD t,on,_,_,Row314CarrySix.Book.b243_239,
      b243_239[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD t,d,g⟩

theorem receiptD (t : ℕ) : SixDonor (buyerD t) := by
  refine ⟨by unfold buyerD;omega,replace729_65,Row314TwoFamilyIndependentOne.Used.breplace729_65,
    replace729_65[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketD t,?_⟩
  change buyerD t=4337074+3981312*ticketD t
  unfold buyerD ticketD;omega

def paramE (t : ℕ) := 97176560937+334731302496*t
def buyerE (t : ℕ) := 108812871052062130+374813367582081024*t
def ticketE (t : ℕ) := 27330907763+94143178827*t

theorem shieldE {R : ℕ→Prop} (t : ℕ) (on : R (buyerE t)) :
    Row314CarrySixShield.Shield R (E t) := by
  have g : E t=1198527634+603979776*paramE t := by unfold E paramE;omega
  have d : buyerE t=2222002+1119744*paramE t := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b243_239,.of243_239,by decide +kernel,
      b243_239[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E t)%603979776=1198527634%603979776
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE t,on,_,_,Row314CarrySix.Book.b243_239,
      b243_239[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE t,d,g⟩

theorem receiptE (t : ℕ) : SixDonor (buyerE t) := by
  refine ⟨by unfold buyerE;omega,replace729_65,Row314TwoFamilyIndependentOne.Used.breplace729_65,
    replace729_65[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE t,?_⟩
  change buyerE t=4337074+3981312*ticketE t
  unfold buyerE ticketE;omega
end Ray3

namespace Ray7
def D (t : ℕ) := 632549744414866+1521681143169024*t
def E (t : ℕ) := 355809231233362+855945643032576*t

def paramD (t : ℕ) := 8378421+20155392*t
def buyerD (t : ℕ) := 9381688714162+22568879259648*t
def ticketD (t : ℕ) := 73637+177147*t

theorem shieldD {R : ℕ→Prop} (t : ℕ) (on : R (buyerD t)) :
    Row314CarrySixShield.Shield R (D t) := by
  have g : D t=139563154+75497472*paramD t := by unfold D paramD;omega
  have d : buyerD t=2069938+1119744*paramD t := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b243_206,.of243_206,by decide +kernel,
      b243_206[11]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D t)%75497472=139563154%75497472
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD t,on,_,_,Row314CarrySix.Book.b243_206,
      b243_206[11]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD t,d,g⟩

theorem receiptD (t : ℕ) : SixDonor (buyerD t) := by
  refine ⟨by unfold buyerD;omega,replace243_117,Row314TwoFamilyIndependentOne.Used.breplace243_117,
    replace243_117[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketD t,?_⟩
  change buyerD t=188818354+127401984*ticketD t
  unfold buyerD ticketD;omega

def paramE (t : ℕ) := 8378421+20155392*t
def buyerE (t : ℕ) := 9381688714162+22568879259648*t
def ticketE (t : ℕ) := 73637+177147*t

theorem shieldE {R : ℕ→Prop} (t : ℕ) (on : R (buyerE t)) :
    Row314CarrySixShield.Shield R (E t) := by
  have g : E t=78504274+42467328*paramE t := by unfold E paramE;omega
  have d : buyerE t=2069938+1119744*paramE t := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b243_206,.of243_206,by decide +kernel,
      b243_206[10]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E t)%42467328=78504274%42467328
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE t,on,_,_,Row314CarrySix.Book.b243_206,
      b243_206[10]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE t,d,g⟩

theorem receiptE (t : ℕ) : SixDonor (buyerE t) := by
  refine ⟨by unfold buyerE;omega,replace243_117,Row314TwoFamilyIndependentOne.Used.breplace243_117,
    replace243_117[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE t,?_⟩
  change buyerE t=188818354+127401984*ticketE t
  unfold buyerE ticketE;omega
end Ray7

namespace Ray17
def D (t : ℕ) := 978549776197501536658+2729307650873251332096*t
def E (t : ℕ) := 7828398209580012293266+21834461206986010656768*t

def paramD (t : ℕ) := 12961358178952+36150980669568*t
def buyerD (t : ℕ) := 43540209158201820082+121439531096594251776*t
def ticketD (t : ℕ) := 24606328417856+68630377364883*t

theorem shieldD {R : ℕ→Prop} (t : ℕ) (on : R (buyerD t)) :
    Row314CarrySixShield.Shield R (D t) := by
  have g : D t=101927314+75497472*paramD t := by unfold D paramD;omega
  have d : buyerD t=4535218+3359232*paramD t := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b729_255,.of729_255,by decide +kernel,
      b729_255[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D t)%75497472=101927314%75497472
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD t,on,_,_,Row314CarrySix.Book.b729_255,
      b729_255[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD t,d,g⟩

theorem receiptD (t : ℕ) : SixDonor (buyerD t) := by
  refine ⟨by unfold buyerD;omega,replace729_547,Row314TwoFamilyIndependentOne.Used.breplace729_547,
    replace729_547[30]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketD t,?_⟩
  change buyerD t=1328050+1769472*ticketD t
  unfold buyerD ticketD;omega

def paramE (t : ℕ) := 12961358178952+36150980669568*t
def buyerE (t : ℕ) := 43540209158201820082+121439531096594251776*t
def ticketE (t : ℕ) := 24606328417856+68630377364883*t

theorem shieldE {R : ℕ→Prop} (t : ℕ) (on : R (buyerE t)) :
    Row314CarrySixShield.Shield R (E t) := by
  have g : E t=815418514+603979776*paramE t := by unfold E paramE;omega
  have d : buyerE t=4535218+3359232*paramE t := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b729_255,.of729_255,by decide +kernel,
      b729_255[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E t)%603979776=815418514%603979776
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE t,on,_,_,Row314CarrySix.Book.b729_255,
      b729_255[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE t,d,g⟩

theorem receiptE (t : ℕ) : SixDonor (buyerE t) := by
  refine ⟨by unfold buyerE;omega,replace729_547,Row314TwoFamilyIndependentOne.Used.breplace729_547,
    replace729_547[30]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE t,?_⟩
  change buyerE t=1328050+1769472*ticketE t
  unfold buyerE ticketE;omega
end Ray17

namespace Ray22
def D (t : ℕ) := 2651930860114+13374150672384*t
def E (t : ℕ) := 100576933361362+507227047723008*t

def paramD (t : ℕ) := 111014+559872*t
def buyerD (t : ℕ) := 372927777202+1880739938304*t
def ticketD (t : ℕ) := 3900+19683*t

theorem shieldD {R : ℕ→Prop} (t : ℕ) (on : R (buyerD t)) :
    Row314CarrySixShield.Shield R (D t) := by
  have g : D t=42637906+23887872*paramD t := by unfold D paramD;omega
  have d : buyerD t=5995954+3359232*paramD t := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b729_572,.of729_572,by decide +kernel,
      b729_572[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D t)%23887872=42637906%23887872
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD t,on,_,_,Row314CarrySix.Book.b729_572,
      b729_572[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD t,d,g⟩

theorem receiptD (t : ℕ) : SixDonor (buyerD t) := by
  refine ⟨by unfold buyerD;omega,replace729_655,Row314TwoFamilyIndependentOne.Used.breplace729_655,
    replace729_655[17]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketD t,?_⟩
  change buyerD t=276974002+95551488*ticketD t
  unfold buyerD ticketD;omega

def paramE (t : ℕ) := 111014+559872*t
def buyerE (t : ℕ) := 372927777202+1880739938304*t
def ticketE (t : ℕ) := 3900+19683*t

theorem shieldE {R : ℕ→Prop} (t : ℕ) (on : R (buyerE t)) :
    Row314CarrySixShield.Shield R (E t) := by
  have g : E t=1617082066+905969664*paramE t := by unfold E paramE;omega
  have d : buyerE t=5995954+3359232*paramE t := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b729_572,.of729_572,by decide +kernel,
      b729_572[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E t)%905969664=1617082066%905969664
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE t,on,_,_,Row314CarrySix.Book.b729_572,
      b729_572[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE t,d,g⟩

theorem receiptE (t : ℕ) : SixDonor (buyerE t) := by
  refine ⟨by unfold buyerE;omega,replace729_655,Row314TwoFamilyIndependentOne.Used.breplace729_655,
    replace729_655[17]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE t,?_⟩
  change buyerE t=276974002+95551488*ticketE t
  unfold buyerE ticketE;omega
end Ray22

namespace Ray28
def D (t : ℕ) := 847677971986027282+22463437455746924544*t
def E (t : ℕ) := 6781423775888218258+179707499645975396352*t

def paramD (t : ℕ) := 5613949377+148769467776*t
def buyerD (t : ℕ) := 18858558397760434+499751156776108032*t
def ticketD (t : ℕ) := 10657732022+282429536481*t

theorem shieldD {R : ℕ→Prop} (t : ℕ) (on : R (buyerD t)) :
    Row314CarrySixShield.Shield R (D t) := by
  have g : D t=187077394+150994944*paramD t := by unfold D paramD;omega
  have d : buyerD t=4161970+3359232*paramD t := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b729_174,.of729_174,by decide +kernel,
      b729_174[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D t)%150994944=187077394%150994944
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD t,on,_,_,Row314CarrySix.Book.b729_174,
      b729_174[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD t,d,g⟩

theorem receiptD (t : ℕ) : SixDonor (buyerD t) := by
  refine ⟨by unfold buyerD;omega,replace729_547,Row314TwoFamilyIndependentOne.Used.breplace729_547,
    replace729_547[30]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketD t,?_⟩
  change buyerD t=1328050+1769472*ticketD t
  unfold buyerD ticketD;omega

def paramE (t : ℕ) := 5613949377+148769467776*t
def buyerE (t : ℕ) := 18858558397760434+499751156776108032*t
def ticketE (t : ℕ) := 10657732022+282429536481*t

theorem shieldE {R : ℕ→Prop} (t : ℕ) (on : R (buyerE t)) :
    Row314CarrySixShield.Shield R (E t) := by
  have g : E t=1496619154+1207959552*paramE t := by unfold E paramE;omega
  have d : buyerE t=4161970+3359232*paramE t := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b729_174,.of729_174,by decide +kernel,
      b729_174[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E t)%1207959552=1496619154%1207959552
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE t,on,_,_,Row314CarrySix.Book.b729_174,
      b729_174[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE t,d,g⟩

theorem receiptE (t : ℕ) : SixDonor (buyerE t) := by
  refine ⟨by unfold buyerE;omega,replace729_547,Row314TwoFamilyIndependentOne.Used.breplace729_547,
    replace729_547[30]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE t,?_⟩
  change buyerE t=1328050+1769472*ticketE t
  unfold buyerE ticketE;omega
end Ray28

namespace Ray33
def D (t : ℕ) := 42356823113050625170+67390312367240773632*t
def E (t : ℕ) := 5294602889131328146+8423789045905096704*t

def paramD (t : ℕ) := 70129538761+111577100832*t
def buyerD (t : ℕ) := 78527130252619186+124937789194027008*t
def ticketD (t : ℕ) := 19723932776+31381059609*t

theorem shieldD {R : ℕ→Prop} (t : ℕ) (on : R (buyerD t)) :
    Row314CarrySixShield.Shield R (D t) := by
  have g : D t=1198527634+603979776*paramD t := by unfold D paramD;omega
  have d : buyerD t=2222002+1119744*paramD t := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b243_239,.of243_239,by decide +kernel,
      b243_239[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D t)%603979776=1198527634%603979776
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD t,on,_,_,Row314CarrySix.Book.b243_239,
      b243_239[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD t,d,g⟩

theorem receiptD (t : ℕ) : SixDonor (buyerD t) := by
  refine ⟨by unfold buyerD;omega,replace729_65,Row314TwoFamilyIndependentOne.Used.breplace729_65,
    replace729_65[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketD t,?_⟩
  change buyerD t=4337074+3981312*ticketD t
  unfold buyerD ticketD;omega

def paramE (t : ℕ) := 70129538761+111577100832*t
def buyerE (t : ℕ) := 78527130252619186+124937789194027008*t
def ticketE (t : ℕ) := 19723932776+31381059609*t

theorem shieldE {R : ℕ→Prop} (t : ℕ) (on : R (buyerE t)) :
    Row314CarrySixShield.Shield R (E t) := by
  have g : E t=149815954+75497472*paramE t := by unfold E paramE;omega
  have d : buyerE t=2222002+1119744*paramE t := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b243_239,.of243_239,by decide +kernel,
      b243_239[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E t)%75497472=149815954%75497472
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE t,on,_,_,Row314CarrySix.Book.b243_239,
      b243_239[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE t,d,g⟩

theorem receiptE (t : ℕ) : SixDonor (buyerE t) := by
  refine ⟨by unfold buyerE;omega,replace729_65,Row314TwoFamilyIndependentOne.Used.breplace729_65,
    replace729_65[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE t,?_⟩
  change buyerE t=4337074+3981312*ticketE t
  unfold buyerE ticketE;omega
end Ray33

namespace Ray34
def D (t : ℕ) := 591226592596498+641959232274432*t
def E (t : ℕ) := 21284157333473938+23110532361879552*t

def paramD (t : ℕ) := 1740238+1889568*t
def buyerD (t : ℕ) := 5845868408242+6347497291776*t
def ticketD (t : ℕ) := 1468326+1594323*t

theorem shieldD {R : ℕ→Prop} (t : ℕ) (on : R (buyerD t)) :
    Row314CarrySixShield.Shield R (D t) := by
  have g : D t=529043986+339738624*paramD t := by unfold D paramD;omega
  have d : buyerD t=5231026+3359232*paramD t := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b729_406,.of729_406,by decide +kernel,
      b729_406[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D t)%339738624=529043986%339738624
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD t,on,_,_,Row314CarrySix.Book.b729_406,
      b729_406[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD t,d,g⟩

theorem receiptD (t : ℕ) : SixDonor (buyerD t) := by
  refine ⟨by unfold buyerD;omega,replace729_92,Row314TwoFamilyIndependentOne.Used.breplace729_92,
    replace729_92[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketD t,?_⟩
  change buyerD t=4484530+3981312*ticketD t
  unfold buyerD ticketD;omega

def paramE (t : ℕ) := 1740238+1889568*t
def buyerE (t : ℕ) := 5845868408242+6347497291776*t
def ticketE (t : ℕ) := 1468326+1594323*t

theorem shieldE {R : ℕ→Prop} (t : ℕ) (on : R (buyerE t)) :
    Row314CarrySixShield.Shield R (E t) := by
  have g : E t=19045583506+12230590464*paramE t := by unfold E paramE;omega
  have d : buyerE t=5231026+3359232*paramE t := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b729_406,.of729_406,by decide +kernel,
      b729_406[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E t)%12230590464=19045583506%12230590464
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE t,on,_,_,Row314CarrySix.Book.b729_406,
      b729_406[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE t,d,g⟩

theorem receiptE (t : ℕ) : SixDonor (buyerE t) := by
  refine ⟨by unfold buyerE;omega,replace729_92,Row314TwoFamilyIndependentOne.Used.breplace729_92,
    replace729_92[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE t,?_⟩
  change buyerE t=4484530+3981312*ticketE t
  unfold buyerE ticketE;omega
end Ray34

namespace Ray39
def D (t : ℕ) := 405714163749721146514+479219999055934390272*t
def E (t : ℕ) := 1026963976991481652114+1213025622610333925376*t

def paramD (t : ℕ) := 13994472574+16529940864*t
def buyerD (t : ℕ) := 15670226699699122+18509302102818816*t
def ticketD (t : ℕ) := 8855877176+10460353203*t

theorem shieldD {R : ℕ→Prop} (t : ℕ) (on : R (buyerD t)) :
    Row314CarrySixShield.Shield R (D t) := by
  have g : D t=46553302162+28991029248*paramD t := by unfold D paramD;omega
  have d : buyerD t=1798066+1119744*paramD t := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b243_147,.of243_147,by decide +kernel,
      b243_147[16]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D t)%28991029248=46553302162%28991029248
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD t,on,_,_,Row314CarrySix.Book.b243_147,
      b243_147[16]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD t,d,g⟩

theorem receiptD (t : ℕ) : SixDonor (buyerD t) := by
  refine ⟨by unfold buyerD;omega,replace729_547,Row314TwoFamilyIndependentOne.Used.breplace729_547,
    replace729_547[30]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketD t,?_⟩
  change buyerD t=1328050+1769472*ticketD t
  unfold buyerD ticketD;omega

def paramE (t : ℕ) := 13994472574+16529940864*t
def buyerE (t : ℕ) := 15670226699699122+18509302102818816*t
def ticketE (t : ℕ) := 8855877176+10460353203*t

theorem shieldE {R : ℕ→Prop} (t : ℕ) (on : R (buyerE t)) :
    Row314CarrySixShield.Shield R (E t) := by
  have g : E t=117838046098+73383542784*paramE t := by unfold E paramE;omega
  have d : buyerE t=1798066+1119744*paramE t := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b243_147,.of243_147,by decide +kernel,
      b243_147[15]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E t)%73383542784=117838046098%73383542784
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE t,on,_,_,Row314CarrySix.Book.b243_147,
      b243_147[15]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE t,d,g⟩

theorem receiptE (t : ℕ) : SixDonor (buyerE t) := by
  refine ⟨by unfold buyerE;omega,replace729_547,Row314TwoFamilyIndependentOne.Used.breplace729_547,
    replace729_547[30]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE t,?_⟩
  change buyerE t=1328050+1769472*ticketE t
  unfold buyerE ticketE;omega
end Ray39

namespace Ray40
def D (t : ℕ) := 1614983176770709906+1871953121312243712*t
def E (t : ℕ) := 12919865414165679250+14975624970497949696*t

def paramD (t : ℕ) := 42782443807+49589822592*t
def buyerD (t : ℕ) := 47905384760166322+55527906308456448*t
def ticketD (t : ℕ) := 111412613+129140163*t

theorem shieldD {R : ℕ→Prop} (t : ℕ) (on : R (buyerD t)) :
    Row314CarrySixShield.Shield R (D t) := by
  have g : D t=65431954+37748736*paramD t := by unfold D paramD;omega
  have d : buyerD t=1940914+1119744*paramD t := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b243_178,.of243_178,by decide +kernel,
      b243_178[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D t)%37748736=65431954%37748736
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD t,on,_,_,Row314CarrySix.Book.b243_178,
      b243_178[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD t,d,g⟩

theorem receiptD (t : ℕ) : SixDonor (buyerD t) := by
  refine ⟨by unfold buyerD;omega,replace729_62,Row314TwoFamilyIndependentOne.Used.breplace729_62,
    replace729_62[13]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketD t,?_⟩
  change buyerD t=466634674+429981696*ticketD t
  unfold buyerD ticketD;omega

def paramE (t : ℕ) := 42782443807+49589822592*t
def buyerE (t : ℕ) := 47905384760166322+55527906308456448*t
def ticketE (t : ℕ) := 111412613+129140163*t

theorem shieldE {R : ℕ→Prop} (t : ℕ) (on : R (buyerE t)) :
    Row314CarrySixShield.Shield R (E t) := by
  have g : E t=523455634+301989888*paramE t := by unfold E paramE;omega
  have d : buyerE t=1940914+1119744*paramE t := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b243_178,.of243_178,by decide +kernel,
      b243_178[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E t)%301989888=523455634%301989888
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE t,on,_,_,Row314CarrySix.Book.b243_178,
      b243_178[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE t,d,g⟩

theorem receiptE (t : ℕ) : SixDonor (buyerE t) := by
  refine ⟨by unfold buyerE;omega,replace729_62,Row314TwoFamilyIndependentOne.Used.breplace729_62,
    replace729_62[13]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE t,?_⟩
  change buyerE t=466634674+429981696*ticketE t
  unfold buyerE ticketE;omega
end Ray40

namespace Ray44
def D (t : ℕ) := 1193057965690454674+2807929681968365568*t
def E (t : ℕ) := 9544463725523637394+22463437455746924544*t

def paramD (t : ℕ) := 15802621385+37192366944*t
def buyerD (t : ℕ) := 17694890482347442+41645929731342336*t
def ticketD (t : ℕ) := 4444487264+10460353203*t

theorem shieldD {R : ℕ→Prop} (t : ℕ) (on : R (buyerD t)) :
    Row314CarrySixShield.Shield R (D t) := by
  have g : D t=149815954+75497472*paramD t := by unfold D paramD;omega
  have d : buyerD t=2222002+1119744*paramD t := by unfold buyerD paramD;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b243_239,.of243_239,by decide +kernel,
      b243_239[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D t)%75497472=149815954%75497472
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerD t,on,_,_,Row314CarrySix.Book.b243_239,
      b243_239[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramD t,d,g⟩

theorem receiptD (t : ℕ) : SixDonor (buyerD t) := by
  refine ⟨by unfold buyerD;omega,replace729_65,Row314TwoFamilyIndependentOne.Used.breplace729_65,
    replace729_65[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketD t,?_⟩
  change buyerD t=4337074+3981312*ticketD t
  unfold buyerD ticketD;omega

def paramE (t : ℕ) := 15802621385+37192366944*t
def buyerE (t : ℕ) := 17694890482347442+41645929731342336*t
def ticketE (t : ℕ) := 4444487264+10460353203*t

theorem shieldE {R : ℕ→Prop} (t : ℕ) (on : R (buyerE t)) :
    Row314CarrySixShield.Shield R (E t) := by
  have g : E t=1198527634+603979776*paramE t := by unfold E paramE;omega
  have d : buyerE t=2222002+1119744*paramE t := by unfold buyerE paramE;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b243_239,.of243_239,by decide +kernel,
      b243_239[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E t)%603979776=1198527634%603979776
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyerE t,on,_,_,Row314CarrySix.Book.b243_239,
      b243_239[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),paramE t,d,g⟩

theorem receiptE (t : ℕ) : SixDonor (buyerE t) := by
  refine ⟨by unfold buyerE;omega,replace729_65,Row314TwoFamilyIndependentOne.Used.breplace729_65,
    replace729_65[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),ticketE t,?_⟩
  change buyerE t=4337074+3981312*ticketE t
  unfold buyerE ticketE;omega
end Ray44

theorem donor_shields {R : ℕ → Prop} (includes : ∀ n, SixDonor n → R n) (i : Fin 10) (t : ℕ) :
    Row314CarrySixShield.Shield R (TwoHelperCatalog.D i t) ∧ Row314CarrySixShield.Shield R (TwoHelperCatalog.E i t) := by
  fin_cases i
  · exact ⟨Ray3.shieldD t (includes _ (Ray3.receiptD t)), Ray3.shieldE t (includes _ (Ray3.receiptE t))⟩
  · exact ⟨Ray7.shieldD t (includes _ (Ray7.receiptD t)), Ray7.shieldE t (includes _ (Ray7.receiptE t))⟩
  · exact ⟨Ray17.shieldD t (includes _ (Ray17.receiptD t)), Ray17.shieldE t (includes _ (Ray17.receiptE t))⟩
  · exact ⟨Ray22.shieldD t (includes _ (Ray22.receiptD t)), Ray22.shieldE t (includes _ (Ray22.receiptE t))⟩
  · exact ⟨Ray28.shieldD t (includes _ (Ray28.receiptD t)), Ray28.shieldE t (includes _ (Ray28.receiptE t))⟩
  · exact ⟨Ray33.shieldD t (includes _ (Ray33.receiptD t)), Ray33.shieldE t (includes _ (Ray33.receiptE t))⟩
  · exact ⟨Ray34.shieldD t (includes _ (Ray34.receiptD t)), Ray34.shieldE t (includes _ (Ray34.receiptE t))⟩
  · exact ⟨Ray39.shieldD t (includes _ (Ray39.receiptD t)), Ray39.shieldE t (includes _ (Ray39.receiptE t))⟩
  · exact ⟨Ray40.shieldD t (includes _ (Ray40.receiptD t)), Ray40.shieldE t (includes _ (Ray40.receiptE t))⟩
  · exact ⟨Ray44.shieldD t (includes _ (Ray44.receiptD t)), Ray44.shieldE t (includes _ (Ray44.receiptE t))⟩

theorem residues (i : Fin 10) (t : ℕ) :
    TwoHelperCatalog.D i t%576=82 ∧ TwoHelperCatalog.E i t%576=82 ∧ TwoHelperCatalog.minimumFee i≤2^30 := by
  have ⟨d,a,e,b,c⟩ := (by decide +kernel : ∀ j : Fin 10,
      TwoHelperCatalog.baseD j%576=82 ∧ TwoHelperCatalog.stepD j%576=0 ∧
      TwoHelperCatalog.baseE j%576=82 ∧ TwoHelperCatalog.stepE j%576=0 ∧ TwoHelperCatalog.minimumFee j≤2^30) i
  refine ⟨?_,?_,c⟩ <;> simp [TwoHelperCatalog.D,TwoHelperCatalog.E,Nat.add_mod,Nat.mul_mod,d,a,e,b]

section Price
open Row314CarrySixShield (Shield)
noncomputable abbrev W (R A X : ℕ→Prop) (G : ℕ→ℕ) (L : ℕ) := Row314TwoFamilyPrice.weight R (Shield R) A X G L
noncomputable abbrev fee (R A X : ℕ→Prop) (G : ℕ→ℕ) := Row314TwoFamilyPrice.price R (Shield R) A X G

theorem at_one {R A X : ℕ→Prop} (G : ℕ→ℕ) (L n : ℕ) (one : n%576=82) (on : Shield R n) :
    W R A X G L n = 2^30*n := by
  have price : fee R A X G n = 2^30 := by
    rw [show fee R A X G n=Row314FlexiblePrice.price (Shield R) A X G n from Row314TwoFamilyPrice.off_six G (by omega)]
    exact Row314FlexiblePrice.at_low G one on
  have q : n=82+576*(n/576) := by omega
  have live : ThreeRow224Price.Live n := by rw [q]; exact Original54HeightOneRank.live _
  change ThreeRow314Price.weight L (fee R A X G) _ n=_
  rw [ThreeRow314Price.at_open314 live (by omega),price]

theorem at_five_off_floor {R A X : ℕ→Prop} (G : ℕ→ℕ) (L n : ℕ) (five : n%2304=2098)
    (ordinary : ¬Row314OwnThreeFourFive.Raised n) (off : ¬Row314StratifiedPrice.Floor A n) :
    2^65*n ≤ W R A X G L n := by
  classical
  have price : 2^65 ≤ fee R A X G n := by
    rw [show fee R A X G n=Row314FlexiblePrice.price (Shield R) A X G n from Row314TwoFamilyPrice.off_six G (by omega),
      Row314FlexiblePrice.at_not_one G (by omega)]
    simp only [Row314StratifiedPrice.price,if_pos (And.intro five ordinary),if_neg off]
    split_ifs <;> decide
  have q : n=2098+2304*(n/2304) := by omega
  have live : ThreeRow224Price.Live n := by rw [q]; exact Original54CrossedRank.h2live _
  change _≤ThreeRow314Price.weight L (fee R A X G) _ n
  rw [ThreeRow314Price.at_open314 live (by omega)]
  exact Nat.mul_le_mul_right _ price

theorem buys {R A X : ℕ→Prop} (G : ℕ→ℕ) (L : ℕ) (includes : ∀ n, SixDonor n → R n)
    (i : Fin 10) (t : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (fund : TwoHelperCatalog.minimumFee i*TwoHelperCatalog.B i t ≤ W R A X G L (TwoHelperCatalog.B i t))
    (below : TriplingAgreementBelowWith (W R A X G L) P (TwoHelperCatalog.B i t)) :
    TwoHelperRankReplay.Q P (TwoHelperCatalog.B i t) := by
  obtain ⟨d,e⟩:=donor_shields includes i t
  obtain ⟨dr,er,_⟩:=residues i t
  exact TwoHelperCatalog.pays inv ⟨i,t,rfl,fund,(at_one G L _ dr d).le,(at_one G L _ er e).le⟩ below

theorem buys_five {R A X : ℕ→Prop} (G : ℕ→ℕ) (L : ℕ) (includes : ∀ n, SixDonor n → R n)
    (i : Fin 10) (t : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (five : TwoHelperCatalog.B i t%2304=2098) (ordinary : ¬Row314OwnThreeFourFive.Raised (TwoHelperCatalog.B i t))
    (off : ¬Row314StratifiedPrice.Floor A (TwoHelperCatalog.B i t))
    (below : TriplingAgreementBelowWith (W R A X G L) P (TwoHelperCatalog.B i t)) :
    TwoHelperRankReplay.Q P (TwoHelperCatalog.B i t) := by
  apply buys G L includes i t inv _ below
  exact (Nat.mul_le_mul_right _ ((residues i t).2.2.trans (by decide : (2:ℕ)^30≤2^65))).trans
    (at_five_off_floor G L _ five ordinary off)
end Price

#print axioms donor_shields
#print axioms buys_five
end CollatzConjecture.TwoHelperCatalogCarry

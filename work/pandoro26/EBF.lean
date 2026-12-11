import Collatz.Community.Ledger.Row314WideBatchFrontier
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314ExceptionalBatchFloor
open Function
open Row314CommonRank (parent Below Guard Paid)
open Row314BatchPointed (Callback Discounted weight)
open Row314BatchCrossedShield (buyer)
open Row314CrossedFamilyPurchases (index)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Floor Keep)
open ThreeHeightSixGateCertificates (Form Gate value upper endpoint Safe safe_at)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private ordinary_price marked_price shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 17000
set_option maxHeartbeats 4500000

def u (w : ℕ) : ℕ := 2897+2916*w
def sourceForm : Form := ⟨16126576134864274,16231265527136256⟩
structure Circuit where
  helper : Form
  residue : ℕ
  modulus : ℕ
  high : ℕ
  lowMate : ℕ
  low : ℕ
  highMate : ℕ

def circuits : Fin 3 → Circuit := ![
  ⟨⟨73311060618825194290,73786976294838206464⟩,6,9,5,33,36,64⟩,
  ⟨⟨9163882577353134898,9223372036854775808⟩,0,9,15,40,17,42⟩,
  ⟨⟨109966590928237737778,110680464442257309696⟩,2,3,15,42,34,61⟩]

abbrev donor (j : Fin 3) (w : ℕ) := value (circuits j).helper w

def physicalPhase (j : Fin 3) (w : ℕ) : Prop :=
  w % (circuits j).modulus = (circuits j).residue

def normalized (j : Fin 3) : Form :=
  ⟨donor j (circuits j).residue,(circuits j).helper.slope*(circuits j).modulus⟩


private def riskTicket : Row314FootOne.Ticket := ⟨⟨⟨6124978,4718592⟩,19,false⟩,0,729⟩

private theorem risk_fee (w : ℕ) : CheapSix (837776818+859963392*(3+4*w)) := by
  apply Or.inl
  have mem : riskTicket ∈ Row314JointOwnOne.tickets81_24 := List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩
  refine ⟨by omega,_,.btickets81_24,riskTicket,mem,723+729*w,?_⟩
  change 837776818+859963392*(3+4*w) = 6124978+4718592*(723+729*w)
  omega

theorem risk (w : ℕ) : Row314CrossedCarryCore.Risk (u w) :=
  ⟨3+4*w,by unfold u; omega,risk_fee w⟩

private def riskGate : Gate := ⟨⟨22117369658770,15850845241344⟩,28,true⟩

theorem caller_shield (w : ℕ) : Shield (buyer (u w)) := by
  have member : riskGate ∈ Row314FootRank.b729_288 := List.mem_iff_getElem.mpr ⟨2,by decide,rfl⟩
  have different : Row314RebookCompSix.seeds Row314FootRank.b729_288 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  have row : buyer (u w)%576=82 := by
    change (1069882424722+5566277615616*(2897+2916*w))%576=82
    omega
  have chart : buyer (u w) = value riskGate.form (1016+1024*w) := by
    change 1069882424722+5566277615616*(2897+2916*w)=22117369658770+15850845241344*(1016+1024*w)
    omega
  have hit : buyer (u w)%riskGate.form.slope = riskGate.form.constant%riskGate.form.slope := by
    rw [chart]
    change (22117369658770+15850845241344*(1016+1024*w))%15850845241344 = 22117369658770%15850845241344
    omega
  have old : Row314RebookedFootprints.Shield (buyer (u w)) :=
    .seed (Or.inl ⟨row,_,.of729_288,different,riskGate,member,hit⟩)
  refine .seed old (Or.inr ⟨_,risk_fee w,⟨4687282,3359232⟩,_,.b729_288,riskGate,member,1016+1024*w,?_,chart⟩)
  change 837776818+859963392*(3+4*w)=4687282+3359232*(1016+1024*w)
  omega

theorem outside_wide (w : ℕ) : ¬Row314WideBatchFrontier.Covered (index (u w)) := by
  rintro ⟨t,eq,_,noRisk⟩
  have addr : t = 1+8*u w := by
    unfold index Row314BatchBinaryCrossedPurchases.index at eq
    omega
  rw [addr,Row314WideBatchFrontier.risk_on_narrow] at noRisk
  exact noRisk (risk w)

theorem source_eq (w : ℕ) : value sourceForm w = buyer (u w) := by
  change 16126576134864274+16231265527136256*w = 1069882424722+5566277615616*(2897+2916*w)
  omega

private theorem affine_contact {a b : Form} {i j : ℕ} (ha : 2^i ∣ a.slope)
    (hb : 2^j ∣ b.slope) (h : endpoint a i = endpoint b j) (w : ℕ) :
    shortcutStep^[i] (value a w) = shortcutStep^[j] (value b w) := by
  rw [endpoint_value _ _ _ ha,endpoint_value _ _ _ hb,h]

private theorem circuit_data : ∀ j : Fin 3, let a := circuits j
    2^a.high ∣ (upper sourceForm).slope ∧ 2^a.lowMate ∣ a.helper.slope ∧
    2^a.low ∣ sourceForm.slope ∧ 2^a.highMate ∣ (upper a.helper).slope ∧
    endpoint (upper sourceForm) a.high = endpoint a.helper a.lowMate ∧
    endpoint sourceForm a.low = endpoint (upper a.helper) a.highMate ∧
    0 < a.helper.constant ∧ a.helper.constant < 2^30*sourceForm.constant ∧
    a.helper.slope ≤ 2^30*sourceForm.slope := by decide +kernel

theorem contacts (j : Fin 3) (w : ℕ) :
    shortcutStep^[(circuits j).high] (9*buyer (u w)-1) =
      shortcutStep^[(circuits j).lowMate] (donor j w) ∧
    shortcutStep^[(circuits j).low] (buyer (u w)) =
      shortcutStep^[(circuits j).highMate] (9*donor j w-1) := by
  obtain ⟨hi,loMate,lo,hiMate,above,below,pos,_⟩ := circuit_data j
  rw [←source_eq,←upper_value _ _ (by decide : 0 < sourceForm.constant),←upper_value _ _ pos]
  exact ⟨affine_contact hi loMate above w,affine_contact lo hiMate below w⟩

structure Case where
  seed : ℕ
  stride : ℕ
  time : ℕ
  timeStride : ℕ
  gate : Gate

def cells : Fin 3 → Fin 5 → Case := ![
  ![
    ⟨4412599656,10460353203,3925448330068411036814339,9305529439445841837293568,
      ⟨⟨492454744210,297538935552⟩,8,false⟩⟩,
    ⟨635581725,1162261467,565413456661343032396803,1033947715493982426365952,
      ⟨⟨21625767442,16529940864⟩,7,false⟩⟩,
    ⟨710993778,1162261467,632500013459376433875971,1033947715493982426365952,
      ⟨⟨15176431954,8264970432⟩,6,true⟩⟩,
    ⟨142403019,387420489,126681716104570015140867,344649238497994142121984,
      ⟨⟨6230707858,5509980288⟩,7,false⟩⟩,
    ⟨3297345,14348907,2933318753158322539523,12764786611036820078592,
      ⟨⟨14031830674,13060694016⟩,13,false⟩⟩],
  ![
    ⟨1296918972,10460353203,144217377864283426547489,1163191179930730229661696,
      ⟨⟨492454744210,297538935552⟩,8,false⟩⟩,
    ⟨137312199,1162261467,15269115375910504523553,129243464436747803295744,
      ⟨⟨21625767442,16529940864⟩,7,false⟩⟩,
    ⟨740608623,1162261467,82355672173943906002721,129243464436747803295744,
      ⟨⟨15176431954,8264970432⟩,6,true⟩⟩,
    ⟨66087441,387420489,7348922941630164920097,43081154812249267765248,
      ⟨⟨6230707858,5509980288⟩,7,false⟩⟩,
    ⟨712260,14348907,79203415929455535905,1595598326379602509824,
      ⟨⟨14031830674,13060694016⟩,13,false⟩⟩],
  ![
    ⟨2031516743,3486784401,2710855718887785400870442,4652764719722920918646784,
      ⟨⟨492454744210,297538935552⟩,8,false⟩⟩,
    ⟨288345767,387420489,384768560974699822818858,516973857746991213182976,
      ⟨⟨21625767442,16529940864⟩,7,false⟩⟩,
    ⟨338620469,387420489,451855117772733224298026,516973857746991213182976,
      ⟨⟨15176431954,8264970432⟩,6,true⟩⟩,
    ⟨88700126,129140163,118361439666923876623914,172324619248997071060992,
      ⟨⟨6230707858,5509980288⟩,7,false⟩⟩,
    ⟨745979,4782969,995435621030594061866,6382393305518410039296,
      ⟨⟨14031830674,13060694016⟩,13,false⟩⟩]]

private def selectedBook : Fin 5 → List Gate := ![
  Row314FootRank.b19683_12894,Row314FootRank.b2187_674,Row314FootRank.b243_203,
  Row314FootRank.b6561_858,Row314FootRank.b729_54]

private theorem selected_book (i : Fin 5) : Row314FootRank.CompanionBook (selectedBook i) := by
  fin_cases i
  · exact .of19683_12894
  · exact .of2187_674
  · exact .of243_203
  · exact .of6561_858
  · exact .of729_54

private theorem selected_gate (j : Fin 3) (i : Fin 5) : (cells j i).gate ∈ selectedBook i := by
  have same : (cells j i).gate = (cells 0 i).gate := by
    fin_cases j <;> fin_cases i <;> rfl
  rw [same]
  fin_cases i
  · exact List.mem_iff_getElem.mpr ⟨7,by decide,rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨6,by decide,rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨12,by decide,rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩

def parameter (j : Fin 3) (i : Fin 5) (v : ℕ) : ℕ :=
  (cells j i).seed+(cells j i).stride*v

private theorem cell_data : ∀ j : Fin 3, ∀ i : Fin 5, let c := cells j i
    c.seed%(circuits j).modulus=(circuits j).residue ∧ (circuits j).modulus ∣ c.stride ∧
    donor j c.seed=36658+82944*c.time ∧
    (circuits j).helper.slope*c.stride=82944*c.timeStride ∧
    (65170+147456*c.time)%c.gate.form.slope=c.gate.form.constant%c.gate.form.slope ∧
    c.gate.form.slope ∣ 147456*c.timeStride := by decide +kernel

theorem phase (j : Fin 3) (i : Fin 5) (v : ℕ) : physicalPhase j (parameter j i v) := by
  obtain ⟨a,⟨m,hm⟩,_⟩ := cell_data j i
  unfold physicalPhase parameter
  rw [hm,Nat.mul_assoc,Nat.add_mul_mod_self_left,a]

private theorem floor (j : Fin 3) (i : Fin 5) (v : ℕ) : Floor LowDonors (donor j (parameter j i v)) := by
  let c := cells j i
  let t := c.time+c.timeStride*v
  obtain ⟨_,_,form,span,residue,⟨m,hm⟩⟩ := cell_data j i
  have dx : donor j (parameter j i v) = 36658+82944*t := by
    change (circuits j).helper.constant+(circuits j).helper.slope*(c.seed+c.stride*v) = _
    calc
      _ = donor j c.seed+((circuits j).helper.slope*c.stride)*v := by
        change _ = (circuits j).helper.constant+(circuits j).helper.slope*c.seed+_
        ring
      _ = _ := by rw [form,span]; unfold t; ring
  refine Or.inr (Or.inl ⟨t,?_,?_⟩)
  · rw [dx]
    change 36658+82944*t = 82+288*(127+288*t)
    omega
  refine ⟨selectedBook i,selected_book i,c.gate,selected_gate j i,?_⟩
  change (82+288*(226+512*t))%c.gate.form.slope=c.gate.form.constant%c.gate.form.slope
  have bx : 82+288*(226+512*t) = 65170+147456*c.time + c.gate.form.slope*(m*v) := by
    calc
      _ = 65170+147456*c.time+(147456*c.timeStride)*v := by unfold t; ring
      _ = _ := by rw [hm,Nat.mul_assoc]
  rw [bx,Nat.add_mul_mod_self_left,residue]

private theorem donor_on_phase {j : Fin 3} {w : ℕ} (p : physicalPhase j w) :
    donor j w=value (normalized j) (w/(circuits j).modulus) := by
  have eq : (circuits j).residue+(circuits j).modulus*(w/(circuits j).modulus)=w := by
    rw [←p,Nat.mod_add_div]
  calc
    _ = donor j ((circuits j).residue+(circuits j).modulus*(w/(circuits j).modulus)) :=
      congrArg (donor j) eq.symm
    _ = _ := by
      change (circuits j).helper.constant+(circuits j).helper.slope*
        ((circuits j).residue+(circuits j).modulus*(w/(circuits j).modulus)) =
        (circuits j).helper.constant+(circuits j).helper.slope*(circuits j).residue+
          ((circuits j).helper.slope*(circuits j).modulus)*(w/(circuits j).modulus)
      ring

private theorem floor_data : ∀ j : Fin 3, let f := normalized j
    Safe f ∧ f.constant%288=82 ∧ f.constant%576=370 ∧ f.constant%2304=2098 ∧
    f.constant%4608=4402 ∧ f.constant%9216=9010 ∧ f.constant%9437184≠6010930 ∧
    f.slope%288=0 ∧ f.slope%576=0 ∧ f.slope%2304=0 ∧ f.slope%4608=0 ∧
    f.slope%9216=0 ∧ f.slope%9437184=0 := by decide +kernel

private theorem donor_price {j : Fin 3} {w : ℕ} (p : physicalPhase j w)
    (low : Floor LowDonors (donor j w)) : weight (donor j w) ≤ Row314CostedPointed.K * donor j w := by
  let k := w/(circuits j).modulus
  obtain ⟨safe,a,b,c,d,e,f,za,zb,zc,zd,ze,zf⟩ := floor_data j
  have eq : donor j w = value (normalized j) k := donor_on_phase p
  have row : donor j w%288=82 := by rw [eq]; exact mod_val _ _ _ _ a za
  have notOne : donor j w%576=370 := by rw [eq]; exact mod_val _ _ _ _ b zb
  have five : donor j w%2304=2098 := by rw [eq]; exact mod_val _ _ _ _ c zc
  have notSix : donor j w%4608=4402 := by rw [eq]; exact mod_val _ _ _ _ d zd
  have notOwnFive : donor j w%9216=9010 := by rw [eq]; exact mod_val _ _ _ _ e ze
  have notSpecial : donor j w%9437184≠6010930 := by
    rw [eq]
    intro bad
    exact f ((mod_val (normalized j) k 9437184 _ rfl zf).symm.trans bad)
  have live : Live (donor j w) := by
    apply ThreeRow224Price.live_of_cheap _ (Or.inr row)
    rw [eq]
    exact (safe_at safe k).1
  have ordinary : ¬Row314OwnThreeFourFive.Raised (donor j w) := by
    rintro (own3|own4|own5|special) <;> omega
  have keep : Keep LowDonors Donors (donor j w) :=
    (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl low)
  have stock : ThreeRow314Price.weight scale fee (Row314TariffBottom.ceiling Row314FootRank.high)
      (donor j w)=donor j w := by
    rw [ThreeRow314Price.at_open314 live row]
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (donor j w) * donor j w = donor j w
    rw [Row314TwoFamilyPrice.off_six grade (by have := notSix; omega : donor j w%4608≠946),
      Row314FlexiblePrice.at_not_one grade (by have := notOne; omega : donor j w%576≠82),
      Row314StratifiedPrice.at_floor grade five ordinary keep low,Nat.one_mul]
  by_cases hit : Discounted (donor j w)
  · rw [marked_price hit]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · rw [ordinary_price hit]
    change Row314CostedPointed.K * ThreeRow314Price.weight scale fee
      (Row314TariffBottom.ceiling Row314FootRank.high) (donor j w) ≤ _
    rw [stock]

theorem purchase (j : Fin 3) (i : Fin 5) (v : ℕ) :
    Original54CrossedRank.Swapped weight (buyer (u (parameter j i v))) := by
  let w := parameter j i v
  have low := floor j i v
  have phaseOK := phase j i v
  have feeD := donor_price phaseOK low
  have priceB : weight (buyer (u w)) = Row314CostedPointed.K*(2^30*buyer (u w)) := by
    rw [ordinary_price (Row314WideBatchFrontier.unmarked _),
      shield_stock (by change (1069882424722+5566277615616*u w)%576=82; omega) (caller_shield w)]
  obtain ⟨_,_,_,_,_,_,pos,small,span⟩ := circuit_data j
  have room : donor j w < 2^30*buyer (u w) := by
    rw [←source_eq]
    change (circuits j).helper.constant+(circuits j).helper.slope*w < 2^30*(sourceForm.constant+sourceForm.slope*w)
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right w span)
  have less : weight (donor j w) < weight (buyer (u w)) := by
    rw [priceB]
    exact feeD.trans_lt (Nat.mul_lt_mul_of_pos_left room (Nat.succ_pos _))
  refine ⟨donor j w,_,_,_,_,?_,?_,less,(contacts j w).1,(contacts j w).2⟩
  · change 0 < (circuits j).helper.constant+(circuits j).helper.slope*w
    omega
  · rw [donor_on_phase phaseOK]
    exact (safe_at (floor_data j).1 _).2.2

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : Fin 3) (i : Fin 5) (v : ℕ)
    (below : Below weight P (parent (index (u (parameter j i v))))) :
    Q P (parent (index (u (parameter j i v)))) := by
  rw [Row314CrossedFamilyPurchases.physical] at below ⊢
  exact Original54CrossedRank.buy inv (purchase j i v) below

def Covered (h : ℕ) : Prop := ∃ j : Fin 3, ∃ i : Fin 5, ∃ v : ℕ, h = index (u (parameter j i v))

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314WideBatchFrontier.Covered h → ¬Covered h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314WideBatchFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro prev h guard cb unpaid seed wide _ below
    exact prev h guard cb unpaid seed wide below
  · intro rest h guard cb unpaid seed wide below
    by_cases hit : Covered h
    · obtain ⟨j,i,v,rfl⟩ := hit
      exact paid inv j i v below
    · exact rest h guard cb unpaid seed wide hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314WideBatchFrontier.open_steps_iff.trans (remaining_iff invariant)

#print axioms contacts
#print axioms caller_shield
#print axioms outside_wide
#print axioms purchase
#print axioms paid
#print axioms open_steps_iff
end CollatzConjecture.Row314ExceptionalBatchFloor

import Collatz.Community.Ledger.Row314Owner2815LaneReplay
import Collatz.Community.Ledger.Row314Owner2815Unmarked

/-!
# Owner-2815 lane: `MarkedSource` for the ten Local children

For the owner-2815 terminal lane `terminal u = 362313774226+1391569403904*u`:

* `source`: at every marked point `terminal u`, the selected owner is at node 2815 with parameter
  `2+9u`, so `SourceLeaf extra h 2815 (2+9u) (terminal u)` holds. By
  `Row314Owner2815LaneReplay.used_cases` the owner can only sit at nodes 87, 1960, 1987 or 2815;
  the first three put the owner `82+288h` on `25475187250+97844723712w`, which is outside literal
  `Keep` (`owner_not_keep`, the catalogue-by-gcd argument of
  `Row314TransferLanePayment.owner_not_keep` at this progression; kelvinleung, n-f5a6572e92),
  while an actual Base at `h%8=7` needs `Keep`.
* `hop_used`: the helper line `18892819090+55037657088 v` is primitive edge 2 of node 2815, so at
  `v = 2+9u` it is `Used 2815 (2+9u)`.
* `marked_source_*`: hence `Row314Owner2815Unmarked.MarkedSource extra C a d` for the ten Local
  receipts of `Row314Owner2815Unmarked` (all helpers on that line), and
  `classPaid_*`: their classes are paid at the actual rank `price extra`.
-/

namespace CollatzConjecture.Row314Owner2815MarkedSource
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314AffineTerminals (Terminal)
open Row314Owner2815LaneReplay (lane used_cases param87 param1960 param1987 param2815
  header87_checked header1960_checked header1987_checked)
open Row314Owner2815Labels (terminal ClassPaid)
open Row314NestedSiblingRule (Mark price)
open Row314FloorSourceJointFrontier (SourceLeaf)
open Row314CompFiveLocate (pick_spec)
open AffineHelperChain (Chain)

open Row314FootRank (Foot CompanionBook)

private def far (a m : ℕ) : Bool :=
  decide (25475187250 % Nat.gcd 97844723712 m ≠ a % Nat.gcd 97844723712 m)

private theorem far_mod {b a m : ℕ} (ok : far a m=true) (hb : b % 97844723712=25475187250)
    (hit : b % m=a % m) : False := by
  have apart := of_decide_eq_true ok
  have eq₁ : b % Nat.gcd 97844723712 m=25475187250 % Nat.gcd 97844723712 m := by
    have e := congrArg (fun x => x % Nat.gcd 97844723712 m) hb
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left 97844723712 m)] at e
    exact e
  have eq₂ : b % Nat.gcd 97844723712 m=a % Nat.gcd 97844723712 m := by
    have e := congrArg (fun x => x % Nat.gcd 97844723712 m) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 97844723712 m),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 97844723712 m)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

private theorem farVal {b a m : ℕ} (ok : far a m=true) (hb : b % 97844723712=25475187250)
    (t : ℕ) : b ≠ a+m*t := by
  rintro rfl
  exact far_mod ok hb (by simp [Nat.add_mod])

private def farBook (gs : List Gate) : Bool := gs.all (fun g => far g.form.constant g.form.slope)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem noFoot {b : ℕ} (hb : b % 97844723712=25475187250) : ¬Foot b := by
  rintro ⟨gs,tag,g,mem,eqn⟩
  have ok : farBook gs=true := by cases tag <;> decide +kernel
  exact far_mod (List.all_eq_true.mp ok g mem) hb eqn

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem noCalled {b : ℕ} (hb : b % 97844723712=25475187250) :
    ¬Row314FootCallerCheap.Called b := by
  rintro ⟨f,gs,tag,g,mem,t,_,rfl⟩
  have ok : farBook gs=true := by cases tag <;> decide +kernel
  exact farVal (List.all_eq_true.mp ok g mem) hb t rfl

private def farReceipts (rs : List Row314FootInterior.Receipt) : Bool :=
  rs.all (fun r => far r.gate.form.constant r.gate.form.slope)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem noInterior {b : ℕ} (hb : b % 97844723712=25475187250) :
    ¬Row314JointInterior.Donors b := by
  rintro ⟨rs,tag,r,mem,eqn⟩
  have ok : farReceipts rs=true := by cases tag <;> decide +kernel
  exact far_mod (List.all_eq_true.mp ok r mem) hb eqn

private theorem noDirect {b : ℕ} (hb : b % 97844723712=25475187250) :
    ¬Row314DirectSupport.Donors b := by
  intro tag
  cases tag with
  | gate0 t => exact farVal (a:=31129325362) (m:=19327352832) (by decide +kernel) hb t rfl
  | gate1 t => exact farVal (a:=102956847922) (m:=57982058496) (by decide +kernel) hb t rfl
  | gate2 t => exact farVal (a:=64302142258) (m:=57982058496) (by decide +kernel) hb t rfl
  | gate3 t => exact farVal (a:=132185465650) (m:=77309411328) (by decide +kernel) hb t rfl
  | gate4 t => exact farVal (a:=810292663090) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate5 t => exact farVal (a:=14296163122) (m:=9663676416) (by decide +kernel) hb t rfl
  | gate6 t => exact farVal (a:=655673840434) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate7 t => exact farVal (a:=83629495090) (m:=57982058496) (by decide +kernel) hb t rfl
  | gate8 t => exact farVal (a:=501055017778) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate9 t => exact farVal (a:=678889313074) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate10 t => exact farVal (a:=833508135730) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate11 t => exact farVal (a:=524270490418) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate12 t => exact farVal (a:=136054711090) (m:=77309411328) (by decide +kernel) hb t rfl

private def farVirtual (gs : List Gate) (a d : ℕ) : Bool :=
  gs.all (fun g => far (value g.form a) (g.form.slope*d))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem noVirtual {b : ℕ} (hb : b % 97844723712=25475187250) :
    ¬Row314VirtualLocalRays.Donors b := by
  rintro ⟨gs,a,d,tag,g,mem,t,rfl⟩
  have ok : farVirtual gs a d=true := by cases tag <;> decide +kernel
  exact farVal (List.all_eq_true.mp ok g mem) hb t (by unfold value; ring)

private theorem noLow {b : ℕ} (hb : b % 97844723712=25475187250) :
    ¬Row314LocalizedFootprints.LowDonors b :=
  fun tag => tag.elim (noCalled hb) (fun row => row.elim (noInterior hb)
    (fun q => q.elim (noDirect hb) (noVirtual hb)))

theorem owner_not_keep (t : ℕ) :
    ¬Row314TwoFamilyIndependentPointed.Keep (25475187250+97844723712*t) := by
  have hb : (25475187250+97844723712*t) % 97844723712=25475187250 := by
    rw [Nat.add_mul_mod_self_left]
  rintro ((foot | low | bad) | ⟨s,eqn,_⟩ | ⟨s,eqn,_⟩)
  · exact noFoot hb foot
  · exact noLow hb low
  · exact bad
  · change _=82+288*(127+288*s) at eqn
    omega
  · change _=82+288*(1007+1728*s) at eqn
    omega


/-! ## Node 2815 -/

private def n2815 : Node := ⟨⟨⟨9225010,26873856⟩,140737544279382⟩,12,[1989, 90, 2076],[⟨⟨⟨106152245650,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨103179982790962,300578991243264⟩,37,false⟩,some 0⟩,⟨⟨⟨18892819090,55037657088⟩,23,true⟩,none⟩,⟨⟨⟨79614183826,231928233984⟩,33,false⟩,none⟩,⟨⟨⟨604570218418,1761205026816⟩,28,true⟩,some 1⟩,⟨⟨⟨302285109682,880602513408⟩,27,true⟩,some 2⟩,⟨⟨⟨716527667602,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨179131917970,521838526464⟩,31,true⟩,none⟩,⟨⟨⟨26538064786,77309411328⟩,33,false⟩,none⟩,⟨⟨⟨955370334610,2783138807808⟩,35,true⟩,none⟩,⟨⟨⟨53076128914,154618822656⟩,34,false⟩,none⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem lookup2815 : Row314CompFiveGraph.book.get 2815=some n2815 := by rfl
private def targetEdge : Edge := ⟨⟨⟨53076128914,154618822656⟩,34,false⟩,none⟩
private def helperEdge : Edge := ⟨⟨⟨18892819090,55037657088⟩,23,true⟩,none⟩

theorem target_primitive (u : ℕ) :
    Row314PrimitiveLeafCriterion.Primitive 2815 (2+9*u) (terminal u) :=
  ⟨n2815,targetEdge,lookup2815,by simp [targetEdge,n2815],rfl,
    by
      show (362313774226+1391569403904*u : ℕ)=53076128914+154618822656*(2+9*u)
      ring⟩

theorem helper_used (u : ℕ) :
    Row314CompFiveGraph.Used 2815 (2+9*u) (18892819090+55037657088*(2+9*u)) :=
  Terminal.primitive (header:=Row314CompFiveData.header) lookup2815
    (show helperEdge ∈ n2815.edges by simp [helperEdge,n2815])
    (show helperEdge.prior=none by rfl) (u:=2+9*u)

/-- A helper on the line `18892819090+55037657088 v` at `v = 2+9(a+2^d z)` is `Used`. -/
theorem hop_used {f : Form} {a d : ℕ} (hc : f.constant=18892819090+55037657088*(2+9*a))
    (hs : f.slope=495338913792*2^d) (z : ℕ) :
    Row314CompFiveGraph.Used 2815 (2+9*(a+2^d*z)) (value f z) := by
  have hit := helper_used (a+2^d*z)
  have eq : value f z=18892819090+55037657088*(2+9*(a+2^d*z)) := by
    unfold value; rw [hc,hs]; ring
  rw [eq]
  exact hit

/-! ## The marked owner is at node 2815 -/

/-- At every marked point of the lane, an actual SourceLeaf triple is `(2815, 2+9u)`. -/
theorem source {extra : ℕ → Prop} (u : ℕ) (marked : Mark extra (terminal u)) :
    ∃ h, SourceLeaf extra h 2815 (2+9*u) (terminal u) := by
  obtain ⟨_,h,guard,base,five,⟨z,chosen,used,_⟩,_⟩ := id marked
  obtain ⟨i,d,v⟩ := z
  obtain ⟨_,selected,hdr,address,_⟩ := pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  change Row314CompFiveData.header i=some d at hdr
  change value d.form v=2098+2304*(h/8) at address
  change Row314CompFiveGraph.Used i v (lane u) at used
  have keep : Row314TwoFamilyIndependentPointed.Keep (82+288*h) := by
    rcases base.1 with ⟨even,_⟩ | ⟨_,k⟩
    · omega
    · exact k
  rcases used_cases used with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
  · rw [header87_checked] at hdr
    cases Option.some.inj hdr
    have pv := param87 e
    subst pv
    change 15922+124416*(204758+786432*u)=2098+2304*(h/8) at address
    have eq : 82+288*h=25475187250+97844723712*u := by omega
    rw [eq] at keep
    exact absurd keep (owner_not_keep u)
  · rw [header1960_checked] at hdr
    cases Option.some.inj hdr
    have pv := param1960 e
    subst pv
    change 264754+746496*(34126+131072*u)=2098+2304*(h/8) at address
    have eq : 82+288*h=25475187250+97844723712*u := by omega
    rw [eq] at keep
    exact absurd keep (owner_not_keep u)
  · rw [header1987_checked] at hdr
    cases Option.some.inj hdr
    have pv := param1987 e
    subst pv
    change 15922+124416*(204758+786432*u)=2098+2304*(h/8) at address
    have eq : 82+288*h=25475187250+97844723712*u := by omega
    rw [eq] at keep
    exact absurd keep (owner_not_keep u)
  · have pv := param2815 e
    subst pv
    exact ⟨h,2815,d,2+9*u,⟨guard,base,five,chosen⟩,used,target_primitive u,fun _ w => w⟩

/-- `MarkedSource` for any receipt chain of the class `a mod 2^d` whose helpers all lie on the
node-2815 helper line at `v = 2+9(a+2^d z)`. -/
theorem marked_source {extra : ℕ → Prop} {C : Chain} {a d : ℕ}
    (ok : C.hops.all (fun g => decide (g.form.constant=18892819090+55037657088*(2+9*a) ∧
      g.form.slope=495338913792*2^d))=true) :
    Row314Owner2815Unmarked.MarkedSource extra C a d := by
  intro z mark
  obtain ⟨h,leaf⟩ := source (a+2^d*z) mark
  refine ⟨h,2815,2+9*(a+2^d*z),leaf,?_⟩
  intro g mem
  obtain ⟨hc,hs⟩ := of_decide_eq_true (List.all_eq_true.mp ok g mem)
  exact hop_used hc hs z

theorem marked_source_d22_2152884 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_0 2152884 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_2152884 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 2152884 22 :=
  Row314Owner2815Unmarked.d22_local_2152884 inc (marked_source_d22_2152884 extra)

theorem marked_source_d22_2162100 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_1 2162100 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_2162100 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 2162100 22 :=
  Row314Owner2815Unmarked.d22_local_2162100 inc (marked_source_d22_2162100 extra)

theorem marked_source_d22_73652 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_2 73652 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_73652 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 73652 22 :=
  Row314Owner2815Unmarked.d22_local_73652 inc (marked_source_d22_73652 extra)

theorem marked_source_d22_3424820 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_4 3424820 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_3424820 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 3424820 22 :=
  Row314Owner2815Unmarked.d22_local_3424820 inc (marked_source_d22_3424820 extra)

theorem marked_source_d22_2424756 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_5 2424756 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_2424756 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 2424756 22 :=
  Row314Owner2815Unmarked.d22_local_2424756 inc (marked_source_d22_2424756 extra)

theorem marked_source_d22_1637812 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_13 1637812 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_1637812 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 1637812 22 :=
  Row314Owner2815Unmarked.d22_local_1637812 inc (marked_source_d22_1637812 extra)

theorem marked_source_ad_3245748 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_0 3245748 23 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_3245748 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 3245748 23 :=
  Row314Owner2815Unmarked.ad_local_3245748 inc (marked_source_ad_3245748 extra)

theorem marked_source_ad_3731380 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_18 3731380 23 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_3731380 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 3731380 23 :=
  Row314Owner2815Unmarked.ad_local_3731380 inc (marked_source_ad_3731380 extra)

theorem marked_source_ad_30234164 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_23 30234164 25 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_30234164 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 30234164 25 :=
  Row314Owner2815Unmarked.ad_local_30234164 inc (marked_source_ad_30234164 extra)

theorem marked_source_ad_6282932 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_33 6282932 23 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_6282932 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 6282932 23 :=
  Row314Owner2815Unmarked.ad_local_6282932 inc (marked_source_ad_6282932 extra)

#print axioms source
#print axioms marked_source
#print axioms classPaid_d22_73652
end CollatzConjecture.Row314Owner2815MarkedSource

import Collatz.Community.Ledger.Row314Owner2815MarkedSource
import Collatz.Community.Ledger.Row314Owner2815LineA

/-!
# Owner-2815 lane: `MarkedSource` for the 23 line-A Local children

Line-A analogue of `Row314Owner2815MarkedSource` (Pandoro180). The helper line
`A u = 181156887442 + 695784701952 u` of `Row314Owner2815LineA` is primitive edge
`⟨26538064786, 77309411328⟩` (prior `none`) of node 2815 at parameter `v = 2+9u`, since
`26538064786 + 77309411328 (2+9u) = 181156887442 + 695784701952 u`. So at a marked point the
owner triple `(2815, 2+9u)` forced by `Row314Owner2815MarkedSource.source` uses every helper on
line A (`lineA_hop_used`) as well as every helper on line B (`Row314Owner2815MarkedSource.hop_used`).

* `marked_source`: `MarkedSource extra C a d` for any chain whose helpers each lie on line A or
  line B at `v = 2+9(a+2^d z)`.
* `marked_source_*`, `classPaid_*`: the 23 Local receipts of `Row314Owner2815LineA` (one, adaptive
  case 17, has a line-B helper too) pay their classes at the actual rank `price extra`, given only
  `inc`.
-/

namespace CollatzConjecture.Row314Owner2815LineASource
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314AffineTerminals (Terminal)
open Row314Owner2815Labels (ClassPaid)
open Row314NestedSiblingRule (price)
open AffineHelperChain (Chain)

private def node2815 : Node := ⟨⟨⟨9225010,26873856⟩,140737544279382⟩,12,[1989, 90, 2076],[⟨⟨⟨106152245650,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨103179982790962,300578991243264⟩,37,false⟩,some 0⟩,⟨⟨⟨18892819090,55037657088⟩,23,true⟩,none⟩,⟨⟨⟨79614183826,231928233984⟩,33,false⟩,none⟩,⟨⟨⟨604570218418,1761205026816⟩,28,true⟩,some 1⟩,⟨⟨⟨302285109682,880602513408⟩,27,true⟩,some 2⟩,⟨⟨⟨716527667602,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨179131917970,521838526464⟩,31,true⟩,none⟩,⟨⟨⟨26538064786,77309411328⟩,33,false⟩,none⟩,⟨⟨⟨955370334610,2783138807808⟩,35,true⟩,none⟩,⟨⟨⟨53076128914,154618822656⟩,34,false⟩,none⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem get2815 : Row314CompFiveGraph.book.get 2815=some node2815 := by rfl
private def edgeA : Edge := ⟨⟨⟨26538064786,77309411328⟩,33,false⟩,none⟩

theorem lineA_used (u : ℕ) :
    Row314CompFiveGraph.Used 2815 (2+9*u) (26538064786+77309411328*(2+9*u)) :=
  Terminal.primitive (header:=Row314CompFiveData.header) get2815
    (show edgeA ∈ node2815.edges by simp [edgeA,node2815])
    (show edgeA.prior=none by rfl) (u:=2+9*u)

/-- A helper on line A at `v = 2+9(a+2^d z)` is `Used` at node 2815. -/
theorem lineA_hop_used {f : Form} {a d : ℕ} (hc : f.constant=181156887442+695784701952*a)
    (hs : f.slope=695784701952*2^d) (z : ℕ) :
    Row314CompFiveGraph.Used 2815 (2+9*(a+2^d*z)) (value f z) := by
  have hit := lineA_used (a+2^d*z)
  have eq : value f z=26538064786+77309411328*(2+9*(a+2^d*z)) := by
    unfold value; rw [hc,hs]; ring
  rw [eq]
  exact hit

/-- `MarkedSource` for a receipt chain of the class `a mod 2^d` whose helpers each lie on line A
or on line B at `v = 2+9(a+2^d z)`. -/
theorem marked_source {extra : ℕ → Prop} {C : Chain} {a d : ℕ}
    (ok : C.hops.all (fun g => decide ((g.form.constant=181156887442+695784701952*a ∧
      g.form.slope=695784701952*2^d) ∨ (g.form.constant=18892819090+55037657088*(2+9*a) ∧
      g.form.slope=495338913792*2^d)))=true) :
    Row314Owner2815Unmarked.MarkedSource extra C a d := by
  intro z mark
  obtain ⟨h,leaf⟩ := Row314Owner2815MarkedSource.source (a+2^d*z) mark
  refine ⟨h,2815,2+9*(a+2^d*z),leaf,?_⟩
  intro g mem
  rcases of_decide_eq_true (List.all_eq_true.mp ok g mem) with ⟨hc,hs⟩ | ⟨hc,hs⟩
  · exact lineA_hop_used hc hs z
  · exact Row314Owner2815MarkedSource.hop_used hc hs z

theorem marked_source_d22_1129127 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_3 1129127 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_1129127 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 1129127 22 :=
  Row314Owner2815LineA.d22_local_1129127 inc (marked_source_d22_1129127 extra)

theorem marked_source_d22_2434471 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_6 2434471 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_2434471 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 2434471 22 :=
  Row314Owner2815LineA.d22_local_2434471 inc (marked_source_d22_2434471 extra)

theorem marked_source_d22_1525671 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_8 1525671 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_1525671 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 1525671 22 :=
  Row314Owner2815LineA.d22_local_1525671 inc (marked_source_d22_1525671 extra)

theorem marked_source_d22_3622823 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_9 3622823 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_3622823 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 3622823 22 :=
  Row314Owner2815LineA.d22_local_3622823 inc (marked_source_d22_3622823 extra)

theorem marked_source_d22_2620071 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_11 2620071 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_2620071 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 2620071 22 :=
  Row314Owner2815LineA.d22_local_2620071 inc (marked_source_d22_2620071 extra)

theorem marked_source_d22_3736487 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_14 3736487 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_3736487 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 3736487 22 :=
  Row314Owner2815LineA.d22_local_3736487 inc (marked_source_d22_3736487 extra)

theorem marked_source_d22_3819431 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_18 3819431 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_3819431 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 3819431 22 :=
  Row314Owner2815LineA.d22_local_3819431 inc (marked_source_d22_3819431 extra)

theorem marked_source_d22_2816679 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_19 2816679 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_2816679 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 2816679 22 :=
  Row314Owner2815LineA.d22_local_2816679 inc (marked_source_d22_2816679 extra)

theorem marked_source_d22_921511 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_26 921511 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_921511 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 921511 22 :=
  Row314Owner2815LineA.d22_local_921511 inc (marked_source_d22_921511 extra)

theorem marked_source_d22_4132519 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314RefinedLocalDepth22.case_2815_29 4132519 22 :=
  marked_source (by decide +kernel)

theorem classPaid_d22_4132519 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 4132519 22 :=
  Row314Owner2815LineA.d22_local_4132519 inc (marked_source_d22_4132519 extra)

theorem marked_source_ad_14910375 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_5 14910375 24 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_14910375 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 14910375 24 :=
  Row314Owner2815LineA.ad_local_14910375 inc (marked_source_ad_14910375 extra)

theorem marked_source_ad_5546919 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_8 5546919 23 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_5546919 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 5546919 23 :=
  Row314Owner2815LineA.ad_local_5546919 inc (marked_source_ad_5546919 extra)

theorem marked_source_ad_3608231 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_13 3608231 23 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_3608231 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 3608231 23 :=
  Row314Owner2815LineA.ad_local_3608231 inc (marked_source_ad_3608231 extra)

theorem marked_source_ad_31999911 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_14 31999911 25 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_31999911 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 31999911 25 :=
  Row314Owner2815LineA.ad_local_31999911 inc (marked_source_ad_31999911 extra)

theorem marked_source_ad_11056551 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_17 11056551 25 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_11056551 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 11056551 25 :=
  Row314Owner2815LineA.ad_local_11056551 inc (marked_source_ad_11056551 extra)

theorem marked_source_ad_23762087 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_20 23762087 25 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_23762087 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 23762087 25 :=
  Row314Owner2815LineA.ad_local_23762087 inc (marked_source_ad_23762087 extra)

theorem marked_source_ad_5086119 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_24 5086119 23 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_5086119 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 5086119 23 :=
  Row314Owner2815LineA.ad_local_5086119 inc (marked_source_ad_5086119 extra)

theorem marked_source_ad_2991015 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_25 2991015 24 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_2991015 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 2991015 24 :=
  Row314Owner2815LineA.ad_local_2991015 inc (marked_source_ad_2991015 extra)

theorem marked_source_ad_6147495 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_26 6147495 23 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_6147495 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 6147495 23 :=
  Row314Owner2815LineA.ad_local_6147495 inc (marked_source_ad_6147495 extra)

theorem marked_source_ad_8250023 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_27 8250023 23 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_8250023 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 8250023 23 :=
  Row314Owner2815LineA.ad_local_8250023 inc (marked_source_ad_8250023 extra)

theorem marked_source_ad_12470951 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_30 12470951 25 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_12470951 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 12470951 25 :=
  Row314Owner2815LineA.ad_local_12470951 inc (marked_source_ad_12470951 extra)

theorem marked_source_ad_6262695 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_31 6262695 25 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_6262695 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 6262695 25 :=
  Row314Owner2815LineA.ad_local_6262695 inc (marked_source_ad_6262695 extra)

theorem marked_source_ad_12562599 (extra : ℕ → Prop) :
    Row314Owner2815Unmarked.MarkedSource extra Row314AdaptiveLocalReceipts.case_2815_32 12562599 24 :=
  marked_source (by decide +kernel)

theorem classPaid_ad_12562599 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 12562599 24 :=
  Row314Owner2815LineA.ad_local_12562599 inc (marked_source_ad_12562599 extra)

#print axioms marked_source
#print axioms classPaid_ad_11056551
end CollatzConjecture.Row314Owner2815LineASource

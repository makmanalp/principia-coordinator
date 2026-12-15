import Collatz.Community.Ledger.Row314EnvelopeLocateAvoid
import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.Row314CommonRank

/-!
# Pick never selects three catalogue-row nodes on their row rays

One `checkTree` pass over the 47 selector chapters (the landed `locate_safe` method of
`Row314CompFiveLocateAvoidChapter0/1`, with a new bad-ray table): `pick` never returns node 143
at parameters 509 mod 512 or 25853 mod 131072, node 837 at 2529 mod 4096, or node 3207 at
5750 mod 16384 or 489078 mod 4194304.  These are the row rays of tile B16 (row (2,16), buyer
form 34893586 + 37748736 j) and of catalogue cells 24 and 26 at those nodes.
Pandoro96 (Opus 5.5) for @mali.
-/

namespace CollatzConjecture.Row314CatalogueRowPickAvoid
open Row314EnvelopeLocateAvoid (ChosenSafe locate_safe empty push)
open Row314CompFiveLocate
open Row314CompFiveSelector
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- Row rays (parameter residues) at which the three nodes must never be picked. -/
def pickBad : ℕ → List Row314GraphModularAvoid.Ray
  | 143 => [(509, 512), (25853, 131072)]
  | 837 => [(2529, 4096)]
  | 3207 => [(5750, 16384), (489078, 4194304)]
  | _ => []

open private prior0 tree0 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe0 : ChosenSafe pickBad take0 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior0) (tree:=tree0) (n:=root0)
    (by decide +kernel) empty

open private prior1 tree1 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe1 : ChosenSafe pickBad take1 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior1) (tree:=tree1) (n:=root1)
    (by decide +kernel) empty

open private prior2 tree2 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe2 : ChosenSafe pickBad take2 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior2) (tree:=tree2) (n:=root2)
    (by decide +kernel) (push empty safe0)

open private prior3 tree3 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe3 : ChosenSafe pickBad take3 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior3) (tree:=tree3) (n:=root3)
    (by decide +kernel) empty

open private prior4 tree4 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe4 : ChosenSafe pickBad take4 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior4) (tree:=tree4) (n:=root4)
    (by decide +kernel) empty

open private prior5 tree5 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe5 : ChosenSafe pickBad take5 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior5) (tree:=tree5) (n:=root5)
    (by decide +kernel) empty

open private prior6 tree6 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe6 : ChosenSafe pickBad take6 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior6) (tree:=tree6) (n:=root6)
    (by decide +kernel) empty

open private prior7 tree7 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe7 : ChosenSafe pickBad take7 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior7) (tree:=tree7) (n:=root7)
    (by decide +kernel) empty

open private prior8 tree8 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe8 : ChosenSafe pickBad take8 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior8) (tree:=tree8) (n:=root8)
    (by decide +kernel) (push empty safe7)

open private prior9 tree9 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe9 : ChosenSafe pickBad take9 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior9) (tree:=tree9) (n:=root9)
    (by decide +kernel) (push empty safe4)

open private prior10 tree10 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe10 : ChosenSafe pickBad take10 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior10) (tree:=tree10) (n:=root10)
    (by decide +kernel) (push empty safe8)

open private prior11 tree11 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe11 : ChosenSafe pickBad take11 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior11) (tree:=tree11) (n:=root11)
    (by decide +kernel) empty

open private prior12 tree12 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe12 : ChosenSafe pickBad take12 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior12) (tree:=tree12) (n:=root12)
    (by decide +kernel) empty

open private prior13 tree13 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe13 : ChosenSafe pickBad take13 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior13) (tree:=tree13) (n:=root13)
    (by decide +kernel) empty

open private prior14 tree14 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe14 : ChosenSafe pickBad take14 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior14) (tree:=tree14) (n:=root14)
    (by decide +kernel) empty

open private prior15 tree15 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe15 : ChosenSafe pickBad take15 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior15) (tree:=tree15) (n:=root15)
    (by decide +kernel) (push empty safe13)

open private prior16 tree16 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe16 : ChosenSafe pickBad take16 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior16) (tree:=tree16) (n:=root16)
    (by decide +kernel) empty

open private prior17 tree17 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe17 : ChosenSafe pickBad take17 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior17) (tree:=tree17) (n:=root17)
    (by decide +kernel) empty

open private prior18 tree18 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe18 : ChosenSafe pickBad take18 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior18) (tree:=tree18) (n:=root18)
    (by decide +kernel) (push empty safe17)

open private prior19 tree19 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe19 : ChosenSafe pickBad take19 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior19) (tree:=tree19) (n:=root19)
    (by decide +kernel) empty

open private prior20 tree20 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe20 : ChosenSafe pickBad take20 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior20) (tree:=tree20) (n:=root20)
    (by decide +kernel) empty

open private prior21 tree21 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe21 : ChosenSafe pickBad take21 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior21) (tree:=tree21) (n:=root21)
    (by decide +kernel) empty

open private prior22 tree22 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe22 : ChosenSafe pickBad take22 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior22) (tree:=tree22) (n:=root22)
    (by decide +kernel) empty

open private prior23 tree23 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe23 : ChosenSafe pickBad take23 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior23) (tree:=tree23) (n:=root23)
    (by decide +kernel) (push empty safe22)

open private prior24 tree24 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe24 : ChosenSafe pickBad take24 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior24) (tree:=tree24) (n:=root24)
    (by decide +kernel) (push (push (push empty safe16) safe18) safe19)

open private prior25 tree25 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe25 : ChosenSafe pickBad take25 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior25) (tree:=tree25) (n:=root25)
    (by decide +kernel) (push (push (push (push empty safe11) safe12) safe15) safe14)

open private prior26 tree26 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe26 : ChosenSafe pickBad take26 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior26) (tree:=tree26) (n:=root26)
    (by decide +kernel) (push (push (push (push empty safe9) safe6) safe5) safe10)

open private prior27 tree27 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe27 : ChosenSafe pickBad take27 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior27) (tree:=tree27) (n:=root27)
    (by decide +kernel) empty

open private prior28 tree28 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe28 : ChosenSafe pickBad take28 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior28) (tree:=tree28) (n:=root28)
    (by decide +kernel) empty

open private prior29 tree29 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe29 : ChosenSafe pickBad take29 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior29) (tree:=tree29) (n:=root29)
    (by decide +kernel) empty

open private prior30 tree30 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe30 : ChosenSafe pickBad take30 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior30) (tree:=tree30) (n:=root30)
    (by decide +kernel) (push empty safe27)

open private prior31 tree31 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe31 : ChosenSafe pickBad take31 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior31) (tree:=tree31) (n:=root31)
    (by decide +kernel) empty

open private prior32 tree32 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe32 : ChosenSafe pickBad take32 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior32) (tree:=tree32) (n:=root32)
    (by decide +kernel) empty

open private prior33 tree33 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe33 : ChosenSafe pickBad take33 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior33) (tree:=tree33) (n:=root33)
    (by decide +kernel) empty

open private prior34 tree34 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe34 : ChosenSafe pickBad take34 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior34) (tree:=tree34) (n:=root34)
    (by decide +kernel) empty

open private prior35 tree35 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe35 : ChosenSafe pickBad take35 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior35) (tree:=tree35) (n:=root35)
    (by decide +kernel) empty

open private prior36 tree36 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe36 : ChosenSafe pickBad take36 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior36) (tree:=tree36) (n:=root36)
    (by decide +kernel) empty

open private prior37 tree37 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe37 : ChosenSafe pickBad take37 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior37) (tree:=tree37) (n:=root37)
    (by decide +kernel) (push empty safe36)

open private prior38 tree38 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe38 : ChosenSafe pickBad take38 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior38) (tree:=tree38) (n:=root38)
    (by decide +kernel) (push empty safe32)

open private prior39 tree39 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe39 : ChosenSafe pickBad take39 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior39) (tree:=tree39) (n:=root39)
    (by decide +kernel) empty

open private prior40 tree40 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe40 : ChosenSafe pickBad take40 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior40) (tree:=tree40) (n:=root40)
    (by decide +kernel) empty

open private prior41 tree41 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe41 : ChosenSafe pickBad take41 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior41) (tree:=tree41) (n:=root41)
    (by decide +kernel) (push empty safe39)

open private prior42 tree42 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe42 : ChosenSafe pickBad take42 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior42) (tree:=tree42) (n:=root42)
    (by decide +kernel) (push (push empty safe41) safe40)

open private prior43 tree43 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe43 : ChosenSafe pickBad take43 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior43) (tree:=tree43) (n:=root43)
    (by decide +kernel) (push (push (push (push empty safe30) safe31) safe28) safe29)

open private prior44 tree44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe44 : ChosenSafe pickBad take44 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior44) (tree:=tree44) (n:=root44)
    (by decide +kernel) (push (push (push empty safe2) safe1) safe3)

open private prior45 tree45 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe45 : ChosenSafe pickBad take45 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior45) (tree:=tree45) (n:=root45)
    (by decide +kernel) (push (push (push (push (push (push (push empty safe43) safe38) safe33) safe35) safe34) safe37) safe42)

open private prior46 tree46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe46 : ChosenSafe pickBad take46 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior46) (tree:=tree46) (n:=root46)
    (by decide +kernel) (push (push (push (push (push (push (push (push empty safe44) safe26) safe25) safe24) safe21) safe20) safe23) safe45)

theorem pick_safe (t : ℕ) {z : Row314EnvelopeLocate.Contact} (selected : pick t = some z) :
    Row314GraphModularAvoid.Safe pickBad z.index z.parameter :=
  safe46 t z selected

#print axioms pick_safe

end CollatzConjecture.Row314CatalogueRowPickAvoid


/-!
# Row rays of tile B16 and catalogue cell 26 in the CompFive terminal graph

One index-aware pass of the landed `Row314GraphModularAvoid.node` audit over all 4,865 nodes of
`Row314CompFiveGraph.book`, for two buyer rays at once:
* tile B16 (row (2,16)): buyer form `34893586 + 37748736 j`; exactly ten nodes have a row ray;
* catalogue cell 26: buyer form `4130631442 + 86973087744 j`; only node 3207 has a row ray.
Consequence (`row_source`, `cell_source`): a `Used i u c` terminal ending on the buyer form forces
the parameter `u` into the listed ray of node `i`.  Pandoro96 (Opus 5.5) for @mali.
-/

namespace CollatzConjecture.Row314CatalogueRowAudit

open Row314GraphModularAvoid (Ray In Safe node safe)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData
open Row314CheckedSegments (ofList append Segment)
open Row314EnvelopeFootprintBatch (Node)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

/-- Tile B16 buyer ray. -/
abbrev rowB : Ray := (34893586, 37748736)
/-- Catalogue cell 26 buyer ray. -/
abbrev cell26 : Ray := (4130631442, 86973087744)

/-- Parameter rays of the B16 row, node by node (pullbacks of `rowB`). -/
def rowBad : ℕ → List Ray
  | 143 => [(509, 512)]
  | 837 => [(2529, 4096)]
  | 1050 => [(1058, 2048)]
  | 1495 => [(163, 256)]
  | 3207 => [(5750, 16384)]
  | 4041 => [(5052, 16384)]
  | 4244 => [(90, 256)]
  | 4319 => [(44, 128)]
  | 4575 => [(9332, 16384)]
  | 4683 => [(92, 256)]
  | _ => []

/-- Parameter rays of catalogue cell 26: node 3207 only. -/
def cellBad : ℕ → List Ray
  | 3207 => [(489078, 4194304)]
  | _ => []

private def test (i : ℕ) (n : Node) : Bool :=
  node header rowB rowBad i n && node header cell26 cellBad i n

private def checkL : ℕ → List Node → Bool
  | _, [] => true
  | s, n :: ns => test s n && checkL (s+1) ns

private def Checks {start count : ℕ} (seg : Segment header start count) : Prop :=
  ∀ k n, seg.get k = some n → test (start+k) n = true

private theorem get_checked {start : ℕ} {ns : List Node}
    (audit : checkL start ns = true) {k : ℕ} {n : Node} (h : ns[k]? = some n) :
    test (start+k) n = true := by
  induction ns generalizing start k with
  | nil => simp at h
  | cons a rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp audit
    cases k with
    | zero =>
      have eq : a = n := Option.some.inj h
      simpa only [Nat.add_zero, eq] using head
    | succ k =>
      have later := ih tail (show rest[k]? = some n from h)
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using later

private theorem ofList_checks {start : ℕ} {ns : List Node}
    {ok : Row314EnvelopeFootprintBatch.check header start ns = true}
    (audit : checkL start ns = true) : Checks (ofList ok) := by
  intro k n h
  exact get_checked audit (show ns[k]? = some n from h)

private theorem append_checks {start a b : ℕ}
    {left : Segment header start a} {right : Segment header (start+a) b}
    (lo : Checks left) (hi : Checks right) : Checks (append left right) := by
  intro k n hit
  change (if k < a then left.get k else right.get (k-a)) = some n at hit
  split at hit
  · exact lo _ _ hit
  · have eq : start+a+(k-a) = start+k := by omega
    exact eq ▸ hi _ _ hit

open Row314CompFiveGraph
private theorem part0_audit : Checks part0 := by
  change Checks ((append (append (append (append (ofList valid0) (append (ofList valid1) (ofList valid2))) (append (ofList valid3) (append (ofList valid4) (ofList valid5)))) (append (append (ofList valid6) (append (ofList valid7) (ofList valid8))) (append (ofList valid9) (append (ofList valid10) (ofList valid11))))) (append (append (append (ofList valid12) (append (ofList valid13) (ofList valid14))) (append (ofList valid15) (append (ofList valid16) (ofList valid17)))) (append (append (ofList valid18) (append (ofList valid19) (ofList valid20))) (append (ofList valid21) (append (ofList valid22) (ofList valid23)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part1_audit : Checks part1 := by
  change Checks ((append (append (append (append (ofList valid24) (append (ofList valid25) (ofList valid26))) (append (ofList valid27) (append (ofList valid28) (ofList valid29)))) (append (append (ofList valid30) (append (ofList valid31) (ofList valid32))) (append (ofList valid33) (append (ofList valid34) (ofList valid35))))) (append (append (append (ofList valid36) (append (ofList valid37) (ofList valid38))) (append (ofList valid39) (append (ofList valid40) (ofList valid41)))) (append (append (ofList valid42) (append (ofList valid43) (ofList valid44))) (append (ofList valid45) (append (ofList valid46) (ofList valid47)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part2_audit : Checks part2 := by
  change Checks ((append (append (append (append (ofList valid48) (append (ofList valid49) (ofList valid50))) (append (ofList valid51) (append (ofList valid52) (ofList valid53)))) (append (append (ofList valid54) (append (ofList valid55) (ofList valid56))) (append (ofList valid57) (append (ofList valid58) (ofList valid59))))) (append (append (append (ofList valid60) (append (ofList valid61) (ofList valid62))) (append (ofList valid63) (append (ofList valid64) (ofList valid65)))) (append (append (ofList valid66) (append (ofList valid67) (ofList valid68))) (append (ofList valid69) (append (ofList valid70) (ofList valid71)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part3_audit : Checks part3 := by
  change Checks ((append (append (append (append (ofList valid72) (append (ofList valid73) (ofList valid74))) (append (ofList valid75) (append (ofList valid76) (ofList valid77)))) (append (append (ofList valid78) (append (ofList valid79) (ofList valid80))) (append (ofList valid81) (append (ofList valid82) (ofList valid83))))) (append (append (append (ofList valid84) (append (ofList valid85) (ofList valid86))) (append (ofList valid87) (append (ofList valid88) (ofList valid89)))) (append (append (ofList valid90) (append (ofList valid91) (ofList valid92))) (append (ofList valid93) (append (ofList valid94) (ofList valid95)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part4_audit : Checks part4 := by
  change Checks ((append (append (append (append (ofList valid96) (append (ofList valid97) (ofList valid98))) (append (ofList valid99) (append (ofList valid100) (ofList valid101)))) (append (append (ofList valid102) (append (ofList valid103) (ofList valid104))) (append (ofList valid105) (append (ofList valid106) (ofList valid107))))) (append (append (append (ofList valid108) (append (ofList valid109) (ofList valid110))) (append (ofList valid111) (append (ofList valid112) (ofList valid113)))) (append (append (ofList valid114) (append (ofList valid115) (ofList valid116))) (append (ofList valid117) (append (ofList valid118) (ofList valid119)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part5_audit : Checks part5 := by
  change Checks ((append (append (append (append (ofList valid120) (append (ofList valid121) (ofList valid122))) (append (ofList valid123) (append (ofList valid124) (ofList valid125)))) (append (append (ofList valid126) (append (ofList valid127) (ofList valid128))) (append (ofList valid129) (append (ofList valid130) (ofList valid131))))) (append (append (append (ofList valid132) (append (ofList valid133) (ofList valid134))) (append (ofList valid135) (append (ofList valid136) (ofList valid137)))) (append (append (ofList valid138) (append (ofList valid139) (ofList valid140))) (append (ofList valid141) (append (ofList valid142) (ofList valid143)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part6_audit : Checks part6 := by
  change Checks ((append (append (append (append (ofList valid144) (append (ofList valid145) (ofList valid146))) (append (ofList valid147) (append (ofList valid148) (ofList valid149)))) (append (append (ofList valid150) (append (ofList valid151) (ofList valid152))) (append (ofList valid153) (append (ofList valid154) (ofList valid155))))) (append (append (append (ofList valid156) (append (ofList valid157) (ofList valid158))) (append (ofList valid159) (append (ofList valid160) (ofList valid161)))) (append (append (ofList valid162) (append (ofList valid163) (ofList valid164))) (append (ofList valid165) (append (ofList valid166) (ofList valid167)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part7_audit : Checks part7 := by
  change Checks ((append (append (append (append (ofList valid168) (append (ofList valid169) (ofList valid170))) (append (ofList valid171) (append (ofList valid172) (ofList valid173)))) (append (append (ofList valid174) (append (ofList valid175) (ofList valid176))) (append (ofList valid177) (append (ofList valid178) (ofList valid179))))) (append (append (append (ofList valid180) (append (ofList valid181) (ofList valid182))) (append (ofList valid183) (append (ofList valid184) (ofList valid185)))) (append (append (ofList valid186) (append (ofList valid187) (ofList valid188))) (append (ofList valid189) (append (ofList valid190) (ofList valid191)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part8_audit : Checks part8 := by
  change Checks ((append (append (append (append (ofList valid192) (append (ofList valid193) (ofList valid194))) (append (ofList valid195) (append (ofList valid196) (ofList valid197)))) (append (append (ofList valid198) (append (ofList valid199) (ofList valid200))) (append (ofList valid201) (append (ofList valid202) (ofList valid203))))) (append (append (append (ofList valid204) (append (ofList valid205) (ofList valid206))) (append (ofList valid207) (append (ofList valid208) (ofList valid209)))) (append (append (ofList valid210) (append (ofList valid211) (ofList valid212))) (append (ofList valid213) (append (ofList valid214) (ofList valid215)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part9_audit : Checks part9 := by
  change Checks ((append (append (append (append (ofList valid216) (append (ofList valid217) (ofList valid218))) (append (ofList valid219) (append (ofList valid220) (ofList valid221)))) (append (append (ofList valid222) (append (ofList valid223) (ofList valid224))) (append (ofList valid225) (append (ofList valid226) (ofList valid227))))) (append (append (append (ofList valid228) (append (ofList valid229) (ofList valid230))) (append (ofList valid231) (append (ofList valid232) (ofList valid233)))) (append (append (ofList valid234) (append (ofList valid235) (ofList valid236))) (append (ofList valid237) (append (ofList valid238) (ofList valid239)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part10_audit : Checks part10 := by
  change Checks ((append (append (append (append (ofList valid240) (append (ofList valid241) (ofList valid242))) (append (ofList valid243) (append (ofList valid244) (ofList valid245)))) (append (append (ofList valid246) (append (ofList valid247) (ofList valid248))) (append (ofList valid249) (append (ofList valid250) (ofList valid251))))) (append (append (append (ofList valid252) (append (ofList valid253) (ofList valid254))) (append (ofList valid255) (append (ofList valid256) (ofList valid257)))) (append (append (ofList valid258) (append (ofList valid259) (ofList valid260))) (append (ofList valid261) (append (ofList valid262) (ofList valid263)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part11_audit : Checks part11 := by
  change Checks ((append (append (append (append (ofList valid264) (append (ofList valid265) (ofList valid266))) (append (ofList valid267) (append (ofList valid268) (ofList valid269)))) (append (append (ofList valid270) (append (ofList valid271) (ofList valid272))) (append (ofList valid273) (append (ofList valid274) (ofList valid275))))) (append (append (append (ofList valid276) (append (ofList valid277) (ofList valid278))) (append (ofList valid279) (append (ofList valid280) (ofList valid281)))) (append (append (ofList valid282) (append (ofList valid283) (ofList valid284))) (append (ofList valid285) (append (ofList valid286) (ofList valid287)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part12_audit : Checks part12 := by
  change Checks ((append (append (append (append (ofList valid288) (append (ofList valid289) (ofList valid290))) (append (ofList valid291) (append (ofList valid292) (ofList valid293)))) (append (append (ofList valid294) (append (ofList valid295) (ofList valid296))) (append (ofList valid297) (append (ofList valid298) (ofList valid299))))) (append (append (append (ofList valid300) (append (ofList valid301) (ofList valid302))) (append (ofList valid303) (append (ofList valid304) (ofList valid305)))) (append (append (ofList valid306) (append (ofList valid307) (ofList valid308))) (append (ofList valid309) (append (ofList valid310) (ofList valid311)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part13_audit : Checks part13 := by
  change Checks ((append (append (append (append (ofList valid312) (append (ofList valid313) (ofList valid314))) (append (ofList valid315) (append (ofList valid316) (ofList valid317)))) (append (append (ofList valid318) (append (ofList valid319) (ofList valid320))) (append (ofList valid321) (append (ofList valid322) (ofList valid323))))) (append (append (append (ofList valid324) (append (ofList valid325) (ofList valid326))) (append (ofList valid327) (append (ofList valid328) (ofList valid329)))) (append (append (ofList valid330) (append (ofList valid331) (ofList valid332))) (append (ofList valid333) (append (ofList valid334) (ofList valid335)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part14_audit : Checks part14 := by
  change Checks ((append (append (append (append (ofList valid336) (append (ofList valid337) (ofList valid338))) (append (ofList valid339) (append (ofList valid340) (ofList valid341)))) (append (append (ofList valid342) (append (ofList valid343) (ofList valid344))) (append (ofList valid345) (append (ofList valid346) (ofList valid347))))) (append (append (append (ofList valid348) (append (ofList valid349) (ofList valid350))) (append (ofList valid351) (append (ofList valid352) (ofList valid353)))) (append (append (ofList valid354) (append (ofList valid355) (ofList valid356))) (append (ofList valid357) (append (ofList valid358) (ofList valid359)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part15_audit : Checks part15 := by
  change Checks ((append (append (append (append (ofList valid360) (append (ofList valid361) (ofList valid362))) (append (ofList valid363) (append (ofList valid364) (ofList valid365)))) (append (append (ofList valid366) (append (ofList valid367) (ofList valid368))) (append (ofList valid369) (append (ofList valid370) (ofList valid371))))) (append (append (append (ofList valid372) (append (ofList valid373) (ofList valid374))) (append (ofList valid375) (append (ofList valid376) (ofList valid377)))) (append (append (ofList valid378) (append (ofList valid379) (ofList valid380))) (append (ofList valid381) (append (ofList valid382) (ofList valid383)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part16_audit : Checks part16 := by
  change Checks ((append (append (append (append (ofList valid384) (append (ofList valid385) (ofList valid386))) (append (ofList valid387) (append (ofList valid388) (ofList valid389)))) (append (append (ofList valid390) (append (ofList valid391) (ofList valid392))) (append (ofList valid393) (append (ofList valid394) (ofList valid395))))) (append (append (append (ofList valid396) (append (ofList valid397) (ofList valid398))) (append (ofList valid399) (append (ofList valid400) (ofList valid401)))) (append (append (ofList valid402) (append (ofList valid403) (ofList valid404))) (append (ofList valid405) (append (ofList valid406) (ofList valid407)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part17_audit : Checks part17 := by
  change Checks ((append (append (append (append (ofList valid408) (append (ofList valid409) (ofList valid410))) (append (ofList valid411) (append (ofList valid412) (ofList valid413)))) (append (append (ofList valid414) (append (ofList valid415) (ofList valid416))) (append (ofList valid417) (append (ofList valid418) (ofList valid419))))) (append (append (append (ofList valid420) (append (ofList valid421) (ofList valid422))) (append (ofList valid423) (append (ofList valid424) (ofList valid425)))) (append (append (ofList valid426) (append (ofList valid427) (ofList valid428))) (append (ofList valid429) (append (ofList valid430) (ofList valid431)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part18_audit : Checks part18 := by
  change Checks ((append (append (append (append (ofList valid432) (append (ofList valid433) (ofList valid434))) (append (ofList valid435) (append (ofList valid436) (ofList valid437)))) (append (append (ofList valid438) (append (ofList valid439) (ofList valid440))) (append (ofList valid441) (append (ofList valid442) (ofList valid443))))) (append (append (append (ofList valid444) (append (ofList valid445) (ofList valid446))) (append (ofList valid447) (append (ofList valid448) (ofList valid449)))) (append (append (ofList valid450) (append (ofList valid451) (ofList valid452))) (append (ofList valid453) (append (ofList valid454) (ofList valid455)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part19_audit : Checks part19 := by
  change Checks ((append (append (append (append (ofList valid456) (append (ofList valid457) (ofList valid458))) (append (ofList valid459) (append (ofList valid460) (ofList valid461)))) (append (append (ofList valid462) (append (ofList valid463) (ofList valid464))) (append (ofList valid465) (append (ofList valid466) (ofList valid467))))) (append (append (append (ofList valid468) (append (ofList valid469) (ofList valid470))) (append (ofList valid471) (append (ofList valid472) (ofList valid473)))) (append (append (ofList valid474) (append (ofList valid475) (ofList valid476))) (append (ofList valid477) (append (ofList valid478) (ofList valid479)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part20_audit : Checks part20 := by
  change Checks ((append (append (append (append (ofList valid480) (append (ofList valid481) (ofList valid482))) (append (ofList valid483) (append (ofList valid484) (ofList valid485)))) (append (append (ofList valid486) (append (ofList valid487) (ofList valid488))) (append (ofList valid489) (append (ofList valid490) (ofList valid491))))) (append (append (append (ofList valid492) (append (ofList valid493) (ofList valid494))) (append (ofList valid495) (append (ofList valid496) (ofList valid497)))) (append (append (ofList valid498) (append (ofList valid499) (ofList valid500))) (append (ofList valid501) (append (ofList valid502) (ofList valid503)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part21_audit : Checks part21 := by
  change Checks ((append (append (append (append (ofList valid504) (append (ofList valid505) (ofList valid506))) (append (ofList valid507) (append (ofList valid508) (ofList valid509)))) (append (append (ofList valid510) (append (ofList valid511) (ofList valid512))) (append (ofList valid513) (append (ofList valid514) (ofList valid515))))) (append (append (append (ofList valid516) (append (ofList valid517) (ofList valid518))) (append (ofList valid519) (append (ofList valid520) (ofList valid521)))) (append (append (ofList valid522) (append (ofList valid523) (ofList valid524))) (append (ofList valid525) (append (ofList valid526) (ofList valid527)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part22_audit : Checks part22 := by
  change Checks ((append (append (append (append (ofList valid528) (append (ofList valid529) (ofList valid530))) (append (ofList valid531) (append (ofList valid532) (ofList valid533)))) (append (append (ofList valid534) (append (ofList valid535) (ofList valid536))) (append (ofList valid537) (append (ofList valid538) (ofList valid539))))) (append (append (append (ofList valid540) (append (ofList valid541) (ofList valid542))) (append (ofList valid543) (append (ofList valid544) (ofList valid545)))) (append (append (ofList valid546) (append (ofList valid547) (ofList valid548))) (append (ofList valid549) (append (ofList valid550) (ofList valid551)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part23_audit : Checks part23 := by
  change Checks ((append (append (append (append (ofList valid552) (append (ofList valid553) (ofList valid554))) (append (ofList valid555) (append (ofList valid556) (ofList valid557)))) (append (append (ofList valid558) (append (ofList valid559) (ofList valid560))) (append (ofList valid561) (append (ofList valid562) (ofList valid563))))) (append (append (append (ofList valid564) (append (ofList valid565) (ofList valid566))) (append (ofList valid567) (append (ofList valid568) (ofList valid569)))) (append (append (ofList valid570) (append (ofList valid571) (ofList valid572))) (append (ofList valid573) (append (ofList valid574) (ofList valid575)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part24_audit : Checks part24 := by
  change Checks ((append (append (append (append (ofList valid576) (append (ofList valid577) (ofList valid578))) (append (ofList valid579) (append (ofList valid580) (ofList valid581)))) (append (append (ofList valid582) (append (ofList valid583) (ofList valid584))) (append (ofList valid585) (append (ofList valid586) (ofList valid587))))) (append (append (append (ofList valid588) (append (ofList valid589) (ofList valid590))) (append (ofList valid591) (append (ofList valid592) (ofList valid593)))) (append (append (ofList valid594) (append (ofList valid595) (ofList valid596))) (append (ofList valid597) (append (ofList valid598) (ofList valid599)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part25_audit : Checks part25 := by
  change Checks ((append (append (append (append (ofList valid600) (ofList valid601)) (append (ofList valid602) (append (ofList valid603) (ofList valid604)))) (append (append (ofList valid605) (ofList valid606)) (append (ofList valid607) (append (ofList valid608) (ofList valid609))))) (append (append (append (ofList valid610) (ofList valid611)) (append (ofList valid612) (append (ofList valid613) (ofList valid614)))) (append (append (ofList valid615) (append (ofList valid616) (ofList valid617))) (append (ofList valid618) (append (ofList valid619) (ofList valid620)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem audit : Checks book := (append_checks (append_checks (append_checks (append_checks part0_audit (append_checks part1_audit part2_audit)) (append_checks part3_audit (append_checks part4_audit part5_audit))) (append_checks (append_checks part6_audit (append_checks part7_audit part8_audit)) (append_checks (append_checks part9_audit part10_audit) (append_checks part11_audit part12_audit)))) (append_checks (append_checks (append_checks part13_audit (append_checks part14_audit part15_audit)) (append_checks part16_audit (append_checks part17_audit part18_audit))) (append_checks (append_checks part19_audit (append_checks part20_audit part21_audit)) (append_checks (append_checks part22_audit part23_audit) (append_checks part24_audit part25_audit)))))

private theorem audit_at {i : ℕ} {n : Node} (hit : book.get i = some n) : test i n = true := by
  simpa only [Nat.zero_add] using audit i n hit

/-- Every B16 buyer reached by a terminal comes from a listed parameter ray. -/
theorem row_source {i u j : ℕ} (used : Used i u (34893586 + 37748736*j)) :
    ∃ r ∈ rowBad i, In r u := by
  by_contra none
  have good : Safe rowBad i u := fun r mem hr => none ⟨r, mem, hr⟩
  refine safe (target := rowB) (fun i n hit => (Bool.and_eq_true_iff.mp (audit_at hit)).1)
    used good ?_
  show (34893586 + 37748736*j) % 37748736 = 34893586 % 37748736
  omega

/-- Every cell-26 buyer reached by a terminal comes from node 3207's ray. -/
theorem cell_source {i u j : ℕ} (used : Used i u (4130631442 + 86973087744*j)) :
    ∃ r ∈ cellBad i, In r u := by
  by_contra none
  have good : Safe cellBad i u := fun r mem hr => none ⟨r, mem, hr⟩
  refine safe (target := cell26) (fun i n hit => (Bool.and_eq_true_iff.mp (audit_at hit)).2)
    used good ?_
  show (4130631442 + 86973087744*j) % 86973087744 = 4130631442 % 86973087744
  omega

#print axioms row_source
#print axioms cell_source

end CollatzConjecture.Row314CatalogueRowAudit

namespace CollatzConjecture.Row314CatalogueRowTerminals

open ThreeHeightSixGateCertificates (Form value)
open Row314GraphModularAvoid (Ray In)
open Row314CommonRank (parent)
open Row314CatalogueRowAudit (rowBad cellBad row_source cell_source)
open Row314CatalogueRowPickAvoid (pickBad pick_safe)

/-- The seven owner progressions of tile B16, as `parent h = o.1 + o.2*w`
(nodes 4244, 4041, 1495, 4683, 4319, 4575, 1050). -/
def owners : List (ℕ × ℕ) :=
  [(814664242, 2293235712), (407329597234, 1320903770112), (4400794162, 6879707136),
   (7428996658, 20639121408), (267307570, 764411904), (83596437298, 146767085568),
   (14219587378, 27518828544)]

private theorem header_flat {i c s : ℕ} {d : Row314EnvelopePaths.Claim}
    (hd : Row314CompFiveData.header i = some d)
    (flat : (Row314CompFiveData.header i).map (fun d => (d.form.constant, d.form.slope)) = some (c, s)) :
    d.form.constant = c ∧ d.form.slope = s := by
  rw [hd] at flat
  have := Option.some.inj flat
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

private theorem h4244 : (Row314CompFiveData.header 4244).map (fun d => (d.form.constant, d.form.slope)) = some (8448562, 8957952) := by decide +kernel
private theorem h4041 : (Row314CompFiveData.header 4041).map (fun d => (d.form.constant, d.form.slope)) = some (29435698, 80621568) := by decide +kernel
private theorem h1495 : (Row314CompFiveData.header 1495).map (fun d => (d.form.constant, d.form.slope)) = some (20355634, 26873856) := by decide +kernel
private theorem h4683 : (Row314CompFiveData.header 4683).map (fun d => (d.form.constant, d.form.slope)) = some (11812402, 80621568) := by decide +kernel
private theorem h4319 : (Row314CompFiveData.header 4319).map (fun d => (d.form.constant, d.form.slope)) = some (4540978, 5971968) := by decide +kernel
private theorem h4575 : (Row314CompFiveData.header 4575).map (fun d => (d.form.constant, d.form.slope)) = some (829234, 8957952) := by decide +kernel
private theorem h1050 : (Row314CompFiveData.header 1050).map (fun d => (d.form.constant, d.form.slope)) = some (3317554, 13436928) := by decide +kernel

private theorem row_cases {i : ℕ} {r : Ray} (mem : r ∈ rowBad i) :
    (i = 143 ∧ r = (509, 512)) ∨ (i = 837 ∧ r = (2529, 4096)) ∨ (i = 1050 ∧ r = (1058, 2048)) ∨
    (i = 1495 ∧ r = (163, 256)) ∨ (i = 3207 ∧ r = (5750, 16384)) ∨ (i = 4041 ∧ r = (5052, 16384)) ∨
    (i = 4244 ∧ r = (90, 256)) ∨ (i = 4319 ∧ r = (44, 128)) ∨ (i = 4575 ∧ r = (9332, 16384)) ∨
    (i = 4683 ∧ r = (92, 256)) := by
  unfold rowBad at mem
  split at mem <;> simp_all

/-- Tile B16: a companion-five issuer `h` whose selected terminal is a B16 buyer lies on one
of the seven owner progressions (the other three row nodes 143, 837, 3207 are never picked
on their row rays). -/
theorem owner_of_terminal {h j : ℕ} (five : h % 8 = 7)
    (hit : Row314CostedPointed.terminal h (34893586 + 37748736*j)) :
    ∃ o ∈ owners, ∃ w, parent h = o.1 + o.2*w := by
  obtain ⟨z, picked, used, _⟩ := hit
  obtain ⟨z', picked', hd, address, _⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [picked] at picked'
  have e : z = z' := Option.some.inj picked'
  subst e
  have safeP := pick_safe (h/8) picked
  obtain ⟨r, mem, inR⟩ := row_source used
  have par : parent h = value z.claim.form z.parameter := by
    rw [address]; unfold parent; omega
  unfold In at inR
  unfold value at par
  rcases row_cases mem with ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ |
      ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · exact (safeP (509, 512) (by rw [hi]; decide) inR).elim
  · exact (safeP (2529, 4096) (by rw [hi]; decide) inR).elim
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h1050
    refine ⟨(14219587378, 27518828544), by decide, z.parameter / 2048, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 2048 = 1058 % 2048 at inR
    show 3317554 + 13436928 * z.parameter = 14219587378 + 27518828544 * (z.parameter / 2048)
    omega
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h1495
    refine ⟨(4400794162, 6879707136), by decide, z.parameter / 256, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 256 = 163 % 256 at inR
    show 20355634 + 26873856 * z.parameter = 4400794162 + 6879707136 * (z.parameter / 256)
    omega
  · exact (safeP (5750, 16384) (by rw [hi]; decide) inR).elim
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h4041
    refine ⟨(407329597234, 1320903770112), by decide, z.parameter / 16384, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 16384 = 5052 % 16384 at inR
    show 29435698 + 80621568 * z.parameter = 407329597234 + 1320903770112 * (z.parameter / 16384)
    omega
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h4244
    refine ⟨(814664242, 2293235712), by decide, z.parameter / 256, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 256 = 90 % 256 at inR
    show 8448562 + 8957952 * z.parameter = 814664242 + 2293235712 * (z.parameter / 256)
    omega
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h4319
    refine ⟨(267307570, 764411904), by decide, z.parameter / 128, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 128 = 44 % 128 at inR
    show 4540978 + 5971968 * z.parameter = 267307570 + 764411904 * (z.parameter / 128)
    omega
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h4575
    refine ⟨(83596437298, 146767085568), by decide, z.parameter / 16384, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 16384 = 9332 % 16384 at inR
    show 829234 + 8957952 * z.parameter = 83596437298 + 146767085568 * (z.parameter / 16384)
    omega
  · rw [hi] at hd
    obtain ⟨hc, hs⟩ := header_flat hd h4683
    refine ⟨(7428996658, 20639121408), by decide, z.parameter / 256, ?_⟩
    rw [par, hc, hs]
    change z.parameter % 256 = 92 % 256 at inR
    show 11812402 + 80621568 * z.parameter = 7428996658 + 20639121408 * (z.parameter / 256)
    omega

/-- Not-Mark for the B16 buyer form, reduced to the issuer licence: if no owner progression
meets `K`, no B16 buyer is `Discounted`, for every `s, fee, F, E` (in particular for
`Row314NestedSiblingRule.Mark extra = Discounted high fee Shield Keep extra`). -/
theorem not_discounted {s : ℕ} {fee : ℕ → ℕ} {F K E : ℕ → Prop}
    (miss : ∀ o ∈ owners, ∀ w, ¬ K (o.1 + o.2*w)) (j : ℕ) :
    ¬ Row314CostedPointed.Discounted s fee F K E (value ⟨34893586, 37748736⟩ j) := by
  rintro ⟨_, h, _, res, five, term, _⟩
  obtain ⟨o, mem, w, eq⟩ := owner_of_terminal five term
  rcases res.1 with ⟨even, _⟩ | ⟨_, keep⟩
  · omega
  · exact miss o mem w (eq ▸ keep)

/-- Catalogue cell 26 (buyer form `4130631442 + 86973087744 j`): no selected terminal at all. -/
theorem cell26_no_terminal (j h : ℕ) :
    ¬ Row314CostedPointed.terminal h (value ⟨4130631442, 86973087744⟩ j) := by
  rintro ⟨z, picked, used, _⟩
  obtain ⟨r, mem, inR⟩ := cell_source used
  have safeP := pick_safe (h/8) picked
  have key : z.index = 3207 ∧ r = (489078, 4194304) := by
    unfold cellBad at mem
    split at mem <;> simp_all
  obtain ⟨hi, rfl⟩ := key
  exact safeP _ (by rw [hi]; decide) inR

#print axioms owner_of_terminal
#print axioms not_discounted
#print axioms cell26_no_terminal

end CollatzConjecture.Row314CatalogueRowTerminals

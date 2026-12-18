import Collatz.Community.Ledger.Row314OwnerFloorDiscount
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

/-! # Original-price payment on the off-Foot lane `24999058 + 21134460321792 z`

Formalizes the owner exclusion of n-ef302b70b7 (kelvinleung) on its explicit example class.
For `c = 24999058 + 21134460321792 z` (the parameter-zero class mod 497664 of the parent lane
`24999058 + 42467328 t`):

* `lane_own`: `OwnOne c`; `lane_off_foot`: `¬ Row314FootRank.Foot c`.
* `used_owner`: an independent census of the whole `Row314CompFiveGraph.book`, checked node by node
  with `Row314GraphModularAvoid.safe`: a terminal `Used i u c` exists only at the headers
  87, 1960, 1987, and then the physical owner `value (header i).form u` lies on
  `1757746 + 1486016741376 w`. No inversion of `pick` is needed.
* `owner_not_keep`: the original `Keep` (via `protected_five_iff`) fails on that whole owner
  progression (Foot, LowDonors and both images).
* `not_mark`: `¬ Row314NestedSiblingRule.Mark extra c` for every `extra`.
* `pay`: `Below (price extra) P c → Q P c` through `Row314OwnerFloorDiscount.unmarked_unshielded`.
-/

namespace CollatzConjecture.Row314OffFootOwnerLane
open ThreeHeightSixGateCertificates (Gate value)
open Row314GraphModularAvoid (Ray In Checks ofList_checks append_checks)
open Row314FootRank (Foot CompanionBook)
open Row314CommonRank (Below parent)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnTwoLift (OwnOne)
open Row314EnvelopePaths (Claim)
open Row314CompFiveData
open ThreeLowPairRank (Q)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 4096

/-- The target lane. -/
def lane (z : ℕ) : ℕ := 24999058 + 21134460321792*z

/-- The target ray in the sense of `Row314GraphModularAvoid`. -/
def target : Ray := (24999058, 21134460321792)

/-- Parameter classes at which a book node can reach the target lane. -/
def bad (i : ℕ) : List Ray :=
  if i = 87 then [(14,11943936)] else if i = 1960 then [(2,1990656)]
  else if i = 1987 then [(14,11943936)] else []

theorem checks0 : Checks Row314CompFiveGraph.part0 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid0) (by decide +kernel)) (append_checks (ofList_checks (ok := valid1) (by decide +kernel)) (ofList_checks (ok := valid2) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid3) (by decide +kernel)) (append_checks (ofList_checks (ok := valid4) (by decide +kernel)) (ofList_checks (ok := valid5) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid6) (by decide +kernel)) (append_checks (ofList_checks (ok := valid7) (by decide +kernel)) (ofList_checks (ok := valid8) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid9) (by decide +kernel)) (append_checks (ofList_checks (ok := valid10) (by decide +kernel)) (ofList_checks (ok := valid11) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid12) (by decide +kernel)) (append_checks (ofList_checks (ok := valid13) (by decide +kernel)) (ofList_checks (ok := valid14) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid15) (by decide +kernel)) (append_checks (ofList_checks (ok := valid16) (by decide +kernel)) (ofList_checks (ok := valid17) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid18) (by decide +kernel)) (append_checks (ofList_checks (ok := valid19) (by decide +kernel)) (ofList_checks (ok := valid20) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid21) (by decide +kernel)) (append_checks (ofList_checks (ok := valid22) (by decide +kernel)) (ofList_checks (ok := valid23) (by decide +kernel)))))))

theorem checks1 : Checks Row314CompFiveGraph.part1 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid24) (by decide +kernel)) (append_checks (ofList_checks (ok := valid25) (by decide +kernel)) (ofList_checks (ok := valid26) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid27) (by decide +kernel)) (append_checks (ofList_checks (ok := valid28) (by decide +kernel)) (ofList_checks (ok := valid29) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid30) (by decide +kernel)) (append_checks (ofList_checks (ok := valid31) (by decide +kernel)) (ofList_checks (ok := valid32) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid33) (by decide +kernel)) (append_checks (ofList_checks (ok := valid34) (by decide +kernel)) (ofList_checks (ok := valid35) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid36) (by decide +kernel)) (append_checks (ofList_checks (ok := valid37) (by decide +kernel)) (ofList_checks (ok := valid38) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid39) (by decide +kernel)) (append_checks (ofList_checks (ok := valid40) (by decide +kernel)) (ofList_checks (ok := valid41) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid42) (by decide +kernel)) (append_checks (ofList_checks (ok := valid43) (by decide +kernel)) (ofList_checks (ok := valid44) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid45) (by decide +kernel)) (append_checks (ofList_checks (ok := valid46) (by decide +kernel)) (ofList_checks (ok := valid47) (by decide +kernel)))))))

theorem checks2 : Checks Row314CompFiveGraph.part2 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid48) (by decide +kernel)) (append_checks (ofList_checks (ok := valid49) (by decide +kernel)) (ofList_checks (ok := valid50) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid51) (by decide +kernel)) (append_checks (ofList_checks (ok := valid52) (by decide +kernel)) (ofList_checks (ok := valid53) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid54) (by decide +kernel)) (append_checks (ofList_checks (ok := valid55) (by decide +kernel)) (ofList_checks (ok := valid56) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid57) (by decide +kernel)) (append_checks (ofList_checks (ok := valid58) (by decide +kernel)) (ofList_checks (ok := valid59) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid60) (by decide +kernel)) (append_checks (ofList_checks (ok := valid61) (by decide +kernel)) (ofList_checks (ok := valid62) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid63) (by decide +kernel)) (append_checks (ofList_checks (ok := valid64) (by decide +kernel)) (ofList_checks (ok := valid65) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid66) (by decide +kernel)) (append_checks (ofList_checks (ok := valid67) (by decide +kernel)) (ofList_checks (ok := valid68) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid69) (by decide +kernel)) (append_checks (ofList_checks (ok := valid70) (by decide +kernel)) (ofList_checks (ok := valid71) (by decide +kernel)))))))

theorem checks3 : Checks Row314CompFiveGraph.part3 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid72) (by decide +kernel)) (append_checks (ofList_checks (ok := valid73) (by decide +kernel)) (ofList_checks (ok := valid74) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid75) (by decide +kernel)) (append_checks (ofList_checks (ok := valid76) (by decide +kernel)) (ofList_checks (ok := valid77) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid78) (by decide +kernel)) (append_checks (ofList_checks (ok := valid79) (by decide +kernel)) (ofList_checks (ok := valid80) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid81) (by decide +kernel)) (append_checks (ofList_checks (ok := valid82) (by decide +kernel)) (ofList_checks (ok := valid83) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid84) (by decide +kernel)) (append_checks (ofList_checks (ok := valid85) (by decide +kernel)) (ofList_checks (ok := valid86) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid87) (by decide +kernel)) (append_checks (ofList_checks (ok := valid88) (by decide +kernel)) (ofList_checks (ok := valid89) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid90) (by decide +kernel)) (append_checks (ofList_checks (ok := valid91) (by decide +kernel)) (ofList_checks (ok := valid92) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid93) (by decide +kernel)) (append_checks (ofList_checks (ok := valid94) (by decide +kernel)) (ofList_checks (ok := valid95) (by decide +kernel)))))))

theorem checks4 : Checks Row314CompFiveGraph.part4 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid96) (by decide +kernel)) (append_checks (ofList_checks (ok := valid97) (by decide +kernel)) (ofList_checks (ok := valid98) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid99) (by decide +kernel)) (append_checks (ofList_checks (ok := valid100) (by decide +kernel)) (ofList_checks (ok := valid101) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid102) (by decide +kernel)) (append_checks (ofList_checks (ok := valid103) (by decide +kernel)) (ofList_checks (ok := valid104) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid105) (by decide +kernel)) (append_checks (ofList_checks (ok := valid106) (by decide +kernel)) (ofList_checks (ok := valid107) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid108) (by decide +kernel)) (append_checks (ofList_checks (ok := valid109) (by decide +kernel)) (ofList_checks (ok := valid110) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid111) (by decide +kernel)) (append_checks (ofList_checks (ok := valid112) (by decide +kernel)) (ofList_checks (ok := valid113) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid114) (by decide +kernel)) (append_checks (ofList_checks (ok := valid115) (by decide +kernel)) (ofList_checks (ok := valid116) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid117) (by decide +kernel)) (append_checks (ofList_checks (ok := valid118) (by decide +kernel)) (ofList_checks (ok := valid119) (by decide +kernel)))))))

theorem checks5 : Checks Row314CompFiveGraph.part5 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid120) (by decide +kernel)) (append_checks (ofList_checks (ok := valid121) (by decide +kernel)) (ofList_checks (ok := valid122) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid123) (by decide +kernel)) (append_checks (ofList_checks (ok := valid124) (by decide +kernel)) (ofList_checks (ok := valid125) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid126) (by decide +kernel)) (append_checks (ofList_checks (ok := valid127) (by decide +kernel)) (ofList_checks (ok := valid128) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid129) (by decide +kernel)) (append_checks (ofList_checks (ok := valid130) (by decide +kernel)) (ofList_checks (ok := valid131) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid132) (by decide +kernel)) (append_checks (ofList_checks (ok := valid133) (by decide +kernel)) (ofList_checks (ok := valid134) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid135) (by decide +kernel)) (append_checks (ofList_checks (ok := valid136) (by decide +kernel)) (ofList_checks (ok := valid137) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid138) (by decide +kernel)) (append_checks (ofList_checks (ok := valid139) (by decide +kernel)) (ofList_checks (ok := valid140) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid141) (by decide +kernel)) (append_checks (ofList_checks (ok := valid142) (by decide +kernel)) (ofList_checks (ok := valid143) (by decide +kernel)))))))

theorem checks6 : Checks Row314CompFiveGraph.part6 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid144) (by decide +kernel)) (append_checks (ofList_checks (ok := valid145) (by decide +kernel)) (ofList_checks (ok := valid146) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid147) (by decide +kernel)) (append_checks (ofList_checks (ok := valid148) (by decide +kernel)) (ofList_checks (ok := valid149) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid150) (by decide +kernel)) (append_checks (ofList_checks (ok := valid151) (by decide +kernel)) (ofList_checks (ok := valid152) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid153) (by decide +kernel)) (append_checks (ofList_checks (ok := valid154) (by decide +kernel)) (ofList_checks (ok := valid155) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid156) (by decide +kernel)) (append_checks (ofList_checks (ok := valid157) (by decide +kernel)) (ofList_checks (ok := valid158) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid159) (by decide +kernel)) (append_checks (ofList_checks (ok := valid160) (by decide +kernel)) (ofList_checks (ok := valid161) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid162) (by decide +kernel)) (append_checks (ofList_checks (ok := valid163) (by decide +kernel)) (ofList_checks (ok := valid164) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid165) (by decide +kernel)) (append_checks (ofList_checks (ok := valid166) (by decide +kernel)) (ofList_checks (ok := valid167) (by decide +kernel)))))))

theorem checks7 : Checks Row314CompFiveGraph.part7 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid168) (by decide +kernel)) (append_checks (ofList_checks (ok := valid169) (by decide +kernel)) (ofList_checks (ok := valid170) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid171) (by decide +kernel)) (append_checks (ofList_checks (ok := valid172) (by decide +kernel)) (ofList_checks (ok := valid173) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid174) (by decide +kernel)) (append_checks (ofList_checks (ok := valid175) (by decide +kernel)) (ofList_checks (ok := valid176) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid177) (by decide +kernel)) (append_checks (ofList_checks (ok := valid178) (by decide +kernel)) (ofList_checks (ok := valid179) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid180) (by decide +kernel)) (append_checks (ofList_checks (ok := valid181) (by decide +kernel)) (ofList_checks (ok := valid182) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid183) (by decide +kernel)) (append_checks (ofList_checks (ok := valid184) (by decide +kernel)) (ofList_checks (ok := valid185) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid186) (by decide +kernel)) (append_checks (ofList_checks (ok := valid187) (by decide +kernel)) (ofList_checks (ok := valid188) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid189) (by decide +kernel)) (append_checks (ofList_checks (ok := valid190) (by decide +kernel)) (ofList_checks (ok := valid191) (by decide +kernel)))))))

theorem checks8 : Checks Row314CompFiveGraph.part8 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid192) (by decide +kernel)) (append_checks (ofList_checks (ok := valid193) (by decide +kernel)) (ofList_checks (ok := valid194) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid195) (by decide +kernel)) (append_checks (ofList_checks (ok := valid196) (by decide +kernel)) (ofList_checks (ok := valid197) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid198) (by decide +kernel)) (append_checks (ofList_checks (ok := valid199) (by decide +kernel)) (ofList_checks (ok := valid200) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid201) (by decide +kernel)) (append_checks (ofList_checks (ok := valid202) (by decide +kernel)) (ofList_checks (ok := valid203) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid204) (by decide +kernel)) (append_checks (ofList_checks (ok := valid205) (by decide +kernel)) (ofList_checks (ok := valid206) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid207) (by decide +kernel)) (append_checks (ofList_checks (ok := valid208) (by decide +kernel)) (ofList_checks (ok := valid209) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid210) (by decide +kernel)) (append_checks (ofList_checks (ok := valid211) (by decide +kernel)) (ofList_checks (ok := valid212) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid213) (by decide +kernel)) (append_checks (ofList_checks (ok := valid214) (by decide +kernel)) (ofList_checks (ok := valid215) (by decide +kernel)))))))

theorem checks9 : Checks Row314CompFiveGraph.part9 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid216) (by decide +kernel)) (append_checks (ofList_checks (ok := valid217) (by decide +kernel)) (ofList_checks (ok := valid218) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid219) (by decide +kernel)) (append_checks (ofList_checks (ok := valid220) (by decide +kernel)) (ofList_checks (ok := valid221) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid222) (by decide +kernel)) (append_checks (ofList_checks (ok := valid223) (by decide +kernel)) (ofList_checks (ok := valid224) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid225) (by decide +kernel)) (append_checks (ofList_checks (ok := valid226) (by decide +kernel)) (ofList_checks (ok := valid227) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid228) (by decide +kernel)) (append_checks (ofList_checks (ok := valid229) (by decide +kernel)) (ofList_checks (ok := valid230) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid231) (by decide +kernel)) (append_checks (ofList_checks (ok := valid232) (by decide +kernel)) (ofList_checks (ok := valid233) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid234) (by decide +kernel)) (append_checks (ofList_checks (ok := valid235) (by decide +kernel)) (ofList_checks (ok := valid236) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid237) (by decide +kernel)) (append_checks (ofList_checks (ok := valid238) (by decide +kernel)) (ofList_checks (ok := valid239) (by decide +kernel)))))))

theorem checks10 : Checks Row314CompFiveGraph.part10 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid240) (by decide +kernel)) (append_checks (ofList_checks (ok := valid241) (by decide +kernel)) (ofList_checks (ok := valid242) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid243) (by decide +kernel)) (append_checks (ofList_checks (ok := valid244) (by decide +kernel)) (ofList_checks (ok := valid245) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid246) (by decide +kernel)) (append_checks (ofList_checks (ok := valid247) (by decide +kernel)) (ofList_checks (ok := valid248) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid249) (by decide +kernel)) (append_checks (ofList_checks (ok := valid250) (by decide +kernel)) (ofList_checks (ok := valid251) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid252) (by decide +kernel)) (append_checks (ofList_checks (ok := valid253) (by decide +kernel)) (ofList_checks (ok := valid254) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid255) (by decide +kernel)) (append_checks (ofList_checks (ok := valid256) (by decide +kernel)) (ofList_checks (ok := valid257) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid258) (by decide +kernel)) (append_checks (ofList_checks (ok := valid259) (by decide +kernel)) (ofList_checks (ok := valid260) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid261) (by decide +kernel)) (append_checks (ofList_checks (ok := valid262) (by decide +kernel)) (ofList_checks (ok := valid263) (by decide +kernel)))))))

theorem checks11 : Checks Row314CompFiveGraph.part11 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid264) (by decide +kernel)) (append_checks (ofList_checks (ok := valid265) (by decide +kernel)) (ofList_checks (ok := valid266) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid267) (by decide +kernel)) (append_checks (ofList_checks (ok := valid268) (by decide +kernel)) (ofList_checks (ok := valid269) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid270) (by decide +kernel)) (append_checks (ofList_checks (ok := valid271) (by decide +kernel)) (ofList_checks (ok := valid272) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid273) (by decide +kernel)) (append_checks (ofList_checks (ok := valid274) (by decide +kernel)) (ofList_checks (ok := valid275) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid276) (by decide +kernel)) (append_checks (ofList_checks (ok := valid277) (by decide +kernel)) (ofList_checks (ok := valid278) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid279) (by decide +kernel)) (append_checks (ofList_checks (ok := valid280) (by decide +kernel)) (ofList_checks (ok := valid281) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid282) (by decide +kernel)) (append_checks (ofList_checks (ok := valid283) (by decide +kernel)) (ofList_checks (ok := valid284) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid285) (by decide +kernel)) (append_checks (ofList_checks (ok := valid286) (by decide +kernel)) (ofList_checks (ok := valid287) (by decide +kernel)))))))

theorem checks12 : Checks Row314CompFiveGraph.part12 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid288) (by decide +kernel)) (append_checks (ofList_checks (ok := valid289) (by decide +kernel)) (ofList_checks (ok := valid290) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid291) (by decide +kernel)) (append_checks (ofList_checks (ok := valid292) (by decide +kernel)) (ofList_checks (ok := valid293) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid294) (by decide +kernel)) (append_checks (ofList_checks (ok := valid295) (by decide +kernel)) (ofList_checks (ok := valid296) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid297) (by decide +kernel)) (append_checks (ofList_checks (ok := valid298) (by decide +kernel)) (ofList_checks (ok := valid299) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid300) (by decide +kernel)) (append_checks (ofList_checks (ok := valid301) (by decide +kernel)) (ofList_checks (ok := valid302) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid303) (by decide +kernel)) (append_checks (ofList_checks (ok := valid304) (by decide +kernel)) (ofList_checks (ok := valid305) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid306) (by decide +kernel)) (append_checks (ofList_checks (ok := valid307) (by decide +kernel)) (ofList_checks (ok := valid308) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid309) (by decide +kernel)) (append_checks (ofList_checks (ok := valid310) (by decide +kernel)) (ofList_checks (ok := valid311) (by decide +kernel)))))))

theorem checks13 : Checks Row314CompFiveGraph.part13 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid312) (by decide +kernel)) (append_checks (ofList_checks (ok := valid313) (by decide +kernel)) (ofList_checks (ok := valid314) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid315) (by decide +kernel)) (append_checks (ofList_checks (ok := valid316) (by decide +kernel)) (ofList_checks (ok := valid317) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid318) (by decide +kernel)) (append_checks (ofList_checks (ok := valid319) (by decide +kernel)) (ofList_checks (ok := valid320) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid321) (by decide +kernel)) (append_checks (ofList_checks (ok := valid322) (by decide +kernel)) (ofList_checks (ok := valid323) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid324) (by decide +kernel)) (append_checks (ofList_checks (ok := valid325) (by decide +kernel)) (ofList_checks (ok := valid326) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid327) (by decide +kernel)) (append_checks (ofList_checks (ok := valid328) (by decide +kernel)) (ofList_checks (ok := valid329) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid330) (by decide +kernel)) (append_checks (ofList_checks (ok := valid331) (by decide +kernel)) (ofList_checks (ok := valid332) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid333) (by decide +kernel)) (append_checks (ofList_checks (ok := valid334) (by decide +kernel)) (ofList_checks (ok := valid335) (by decide +kernel)))))))

theorem checks14 : Checks Row314CompFiveGraph.part14 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid336) (by decide +kernel)) (append_checks (ofList_checks (ok := valid337) (by decide +kernel)) (ofList_checks (ok := valid338) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid339) (by decide +kernel)) (append_checks (ofList_checks (ok := valid340) (by decide +kernel)) (ofList_checks (ok := valid341) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid342) (by decide +kernel)) (append_checks (ofList_checks (ok := valid343) (by decide +kernel)) (ofList_checks (ok := valid344) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid345) (by decide +kernel)) (append_checks (ofList_checks (ok := valid346) (by decide +kernel)) (ofList_checks (ok := valid347) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid348) (by decide +kernel)) (append_checks (ofList_checks (ok := valid349) (by decide +kernel)) (ofList_checks (ok := valid350) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid351) (by decide +kernel)) (append_checks (ofList_checks (ok := valid352) (by decide +kernel)) (ofList_checks (ok := valid353) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid354) (by decide +kernel)) (append_checks (ofList_checks (ok := valid355) (by decide +kernel)) (ofList_checks (ok := valid356) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid357) (by decide +kernel)) (append_checks (ofList_checks (ok := valid358) (by decide +kernel)) (ofList_checks (ok := valid359) (by decide +kernel)))))))

theorem checks15 : Checks Row314CompFiveGraph.part15 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid360) (by decide +kernel)) (append_checks (ofList_checks (ok := valid361) (by decide +kernel)) (ofList_checks (ok := valid362) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid363) (by decide +kernel)) (append_checks (ofList_checks (ok := valid364) (by decide +kernel)) (ofList_checks (ok := valid365) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid366) (by decide +kernel)) (append_checks (ofList_checks (ok := valid367) (by decide +kernel)) (ofList_checks (ok := valid368) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid369) (by decide +kernel)) (append_checks (ofList_checks (ok := valid370) (by decide +kernel)) (ofList_checks (ok := valid371) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid372) (by decide +kernel)) (append_checks (ofList_checks (ok := valid373) (by decide +kernel)) (ofList_checks (ok := valid374) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid375) (by decide +kernel)) (append_checks (ofList_checks (ok := valid376) (by decide +kernel)) (ofList_checks (ok := valid377) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid378) (by decide +kernel)) (append_checks (ofList_checks (ok := valid379) (by decide +kernel)) (ofList_checks (ok := valid380) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid381) (by decide +kernel)) (append_checks (ofList_checks (ok := valid382) (by decide +kernel)) (ofList_checks (ok := valid383) (by decide +kernel)))))))

theorem checks16 : Checks Row314CompFiveGraph.part16 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid384) (by decide +kernel)) (append_checks (ofList_checks (ok := valid385) (by decide +kernel)) (ofList_checks (ok := valid386) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid387) (by decide +kernel)) (append_checks (ofList_checks (ok := valid388) (by decide +kernel)) (ofList_checks (ok := valid389) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid390) (by decide +kernel)) (append_checks (ofList_checks (ok := valid391) (by decide +kernel)) (ofList_checks (ok := valid392) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid393) (by decide +kernel)) (append_checks (ofList_checks (ok := valid394) (by decide +kernel)) (ofList_checks (ok := valid395) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid396) (by decide +kernel)) (append_checks (ofList_checks (ok := valid397) (by decide +kernel)) (ofList_checks (ok := valid398) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid399) (by decide +kernel)) (append_checks (ofList_checks (ok := valid400) (by decide +kernel)) (ofList_checks (ok := valid401) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid402) (by decide +kernel)) (append_checks (ofList_checks (ok := valid403) (by decide +kernel)) (ofList_checks (ok := valid404) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid405) (by decide +kernel)) (append_checks (ofList_checks (ok := valid406) (by decide +kernel)) (ofList_checks (ok := valid407) (by decide +kernel)))))))

theorem checks17 : Checks Row314CompFiveGraph.part17 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid408) (by decide +kernel)) (append_checks (ofList_checks (ok := valid409) (by decide +kernel)) (ofList_checks (ok := valid410) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid411) (by decide +kernel)) (append_checks (ofList_checks (ok := valid412) (by decide +kernel)) (ofList_checks (ok := valid413) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid414) (by decide +kernel)) (append_checks (ofList_checks (ok := valid415) (by decide +kernel)) (ofList_checks (ok := valid416) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid417) (by decide +kernel)) (append_checks (ofList_checks (ok := valid418) (by decide +kernel)) (ofList_checks (ok := valid419) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid420) (by decide +kernel)) (append_checks (ofList_checks (ok := valid421) (by decide +kernel)) (ofList_checks (ok := valid422) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid423) (by decide +kernel)) (append_checks (ofList_checks (ok := valid424) (by decide +kernel)) (ofList_checks (ok := valid425) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid426) (by decide +kernel)) (append_checks (ofList_checks (ok := valid427) (by decide +kernel)) (ofList_checks (ok := valid428) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid429) (by decide +kernel)) (append_checks (ofList_checks (ok := valid430) (by decide +kernel)) (ofList_checks (ok := valid431) (by decide +kernel)))))))

theorem checks18 : Checks Row314CompFiveGraph.part18 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid432) (by decide +kernel)) (append_checks (ofList_checks (ok := valid433) (by decide +kernel)) (ofList_checks (ok := valid434) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid435) (by decide +kernel)) (append_checks (ofList_checks (ok := valid436) (by decide +kernel)) (ofList_checks (ok := valid437) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid438) (by decide +kernel)) (append_checks (ofList_checks (ok := valid439) (by decide +kernel)) (ofList_checks (ok := valid440) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid441) (by decide +kernel)) (append_checks (ofList_checks (ok := valid442) (by decide +kernel)) (ofList_checks (ok := valid443) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid444) (by decide +kernel)) (append_checks (ofList_checks (ok := valid445) (by decide +kernel)) (ofList_checks (ok := valid446) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid447) (by decide +kernel)) (append_checks (ofList_checks (ok := valid448) (by decide +kernel)) (ofList_checks (ok := valid449) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid450) (by decide +kernel)) (append_checks (ofList_checks (ok := valid451) (by decide +kernel)) (ofList_checks (ok := valid452) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid453) (by decide +kernel)) (append_checks (ofList_checks (ok := valid454) (by decide +kernel)) (ofList_checks (ok := valid455) (by decide +kernel)))))))

theorem checks19 : Checks Row314CompFiveGraph.part19 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid456) (by decide +kernel)) (append_checks (ofList_checks (ok := valid457) (by decide +kernel)) (ofList_checks (ok := valid458) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid459) (by decide +kernel)) (append_checks (ofList_checks (ok := valid460) (by decide +kernel)) (ofList_checks (ok := valid461) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid462) (by decide +kernel)) (append_checks (ofList_checks (ok := valid463) (by decide +kernel)) (ofList_checks (ok := valid464) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid465) (by decide +kernel)) (append_checks (ofList_checks (ok := valid466) (by decide +kernel)) (ofList_checks (ok := valid467) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid468) (by decide +kernel)) (append_checks (ofList_checks (ok := valid469) (by decide +kernel)) (ofList_checks (ok := valid470) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid471) (by decide +kernel)) (append_checks (ofList_checks (ok := valid472) (by decide +kernel)) (ofList_checks (ok := valid473) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid474) (by decide +kernel)) (append_checks (ofList_checks (ok := valid475) (by decide +kernel)) (ofList_checks (ok := valid476) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid477) (by decide +kernel)) (append_checks (ofList_checks (ok := valid478) (by decide +kernel)) (ofList_checks (ok := valid479) (by decide +kernel)))))))

theorem checks20 : Checks Row314CompFiveGraph.part20 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid480) (by decide +kernel)) (append_checks (ofList_checks (ok := valid481) (by decide +kernel)) (ofList_checks (ok := valid482) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid483) (by decide +kernel)) (append_checks (ofList_checks (ok := valid484) (by decide +kernel)) (ofList_checks (ok := valid485) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid486) (by decide +kernel)) (append_checks (ofList_checks (ok := valid487) (by decide +kernel)) (ofList_checks (ok := valid488) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid489) (by decide +kernel)) (append_checks (ofList_checks (ok := valid490) (by decide +kernel)) (ofList_checks (ok := valid491) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid492) (by decide +kernel)) (append_checks (ofList_checks (ok := valid493) (by decide +kernel)) (ofList_checks (ok := valid494) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid495) (by decide +kernel)) (append_checks (ofList_checks (ok := valid496) (by decide +kernel)) (ofList_checks (ok := valid497) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid498) (by decide +kernel)) (append_checks (ofList_checks (ok := valid499) (by decide +kernel)) (ofList_checks (ok := valid500) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid501) (by decide +kernel)) (append_checks (ofList_checks (ok := valid502) (by decide +kernel)) (ofList_checks (ok := valid503) (by decide +kernel)))))))

theorem checks21 : Checks Row314CompFiveGraph.part21 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid504) (by decide +kernel)) (append_checks (ofList_checks (ok := valid505) (by decide +kernel)) (ofList_checks (ok := valid506) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid507) (by decide +kernel)) (append_checks (ofList_checks (ok := valid508) (by decide +kernel)) (ofList_checks (ok := valid509) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid510) (by decide +kernel)) (append_checks (ofList_checks (ok := valid511) (by decide +kernel)) (ofList_checks (ok := valid512) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid513) (by decide +kernel)) (append_checks (ofList_checks (ok := valid514) (by decide +kernel)) (ofList_checks (ok := valid515) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid516) (by decide +kernel)) (append_checks (ofList_checks (ok := valid517) (by decide +kernel)) (ofList_checks (ok := valid518) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid519) (by decide +kernel)) (append_checks (ofList_checks (ok := valid520) (by decide +kernel)) (ofList_checks (ok := valid521) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid522) (by decide +kernel)) (append_checks (ofList_checks (ok := valid523) (by decide +kernel)) (ofList_checks (ok := valid524) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid525) (by decide +kernel)) (append_checks (ofList_checks (ok := valid526) (by decide +kernel)) (ofList_checks (ok := valid527) (by decide +kernel)))))))

theorem checks22 : Checks Row314CompFiveGraph.part22 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid528) (by decide +kernel)) (append_checks (ofList_checks (ok := valid529) (by decide +kernel)) (ofList_checks (ok := valid530) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid531) (by decide +kernel)) (append_checks (ofList_checks (ok := valid532) (by decide +kernel)) (ofList_checks (ok := valid533) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid534) (by decide +kernel)) (append_checks (ofList_checks (ok := valid535) (by decide +kernel)) (ofList_checks (ok := valid536) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid537) (by decide +kernel)) (append_checks (ofList_checks (ok := valid538) (by decide +kernel)) (ofList_checks (ok := valid539) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid540) (by decide +kernel)) (append_checks (ofList_checks (ok := valid541) (by decide +kernel)) (ofList_checks (ok := valid542) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid543) (by decide +kernel)) (append_checks (ofList_checks (ok := valid544) (by decide +kernel)) (ofList_checks (ok := valid545) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid546) (by decide +kernel)) (append_checks (ofList_checks (ok := valid547) (by decide +kernel)) (ofList_checks (ok := valid548) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid549) (by decide +kernel)) (append_checks (ofList_checks (ok := valid550) (by decide +kernel)) (ofList_checks (ok := valid551) (by decide +kernel)))))))

theorem checks23 : Checks Row314CompFiveGraph.part23 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid552) (by decide +kernel)) (append_checks (ofList_checks (ok := valid553) (by decide +kernel)) (ofList_checks (ok := valid554) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid555) (by decide +kernel)) (append_checks (ofList_checks (ok := valid556) (by decide +kernel)) (ofList_checks (ok := valid557) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid558) (by decide +kernel)) (append_checks (ofList_checks (ok := valid559) (by decide +kernel)) (ofList_checks (ok := valid560) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid561) (by decide +kernel)) (append_checks (ofList_checks (ok := valid562) (by decide +kernel)) (ofList_checks (ok := valid563) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid564) (by decide +kernel)) (append_checks (ofList_checks (ok := valid565) (by decide +kernel)) (ofList_checks (ok := valid566) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid567) (by decide +kernel)) (append_checks (ofList_checks (ok := valid568) (by decide +kernel)) (ofList_checks (ok := valid569) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid570) (by decide +kernel)) (append_checks (ofList_checks (ok := valid571) (by decide +kernel)) (ofList_checks (ok := valid572) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid573) (by decide +kernel)) (append_checks (ofList_checks (ok := valid574) (by decide +kernel)) (ofList_checks (ok := valid575) (by decide +kernel)))))))

theorem checks24 : Checks Row314CompFiveGraph.part24 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid576) (by decide +kernel)) (append_checks (ofList_checks (ok := valid577) (by decide +kernel)) (ofList_checks (ok := valid578) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid579) (by decide +kernel)) (append_checks (ofList_checks (ok := valid580) (by decide +kernel)) (ofList_checks (ok := valid581) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid582) (by decide +kernel)) (append_checks (ofList_checks (ok := valid583) (by decide +kernel)) (ofList_checks (ok := valid584) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid585) (by decide +kernel)) (append_checks (ofList_checks (ok := valid586) (by decide +kernel)) (ofList_checks (ok := valid587) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid588) (by decide +kernel)) (append_checks (ofList_checks (ok := valid589) (by decide +kernel)) (ofList_checks (ok := valid590) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid591) (by decide +kernel)) (append_checks (ofList_checks (ok := valid592) (by decide +kernel)) (ofList_checks (ok := valid593) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid594) (by decide +kernel)) (append_checks (ofList_checks (ok := valid595) (by decide +kernel)) (ofList_checks (ok := valid596) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid597) (by decide +kernel)) (append_checks (ofList_checks (ok := valid598) (by decide +kernel)) (ofList_checks (ok := valid599) (by decide +kernel)))))))

theorem checks25 : Checks Row314CompFiveGraph.part25 target bad :=
  (append_checks (append_checks (append_checks (append_checks (ofList_checks (ok := valid600) (by decide +kernel)) (ofList_checks (ok := valid601) (by decide +kernel))) (append_checks (ofList_checks (ok := valid602) (by decide +kernel)) (append_checks (ofList_checks (ok := valid603) (by decide +kernel)) (ofList_checks (ok := valid604) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid605) (by decide +kernel)) (ofList_checks (ok := valid606) (by decide +kernel))) (append_checks (ofList_checks (ok := valid607) (by decide +kernel)) (append_checks (ofList_checks (ok := valid608) (by decide +kernel)) (ofList_checks (ok := valid609) (by decide +kernel)))))) (append_checks (append_checks (append_checks (ofList_checks (ok := valid610) (by decide +kernel)) (ofList_checks (ok := valid611) (by decide +kernel))) (append_checks (ofList_checks (ok := valid612) (by decide +kernel)) (append_checks (ofList_checks (ok := valid613) (by decide +kernel)) (ofList_checks (ok := valid614) (by decide +kernel))))) (append_checks (append_checks (ofList_checks (ok := valid615) (by decide +kernel)) (append_checks (ofList_checks (ok := valid616) (by decide +kernel)) (ofList_checks (ok := valid617) (by decide +kernel)))) (append_checks (ofList_checks (ok := valid618) (by decide +kernel)) (append_checks (ofList_checks (ok := valid619) (by decide +kernel)) (ofList_checks (ok := valid620) (by decide +kernel)))))))

theorem checks : Checks Row314CompFiveGraph.book target bad :=
  (append_checks (append_checks (append_checks (append_checks checks0 (append_checks checks1 checks2)) (append_checks checks3 (append_checks checks4 checks5))) (append_checks (append_checks checks6 (append_checks checks7 checks8)) (append_checks (append_checks checks9 checks10) (append_checks checks11 checks12)))) (append_checks (append_checks (append_checks checks13 (append_checks checks14 checks15)) (append_checks checks16 (append_checks checks17 checks18))) (append_checks (append_checks checks19 (append_checks checks20 checks21)) (append_checks (append_checks checks22 checks23) (append_checks checks24 checks25)))))

theorem lane_mod (z m k : ℕ) (h : 21134460321792 = m*k) : lane z % m = 24999058 % m := by
  have e : lane z = 24999058 + m*(k*z) := by
    unfold lane
    rw [← Nat.mul_assoc, ← h]
  rw [e, Nat.add_mul_mod_self_left]

theorem lane_phase (z : ℕ) : lane z % 21134460321792 = 24999058 :=
  (Nat.add_mul_mod_self_left 24999058 21134460321792 z).trans (by decide)

theorem lane_in (z : ℕ) : In target (lane z) := (lane_phase z).trans (by decide)

theorem lane_own (z : ℕ) : OwnOne (lane z) := by
  unfold OwnOne
  rw [lane_mod z 576 36691771392 (by norm_num), lane_mod z 147456 143327232 (by norm_num)]
  decide

/-- Every terminal of the book that lies on the target lane comes from one of three header
classes. -/
theorem used_owner {i u c : ℕ} (used : Row314CompFiveGraph.Used i u c) (hit : In target c) :
    ∃ r ∈ bad i, In r u := by
  classical
  by_contra hno
  refine Row314GraphModularAvoid.safe (graph := Row314CompFiveGraph.book.get) (header := header)
    (target := target) (bad := bad) ?_ used ?_ hit
  · intro j n found
    have ok := checks j n found
    rwa [Nat.zero_add] at ok
  · intro r mem hr
    exact hno ⟨r, mem, hr⟩

theorem owner_of_bad {i u : ℕ} {d : Claim} (hd : header i = some d) {r : Ray}
    (mem : r ∈ bad i) (hr : In r u) : value d.form u % 1486016741376 = 1757746 := by
  unfold bad at mem
  split_ifs at mem with h87 h1960 h1987
  · subst h87
    rw [show header 87 = some ⟨⟨15922,124416⟩,5435931856⟩ from rfl] at hd
    cases Option.some.inj hd
    rw [List.mem_singleton] at mem
    subst mem
    have hr' : u % 11943936 = 14 := hr
    obtain ⟨k, rfl⟩ : ∃ k, u = 14 + 11943936*k := ⟨u/11943936, by omega⟩
    show (15922 + 124416*(14 + 11943936*k)) % 1486016741376 = 1757746
    rw [show 15922 + 124416*(14 + 11943936*k) = 1757746 + 1486016741376*k by ring,
      Nat.add_mul_mod_self_left]
  · subst h1960
    rw [show header 1960 = some ⟨⟨264754,746496⟩,26512177⟩ from rfl] at hd
    cases Option.some.inj hd
    rw [List.mem_singleton] at mem
    subst mem
    have hr' : u % 1990656 = 2 := hr
    obtain ⟨k, rfl⟩ : ∃ k, u = 2 + 1990656*k := ⟨u/1990656, by omega⟩
    show (264754 + 746496*(2 + 1990656*k)) % 1486016741376 = 1757746
    rw [show 264754 + 746496*(2 + 1990656*k) = 1757746 + 1486016741376*k by ring,
      Nat.add_mul_mod_self_left]
  · subst h1987
    rw [show header 1987 = some ⟨⟨15922,124416⟩,1811977274⟩ from rfl] at hd
    cases Option.some.inj hd
    rw [List.mem_singleton] at mem
    subst mem
    have hr' : u % 11943936 = 14 := hr
    obtain ⟨k, rfl⟩ : ∃ k, u = 14 + 11943936*k := ⟨u/11943936, by omega⟩
    show (15922 + 124416*(14 + 11943936*k)) % 1486016741376 = 1757746
    rw [show 15922 + 124416*(14 + 11943936*k) = 1757746 + 1486016741376*k by ring,
      Nat.add_mul_mod_self_left]
  · simp at mem

/-! ## Foot and LowDonors exclusions (the pattern of Row314CrossBranch3247Payment) -/

def avoids (m r : ℕ) (gs : List Gate) : Bool := gs.all fun g =>
  decide (r % Nat.gcd m g.form.slope ≠ g.form.constant % Nat.gcd m g.form.slope)

theorem all_foot_checks {gs : List Gate} (known : CompanionBook gs) :
    avoids 21134460321792 24999058 gs = true ∧ avoids 1486016741376 1757746 gs = true := by
  cases known <;> decide +kernel

theorem hull_apart {m r b s a : ℕ}
    (apart : r % Nat.gcd m s ≠ a % Nat.gcd m s)
    (phase : b % m = r) (hit : b % s = a % s) : False := by
  have eq₁ : b % Nat.gcd m s = r % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) phase
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m s)] at e
    exact e
  have eq₂ : b % Nat.gcd m s = a % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

theorem no_foot_of {m r b : ℕ}
    (checks : ∀ gs, CompanionBook gs → avoids m r gs = true)
    (phase : b % m = r) : ¬Foot b := by
  rintro ⟨gs,known,g,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp (checks gs known) g mem)
  exact hull_apart apart phase hit

theorem lane_off_foot (z : ℕ) : ¬Foot (lane z) :=
  no_foot_of (fun _ h => (all_foot_checks h).1) (lane_phase z)

theorem owner_not_foot {b : ℕ} (hb : b % 1486016741376 = 1757746) : ¬Foot b :=
  no_foot_of (fun _ h => (all_foot_checks h).2) hb

theorem all_cheap_checks {gs : List Gate} (known : Row314JointCheap.Known gs) :
    avoids 1486016741376 1757746 gs = true := by
  cases known <;> decide +kernel

theorem owner_not_cheap {b : ℕ} (hb : b % 1486016741376 = 1757746) :
    ¬Row314JointCheap.ExtraCheap b := by
  rintro ⟨gs,known,g,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp (all_cheap_checks known) g mem)
  exact hull_apart apart hb hit

def receiptAvoids (m r : ℕ) (rs : List Row314FootInterior.Receipt) : Bool := rs.all fun a =>
  decide (r % Nat.gcd m a.gate.form.slope ≠ a.gate.form.constant % Nat.gcd m a.gate.form.slope)

theorem all_interior_checks {rs : List Row314FootInterior.Receipt}
    (known : Row314JointInterior.PathData rs) :
    receiptAvoids 1486016741376 1757746 rs = true := by
  cases known <;> decide +kernel

theorem owner_not_interior {b : ℕ} (hb : b % 1486016741376 = 1757746) :
    ¬Row314JointInterior.Donors b := by
  rintro ⟨rs,known,r,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp (all_interior_checks known) r mem)
  exact hull_apart apart hb hit

theorem owner_not_low {b : ℕ} (hb : b % 1486016741376 = 1757746) :
    ¬Row314LocalizedFootprints.LowDonors b := by
  intro hit
  rcases Row314LocalizedFootprints.lowDonors_subset hit with cheap | interior
  · exact owner_not_cheap hb cheap
  · exact owner_not_interior hb interior

theorem owner_mod {b : ℕ} (hb : b % 1486016741376 = 1757746) (m : ℕ) (hm : m ∣ 1486016741376) :
    b % m = 1757746 % m := by
  rw [← Nat.mod_mod_of_dvd b hm, hb]

/-- The original `Keep` fails on the whole owner progression `1757746 + 1486016741376 w`. -/
theorem owner_not_keep {b : ℕ} (hb : b % 1486016741376 = 1757746) : ¬Keep b := by
  intro held
  have m1 := owner_mod hb 82944 ⟨17915904, rfl⟩
  have m2 := owner_mod hb 497664 ⟨2985984, rfl⟩
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mp held with low | middle
  · rcases low with donor | legacy | image
    · exact owner_not_low hb donor
    · obtain ⟨v,eq,_⟩ := legacy
      change b = 82+288*(127+288*v) at eq
      rw [eq] at m1
      omega
    · obtain ⟨v,eq,_⟩ := image
      change b = 82+288*(1007+1728*v) at eq
      rw [eq] at m2
      omega
  · rcases middle with footprint | image
    · exact owner_not_foot hb footprint
    · obtain ⟨v,eq,_⟩ := image
      change b = 82+288*(1007+1728*v) at eq
      rw [eq] at m2
      omega

/-- No actual owner discounts any terminal of the lane, uniformly in `extra`. -/
theorem not_mark (extra : ℕ → Prop) (z : ℕ) : ¬Row314NestedSiblingRule.Mark extra (lane z) := by
  rintro ⟨_,h,_,res,five,⟨c0,chosen,used,_⟩,_⟩
  obtain ⟨contact,selected,hdr,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  have physical : value c0.claim.form c0.parameter = parent h :=
    address.trans (by unfold parent; omega)
  obtain ⟨r,mem,hr⟩ := used_owner used (lane_in z)
  have hb := owner_of_bad hdr mem hr
  rw [physical] at hb
  rcases res.1 with ⟨even,_⟩ | ⟨_,held⟩
  · omega
  · exact owner_not_keep hb held

theorem no_shield {c : ℕ} (off : ¬Foot c) : ¬Shield c :=
  fun held => off (Row314RebookedFootprints.shield_foot
    (Row314TwoFamilyIndependentFootprints.previous_shield held))

/-- Original-price payment on the lane: for every invariant `P`, every `extra` and every `z`. -/
theorem pay {extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : Below (Row314NestedSiblingRule.price extra) P (lane z)) : Q P (lane z) :=
  Row314OwnerFloorDiscount.unmarked_unshielded inv (lane_own z) (no_shield (lane_off_foot z))
    (not_mark extra z) below

/-- The same statement with the lane written out. -/
theorem pay_explicit {extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : Below (Row314NestedSiblingRule.price extra) P (24999058 + 21134460321792*z)) :
    Q P (24999058 + 21134460321792*z) :=
  pay inv z below

#print axioms not_mark
#print axioms pay
end CollatzConjecture.Row314OffFootOwnerLane

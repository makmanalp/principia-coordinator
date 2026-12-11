import Collatz.Community.Ledger.HeightTwoDonorKernel
namespace CollatzConjecture.HeightTwoLargeBook
open HeightTwoDonorKernel
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 40000
private def page0 : List Strip := [
  ⟨9,8,144523,147456,0,7,7,14,true⟩,
  ⟨81,78,1147915,1179648,0,3,10,13,false⟩,
  ⟨243,65,2556235,9437184,0,0,13,13,false⟩,
  ⟨243,99,1938331,4718592,0,7,12,19,true⟩,
  ⟨243,117,9151435,18874368,0,3,14,17,false⟩,
  ⟨243,120,9384436,18874368,0,7,14,21,true⟩,
  ⟨243,145,2831563,4718592,0,0,12,12,false⟩,
  ⟨243,154,1503163,2359296,0,0,11,11,false⟩,
  ⟨243,156,24361291,37748736,0,7,15,22,true⟩,
  ⟨243,157,6129163,9437184,0,3,13,16,false⟩,
  ⟨243,176,13734091,18874368,0,7,14,21,true⟩,
  ⟨243,216,8420491,9437184,0,0,13,13,true⟩,
  ⟨243,232,2260468,2359296,4,0,15,11,false⟩,
  ⟨243,239,9313723,9437184,0,7,13,20,true⟩,
  ⟨729,18,3898315,150994944,0,7,17,24,true⟩,
  ⟨729,33,3502603,75497472,0,7,16,23,true⟩]
private theorem page0_valid : page0.all valid=true := by decide +kernel
private def page1 : List Strip := [
  ⟨729,59,1548811,18874368,0,0,14,14,false⟩,
  ⟨729,64,1678267,18874368,0,3,14,17,false⟩,
  ⟨729,68,3563659,37748736,3,0,18,15,true⟩,
  ⟨729,84,549019,4718592,0,7,12,19,true⟩,
  ⟨729,204,42423796,150994944,0,0,17,17,false⟩,
  ⟨729,235,24422347,75497472,0,0,16,16,false⟩,
  ⟨729,249,808507,2359296,4,0,15,11,false⟩,
  ⟨729,265,13764619,37748736,0,0,15,15,false⟩,
  ⟨729,304,31568203,75497472,0,3,16,19,false⟩,
  ⟨729,310,64379188,150994944,4,5,21,22,false⟩,
  ⟨729,329,17078635,37748736,0,7,15,22,true⟩,
  ⟨729,330,8565211,18874368,0,3,14,17,false⟩,
  ⟨729,334,17337547,37748736,0,3,15,18,false⟩,
  ⟨729,389,10092763,18874368,0,0,14,14,true⟩,
  ⟨729,453,11749771,18874368,0,0,14,14,true⟩,
  ⟨729,514,6664555,9437184,0,0,13,13,false⟩]
private theorem page1_valid : page1.all valid=true := by decide +kernel
private def page2 : List Strip := [
  ⟨729,522,13536235,18874368,0,7,14,21,true⟩,
  ⟨729,538,55801972,75497472,4,5,20,21,false⟩,
  ⟨729,570,59115979,75497472,0,3,16,19,false⟩,
  ⟨729,591,15322699,18874368,4,0,18,14,false⟩,
  ⟨729,600,31111435,37748736,0,3,15,18,false⟩,
  ⟨729,634,65744011,75497472,3,0,19,16,true⟩,
  ⟨729,655,16979707,18874368,0,7,14,21,true⟩,
  ⟨729,659,34166539,37748736,0,0,15,15,true⟩,
  ⟨729,688,142672843,150994944,0,3,17,20,false⟩,
  ⟨729,703,72889867,75497472,0,3,16,19,false⟩,
  ⟨729,711,9214795,9437184,4,0,17,13,false⟩,
  ⟨2187,48,3370699,150994944,0,7,17,24,true⟩,
  ⟨2187,57,7984180,301989888,4,3,22,21,false⟩,
  ⟨2187,61,4268251,150994944,3,0,20,17,true⟩,
  ⟨2187,85,5925259,150994944,3,0,20,17,true⟩,
  ⟨2187,92,12817099,301989888,0,7,18,25,true⟩]
private theorem page2_valid : page2.all valid=true := by decide +kernel
private def page3 : List Strip := [
  ⟨2187,109,7582267,150994944,0,0,17,17,false⟩,
  ⟨2187,214,29663371,301989888,3,0,21,18,true⟩,
  ⟨2187,218,15107851,150994944,3,0,20,17,true⟩,
  ⟨2187,273,37810315,301989888,7,0,25,18,false⟩,
  ⟨2187,325,22495348,150994944,4,0,21,17,false⟩,
  ⟨2187,348,12041659,75497472,0,3,16,19,false⟩,
  ⟨2187,351,24290443,150994944,3,4,20,21,true⟩,
  ⟨2187,408,56451700,301989888,4,5,22,23,false⟩,
  ⟨2187,436,30159028,150994944,4,5,21,22,false⟩,
  ⟨2187,484,33473035,150994944,0,3,17,20,false⟩,
  ⟨2187,489,67636468,301989888,0,7,18,25,true⟩,
  ⟨2187,491,67912651,301989888,0,0,18,18,false⟩,
  ⟨2187,492,17012683,75497472,4,0,20,16,false⟩,
  ⟨2187,527,72883675,301989888,0,7,18,25,true⟩,
  ⟨2187,528,73021771,301989888,0,3,18,21,false⟩,
  ⟨2187,577,19946971,75497472,0,0,16,16,false⟩]
private theorem page3_valid : page3.all valid=true := by decide +kernel
private def page4 : List Strip := [
  ⟨2187,580,40101067,150994944,0,0,17,17,false⟩,
  ⟨2187,582,10059787,37748736,4,0,19,15,false⟩,
  ⟨2187,619,10698427,37748736,0,0,15,15,false⟩,
  ⟨2187,709,98014987,301989888,3,0,21,18,true⟩,
  ⟨2187,750,51838219,150994944,0,3,17,20,false⟩,
  ⟨2187,757,104643019,301989888,0,0,18,18,false⟩,
  ⟨2187,805,111271051,301989888,0,0,18,18,true⟩,
  ⟨2187,859,59363803,150994944,0,3,17,20,false⟩,
  ⟨2187,867,1872379,4718592,4,0,16,12,false⟩,
  ⟨2187,868,119970379,301989888,4,5,22,23,false⟩,
  ⟨2187,891,30786571,75497472,4,0,20,16,false⟩,
  ⟨2187,918,63437275,150994944,0,7,17,24,true⟩,
  ⟨2187,928,32063851,75497472,0,3,16,19,false⟩,
  ⟨2187,939,32443579,75497472,0,7,16,23,true⟩,
  ⟨2187,950,131293243,301989888,0,7,18,25,true⟩,
  ⟨2187,979,67648843,150994944,0,0,17,17,false⟩]
private theorem page4_valid : page4.all valid=true := by decide +kernel
private def page5 : List Strip := [
  ⟨2187,1024,35377867,75497472,0,0,16,16,false⟩,
  ⟨2187,1047,144687412,301989888,4,0,22,18,false⟩,
  ⟨2187,1077,18603739,37748736,0,0,15,15,true⟩,
  ⟨2187,1102,9517627,18874368,4,3,18,17,false⟩,
  ⟨2187,1108,153110539,301989888,0,3,18,21,false⟩,
  ⟨2187,1109,38312155,75497472,3,0,19,16,true⟩,
  ⟨2187,1119,154629451,301989888,0,7,18,25,true⟩,
  ⟨2187,1132,156424564,301989888,4,1,22,19,false⟩,
  ⟨2187,1157,39969163,75497472,3,0,19,16,true⟩,
  ⟨2187,1173,20260747,37748736,0,0,15,15,true⟩,
  ⟨2187,1194,41246443,75497472,0,3,16,19,false⟩,
  ⟨2187,1253,43283179,75497472,0,0,16,16,true⟩,
  ⟨2187,1284,22176667,37748736,0,3,15,18,false⟩,
  ⟨2187,1289,178103755,301989888,3,0,21,18,true⟩,
  ⟨2187,1306,90225595,150994944,0,3,17,20,false⟩,
  ⟨2187,1353,11683819,18874368,0,7,14,21,true⟩]
private theorem page5_valid : page5.all valid=true := by decide +kernel
private def page6 : List Strip := [
  ⟨2187,1365,94299067,150994944,0,0,17,17,true⟩,
  ⟨2187,1389,95956084,150994944,4,0,21,17,false⟩,
  ⟨2187,1398,193154932,301989888,4,3,22,21,false⟩,
  ⟨2187,1427,12322459,18874368,3,0,17,14,true⟩,
  ⟨2187,1433,197987851,301989888,0,0,18,18,true⟩,
  ⟨2187,1437,99270091,150994944,0,0,17,17,true⟩,
  ⟨2187,1471,50808763,75497472,0,0,16,16,false⟩,
  ⟨2187,1474,101824651,150994944,0,0,17,17,true⟩,
  ⟨2187,1482,51188491,75497472,0,0,16,16,true⟩,
  ⟨2187,1483,25611508,37748736,4,0,19,15,false⟩,
  ⟨2187,1507,208206091,301989888,0,3,18,21,false⟩,
  ⟨2187,1519,52465771,75497472,0,7,16,23,true⟩,
  ⟨2187,1555,214834123,301989888,0,3,18,21,false⟩,
  ⟨2187,1566,216353035,301989888,0,7,18,25,true⟩,
  ⟨2187,1607,111007243,150994944,0,0,17,17,false⟩,
  ⟨2187,1609,27786331,37748736,0,0,15,15,true⟩]
private theorem page6_valid : page6.all valid=true := by decide +kernel
private def page7 : List Strip := [
  ⟨2187,1631,112664251,150994944,0,7,17,24,true⟩,
  ⟨2187,1640,113285620,150994944,0,7,17,24,true⟩,
  ⟨2187,1641,56677339,75497472,0,3,16,19,false⟩,
  ⟨2187,1644,113561803,150994944,0,3,17,20,false⟩,
  ⟨2187,1651,228090187,301989888,0,0,18,18,false⟩,
  ⟨2187,1701,234994420,301989888,4,5,22,23,false⟩,
  ⟨2187,1748,60371083,75497472,0,0,16,16,true⟩,
  ⟨2187,1752,15127291,18874368,0,7,14,21,true⟩,
  ⟨2187,1777,122744395,150994944,4,3,21,20,false⟩,
  ⟨2187,1785,246593467,301989888,0,3,18,21,false⟩,
  ⟨2187,1822,62925643,75497472,4,3,20,19,false⟩,
  ⟨2187,1869,258192523,301989888,3,4,21,22,true⟩,
  ⟨2187,1873,129372427,150994944,0,0,17,17,false⟩,
  ⟨2187,1903,65721844,75497472,4,0,20,16,false⟩,
  ⟨2187,1954,269929675,301989888,0,3,18,21,false⟩,
  ⟨2187,1959,16913755,18874368,0,0,14,14,false⟩]
private theorem page7_valid : page7.all valid=true := by decide +kernel
private def page8 : List Strip := [
  ⟨2187,1966,67896667,75497472,0,7,16,23,true⟩,
  ⟨2187,2013,278076619,301989888,0,0,18,18,true⟩,
  ⟨2187,2127,9181819,9437184,4,0,17,13,false⟩,
  ⟨2187,2170,299755828,301989888,4,0,22,18,false⟩]
private theorem page8_valid : page8.all valid=true := by decide +kernel

def book : List Strip := page0 ++ page1 ++ page2 ++ page3 ++ page4 ++ page5 ++ page6 ++ page7 ++ page8
theorem book_valid : book.all valid=true := by
  simp only [book,List.all_append,page0_valid,page1_valid,page2_valid,page3_valid,page4_valid,page5_valid,page6_valid,page7_valid,page8_valid,Bool.and_self]
def primary : Strip := ⟨9,8,144523,147456,0,7,7,14,true⟩
theorem primary_mem : primary∈book := by decide +kernel

def accepted (q : ℕ) : Bool := book.any fun s=>decide (q%s.modulus=s.phase)
theorem periodic (q : ℕ) : accepted (q%2187)=accepted q := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨s,mem,h⟩:=List.any_eq_true.mp yes
    have div:=(terms (List.all_eq_true.mp book_valid s mem)).2.1
    apply List.any_eq_true.mpr
    exact ⟨s,mem,by simpa only [Nat.mod_mod_of_dvd _ div] using h⟩
  intro yes
  obtain ⟨s,mem,h⟩:=List.any_eq_true.mp yes
  have div:=(terms (List.all_eq_true.mp book_valid s mem)).2.1
  apply List.any_eq_true.mpr
  exact ⟨s,mem,by simpa only [Nat.mod_mod_of_dvd _ div] using h⟩

theorem book_size : book.length=132 := by decide +kernel
theorem score : ((List.range 2187).filter accepted).length=554 := by decide +kernel
theorem disjoint_residues : (List.range 2187).all
    (fun q=>decide ((book.filter fun s=>decide (q%s.modulus=s.phase)).length≤1))=true := by decide +kernel
theorem exchange_score : ((List.range 2187).filter fun q=>book.any
    (fun s=>s.exchange && decide (q%s.modulus=s.phase))).length=368 := by decide +kernel

#print axioms book_valid
#print axioms periodic
#print axioms score
#print axioms disjoint_residues
#print axioms exchange_score
end CollatzConjecture.HeightTwoLargeBook

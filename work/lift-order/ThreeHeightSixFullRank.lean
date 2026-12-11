import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.ThreeHeightSixLeaves
open ThreeHeightSixGateCertificates

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

/-- The first five rows reuse the affine chains of findings n-789a4c7cec.
Subsequent rows are the additional positive inverse-tree certificates. -/
def leaves : List Leaf := [
  ⟨1, 2, 8, [⟨⟨22730068, 37748736⟩, 22, false⟩, ⟨⟨744818857300, 1236950581248⟩, 37, false⟩, ⟨⟨690425803, 1146617856⟩, 19, true⟩, ⟨⟨46551249748, 77309411328⟩, 33, true⟩, ⟨⟨505684, 839808⟩, 7, true⟩]⟩,
  ⟨4, 8, 10, [⟨⟨348724, 663552⟩, 13, false⟩, ⟨⟨10157325076, 19327352832⟩, 31, true⟩, ⟨⟨929908, 1769472⟩, 16, false⟩, ⟨⟨10157076244, 19327352832⟩, 31, true⟩]⟩,
  ⟨6, 16, 11, [⟨⟨2744596, 7077888⟩, 18, false⟩, ⟨⟨7494588235, 19327352832⟩, 31, true⟩]⟩,
  ⟨2, 32, 12, [⟨⟨975124, 14155776⟩, 19, false⟩, ⟨⟨9873172, 143327232⟩, 16, true⟩]⟩,
  ⟨0, 64, 13, [⟨⟨61805908, 19327352832⟩, 31, false⟩, ⟨⟨1977788980, 618475290624⟩, 36, false⟩, ⟨⟨2225013076, 695784701952⟩, 33, true⟩]⟩,
  ⟨72, 128, 14, [⟨⟨170353108, 301989888⟩, 25, false⟩, ⟨⟨727660756, 1289945088⟩, 16, true⟩]⟩,
  ⟨10, 128, 14, [⟨⟨376210, 4718592⟩, 19, false⟩, ⟨⟨141067, 1769472⟩, 16, true⟩, ⟨⟨6019003, 75497472⟩, 23, true⟩]⟩,
  ⟨74, 128, 14, [⟨⟨2735506, 4718592⟩, 19, false⟩, ⟨⟨2596564, 4478976⟩, 11, false⟩, ⟨⟨787816756, 1358954496⟩, 24, true⟩, ⟨⟨131302612, 226492416⟩, 23, false⟩]⟩,
  ⟨14, 128, 14, [⟨⟨65458, 589824⟩, 16, true⟩, ⟨⟨196372, 1769472⟩, 16, false⟩, ⟨⟨6283540, 56623104⟩, 21, false⟩, ⟨⟨63620884, 573308928⟩, 18, true⟩]⟩,
  ⟨78, 128, 14, [⟨⟨8648884, 14155776⟩, 19, false⟩, ⟨⟨116759764, 191102976⟩, 18, false⟩, ⟨⟨553527730, 905969664⟩, 25, true⟩]⟩,
  ⟨16, 128, 14, [⟨⟨38231380, 301989888⟩, 25, false⟩, ⟨⟨1161278011, 9172942848⟩, 22, false⟩, ⟨⟨258061780, 2038431744⟩, 23, true⟩]⟩,
  ⟨80, 128, 14, [⟨⟨189226324, 301989888⟩, 25, false⟩, ⟨⟨310378469140, 495338913792⟩, 23, false⟩, ⟨⟨12629332, 20155392⟩, 10, true⟩]⟩,
  ⟨18, 128, 14, [⟨⟨671122, 4718592⟩, 19, false⟩, ⟨⟨8053012, 56623104⟩, 21, false⟩, ⟨⟨81536788, 573308928⟩, 18, true⟩]⟩,
  ⟨82, 128, 14, [⟨⟨3030418, 4718592⟩, 19, false⟩, ⟨⟨36364564, 56623104⟩, 21, false⟩, ⟨⟨368191252, 573308928⟩, 18, true⟩]⟩,
  ⟨88, 128, 14, [⟨⟨42868, 62208⟩, 8, true⟩, ⟨⟨228628, 331776⟩, 12, false⟩]⟩,
  ⟨26, 128, 14, [⟨⟨2173492, 10616832⟩, 17, false⟩, ⟨⟨417310516, 2038431744⟩, 23, true⟩, ⟨⟨39122866, 191102976⟩, 18, true⟩]⟩,
  ⟨90, 128, 14, [⟨⟨3325330, 4718592⟩, 19, false⟩, ⟨⟨1246987, 1769472⟩, 16, true⟩, ⟨⟨4987954, 7077888⟩, 18, false⟩]⟩,
  ⟨30, 128, 14, [⟨⟨71262676, 301989888⟩, 25, false⟩, ⟨⟨352306, 1492992⟩, 11, false⟩, ⟨⟨3848124628, 16307453952⟩, 26, true⟩]⟩,
  ⟨94, 128, 14, [⟨⟨55564210, 75497472⟩, 23, false⟩, ⟨⟨250038964, 339738624⟩, 22, true⟩]⟩,
  ⟨40, 128, 14, [⟨⟨23713714, 75497472⟩, 23, false⟩, ⟨⟨5122162900, 16307453952⟩, 26, true⟩, ⟨⟨13338955, 42467328⟩, 19, false⟩, ⟨⟨67528468, 214990848⟩, 15, true⟩]⟩,
  ⟨104, 128, 14, [⟨⟨368775892, 452984832⟩, 24, false⟩, ⟨⟨7292683, 8957952⟩, 12, false⟩]⟩,
  ⟨42, 128, 14, [⟨⟨99571924, 301989888⟩, 25, false⟩, ⟨⟨378062164, 1146617856⟩, 19, true⟩]⟩,
  ⟨106, 128, 14, [⟨⟨8809012, 10616832⟩, 17, false⟩, ⟨⟨89191252, 107495424⟩, 14, true⟩]⟩,
  ⟨46, 128, 14, [⟨⟨212914, 589824⟩, 16, true⟩, ⟨⟨638740, 1769472⟩, 16, false⟩, ⟨⟨1703188, 4718592⟩, 19, false⟩, ⟨⟨101044, 279936⟩, 7, true⟩]⟩,
  ⟨110, 128, 14, [⟨⟨4062610, 4718592⟩, 19, false⟩]⟩,
  ⟨48, 128, 14, [⟨⟨15993172, 42467328⟩, 19, false⟩, ⟨⟨6141378772, 16307453952⟩, 26, true⟩, ⟨⟨682375636, 1811939328⟩, 26, true⟩]⟩,
  ⟨112, 128, 14, [⟨⟨37226836, 42467328⟩, 19, false⟩, ⟨⟨2382516820, 2717908992⟩, 25, true⟩, ⟨⟨188460820, 214990848⟩, 15, true⟩]⟩,
  ⟨50, 128, 14, [⟨⟨1850770, 4718592⟩, 19, false⟩, ⟨⟨22208788, 56623104⟩, 21, false⟩, ⟨⟨224864020, 573308928⟩, 18, true⟩]⟩,
  ⟨114, 128, 14, [⟨⟨4210066, 4718592⟩, 19, false⟩, ⟨⟨18945163, 21233664⟩, 18, true⟩]⟩,
  ⟨56, 128, 14, [⟨⟨2071954, 4718592⟩, 19, false⟩, ⟨⟨655579, 1492992⟩, 11, false⟩]⟩,
  ⟨120, 128, 14, [⟨⟨53174836, 56623104⟩, 21, false⟩, ⟨⟨2422778491, 2579890176⟩, 17, true⟩, ⟨⟨89732530, 95551488⟩, 17, true⟩]⟩,
  ⟨62, 128, 14, [⟨⟨286642, 589824⟩, 16, true⟩, ⟨⟨859924, 1769472⟩, 16, false⟩, ⟨⟨9172468, 18874368⟩, 21, false⟩]⟩,
  ⟨126, 128, 14, [⟨⟨581554, 589824⟩, 16, true⟩, ⟨⟨1744660, 1769472⟩, 16, false⟩, ⟨⟨18609652, 18874368⟩, 21, false⟩]⟩,
  ⟨8, 256, 15, [⟨⟨302482, 9437184⟩, 20, false⟩]⟩,
  ⟨136, 256, 15, [⟨⟨321346900, 603979776⟩, 26, false⟩, ⟨⟨175696417108, 330225942528⟩, 24, false⟩, ⟨⟨7320684043, 13759414272⟩, 21, true⟩, ⟨⟨22594699, 42467328⟩, 19, false⟩]⟩,
  ⟨152, 256, 15, [⟨⟨2154595762, 3623878656⟩, 27, true⟩, ⟨⟨75747547, 127401984⟩, 19, false⟩, ⟨⟨332875, 559872⟩, 8, true⟩]⟩,
  ⟨32, 256, 15, [⟨⟨75980116, 603979776⟩, 26, false⟩, ⟨⟨1730922004, 13759414272⟩, 21, false⟩, ⟨⟨5071060, 40310784⟩, 11, true⟩]⟩,
  ⟨160, 256, 15, [⟨⟨5905810, 9437184⟩, 20, false⟩, ⟨⟨47245780, 75497472⟩, 23, false⟩, ⟨⟨23622868, 37748736⟩, 22, true⟩]⟩,
  ⟨96, 256, 15, [⟨⟨56743858, 150994944⟩, 24, false⟩, ⟨⟨340463179, 905969664⟩, 25, true⟩, ⟨⟨1329931, 3538944⟩, 17, false⟩]⟩,
  ⟨224, 256, 15, [⟨⟨132241330, 150994944⟩, 24, false⟩, ⟨⟨376577812, 429981696⟩, 16, true⟩]⟩,
  ⟨58, 256, 15, [⟨⟨274642516, 1207959552⟩, 27, false⟩, ⟨⟨1319772628, 5804752896⟩, 15, true⟩, ⟨⟨86898610, 382205952⟩, 19, true⟩]⟩,
  ⟨186, 256, 15, [⟨⟨6864274, 9437184⟩, 20, false⟩, ⟨⟨15444532, 21233664⟩, 18, false⟩, ⟨⟨2965350196, 4076863488⟩, 24, true⟩, ⟨⟨278001586, 382205952⟩, 19, true⟩]⟩,
  ⟨122, 256, 15, [⟨⟨1153270612, 2415919104⟩, 28, false⟩, ⟨⟨2919216331, 6115295232⟩, 23, true⟩, ⟨⟨6757426, 14155776⟩, 19, false⟩]⟩,
  ⟨24, 512, 16, [⟨⟨11764, 248832⟩, 10, true⟩, ⟨⟨2007892, 42467328⟩, 19, false⟩, ⟨⟨7138738, 150994944⟩, 24, true⟩, ⟨⟨669259, 14155776⟩, 19, true⟩]⟩,
  ⟨250, 512, 16, [⟨⟨1180612180, 2415919104⟩, 28, false⟩, ⟨⟨5673337300, 11609505792⟩, 16, true⟩, ⟨⟨373553074, 764411904⟩, 20, true⟩]⟩,
  ⟨506, 512, 16, [⟨⟨298571698, 301989888⟩, 25, false⟩, ⟨⟨895715083, 905969664⟩, 25, false⟩, ⟨⟨167946571, 169869312⟩, 21, false⟩]⟩,
  ⟨792, 1024, 17, [⟨⟨385012, 497664⟩, 11, true⟩, ⟨⟨1368946, 1769472⟩, 16, false⟩, ⟨⟨525674260, 679477248⟩, 23, false⟩, ⟨⟨16427314, 21233664⟩, 18, true⟩]⟩,
  ⟨1304, 2048, 18, [⟨⟨633844, 995328⟩, 12, true⟩, ⟨⟨2253682, 3538944⟩, 17, false⟩, ⟨⟨563419, 884736⟩, 15, false⟩]⟩,
  ⟨280, 4096, 19, [⟨⟨136180, 1990656⟩, 13, true⟩, ⟨⟨20656468, 301989888⟩, 25, false⟩, ⟨⟨1322013844, 19327352832⟩, 31, false⟩, ⟨⟨661007188, 9663676416⟩, 30, true⟩]⟩,
  ⟨2328, 4096, 19, [⟨⟨1131508, 1990656⟩, 13, true⟩, ⟨⟨171651412, 301989888⟩, 25, false⟩, ⟨⟨206214292, 362797056⟩, 11, false⟩, ⟨⟨6179451220, 10871635968⟩, 27, true⟩]⟩
]

def common : ℕ := 4096
def residual : List ℕ := []

def covered (k : ℕ) : Bool :=
  leaves.any fun l => decide (k%l.period=l.seed)

private theorem checkLeaves :
    leaves.all (fun l => decide (l.Valid ∧ l.seed<l.period ∧ l.period∣common))=true := by
  decide +kernel

theorem leaf_valid {l : Leaf} (mem : l∈leaves) :
    l.Valid ∧ l.seed<l.period ∧ l.period∣common :=
  of_decide_eq_true (List.all_eq_true.mp checkLeaves _ mem)


private inductive Partition where
  | leaf (index : ℕ)
  | split (even odd : Partition)

private def Partition.valid : Partition → ℕ → ℕ → Bool
  | .leaf i, a, p =>
    match leaves[i]? with
    | some l => decide (l.seed=a ∧ l.period=p)
    | none => false
  | .split even odd, a, p =>
    even.valid a (2*p) && odd.valid (a+p) (2*p)

private def partition : Partition :=
  .split (.split (.split (.split (.split (.split (.leaf 4) (.split (.split (.leaf 36) (.leaf 37)) (.split (.leaf 38) (.leaf 39)))) (.split (.split (.leaf 10) (.leaf 11)) (.split (.leaf 25) (.leaf 26)))) (.split (.split (.split (.split (.leaf 33) (.leaf 34)) (.leaf 5)) (.split (.leaf 19) (.leaf 20))) (.split (.split (.split (.split (.leaf 43) (.split (.split (.split (.leaf 48) (.leaf 49)) (.leaf 47)) (.leaf 46))) (.leaf 35)) (.leaf 14)) (.split (.leaf 29) (.leaf 30))))) (.leaf 1)) (.split (.split (.split (.leaf 3) (.split (.split (.leaf 12) (.leaf 13)) (.split (.leaf 27) (.leaf 28)))) (.split (.split (.split (.leaf 6) (.leaf 7)) (.split (.leaf 21) (.leaf 22))) (.split (.split (.leaf 15) (.leaf 16)) (.split (.split (.leaf 40) (.leaf 41)) (.split (.leaf 42) (.split (.leaf 44) (.leaf 45))))))) (.split (.leaf 2) (.split (.split (.split (.leaf 8) (.leaf 9)) (.split (.leaf 23) (.leaf 24))) (.split (.split (.leaf 17) (.leaf 18)) (.split (.leaf 31) (.leaf 32))))))) (.leaf 0)

private theorem checkedPartition : partition.valid 0 1=true := by
  decide +kernel

private theorem Partition.sound {tree : Partition} {a p k : ℕ}
    (ok : tree.valid a p=true) :
    ∃ l∈leaves, ∃ v : ℕ, a+p*k=l.seed+l.period*v := by
  induction tree generalizing a p k with
  | leaf i =>
    unfold Partition.valid at ok
    cases h : leaves[i]? with
    | none => simp [h] at ok
    | some l =>
      rw [h] at ok
      obtain ⟨s,t⟩ := of_decide_eq_true ok
      exact ⟨l,List.mem_of_getElem? h,k,by rw [s,t]⟩
  | split even odd ihE ihO =>
    obtain ⟨yesE,yesO⟩ := Bool.and_eq_true_iff.mp ok
    have division := Nat.mod_add_div k 2
    by_cases ev : k%2=0
    · obtain ⟨l,mem,u,eq⟩ := ihE (k:=k/2) yesE
      have shape : k=2*(k/2) := by omega
      refine ⟨l,mem,u,?_⟩
      calc
        _ = a+p*(2*(k/2)) := congrArg (fun v : ℕ => a+p*v) shape
        _ = a+(2*p)*(k/2) := by ring
        _ = _ := eq
    · obtain ⟨l,mem,u,eq⟩ := ihO (k:=k/2) yesO
      have shape : k=2*(k/2)+1 := by omega
      refine ⟨l,mem,u,?_⟩
      calc
        _ = a+p*(2*(k/2)+1) := congrArg (fun v : ℕ => a+p*v) shape
        _ = a+p+(2*p)*(k/2) := by ring
        _ = _ := eq

theorem covered_all (k : ℕ) : covered k=true := by
  obtain ⟨l,mem,v,e⟩ := Partition.sound (k:=k) checkedPartition
  have eq : k=l.seed+l.period*v := by simpa only [one_mul,zero_add] using e
  apply List.any_eq_true.mpr
  refine ⟨l,mem,decide_eq_true ?_⟩
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (leaf_valid mem).2.1]

theorem covered_exact (k : ℕ) : covered k=true ↔ k%common∉residual := by
  simp [covered_all,residual]

#print axioms leaf_valid
#print axioms covered_exact
end CollatzConjecture.ThreeHeightSixLeaves


namespace CollatzConjecture.ThreeHeightSixRank
open TriplingNineStackedThree
open ThreeHeightFourNineRank (Nine)
open ThreeCompanionSevenRank (Cheap7 K)
open ThreeHeightSixGateCertificates (Height6 value)
open private full prior_below cheap7_imp_cheap w_cap7 w_fixed7 w_cheap7_le
  from Collatz.Community.Ledger.ThreeCompanionSevenRank
open private shared_bottom_ge from Collatz.Community.Ledger.ThreeDeepShiftRank
open private full_mark full_nine full314_of_ns nine_full_mark nine_full314 nine_prior_below
  from Collatz.Community.Ledger.ThreeAllRowsDropRank
open private all_prior_below nc_mark nc_nine nc_seed from Collatz.Community.Ledger.ThreeDeepDropRank
open private nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

private instance heightDecidable (b : ℕ) : Decidable (Height6 b) := by
  unfold Height6
  infer_instance

/-- Lift the previously raised callers and all of 303 height six, leaving
the purchased low-height helper tariffs unchanged. -/
def W (b : ℕ) : ℕ :=
  if Cheap7 b ∧ ¬Height6 b then ThreeCompanionSevenRank.W b
  else K*ThreeCompanionSevenRank.W b

private theorem raised {b : ℕ} (scope : ¬Cheap7 b ∨ Height6 b) :
    W b=K*ThreeCompanionSevenRank.W b := by
  apply ite_eq_right
  intro stay
  rcases scope with bad|yes
  · exact bad stay.1
  · exact stay.2 yes

private theorem bound (b : ℕ) : W b≤K*ThreeCompanionSevenRank.W b := by
  unfold W
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  · exact le_rfl

theorem earlier_below {P : ℕ→Prop} {b : ℕ} (scope : ¬Cheap7 b ∨ Height6 b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeCompanionSevenRank.W P b := by
  intro c pos unit lt
  apply below c pos unit
  rw [raised scope]
  exact (bound c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide : 0<K))

private abbrev cap : ℕ :=
  K*221464253713733114084818657377881155357234379651943905422706614710235088513393768792064

private theorem cap_bound (b : ℕ) : W b ≤ cap*rank b := by
  exact (bound b).trans ((Nat.mul_le_mul_left K (w_cap7 b)).trans_eq (Nat.mul_assoc ..).symm)

private theorem off_price (b : ℕ) (off : ¬ Bottom b) : W b=cap*rank b := by
  have no : ¬ Cheap7 b := by
    rintro (⟨row,_⟩|⟨row,_,_,_⟩|⟨row,_,_,_⟩)
    · exact off (Or.inl row)
    · exact off (Or.inr (Or.inl row))
    · exact off (Or.inr (Or.inr row))
  rw [raised (Or.inl no),w_fixed7 b off]
  exact (Nat.mul_assoc ..).symm

private theorem earlier_floor (b : ℕ) (physical : Bottom b) :
    81*b≤ThreeCompanionSevenRank.W b := by
  calc
    _ ≤ ThreeSharedEndpointRank.W b := shared_bottom_ge b physical
    _ ≤ ThreeHeightFourTransferRank.W b := by
      unfold ThreeHeightFourTransferRank.W
      split <;> omega
    _ ≤ ThreeHeightFourNineRank.W b := by
      unfold ThreeHeightFourNineRank.W
      split <;> omega
    _ ≤ ThreeAllRowsDropRank.W b := by
      unfold ThreeAllRowsDropRank.W
      split <;> omega
    _ ≤ ThreeDeepShiftRank.W b := by
      unfold ThreeDeepShiftRank.W
      split
      · exact le_rfl
      · exact Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ _ := by
      unfold ThreeCompanionSevenRank.W
      split
      · exact le_rfl
      · exact Nat.le_mul_of_pos_left _ (by decide)

private theorem shape {b : ℕ} (height : Height6 b) : ∃ k : ℕ, b=235+1152*k := by
  obtain ⟨row,six,seven⟩ := height
  obtain ⟨i,bi⟩ : ∃ i, b=91+144*i := ⟨b/144,by omega⟩
  obtain ⟨n,hn⟩ := six
  have e : 272+432*i=64*n := by
    change 3*b-1=64*n at hn
    omega
  have odd : n%2≠0 := by
    intro mod
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero mod
    apply seven
    refine ⟨v,?_⟩
    change 3*b-1=128*v
    rw [hv] at hn
    omega
  refine ⟨i/8,?_⟩
  omega

private theorem new_receipt {b c : ℕ} (hb : Bottom b) (pos : 0<b) (height : Height6 b)
    (cheap : Cheap7 c) (separate : ¬Height6 c) (size : c≤2^34*b) :
    W c<W b := by
  have fixed : W c=ThreeCompanionSevenRank.W c := ite_eq_left ⟨cheap,separate⟩
  have big : 81*K*b≤W b := by
    rw [raised (Or.inr height),show 81*K*b=K*(81*b) by ring]
    exact Nat.mul_le_mul_left _ (earlier_floor b hb)
  have factor : (2102928824402888884224:ℕ)*2^34<81*K := by decide +kernel
  calc
    _ = _ := fixed
    _ ≤ 2102928824402888884224*c := w_cheap7_le c cheap
    _ ≤ 2102928824402888884224*(2^34*b) := Nat.mul_le_mul_left _ size
    _ = (2102928824402888884224*2^34)*b := (Nat.mul_assoc ..).symm
    _ < 81*K*b := Nat.mul_lt_mul_of_pos_right factor pos
    _ ≤ _ := big

/-- The finite certificate covers every cofactor of row 303 height six. -/
theorem height6_paid {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {b : ℕ} (height : Height6 b) (below : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨k,bk⟩ := shape height
  have covered : ThreeHeightSixLeaves.covered k=true :=
    (ThreeHeightSixLeaves.covered_exact k).mpr (by simp [ThreeHeightSixLeaves.residual])
  obtain ⟨l,mem,phase⟩ := List.any_eq_true.mp covered
  have lc : k%l.period=l.seed := of_decide_eq_true phase
  have form : k=l.seed+l.period*(k/l.period) := by
    have h := Nat.mod_add_div k l.period
    rw [lc] at h
    exact h.symm
  have e : value l.source (k/l.period)=b := calc
    _ = 235+1152*(l.seed+l.period*(k/l.period)) := by
      unfold value ThreeHeightSixGateCertificates.Leaf.source
      dsimp only
      ring
    _ = 235+1152*k := congrArg (fun u : ℕ => 235+1152*u) form.symm
    _ = _ := bk.symm
  have purchase := ThreeHeightSixGateCertificates.Leaf.sound inv
    (ThreeHeightSixLeaves.leaf_valid mem).1 (k/l.period)
    (fun c cheap separate pos unit size => by
      rw [e] at size
      exact below c pos unit (new_receipt (Or.inr (Or.inl height.1)) (by omega)
        height cheap separate size))
  rwa [e] at purchase

/-- Every cofactor of height six was in the previous 303 callback: its
own height is exactly six and it lies outside both earlier exceptional guards. -/
theorem formerly_open (k : ℕ) :
    ¬2^7∣272+432*(1+8*k) ∧ (1+8*k)%576≠76 ∧ ¬Nine (235+1152*k) := by
  refine ⟨?_,by omega,?_⟩
  · rintro ⟨u,hu⟩
    change 272+432*(1+8*k)=128*u at hu
    omega
  · intro marked
    unfold Nine at marked
    have table : ∀ r∈[1819,11035,57115,66331,93979,158491,167707,176923,241435],
        r%1152=667 := by decide +kernel
    have h := Nat.mod_mod_of_dvd (235+1152*k) (by decide : (1152:ℕ)∣248832)
    rw [table _ marked] at h
    omega

/-- One full height is removed from the current criterion. The previous row
224, row 314 and base-interval payments are retained at the successor rank. -/
theorem residue_agreement_iff_remaining {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    ((∀ k, ¬2^8∣56+72*k →
      TriplingAgreementBelowWith W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
    (∀ i, ¬2^6∣272+432*i → i%576≠76 → ¬Nine (91+144*i) →
      TriplingAgreementBelowWith W P (91+144*i) →
      (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
    (∀ h, ¬ (2^6∣46+162*h ∨ 2^7∣56+216*h ∨
      ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
      TriplingAgreementBelowWith W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨row224,row303,row314⟩ n positive unit
  apply agreement_of_rank_change inv (W:=W) (M:=cap) (by decide +kernel)
    (fun c _ _ => cap_bound c) (fun b _ _ off => off_price b off) ?_ positive unit
  intro b _ _ _ bottom below
  rcases bottom with row|row|row
  · obtain ⟨k,rfl⟩ : ∃ k,b=244+288*k := ⟨b/288,by omega⟩
    by_cases high : 2^8∣56+72*k
    · have outside : ¬Cheap7 (244+288*k) := by
        rintro (⟨_,lo⟩|⟨bad,_,_,_⟩|⟨bad,_,_,_⟩)
        · apply lo
          simpa only [show (244+288*k)/288=k by omega] using high
        · omega
        · omega
      obtain ⟨m,e⟩ := high
      exact ThreeDeepDropRank.q224_from8 inv k 8 m le_rfl e
        (prior_below (full _ outside) (earlier_below (Or.inl outside) below))
    · exact row224 k high below
  · obtain ⟨i,rfl⟩ : ∃ i,b=91+144*i := ⟨b/144,by omega⟩
    by_cases top : 2^7∣272+432*i
    · have outside : ¬Cheap7 (91+144*i) := by
        rintro (⟨bad,_⟩|⟨_,lo,_,_⟩|⟨bad,_,_,_⟩)
        · omega
        · apply lo
          simpa only [show 3*(91+144*i)-1=272+432*i by omega] using top
        · omega
      obtain ⟨m,e⟩ := top
      exact ThreeDeepShiftRank.q303_from7 inv i 7 m le_rfl e
        (prior_below (full _ outside) (earlier_below (Or.inl outside) below))
    · by_cases mid : 2^6∣272+432*i
      · have shape : 3*(91+144*i)-1=272+432*i := by omega
        exact height6_paid inv ⟨by omega,by rwa [shape],by rwa [shape]⟩ below
      · by_cases mark : i%576=76
        · have outside := fun hc => nc_mark i mark (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside) (earlier_below (Or.inl outside) below)
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_mark i mark)) bd
          have b9 := all_prior_below (full_mark i mark) ba
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u,hu⟩ : ∃ u,i=76+576*u := ⟨i/576,by omega⟩
          have hb : 91+144*i=11035+82944*u := by omega
          rw [hb] at bt ⊢
          exact selected_paid inv u bt
        · by_cases nine : Nine (91+144*i)
          · have outside := fun hc => nc_nine i nine (cheap7_imp_cheap _ hc)
            have bd := prior_below (full _ outside) (earlier_below (Or.inl outside) below)
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_nine i nine)) bd
            have b9 := all_prior_below (full_nine i nine) ba
            exact nine_paid inv _ nine b9
          · exact row303 i mid mark nine below
  · obtain ⟨h,rfl⟩ : ∃ h,b=82+288*h := ⟨b/288,by omega⟩
    have cursor : (82+288*h)/288=h := by omega
    by_cases own : 2^6∣46+162*h
    · have outside : ¬Cheap7 (82+288*h) := by
        rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|⟨_,lo,_,_⟩)
        · omega
        · omega
        · exact lo (by rwa [cursor])
      obtain ⟨m,e⟩ := own
      exact ThreeDeepShiftRank.q314_from6 inv h 6 m le_rfl e
        (prior_below (full _ outside) (earlier_below (Or.inl outside) below))
    · by_cases comp : 2^7∣56+216*h
      · have outside : ¬Cheap7 (82+288*h) := by
          rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|⟨_,_,lo,_⟩)
          · omega
          · omega
          · exact lo (by rwa [cursor])
        obtain ⟨m,e⟩ := comp
        exact ThreeCompanionSevenRank.companion_from7 inv h 7 m le_rfl e
          (earlier_below (Or.inl outside) below)
      · by_cases seed : ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19
        · rcases seed with ⟨g,w,e,phase⟩
          have notSeed : (82+288*h)%9437184≠6010930 := by
            have div : 256∣4^(g+11) := by
              have d := Nat.pow_dvd_pow (4:ℕ) (by omega : 4≤g+11)
              norm_num at d
              exact d
            obtain ⟨z,hz⟩ := div
            rw [hz,Nat.mul_assoc] at e
            omega
          have outside := fun hc => nc_seed h g w e (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside) (earlier_below (Or.inl outside) below)
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_seed h g w e)) bd
          have b9 := all_prior_below (full314_of_ns h notSeed) ba
          have bt := nine_prior_below (nine_full314 h notSeed) b9
          have bs := original_below (scale314 h) bt
          exact seed_paid inv h g w e phase bs
        · exact row314 h (fun bad => bad.elim own (fun rest => rest.elim comp seed)) below

#print axioms earlier_below
#print axioms height6_paid
#print axioms formerly_open
#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeHeightSixRank

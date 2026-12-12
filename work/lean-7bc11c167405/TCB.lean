import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-!
Three residue classes of row 314 are paid by gate chains through cheap callers outside them.

A menu is a list of helper classes `c % modulus = residue ∧ c % skipModulus ≠ skip`.  A leaf is
a caller form `base+step*(seed+period*k)` with a chain of helper gates joining the label of the
caller to the label of its tripling partner; every helper is an unraised cheap caller in a class
of the menu, of size at most `2^34` times the caller.  One checker serves every level order of
the bottom rows: only the menu changes.

The books: every caller `2098+2304*t`, every caller `2674+9216*t`, and every caller
`946+4608*t` with `t % 8192 ≠ 7585`, buying only row 224 at heights 3, 4, 5, 7 and the
row-314 classes `82 mod 576`, `1522 mod 2304`, `370 mod 4608`.
-/
namespace CollatzConjecture.MenuGateCertificates
open Function TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates
open private mod_val avoids_at endpoints_labels
  from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 2300000

/-- A helper class: `c % modulus = residue` and `c % skipModulus ≠ skip`. -/
structure Cls where
  modulus : ℕ
  residue : ℕ
  skipModulus : ℕ
  skip : ℕ

def Cls.Has (x : Cls) (c : ℕ) : Prop := c%x.modulus=x.residue ∧ c%x.skipModulus≠x.skip

def Cls.Holds (x : Cls) (f : Form) : Prop :=
  f.constant%x.modulus=x.residue ∧ f.slope%x.modulus=0 ∧
    Avoids f.constant f.slope x.skipModulus x.skip

instance (x : Cls) (f : Form) : Decidable (x.Holds f) := by
  unfold Cls.Holds
  infer_instance

/-- The helpers a caller with this menu may buy. -/
def Other (menu : List Cls) (c : ℕ) : Prop := ∃ x ∈ menu, x.Has c

def Mine (menu : List Cls) (f : Form) : Prop := ∃ x ∈ menu, x.Holds f

instance (menu : List Cls) (f : Form) : Decidable (Mine menu f) := by
  unfold Mine
  infer_instance

theorem mine_at {menu : List Cls} {f : Form} (mine : Mine menu f) (k : ℕ) :
    Other menu (value f k) := by
  obtain ⟨x,mem,start,stride,a⟩ := mine
  exact ⟨x,mem,mod_val f k _ _ start stride,avoids_at a k⟩

abbrev Buy (P : ℕ → Prop) (menu : List Cls) (b : ℕ) : Prop :=
  ∀ c, Cheap7 c → ¬Height6 c → Other menu c → 0<c → c%9=1 → c≤2^34*b → (P c ↔ P (9*c-1))

def GateOk (menu : List Cls) (source : Form) (g : Gate) : Prop :=
  g.Valid source ∧ Mine menu g.form

instance (menu : List Cls) (source : Form) (g : Gate) : Decidable (GateOk menu source g) := by
  unfold GateOk
  infer_instance

private theorem gate_sound {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {menu : List Cls} {source : Form} {g : Gate} (ok : GateOk menu source g) (k : ℕ)
    (buy : Buy P menu (value source k)) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨⟨pos,precise,safe,base,step⟩,mine⟩:=ok
  obtain ⟨cheap,six,unit⟩:=safe_at safe k
  have bound : value g.form k≤2^34*value source k := calc
    _ ≤ 2^34*source.constant+(2^34*source.slope)*k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k step)
    _ = _ := by unfold value;ring
  have pay := buy (value g.form k) cheap six (mine_at mine k) (by unfold value;omega) unit bound
  obtain ⟨low,high⟩:=endpoints_labels inv (k:=k) pos precise
  have same := low.symm.trans (pay.trans high)
  cases h : g.backwards
  · simpa [Gate.entry,Gate.exit,h] using same
  · simpa [Gate.entry,Gate.exit,h] using same.symm

private theorem path_sound {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {menu : List Cls} {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (GateOk menu source g))=true)
    (path : connects x gs y=true)
    (k : ℕ) (buy : Buy P menu (value source k)) :
    P (value x k) ↔ P (value y k) := by
  induction gs generalizing x with
  | nil =>
    have same : x=y := of_decide_eq_true path
    rw [same]
  | cons g gs ih =>
    obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp safe
    obtain ⟨e,next⟩:=Bool.and_eq_true_iff.mp path
    have eq : x=g.entry := of_decide_eq_true e
    rw [eq]
    exact (gate_sound inv (of_decide_eq_true first) k buy).trans (ih rest next)

structure Leaf where
  base : ℕ
  step : ℕ
  seed : ℕ
  period : ℕ
  clocks : ℕ
  gates : List Gate

def Leaf.source (l : Leaf) : Form := ⟨l.base+l.step*l.seed,l.step*l.period⟩

def Leaf.Valid (menu : List Cls) (l : Leaf) : Prop :=
  0<l.source.constant ∧ 2^l.clocks∣l.source.slope ∧
  (l.gates.all fun g => decide (GateOk menu l.source g))=true ∧
  connects (endpoint l.source l.clocks) l.gates (endpoint (upper l.source) l.clocks)=true

instance (menu : List Cls) (l : Leaf) : Decidable (l.Valid menu) := by
  unfold Leaf.Valid
  infer_instance

/-- A valid leaf pays every caller `base+step*(seed+period*k)` that can buy the menu. -/
theorem Leaf.pays {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {menu : List Cls} {l : Leaf} (valid : l.Valid menu) (k : ℕ)
    (buy : Buy P menu (l.base+l.step*(l.seed+l.period*k))) :
    P (l.base+l.step*(l.seed+l.period*k)) ↔ P (9*(l.base+l.step*(l.seed+l.period*k))-1) := by
  have shape : value l.source k = l.base+l.step*(l.seed+l.period*k) := by
    unfold value Leaf.source
    ring
  obtain ⟨pos,precise,checked,path⟩:=valid
  obtain ⟨left,right⟩:=endpoints_labels inv (k:=k) pos precise
  have h := left.trans ((path_sound inv checked path k (by rw [shape]; exact buy)).trans
    right.symm)
  rwa [shape] at h

/-- Smoke test: the first leaf of the landed row-224 height-six cover, with the one-class
menu "row 224 at exact height seven". -/
example : (⟨2836,4608,0,64,15,[⟨⟨532,55296⟩,11,false⟩]⟩ : Leaf).Valid [⟨9216,532,9216,533⟩] := by
  decide +kernel

#print axioms mine_at
#print axioms Leaf.pays
end CollatzConjecture.MenuGateCertificates


/-!
Leaf book: row 314, class `2098+2304*t`, is paid for every `t` by a buyer of the menu below.
68 dyadic classes of `t` (largest modulus 512) cover all these `t`; helper classes: 224h3, 224h4, 224h5, 224h7, E, J2, J3.
-/
namespace CollatzConjecture.Row314ThreeClassBooks.I2
open TriplingNineStackedThree
open MenuGateCertificates
open ThreeHeightSixGateCertificates (Gate Form)

set_option maxRecDepth 80000
set_option maxHeartbeats 12000000

/-- The helper classes bought. -/
def menu : List Cls := [⟨576,244,576,245⟩,⟨1152,1108,1152,1109⟩,⟨2304,1684,2304,1685⟩,⟨4608,532,1024,20⟩,⟨576,82,576,83⟩,⟨2304,1522,2304,1523⟩,⟨4608,370,4608,371⟩]

private def l0 : Leaf := ⟨2098,2304,1,16,12,[⟨⟨422740,3538944⟩,17,false⟩,⟨⟨1690804,14155776⟩,19,false⟩,⟨⟨7608628,63700992⟩,18,true⟩]⟩
private theorem v0 : l0.Valid menu := by decide +kernel
private def l1 : Leaf := ⟨2098,2304,9,16,12,[⟨⟨68500,110592⟩,12,false⟩,⟨⟨210431188,339738624⟩,22,false⟩,⟨⟨374098996,603979776⟩,26,false⟩,⟨⟨280574164,452984832⟩,24,true⟩]⟩
private theorem v1 : l1.Valid menu := by decide +kernel
private def l2 : Leaf := ⟨2098,2304,12,16,12,[⟨⟨237970,294912⟩,15,false⟩,⟨⟨1903762,2359296⟩,18,true⟩,⟨⟨102803572,127401984⟩,19,true⟩]⟩
private theorem v2 : l2.Valid menu := by decide +kernel
private def l3 : Leaf := ⟨2098,2304,15,16,12,[⟨⟨3519316,3538944⟩,17,false⟩,⟨⟨56308276,56623104⟩,21,false⟩,⟨⟨253387252,254803968⟩,20,false⟩,⟨⟨1140242644,1146617856⟩,19,true⟩,⟨⟨75077812,75497472⟩,23,false⟩,⟨⟨1759636,1769472⟩,16,true⟩,⟨⟨293266,294912⟩,15,false⟩,⟨⟨1319698,1327104⟩,14,false⟩,⟨⟨2027056852,2038431744⟩,23,true⟩,⟨⟨1801828468,1811939328⟩,26,true⟩,⟨⟨112614292,113246208⟩,22,true⟩]⟩
private theorem v3 : l3.Valid menu := by decide +kernel
private def l4 : Leaf := ⟨2098,2304,4,32,13,[⟨⟨271540,1769472⟩,16,false⟩,⟨⟨234610804,1528823808⟩,21,true⟩,⟨⟨156407284,1019215872⟩,22,true⟩,⟨⟨92685844,603979776⟩,26,true⟩,⟨⟨11585746,75497472⟩,23,false⟩,⟨⟨29326420,191102976⟩,18,true⟩]⟩
private theorem v4 : l4.Valid menu := by decide +kernel
private def l5 : Leaf := ⟨2098,2304,5,32,13,[⟨⟨40852,221184⟩,13,false⟩,⟨⟨501983092,2717908992⟩,25,false⟩,⟨⟨55775890,301989888⟩,25,false⟩,⟨⟨19853812,107495424⟩,14,false⟩,⟨⟨980434,5308416⟩,16,true⟩,⟨⟨892415188,4831838208⟩,29,true⟩,⟨⟨167327956,905969664⟩,25,true⟩]⟩
private theorem v5 : l5.Valid menu := by decide +kernel
private def l6 : Leaf := ⟨2098,2304,6,32,13,[⟨⟨47764,221184⟩,13,false⟩,⟨⟨90676,419904⟩,6,false⟩,⟨⟨73364626,339738624⟩,22,false⟩,⟨⟨9170578,42467328⟩,19,true⟩,⟨⟨110047060,509607936⟩,21,true⟩,⟨⟨3056788,14155776⟩,19,false⟩,⟨⟨48908116,226492416⟩,23,false⟩,⟨⟨8704594,40310784⟩,11,true⟩,⟨⟨586897588,2717908992⟩,25,true⟩,⟨⟨26866,124416⟩,9,true⟩]⟩
private theorem v6 : l6.Valid menu := by decide +kernel
private def l7 : Leaf := ⟨2098,2304,10,32,13,[⟨⟨19306324,56623104⟩,21,false⟩,⟨⟨51483538,150994944⟩,24,true⟩]⟩
private theorem v7 : l7.Valid menu := by decide +kernel
private def l8 : Leaf := ⟨2098,2304,13,32,13,[⟨⟨96148,221184⟩,13,false⟩,⟨⟨65636884,150994944⟩,24,false⟩,⟨⟨36920692,84934656⟩,20,false⟩,⟨⟨1993717396,4586471424⟩,21,true⟩,⟨⟨2100374740,4831838208⟩,29,true⟩,⟨⟨393820372,905969664⟩,25,true⟩]⟩
private theorem v8 : l8.Valid menu := by decide +kernel
private def l9 : Leaf := ⟨2098,2304,14,32,13,[⟨⟨274834,589824⟩,16,false⟩,⟨⟨190180180,408146688⟩,8,false⟩,⟨⟨633218932,1358954496⟩,24,true⟩]⟩
private theorem v9 : l9.Valid menu := by decide +kernel
private def l10 : Leaf := ⟨2098,2304,16,32,13,[⟨⟨404038324,764411904⟩,20,false⟩,⟨⟨359145172,679477248⟩,23,true⟩,⟨⟨638480692,1207959552⟩,27,true⟩,⟨⟨7482196,14155776⟩,19,true⟩,⟨⟨311698,589824⟩,16,false⟩,⟨⟨2493586,4718592⟩,19,true⟩,⟨⟨1402642,2654208⟩,15,false⟩,⟨⟨1436306194,2717908992⟩,25,true⟩,⟨⟨1276716628,2415919104⟩,28,true⟩]⟩
private theorem v10 : l10.Valid menu := by decide +kernel
private def l11 : Leaf := ⟨2098,2304,21,32,13,[⟨⟨151444,221184⟩,13,false⟩,⟨⟨287506,419904⟩,6,false⟩,⟨⟨232617268,339738624⟩,22,true⟩,⟨⟨620312788,905969664⟩,25,true⟩]⟩
private theorem v11 : l11.Valid menu := by decide +kernel
private def l12 : Leaf := ⟨2098,2304,22,32,13,[⟨⟨158356,221184⟩,13,false⟩,⟨⟨1945872244,2717908992⟩,25,false⟩,⟨⟨1729664146,2415919104⟩,28,true⟩,⟨⟨3459328372,4831838208⟩,29,true⟩,⟨⟨68409586,95551488⟩,17,false⟩,⟨⟨1729664596,2415919104⟩,28,true⟩,⟨⟨648624340,905969664⟩,25,true⟩]⟩
private theorem v12 : l12.Valid menu := by decide +kernel
private def l13 : Leaf := ⟨2098,2304,23,32,13,[⟨⟨165268,221184⟩,13,false⟩,⟨⟨225645076,301989888⟩,25,false⟩,⟨⟨1805160628,2415919104⟩,28,true⟩,⟨⟨676935892,905969664⟩,25,true⟩,⟨⟨440722,589824⟩,16,false⟩,⟨⟨14103028,18874368⟩,21,true⟩,⟨⟨209170,279936⟩,7,true⟩]⟩
private theorem v13 : l13.Valid menu := by decide +kernel
private def l14 : Leaf := ⟨2098,2304,26,32,13,[⟨⟨47617876,56623104⟩,21,false⟩,⟨⟨57205972,68024448⟩,7,false⟩,⟨⟨214280434,254803968⟩,20,false⟩,⟨⟨642841300,764411904⟩,20,true⟩,⟨⟨126981010,150994944⟩,24,true⟩]⟩
private theorem v14 : l14.Valid menu := by decide +kernel
private def l15 : Leaf := ⟨2098,2304,29,32,13,[⟨⟨206740,221184⟩,13,false⟩,⟨⟨1693609876,1811939328⟩,26,false⟩,⟨⟨476327764,509607936⟩,21,true⟩,⟨⟨4516293844,4831838208⟩,29,true⟩,⟨⟨846805204,905969664⟩,25,true⟩]⟩
private theorem v15 : l15.Valid menu := by decide +kernel
private def l16 : Leaf := ⟨2098,2304,30,32,13,[⟨⟨213652,221184⟩,13,false⟩,⟨⟨4667279572,4831838208⟩,29,false⟩,⟨⟨1246013236,1289945088⟩,16,true⟩,⟨⟨492252148,509607936⟩,21,true⟩,⟨⟨65707732,68024448⟩,7,true⟩,⟨⟨164083924,169869312⟩,21,true⟩]⟩
private theorem v16 : l16.Valid menu := by decide +kernel
private def l17 : Leaf := ⟨2098,2304,3,64,14,[⟨⟨865108,14155776⟩,19,false⟩,⟨⟨55366228,905969664⟩,25,false⟩,⟨⟨332197588,5435817984⟩,26,true⟩,⟨⟨295287508,4831838208⟩,29,true⟩]⟩
private theorem v17 : l17.Valid menu := by decide +kernel
private def l18 : Leaf := ⟨2098,2304,18,64,14,[⟨⟨803219572,2717908992⟩,25,false⟩,⟨⟨1427944276,4831838208⟩,29,true⟩,⟨⟨133870420,452984832⟩,24,true⟩,⟨⟨33462100,113246208⟩,22,false⟩,⟨⟨15881428,53747712⟩,13,true⟩]⟩
private theorem v18 : l18.Valid menu := by decide +kernel
private def l19 : Leaf := ⟨2098,2304,20,64,14,[⟨⟨385426,1179648⟩,17,false⟩,⟨⟨3083410,9437184⟩,20,true⟩,⟨⟨1734418,5308416⟩,16,false⟩,⟨⟨1776044818,5435817984⟩,26,true⟩,⟨⟨1578706516,4831838208⟩,29,true⟩]⟩
private theorem v19 : l19.Valid menu := by decide +kernel
private def l20 : Leaf := ⟨2098,2304,24,64,14,[⟨⟨172180,442368⟩,14,false⟩,⟨⟨58770964,150994944⟩,24,true⟩,⟨⟨70604884,181398528⟩,10,false⟩,⟨⟨940336660,2415919104⟩,28,true⟩,⟨⟨11767636,30233088⟩,9,false⟩,⟨⟨3173678164,8153726976⟩,25,true⟩,⟨⟨705262420,1811939328⟩,26,true⟩,⟨⟨12397204,31850496⟩,17,false⟩]⟩
private theorem v20 : l20.Valid menu := by decide +kernel
private def l21 : Leaf := ⟨2098,2304,35,64,14,[⟨⟨7942996,14155776⟩,19,false⟩,⟨⟨5957236,10616832⟩,17,false⟩,⟨⟨338900500,603979776⟩,26,false⟩,⟨⟨127087156,226492416⟩,23,false⟩,⟨⟨190630738,339738624⟩,22,false⟩,⟨⟨2573514964,4586471424⟩,21,true⟩]⟩
private theorem v21 : l21.Valid menu := by decide +kernel
private def l22 : Leaf := ⟨2098,2304,40,64,14,[⟨⟨282772,442368⟩,14,false⟩,⟨⟨115954516,181398528⟩,10,false⟩,⟨⟨1544316436,2415919104⟩,28,true⟩,⟨⟨48259252,75497472⟩,23,false⟩,⟨⟨6177184660,9663676416⟩,30,true⟩,⟨⟨3088596052,4831838208⟩,29,true⟩,⟨⟨159058,248832⟩,10,true⟩,⟨⟨144781012,226492416⟩,23,true⟩,⟨⟨20359828,31850496⟩,17,false⟩]⟩
private theorem v22 : l22.Valid menu := by decide +kernel
private def l23 : Leaf := ⟨2098,2304,51,64,14,[⟨⟨244937044,301989888⟩,25,false⟩,⟨⟨87187060,107495424⟩,14,false⟩,⟨⟨77499604,95551488⟩,17,true⟩,⟨⟨45925588,56623104⟩,21,false⟩,⟨⟨34444180,42467328⟩,19,false⟩,⟨⟨7654258,9437184⟩,20,true⟩]⟩
private theorem v23 : l23.Valid menu := by decide +kernel
private def l24 : Leaf := ⟨2098,2304,52,64,14,[⟨⟨975250,1179648⟩,17,false⟩,⟨⟨5991942196,7247757312⟩,28,true⟩,⟨⟨2246978548,2717908992⟩,25,true⟩,⟨⟨2527850836,3057647616⟩,22,true⟩]⟩
private theorem v24 : l24.Valid menu := by decide +kernel
private def l25 : Leaf := ⟨2098,2304,56,64,14,[⟨⟨393364,442368⟩,14,false⟩,⟨⟨134268436,150994944⟩,24,true⟩,⟨⟨161304148,181398528⟩,10,false⟩,⟨⟨2148296212,2415919104⟩,28,true⟩,⟨⟨201401362,226492416⟩,23,false⟩,⟨⟨2718918388,3057647616⟩,22,true⟩,⟨⟨221266,248832⟩,10,true⟩]⟩
private theorem v25 : l25.Valid menu := by decide +kernel
private def l26 : Leaf := ⟨2098,2304,7,128,15,[⟨⟨1749844,28311552⟩,20,false⟩,⟨⟨27996724,452984832⟩,24,false⟩,⟨⟨597263572,9663676416⟩,30,true⟩,⟨⟨874900,14155776⟩,19,true⟩,⟨⟨145810,2359296⟩,18,false⟩,⟨⟨4665844,75497472⟩,23,true⟩,⟨⟨69202,1119744⟩,9,true⟩]⟩
private theorem v26 : l26.Valid menu := by decide +kernel
private def l27 : Leaf := ⟨2098,2304,11,128,15,[⟨⟨2634580,28311552⟩,20,false⟩,⟨⟨56204146,603979776⟩,26,false⟩]⟩
private theorem v27 : l27.Valid menu := by decide +kernel
private def l28 : Leaf := ⟨2098,2304,27,128,15,[⟨⟨6173524,28311552⟩,20,false⟩,⟨⟨4630132,21233664⟩,18,false⟩,⟨⟨263403028,1207959552⟩,27,false⟩,⟨⟨183124,839808⟩,7,false⟩,⟨⟨888979348,4076863488⟩,24,true⟩,⟨⟨3555917524,16307453952⟩,26,true⟩,⟨⟨1777959028,8153726976⟩,25,true⟩]⟩
private theorem v28 : l28.Valid menu := by decide +kernel
private def l29 : Leaf := ⟨2098,2304,32,128,15,[⟨⟨227476,884736⟩,15,false⟩,⟨⟨65513332,254803968⟩,20,true⟩,⟨⟨147404116,573308928⟩,18,false⟩,⟨⟨4969277812,19327352832⟩,31,true⟩,⟨⟨232934932,905969664⟩,25,true⟩,⟨⟨931739860,3623878656⟩,27,true⟩]⟩
private theorem v29 : l29.Valid menu := by decide +kernel
private def l30 : Leaf := ⟨2098,2304,39,128,15,[⟨⟨275860,884736⟩,15,false⟩,⟨⟨94160404,301989888⟩,25,true⟩,⟨⟨2259853012,7247757312⟩,28,true⟩,⟨⟨23540212,75497472⟩,23,true⟩,⟨⟨349138,1119744⟩,9,true⟩]⟩
private theorem v30 : l30.Valid menu := by decide +kernel
private def l31 : Leaf := ⟨2098,2304,43,128,15,[⟨⟨9712468,28311552⟩,20,false⟩,⟨⟨310799188,905969664⟩,25,false⟩,⟨⟨4972787092,14495514624⟩,29,true⟩,⟨⟨233099380,679477248⟩,23,false⟩,⟨⟨87412276,254803968⟩,20,true⟩,⟨⟨2428084,7077888⟩,18,false⟩,⟨⟨1657572436,4831838208⟩,29,true⟩]⟩
private theorem v31 : l31.Valid menu := by decide +kernel
private def l32 : Leaf := ⟨2098,2304,50,128,15,[⟨⟨90090676,226492416⟩,23,false⟩,⟨⟨11261332,28311552⟩,20,true⟩,⟨⟨938386,2359296⟩,18,false⟩,⟨⟨4222738,10616832⟩,17,true⟩]⟩
private theorem v32 : l32.Valid menu := by decide +kernel
private def l33 : Leaf := ⟨2098,2304,66,128,15,[⟨⟨462484,884736⟩,15,false⟩,⟨⟨710378164,1358954496⟩,24,false⟩,⟨⟨1065567250,2038431744⟩,23,true⟩,⟨⟨631447444,1207959552⟩,27,true⟩,⟨⟨631448020,1207959552⟩,27,true⟩]⟩
private theorem v33 : l33.Valid menu := by decide +kernel
private def l34 : Leaf := ⟨2098,2304,71,128,15,[⟨⟨279604,497664⟩,11,false⟩,⟨⟨509003668,905969664⟩,25,false⟩,⟨⟨5429372788,9663676416⟩,30,true⟩,⟨⟨745588,1327104⟩,14,false⟩,⟨⟨1325458,2359296⟩,18,false⟩,⟨⟨42414580,75497472⟩,23,true⟩,⟨⟨629074,1119744⟩,9,true⟩]⟩
private theorem v34 : l34.Valid menu := by decide +kernel
private def l35 : Leaf := ⟨2098,2304,72,128,15,[⟨⟨503956,884736⟩,15,false⟩,⟨⟨206653780,362797056⟩,11,false⟩,⟨⟨2752275988,4831838208⟩,29,true⟩,⟨⟨5504579092,9663676416⟩,30,true⟩,⟨⟨96760180,169869312⟩,21,true⟩,⟨⟨36285076,63700992⟩,18,false⟩]⟩
private theorem v35 : l35.Valid menu := by decide +kernel
private def l36 : Leaf := ⟨2098,2304,91,128,15,[⟨⟨20329300,28311552⟩,20,false⟩,⟨⟨6939071092,9663676416⟩,30,false⟩,⟨⟨463126996,644972544⟩,15,false⟩,⟨⟨3469534804,4831838208⟩,29,true⟩,⟨⟨10164628,14155776⟩,19,false⟩,⟨⟨5204289844,7247757312⟩,28,true⟩]⟩
private theorem v36 : l36.Valid menu := by decide +kernel
private def l37 : Leaf := ⟨2098,2304,96,128,15,[⟨⟨669844,884736⟩,15,false⟩,⟨⟨3658239316,4831838208⟩,29,false⟩,⟨⟨14632955092,19327352832⟩,31,true⟩,⟨⟨2743679188,3623878656⟩,27,true⟩]⟩
private theorem v37 : l37.Valid menu := by decide +kernel
private def l38 : Leaf := ⟨2098,2304,98,128,15,[⟨⟨933445972,1207959552⟩,27,false⟩,⟨⟨9451141300,12230590464⟩,24,false⟩,⟨⟨17521876,22674816⟩,7,true⟩,⟨⟨116679124,150994944⟩,24,false⟩,⟨⟨2800299124,3623878656⟩,27,true⟩,⟨⟨3893716,5038848⟩,8,false⟩,⟨⟨466718932,603979776⟩,26,true⟩]⟩
private theorem v38 : l38.Valid menu := by decide +kernel
private def l39 : Leaf := ⟨2098,2304,107,128,15,[⟨⟨23868244,28311552⟩,20,false⟩]⟩
private theorem v39 : l39.Valid menu := by decide +kernel
private def l40 : Leaf := ⟨2098,2304,114,128,15,[⟨⟨794260,884736⟩,15,false⟩,⟨⟨9531154,10616832⟩,17,false⟩,⟨⟨2118034,2359296⟩,18,true⟩,⟨⟨203331412,226492416⟩,23,false⟩,⟨⟨96502996,107495424⟩,14,true⟩]⟩
private theorem v40 : l40.Valid menu := by decide +kernel
private def l41 : Leaf := ⟨2098,2304,0,256,16,[⟨⟨6292,1769472⟩,16,false⟩,⟨⟨8590996,2415919104⟩,28,false⟩,⟨⟨107506,30233088⟩,9,false⟩,⟨⟨68726260,19327352832⟩,31,true⟩,⟨⟨19329364,5435817984⟩,26,true⟩]⟩
private theorem v41 : l41.Valid menu := by decide +kernel
private def l42 : Leaf := ⟨2098,2304,2,256,16,[⟨⟨1285588,113246208⟩,22,false⟩,⟨⟨61688980,5435817984⟩,26,false⟩,⟨⟨32937940,2902376448⟩,14,true⟩,⟨⟨3427156,301989888⟩,25,true⟩,⟨⟨5150548,452984832⟩,24,false⟩,⟨⟨2444500,214990848⟩,15,true⟩]⟩
private theorem v42 : l42.Valid menu := by decide +kernel
private def l43 : Leaf := ⟨2098,2304,8,256,16,[⟨⟨61588,1769472⟩,16,false⟩,⟨⟨10511218,301989888⟩,25,false⟩,⟨⟨7103188,204073344⟩,7,false⟩,⟨⟨336363922,9663676416⟩,30,true⟩]⟩
private theorem v43 : l43.Valid menu := by decide +kernel
private def l44 : Leaf := ⟨2098,2304,19,256,16,[⟨⟨4404052,56623104⟩,21,false⟩,⟨⟨2786932,35831808⟩,14,false⟩,⟨⟨23488210,301989888⟩,25,false⟩,⟨⟨1503245458,19327352832⟩,31,true⟩,⟨⟨79272244,1019215872⟩,22,false⟩,⟨⟨17616052,226492416⟩,23,true⟩]⟩
private theorem v44 : l44.Valid menu := by decide +kernel
private def l45 : Leaf := ⟨2098,2304,34,256,16,[⟨⟨241300,1769472⟩,16,false⟩,⟨⟨5271259348,38654705664⟩,32,false⟩,⟨⟨1407256372,10319560704⟩,19,true⟩,⟨⟨185317588,1358954496⟩,24,true⟩,⟨⟨1374292,10077696⟩,9,false⟩,⟨⟨164729044,1207959552⟩,27,true⟩]⟩
private theorem v45 : l45.Valid menu := by decide +kernel
private def l46 : Leaf := ⟨2098,2304,64,256,16,[⟨⟨448660,1769472⟩,16,false⟩,⟨⟨45994708,181398528⟩,10,false⟩,⟨⟨6977567602,27518828544⟩,22,true⟩,⟨⟨689142484,2717908992⟩,25,true⟩,⟨⟨5513140756,21743271936⟩,28,true⟩,⟨⟨24227668,95551488⟩,17,true⟩]⟩
private theorem v46 : l46.Valid menu := by decide +kernel
private def l47 : Leaf := ⟨2098,2304,75,256,16,[⟨⟨16790356,56623104⟩,21,false⟩,⟨⟨12592756,42467328⟩,19,false⟩,⟨⟨716387860,2415919104⟩,28,false⟩,⟨⟨358196212,1207959552⟩,27,false⟩,⟨⟨268647220,905969664⟩,25,true⟩,⟨⟨4197556,14155776⟩,19,false⟩,⟨⟨2865531988,9663676416⟩,30,true⟩]⟩
private theorem v47 : l47.Valid menu := by decide +kernel
private def l48 : Leaf := ⟨2098,2304,103,256,16,[⟨⟨22983508,56623104⟩,21,false⟩,⟨⟨5883769396,14495514624⟩,29,false⟩,⟨⟨2482215220,6115295232⟩,23,true⟩,⟨⟨245157076,603979776⟩,26,true⟩,⟨⟨1915282,4718592⟩,19,false⟩]⟩
private theorem v48 : l48.Valid menu := by decide +kernel
private def l49 : Leaf := ⟨2098,2304,123,256,16,[⟨⟨27406900,56623104⟩,21,false⟩,⟨⟨2959945012,6115295232⟩,23,false⟩,⟨⟨14032331956,28991029248⟩,30,true⟩,⟨⟨584683156,1207959552⟩,27,false⟩,⟨⟨13319813332,27518828544⟩,22,true⟩,⟨⟨73085428,150994944⟩,24,false⟩]⟩
private theorem v49 : l49.Valid menu := by decide +kernel
private def l50 : Leaf := ⟨2098,2304,130,256,16,[⟨⟨904852,1769472⟩,16,false⟩,⟨⟨2412946,4718592⟩,19,true⟩,⟨⟨231642964,452984832⟩,24,false⟩,⟨⟨109939924,214990848⟩,15,true⟩]⟩
private theorem v50 : l50.Valid menu := by decide +kernel
private def l51 : Leaf := ⟨2098,2304,136,256,16,[⟨⟨5168197972,9663676416⟩,30,false⟩,⟨⟨5814222292,10871635968⟩,27,false⟩,⟨⟨459914068,859963392⟩,17,true⟩,⟨⟨517403476,967458816⟩,14,false⟩,⟨⟨1292049748,2415919104⟩,28,true⟩]⟩
private theorem v51 : l51.Valid menu := by decide +kernel
private def l52 : Leaf := ⟨2098,2304,162,256,16,[⟨⟨768709972,1207959552⟩,27,false⟩,⟨⟨384354964,603979776⟩,26,true⟩,⟨⟨9224520148,14495514624⟩,29,true⟩]⟩
private theorem v52 : l52.Valid menu := by decide +kernel
private def l53 : Leaf := ⟨2098,2304,187,256,16,[⟨⟨41562964,56623104⟩,21,false⟩,⟨⟨26301556,35831808⟩,14,false⟩,⟨⟨221669074,301989888⟩,25,false⟩,⟨⟨14186820754,19327352832⟩,31,true⟩]⟩
private theorem v53 : l53.Valid menu := by decide +kernel
private def l54 : Leaf := ⟨2098,2304,192,256,16,[⟨⟨42668884,56623104⟩,21,false⟩,⟨⟨1024051924,1358954496⟩,24,false⟩,⟨⟨2730805138,3623878656⟩,27,true⟩]⟩
private theorem v54 : l54.Valid menu := by decide +kernel
private def l55 : Leaf := ⟨2098,2304,203,256,16,[⟨⟨45101908,56623104⟩,21,false⟩]⟩
private theorem v55 : l55.Valid menu := by decide +kernel
private def l56 : Leaf := ⟨2098,2304,231,256,16,[⟨⟨51295060,56623104⟩,21,false⟩,⟨⟨820720180,905969664⟩,25,false⟩,⟨⟨14772961396,16307453952⟩,26,false⟩,⟨⟨13131521236,14495514624⟩,29,true⟩,⟨⟨547146964,603979776⟩,26,true⟩,⟨⟨4274578,4718592⟩,19,false⟩]⟩
private theorem v56 : l56.Valid menu := by decide +kernel
private def l57 : Leaf := ⟨2098,2304,251,256,16,[⟨⟨55718740,56623104⟩,21,false⟩,⟨⟨3565998676,3623878656⟩,27,false⟩,⟨⟨668624788,679477248⟩,23,true⟩]⟩
private theorem v57 : l57.Valid menu := by decide +kernel
private def l58 : Leaf := ⟨2098,2304,59,512,17,[⟨⟨13251412,113246208⟩,22,false⟩,⟨⟨35337106,301989888⟩,25,false⟩,⟨⟨212022676,1811939328⟩,26,true⟩,⟨⟨3312820,28311552⟩,20,false⟩,⟨⟨715569364,6115295232⟩,23,true⟩]⟩
private theorem v58 : l58.Valid menu := by decide +kernel
private def l59 : Leaf := ⟨2098,2304,83,512,17,[⟨⟨579988,3538944⟩,17,false⟩,⟨⟨3563453908,21743271936⟩,28,false⟩,⟨⟨281874772,1719926784⟩,18,true⟩,⟨⟨49492468,301989888⟩,25,false⟩,⟨⟨206452,1259712⟩,6,true⟩]⟩
private theorem v59 : l59.Valid menu := by decide +kernel
private def l60 : Leaf := ⟨2098,2304,128,512,17,[⟨⟨28513108,113246208⟩,22,false⟩,⟨⟨4866234580,19327352832⟩,31,false⟩,⟨⟨608279410,2415919104⟩,28,true⟩,⟨⟨14256532,56623104⟩,21,false⟩,⟨⟨64154386,254803968⟩,20,false⟩]⟩
private theorem v60 : l60.Valid menu := by decide +kernel
private def l61 : Leaf := ⟨2098,2304,147,512,17,[⟨⟨1022356,3538944⟩,17,false⟩,⟨⟨1395855892,4831838208⟩,29,false⟩,⟨⟨7066520434,24461180928⟩,25,true⟩,⟨⟨22333698100,77309411328⟩,33,true⟩]⟩
private theorem v61 : l61.Valid menu := by decide +kernel
private def l62 : Leaf := ⟨2098,2304,211,512,17,[⟨⟨46871380,113246208⟩,22,false⟩,⟨⟨999922546,2415919104⟩,28,false⟩,⟨⟨421842322,1019215872⟩,22,false⟩,⟨⟨999922420,2415919104⟩,28,true⟩]⟩
private theorem v62 : l62.Valid menu := by decide +kernel
private def l63 : Leaf := ⟨2098,2304,315,512,17,[⟨⟨69874516,113246208⟩,22,false⟩,⟨⟨17887872340,28991029248⟩,30,false⟩,⟨⟨1490655988,2415919104⟩,28,true⟩,⟨⟨17468596,28311552⟩,20,false⟩,⟨⟨3773216980,6115295232⟩,23,true⟩]⟩
private theorem v63 : l63.Valid menu := by decide +kernel
private def l64 : Leaf := ⟨2098,2304,339,512,17,[⟨⟨2349460,3538944⟩,17,false⟩,⟨⟨25060852,37748736⟩,22,true⟩,⟨⟨300731284,452984832⟩,24,false⟩,⟨⟨541927540,816293376⟩,9,false⟩,⟨⟨16239489364,24461180928⟩,25,true⟩]⟩
private theorem v64 : l64.Valid menu := by decide +kernel
private def l65 : Leaf := ⟨2098,2304,384,512,17,[⟨⟨2660500,3538944⟩,17,false⟩,⟨⟨272742868,362797056⟩,11,false⟩,⟨⟨10897409908,14495514624⟩,29,true⟩,⟨⟨143667028,191102976⟩,18,true⟩]⟩
private theorem v65 : l65.Valid menu := by decide +kernel
private def l66 : Leaf := ⟨2098,2304,403,512,17,[⟨⟨134008372,169869312⟩,21,false⟩,⟨⟨15247174708,19327352832⟩,31,false⟩,⟨⟨36634538548,46438023168⟩,18,true⟩,⟨⟨1608100372,2038431744⟩,23,false⟩]⟩
private theorem v66 : l66.Valid menu := by decide +kernel
private def l67 : Leaf := ⟨2098,2304,467,512,17,[⟨⟨103494484,113246208⟩,22,false⟩,⟨⟨8383054132,9172942848⟩,22,false⟩,⟨⟨35326121140,38654705664⟩,32,true⟩]⟩
private theorem v67 : l67.Valid menu := by decide +kernel

private def ls : List Leaf := [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l12,l13,l14,l15,l16,l17,l18,l19,l20,l21,l22,l23,l24,l25,l26,l27,l28,l29,l30,l31,l32,l33,l34,l35,l36,l37,l38,l39,l40,l41,l42,l43,l44,l45,l46,l47,l48,l49,l50,l51,l52,l53,l54,l55,l56,l57,l58,l59,l60,l61,l62,l63,l64,l65,l66,l67]

private theorem valid : ∀ l ∈ ls, l.Valid menu ∧ l.base = 2098 ∧ l.step = 2304 := by
  intro l mem
  simp only [ls, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [⟨v0,rfl,rfl⟩,⟨v1,rfl,rfl⟩,⟨v2,rfl,rfl⟩,⟨v3,rfl,rfl⟩,⟨v4,rfl,rfl⟩,⟨v5,rfl,rfl⟩,⟨v6,rfl,rfl⟩,⟨v7,rfl,rfl⟩,⟨v8,rfl,rfl⟩,⟨v9,rfl,rfl⟩,⟨v10,rfl,rfl⟩,⟨v11,rfl,rfl⟩,⟨v12,rfl,rfl⟩,⟨v13,rfl,rfl⟩,⟨v14,rfl,rfl⟩,⟨v15,rfl,rfl⟩,⟨v16,rfl,rfl⟩,⟨v17,rfl,rfl⟩,⟨v18,rfl,rfl⟩,⟨v19,rfl,rfl⟩,⟨v20,rfl,rfl⟩,⟨v21,rfl,rfl⟩,⟨v22,rfl,rfl⟩,⟨v23,rfl,rfl⟩,⟨v24,rfl,rfl⟩,⟨v25,rfl,rfl⟩,⟨v26,rfl,rfl⟩,⟨v27,rfl,rfl⟩,⟨v28,rfl,rfl⟩,⟨v29,rfl,rfl⟩,⟨v30,rfl,rfl⟩,⟨v31,rfl,rfl⟩,⟨v32,rfl,rfl⟩,⟨v33,rfl,rfl⟩,⟨v34,rfl,rfl⟩,⟨v35,rfl,rfl⟩,⟨v36,rfl,rfl⟩,⟨v37,rfl,rfl⟩,⟨v38,rfl,rfl⟩,⟨v39,rfl,rfl⟩,⟨v40,rfl,rfl⟩,⟨v41,rfl,rfl⟩,⟨v42,rfl,rfl⟩,⟨v43,rfl,rfl⟩,⟨v44,rfl,rfl⟩,⟨v45,rfl,rfl⟩,⟨v46,rfl,rfl⟩,⟨v47,rfl,rfl⟩,⟨v48,rfl,rfl⟩,⟨v49,rfl,rfl⟩,⟨v50,rfl,rfl⟩,⟨v51,rfl,rfl⟩,⟨v52,rfl,rfl⟩,⟨v53,rfl,rfl⟩,⟨v54,rfl,rfl⟩,⟨v55,rfl,rfl⟩,⟨v56,rfl,rfl⟩,⟨v57,rfl,rfl⟩,⟨v58,rfl,rfl⟩,⟨v59,rfl,rfl⟩,⟨v60,rfl,rfl⟩,⟨v61,rfl,rfl⟩,⟨v62,rfl,rfl⟩,⟨v63,rfl,rfl⟩,⟨v64,rfl,rfl⟩,⟨v65,rfl,rfl⟩,⟨v66,rfl,rfl⟩,⟨v67,rfl,rfl⟩]

private def hit (r : ℕ) (l : Leaf) : Bool :=
  decide (512 % l.period = 0) && decide (r % l.period = l.seed)

private theorem all : (List.range 512).all (fun r => ls.any (hit r)) = true := by decide +kernel

/-- Every caller `2098+2304*t` is paid by a buyer of the menu. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (buy : Buy P menu (2098+2304*t)) : P (2098+2304*t) ↔ P (9*(2098+2304*t)-1) := by
  have row : (ls.any (hit (t % 512))) = true :=
    List.all_eq_true.mp all _ (List.mem_range.mpr (Nat.mod_lt t (by decide : 0 < 512)))
  obtain ⟨l, mem, h⟩ := List.any_eq_true.mp row
  unfold hit at h
  obtain ⟨d, e⟩ := Bool.and_eq_true_iff.mp h
  have dv : l.period ∣ 512 := Nat.dvd_of_mod_eq_zero (of_decide_eq_true d)
  have e' : t % 512 % l.period = l.seed := of_decide_eq_true e
  rw [Nat.mod_mod_of_dvd _ dv] at e'
  have shape : t = l.seed+l.period*(t/l.period) := by
    rw [← e']
    exact (Nat.mod_add_div t l.period).symm
  obtain ⟨ok, b, s⟩ := valid l mem
  have paid := Leaf.pays inv ok (t/l.period) (by rw [← shape, b, s]; exact buy)
  rwa [← shape, b, s] at paid

#print axioms pay
end CollatzConjecture.Row314ThreeClassBooks.I2


/-!
Leaf book: row 314, class `946+4608*t`, is paid for every `t` with `t % 8192 ≠ 7585` by a buyer of the menu below.
38 dyadic classes of `t` (largest modulus 8192) cover all these `t`; helper classes: 224h3, 224h4, 224h5, 224h7, E, J2, J3.
-/
namespace CollatzConjecture.Row314ThreeClassBooks.I3
open TriplingNineStackedThree
open MenuGateCertificates
open ThreeHeightSixGateCertificates (Gate Form)

set_option maxRecDepth 80000
set_option maxHeartbeats 12000000

/-- The helper classes bought. -/
def menu : List Cls := [⟨576,244,576,245⟩,⟨1152,1108,1152,1109⟩,⟨2304,1684,2304,1685⟩,⟨4608,532,1024,20⟩,⟨576,82,576,83⟩,⟨2304,1522,2304,1523⟩,⟨4608,370,4608,371⟩]

private def l0 : Leaf := ⟨946,4608,2,8,12,[⟨⟨975700,3538944⟩,17,false⟩,⟨⟨31222324,113246208⟩,22,false⟩,⟨⟨316126036,1146617856⟩,19,true⟩]⟩
private theorem v0 : l0.Valid menu := by decide +kernel
private def l1 : Leaf := ⟨946,4608,6,8,12,[⟨⟨16084,20736⟩,8,false⟩,⟨⟨7319764,9437184⟩,20,false⟩,⟨⟨3088018,3981312⟩,14,false⟩,⟨⟨1054043506,1358954496⟩,24,true⟩,⟨⟨386002,497664⟩,11,true⟩,⟨⟨41688532,53747712⟩,13,false⟩,⟨⟨29279188,37748736⟩,22,true⟩]⟩
private theorem v1 : l1.Valid menu := by decide +kernel
private def l2 : Leaf := ⟨946,4608,3,16,13,[⟨⟨8308,41472⟩,9,false⟩,⟨⟨12113236,60466176⟩,10,false⟩,⟨⟨51045076,254803968⟩,20,true⟩,⟨⟨408361618,2038431744⟩,23,true⟩,⟨⟨725976244,3623878656⟩,27,true⟩]⟩
private theorem v2 : l2.Valid menu := by decide +kernel
private def l3 : Leaf := ⟨946,4608,13,16,13,[⟨⟨34228,41472⟩,9,false⟩,⟨⟨15577300,18874368⟩,21,false⟩,⟨⟨39430036,47775744⟩,16,false⟩,⟨⟨373855060,452984832⟩,24,true⟩,⟨⟨44358868,53747712⟩,13,false⟩,⟨⟨1682351092,2038431744⟩,23,true⟩,⟨⟨35048980,42467328⟩,19,true⟩,⟨⟨140196052,169869312⟩,21,true⟩]⟩
private theorem v3 : l3.Valid menu := by decide +kernel
private def l4 : Leaf := ⟨946,4608,0,32,14,[⟨⟨532,82944⟩,10,false⟩,⟨⟨7570,1179648⟩,17,true⟩]⟩
private theorem v4 : l4.Valid menu := by decide +kernel
private def l5 : Leaf := ⟨946,4608,4,32,14,[⟨⟨317485396,2415919104⟩,28,false⟩,⟨⟨23838292,181398528⟩,10,true⟩,⟨⟨119057266,905969664⟩,25,true⟩,⟨⟨59528692,452984832⟩,24,false⟩,⟨⟨79371604,603979776⟩,26,true⟩]⟩
private theorem v5 : l5.Valid menu := by decide +kernel
private def l6 : Leaf := ⟨946,4608,5,32,14,[⟨⟨287956,1769472⟩,16,false⟩,⟨⟨393163444,2415919104⟩,28,false⟩,⟨⟨49145428,301989888⟩,25,true⟩,⟨⟨73712980,452984832⟩,24,false⟩,⟨⟨98283988,603979776⟩,26,true⟩]⟩
private theorem v6 : l6.Valid menu := by decide +kernel
private def l7 : Leaf := ⟨946,4608,7,32,14,[⟨⟨18676,82944⟩,10,false⟩,⟨⟨38248948,169869312⟩,21,false⟩,⟨⟨64545076,286654464⟩,17,false⟩,⟨⟨815977234,3623878656⟩,27,true⟩,⟨⟨796852,3538944⟩,17,true⟩]⟩
private theorem v7 : l7.Valid menu := by decide +kernel
private def l8 : Leaf := ⟨946,4608,8,32,14,[⟨⟨3629908,14155776⟩,19,false⟩,⟨⟨116156980,452984832⟩,24,false⟩,⟨⟨1176089428,4586471424⟩,21,true⟩,⟨⟨2722420,10616832⟩,17,false⟩,⟨⟨5814388,22674816⟩,7,true⟩,⟨⟨2297044,8957952⟩,12,true⟩]⟩
private theorem v8 : l8.Valid menu := by decide +kernel
private def l9 : Leaf := ⟨946,4608,9,32,14,[⟨⟨23860,82944⟩,10,false⟩,⟨⟨21717874,75497472⟩,23,true⟩,⟨⟨521229844,1811939328⟩,26,true⟩,⟨⟨73297972,254803968⟩,20,true⟩,⟨⟨130307572,452984832⟩,24,false⟩,⟨⟨173743444,603979776⟩,26,true⟩]⟩
private theorem v9 : l9.Valid menu := by decide +kernel
private def l10 : Leaf := ⟨946,4608,11,32,14,[⟨⟨29044,82944⟩,10,false⟩,⟨⟨42346324,120932352⟩,11,false⟩,⟨⟨178447060,509607936⟩,21,true⟩,⟨⟨1427577490,4076863488⟩,24,true⟩,⟨⟨845971858,2415919104⟩,28,true⟩]⟩
private theorem v10 : l10.Valid menu := by decide +kernel
private def l11 : Leaf := ⟨946,4608,15,32,14,[⟨⟨6726484,14155776⟩,19,false⟩,⟨⟨286991956,603979776⟩,26,false⟩,⟨⟨3443903668,7247757312⟩,28,true⟩,⟨⟨560530,1179648⟩,17,true⟩]⟩
private theorem v11 : l11.Valid menu := by decide +kernel
private def l12 : Leaf := ⟨946,4608,16,32,14,[⟨⟨7168852,14155776⟩,19,false⟩,⟨⟨1223484562,2415919104⟩,28,false⟩,⟨⟨3096945298,6115295232⟩,23,false⟩,⟨⟨258078772,509607936⟩,21,true⟩,⟨⟨1376421940,2717908992⟩,25,true⟩]⟩
private theorem v12 : l12.Valid menu := by decide +kernel
private def l13 : Leaf := ⟨946,4608,20,32,14,[⟨⟨52372,82944⟩,10,false⟩,⟨⟨35752276,56623104⟩,21,false⟩,⟨⟨3050860852,4831838208⟩,29,false⟩,⟨⟨762715252,1207959552⟩,27,true⟩,⟨⟨53628436,84934656⟩,20,true⟩,⟨⟨214513876,339738624⟩,22,true⟩]⟩
private theorem v13 : l13.Valid menu := by decide +kernel
private def l14 : Leaf := ⟨946,4608,21,32,14,[⟨⟨54964,82944⟩,10,false⟩,⟨⟨180309844,272097792⟩,9,false⟩,⟨⟨300177460,452984832⟩,24,true⟩]⟩
private theorem v14 : l14.Valid menu := by decide +kernel
private def l15 : Leaf := ⟨946,4608,23,32,14,[⟨⟨60148,82944⟩,10,false⟩,⟨⟨27373780,37748736⟩,22,false⟩,⟨⟨246364372,339738624⟩,22,true⟩]⟩
private theorem v15 : l15.Valid menu := by decide +kernel
private def l16 : Leaf := ⟨946,4608,24,32,14,[⟨⟨11764,15552⟩,6,false⟩]⟩
private theorem v16 : l16.Valid menu := by decide +kernel
private def l17 : Leaf := ⟨946,4608,27,32,14,[⟨⟨70516,82944⟩,10,false⟩,⟨⟨32092372,37748736⟩,22,false⟩,⟨⟨1155326068,1358954496⟩,24,true⟩,⟨⟨38554354,45349632⟩,8,false⟩,⟨⟨1540434772,1811939328⟩,26,true⟩,⟨⟨288831700,339738624⟩,22,true⟩]⟩
private theorem v17 : l17.Valid menu := by decide +kernel
private def l18 : Leaf := ⟨946,4608,28,32,14,[⟨⟨73108,82944⟩,10,false⟩,⟨⟨1064714932,1207959552⟩,27,false⟩,⟨⟨71061076,80621568⟩,12,false⟩,⟨⟨3031939252,3439853568⟩,19,true⟩,⟨⟨149725396,169869312⟩,21,true⟩]⟩
private theorem v18 : l18.Valid menu := by decide +kernel
private def l19 : Leaf := ⟨946,4608,31,32,14,[⟨⟨80884,82944⟩,10,false⟩,⟨⟨588980692,603979776⟩,26,false⟩,⟨⟨331301746,339738624⟩,22,true⟩,⟨⟨3451060,3538944⟩,17,true⟩]⟩
private theorem v19 : l19.Valid menu := by decide +kernel
private def l20 : Leaf := ⟨946,4608,12,64,15,[⟨⟨31636,165888⟩,11,false⟩,⟨⟨449938,2359296⟩,18,true⟩,⟨⟨345568114,1811939328⟩,26,true⟩,⟨⟨3599668,18874368⟩,21,true⟩]⟩
private theorem v20 : l20.Valid menu := by decide +kernel
private def l21 : Leaf := ⟨946,4608,17,64,15,[⟨⟨44596,165888⟩,11,false⟩,⟨⟨43347412,161243136⟩,13,false⟩,⟨⟨5195822644,19327352832⟩,31,true⟩]⟩
private theorem v21 : l21.Valid menu := by decide +kernel
private def l22 : Leaf := ⟨946,4608,25,64,15,[⟨⟨65332,165888⟩,11,false⟩,⟨⟨29733076,75497472⟩,23,false⟩,⟨⟨1070391412,2717908992⟩,25,true⟩,⟨⟨6422349268,16307453952⟩,26,true⟩,⟨⟨59466196,150994944⟩,24,true⟩]⟩
private theorem v22 : l22.Valid menu := by decide +kernel
private def l23 : Leaf := ⟨946,4608,44,64,15,[⟨⟨1222228,1769472⟩,16,false⟩,⟨⟨2112008788,3057647616⟩,22,false⟩,⟨⟨208593460,301989888⟩,25,true⟩]⟩
private theorem v23 : l23.Valid menu := by decide +kernel
private def l24 : Leaf := ⟨946,4608,57,64,15,[⟨⟨134976340,150994944⟩,24,false⟩,⟨⟨1822180564,2038431744⟩,23,false⟩,⟨⟨3163348,3538944⟩,17,false⟩]⟩
private theorem v24 : l24.Valid menu := by decide +kernel
private def l25 : Leaf := ⟨946,4608,1,128,16,[⟨⟨90992980,9663676416⟩,30,false⟩,⟨⟨6832180,725594112⟩,12,true⟩,⟨⟨34122610,3623878656⟩,27,true⟩,⟨⟨9597268,1019215872⟩,22,true⟩]⟩
private theorem v25 : l25.Valid menu := by decide +kernel
private def l26 : Leaf := ⟨946,4608,49,128,16,[⟨⟨127540,331776⟩,12,false⟩,⟨⟨29022292,75497472⟩,23,false⟩,⟨⟨1567203796,4076863488⟩,24,true⟩,⟨⟨116089300,301989888⟩,25,true⟩]⟩
private theorem v26 : l26.Valid menu := by decide +kernel
private def l27 : Leaf := ⟨946,4608,97,128,16,[⟨⟨251956,331776⟩,12,false⟩,⟨⟨244901332,322486272⟩,14,false⟩,⟨⟨29355013684,38654705664⟩,32,true⟩]⟩
private theorem v27 : l27.Valid menu := by decide +kernel
private def l28 : Leaf := ⟨946,4608,113,128,16,[⟨⟨100158292,113246208⟩,22,false⟩,⟨⟨4807596340,5435817984⟩,26,false⟩,⟨⟨450712180,509607936⟩,21,true⟩]⟩
private theorem v28 : l28.Valid menu := by decide +kernel
private def l29 : Leaf := ⟨946,4608,33,256,17,[⟨⟨86068,663552⟩,13,false⟩,⟨⟨83658196,644972544⟩,15,false⟩,⟨⟨3569416372,27518828544⟩,22,true⟩,⟨⟨6345629236,48922361856⟩,26,true⟩,⟨⟨264401236,2038431744⟩,23,true⟩]⟩
private theorem v29 : l29.Valid menu := by decide +kernel
private def l30 : Leaf := ⟨946,4608,193,256,17,[⟨⟨500788,663552⟩,13,false⟩,⟨⟨486766036,644972544⟩,15,false⟩,⟨⟨58346042932,77309411328⟩,33,true⟩]⟩
private theorem v30 : l30.Valid menu := by decide +kernel
private def l31 : Leaf := ⟨946,4608,65,512,18,[⟨⟨169012,1327104⟩,14,false⟩,⟨⟨923031028,7247757312⟩,28,false⟩,⟨⟨1230708052,9663676416⟩,30,true⟩]⟩
private theorem v31 : l31.Valid menu := by decide +kernel
private def l32 : Leaf := ⟨946,4608,161,512,18,[⟨⟨95083732,301989888⟩,25,false⟩,⟨⟨4564016020,14495514624⟩,29,false⟩,⟨⟨3042677332,9663676416⟩,30,true⟩]⟩
private theorem v32 : l32.Valid menu := by decide +kernel
private def l33 : Leaf := ⟨946,4608,321,512,18,[⟨⟨832564,1327104⟩,14,false⟩,⟨⟨92074929364,146767085568⟩,26,false⟩,⟨⟨18187640308,28991029248⟩,30,true⟩,⟨⟨2557636948,4076863488⟩,24,true⟩]⟩
private theorem v33 : l33.Valid menu := by decide +kernel
private def l34 : Leaf := ⟨946,4608,929,1024,19,[⟨⟨2408500,2654208⟩,15,false⟩,⟨⟨8769081106,9663676416⟩,30,true⟩,⟨⟨18728496532,20639121408⟩,20,true⟩,⟨⟨7398912340,8153726976⟩,25,true⟩]⟩
private theorem v34 : l34.Valid menu := by decide +kernel
private def l35 : Leaf := ⟨946,4608,417,2048,20,[⟨⟨246078676,1207959552⟩,27,false⟩,⟨⟨11811773332,57982058496⟩,31,false⟩,⟨⟨7874515540,38654705664⟩,32,true⟩]⟩
private theorem v35 : l35.Valid menu := by decide +kernel
private def l36 : Leaf := ⟨946,4608,1441,4096,21,[⟨⟨850058452,2415919104⟩,28,false⟩,⟨⟨1434473524,4076863488⟩,24,false⟩,⟨⟨2550175156,7247757312⟩,28,true⟩]⟩
private theorem v36 : l36.Valid menu := by decide +kernel
private def l37 : Leaf := ⟨946,4608,3489,8192,22,[⟨⟨9044020,21233664⟩,18,false⟩,⟨⟨8790787540,20639121408⟩,20,false⟩,⟨⟨18522153172,43486543872⟩,29,true⟩]⟩
private theorem v37 : l37.Valid menu := by decide +kernel

private def ls : List Leaf := [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l12,l13,l14,l15,l16,l17,l18,l19,l20,l21,l22,l23,l24,l25,l26,l27,l28,l29,l30,l31,l32,l33,l34,l35,l36,l37]

private theorem valid : ∀ l ∈ ls, l.Valid menu ∧ l.base = 946 ∧ l.step = 4608 := by
  intro l mem
  simp only [ls, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [⟨v0,rfl,rfl⟩,⟨v1,rfl,rfl⟩,⟨v2,rfl,rfl⟩,⟨v3,rfl,rfl⟩,⟨v4,rfl,rfl⟩,⟨v5,rfl,rfl⟩,⟨v6,rfl,rfl⟩,⟨v7,rfl,rfl⟩,⟨v8,rfl,rfl⟩,⟨v9,rfl,rfl⟩,⟨v10,rfl,rfl⟩,⟨v11,rfl,rfl⟩,⟨v12,rfl,rfl⟩,⟨v13,rfl,rfl⟩,⟨v14,rfl,rfl⟩,⟨v15,rfl,rfl⟩,⟨v16,rfl,rfl⟩,⟨v17,rfl,rfl⟩,⟨v18,rfl,rfl⟩,⟨v19,rfl,rfl⟩,⟨v20,rfl,rfl⟩,⟨v21,rfl,rfl⟩,⟨v22,rfl,rfl⟩,⟨v23,rfl,rfl⟩,⟨v24,rfl,rfl⟩,⟨v25,rfl,rfl⟩,⟨v26,rfl,rfl⟩,⟨v27,rfl,rfl⟩,⟨v28,rfl,rfl⟩,⟨v29,rfl,rfl⟩,⟨v30,rfl,rfl⟩,⟨v31,rfl,rfl⟩,⟨v32,rfl,rfl⟩,⟨v33,rfl,rfl⟩,⟨v34,rfl,rfl⟩,⟨v35,rfl,rfl⟩,⟨v36,rfl,rfl⟩,⟨v37,rfl,rfl⟩]

private def hit (r : ℕ) (l : Leaf) : Bool :=
  decide (8192 % l.period = 0) && decide (r % l.period = l.seed)

private theorem all : (List.range 8192).all (fun r => decide (r % 8192 = 7585) || ls.any (hit r)) = true := by decide +kernel

/-- Every caller `946+4608*t` with `t % 8192 ≠ 7585` is paid by a buyer of the menu. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (off : t % 8192 ≠ 7585)
    (buy : Buy P menu (946+4608*t)) : P (946+4608*t) ↔ P (9*(946+4608*t)-1) := by
  have row : (decide (t % 8192 % 8192 = 7585) || ls.any (hit (t % 8192))) = true :=
    List.all_eq_true.mp all _ (List.mem_range.mpr (Nat.mod_lt t (by decide : 0 < 8192)))
  have out : decide (t % 8192 % 8192 = 7585) = false := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 8192 ∣ 8192)]
    exact decide_eq_false off
  rw [out, Bool.false_or] at row
  obtain ⟨l, mem, h⟩ := List.any_eq_true.mp row
  unfold hit at h
  obtain ⟨d, e⟩ := Bool.and_eq_true_iff.mp h
  have dv : l.period ∣ 8192 := Nat.dvd_of_mod_eq_zero (of_decide_eq_true d)
  have e' : t % 8192 % l.period = l.seed := of_decide_eq_true e
  rw [Nat.mod_mod_of_dvd _ dv] at e'
  have shape : t = l.seed+l.period*(t/l.period) := by
    rw [← e']
    exact (Nat.mod_add_div t l.period).symm
  obtain ⟨ok, b, s⟩ := valid l mem
  have paid := Leaf.pays inv ok (t/l.period) (by rw [← shape, b, s]; exact buy)
  rwa [← shape, b, s] at paid

#print axioms pay
end CollatzConjecture.Row314ThreeClassBooks.I3


/-!
Leaf book: row 314, class `2674+9216*t`, is paid for every `t` by a buyer of the menu below.
28 dyadic classes of `t` (largest modulus 128) cover all these `t`; helper classes: 224h3, 224h4, 224h5, 224h7, E, J2, J3.
-/
namespace CollatzConjecture.Row314ThreeClassBooks.J4
open TriplingNineStackedThree
open MenuGateCertificates
open ThreeHeightSixGateCertificates (Gate Form)

set_option maxRecDepth 80000
set_option maxHeartbeats 12000000

/-- The helper classes bought. -/
def menu : List Cls := [⟨576,244,576,245⟩,⟨1152,1108,1152,1109⟩,⟨2304,1684,2304,1685⟩,⟨4608,532,1024,20⟩,⟨576,82,576,83⟩,⟨2304,1522,2304,1523⟩,⟨4608,370,4608,371⟩]

private def l0 : Leaf := ⟨2674,9216,2,8,13,[⟨⟨2026324,7077888⟩,18,false⟩,⟨⟨129684052,452984832⟩,24,false⟩,⟨⟨10806994,37748736⟩,22,false⟩,⟨⟨86455954,301989888⟩,25,true⟩,⟨⟨168850,589824⟩,16,false⟩,⟨⟨1350802,4718592⟩,19,true⟩]⟩
private theorem v0 : l0.Valid menu := by decide +kernel
private def l1 : Leaf := ⟨2674,9216,6,8,13,[⟨⟨5565268,7077888⟩,18,false⟩,⟨⟨356176468,452984832⟩,24,false⟩,⟨⟨29681362,37748736⟩,22,false⟩,⟨⟨237450898,301989888⟩,25,true⟩,⟨⟨6260788,7962624⟩,15,false⟩,⟨⟨118723060,150994944⟩,24,false⟩]⟩
private theorem v1 : l1.Valid menu := by decide +kernel
private def l2 : Leaf := ⟨2674,9216,7,8,13,[⟨⟨6450004,7077888⟩,18,false⟩,⟨⟨412799572,452984832⟩,24,false⟩,⟨⟨34399954,37748736⟩,22,false⟩,⟨⟨275199634,301989888⟩,25,true⟩,⟨⟨537490,589824⟩,16,false⟩,⟨⟨4299922,4718592⟩,19,true⟩]⟩
private theorem v2 : l2.Valid menu := by decide +kernel
private def l3 : Leaf := ⟨2674,9216,1,16,14,[⟨⟨1522036,18874368⟩,21,false⟩,⟨⟨246569842,3057647616⟩,22,false⟩,⟨⟨146115442,1811939328⟩,26,true⟩,⟨⟨277391476,3439853568⟩,19,true⟩,⟨⟨36528274,452984832⟩,24,true⟩,⟨⟨219169684,2717908992⟩,25,true⟩,⟨⟨78015124,967458816⟩,14,true⟩,⟨⟨61641586,764411904⟩,20,true⟩]⟩
private theorem v3 : l3.Valid menu := by decide +kernel
private def l4 : Leaf := ⟨2674,9216,5,16,14,[⟨⟨24962932,75497472⟩,23,false⟩,⟨⟨189562258,573308928⟩,18,false⟩,⟨⟨13328596,40310784⟩,11,true⟩,⟨⟨37443700,113246208⟩,22,false⟩,⟨⟨3949138,11943936⟩,14,false⟩,⟨⟨798798484,2415919104⟩,28,true⟩,⟨⟨555346,1679616⟩,8,false⟩,⟨⟨49924756,150994944⟩,24,true⟩]⟩
private theorem v4 : l4.Valid menu := by decide +kernel
private def l5 : Leaf := ⟨2674,9216,9,16,14,[⟨⟨43837012,75497472⟩,23,false⟩,⟨⟨4734397972,8153726976⟩,25,false⟩,⟨⟨1052088436,1811939328⟩,26,true⟩,⟨⟨684946,1179648⟩,17,false⟩,⟨⟨24658066,42467328⟩,19,true⟩,⟨⟨43836562,75497472⟩,23,false⟩,⟨⟨147948436,254803968⟩,20,true⟩]⟩
private theorem v5 : l5.Valid menu := by decide +kernel
private def l6 : Leaf := ⟨2674,9216,3,32,15,[⟨⟨2911060,28311552⟩,20,false⟩,⟨⟨93153844,905969664⟩,25,false⟩,⟨⟨993640564,9663676416⟩,30,false⟩,⟨⟨372615220,3623878656⟩,27,true⟩,⟨⟨242578,2359296⟩,18,false⟩,⟨⟨1940626,18874368⟩,21,true⟩]⟩
private theorem v6 : l6.Valid menu := by decide +kernel
private def l7 : Leaf := ⟨2674,9216,8,32,15,[⟨⟨156483892,603979776⟩,26,true⟩,⟨⟨3755632114,14495514624⟩,29,false⟩,⟨⟨9283636,35831808⟩,14,true⟩,⟨⟨8251444,31850496⟩,17,false⟩,⟨⟨156471796,603979776⟩,26,false⟩]⟩
private theorem v7 : l7.Valid menu := by decide +kernel
private def l8 : Leaf := ⟨2674,9216,11,32,15,[⟨⟨426197332,1207959552⟩,27,false⟩,⟨⟨213098644,603979776⟩,26,true⟩,⟨⟨59933908,169869312⟩,21,false⟩,⟨⟨832402,2359296⟩,18,false⟩,⟨⟨6659218,18874368⟩,21,true⟩]⟩
private theorem v8 : l8.Valid menu := by decide +kernel
private def l9 : Leaf := ⟨2674,9216,13,32,15,[⟨⟨501694804,1207959552⟩,27,false⟩,⟨⟨250847380,603979776⟩,26,true⟩,⟨⟨13228084,31850496⟩,17,false⟩,⟨⟨6772779316,16307453952⟩,26,true⟩,⟨⟨35274898,84934656⟩,20,true⟩,⟨⟨1505062612,3623878656⟩,27,true⟩]⟩
private theorem v9 : l9.Valid menu := by decide +kernel
private def l10 : Leaf := ⟨2674,9216,20,32,15,[⟨⟨6731956,10616832⟩,17,false⟩,⟨⟨9191365012,14495514624⟩,29,false⟩,⟨⟨5521046068,8707129344⟩,14,true⟩,⟨⟨95743378,150994944⟩,24,true⟩,⟨⟨20195380,31850496⟩,17,false⟩,⟨⟨3446677972,5435817984⟩,26,true⟩,⟨⟨382964212,603979776⟩,26,false⟩]⟩
private theorem v10 : l10.Valid menu := by decide +kernel
private def l11 : Leaf := ⟨2674,9216,24,32,15,[⟨⟨21490516,28311552⟩,20,false⟩,⟨⟨3667714516,4831838208⟩,29,false⟩,⟨⟨326387188,429981696⟩,16,false⟩,⟨⟨290121940,382205952⟩,19,true⟩,⟨⟨1790866,2359296⟩,18,false⟩,⟨⟨14326930,18874368⟩,21,true⟩]⟩
private theorem v11 : l11.Valid menu := by decide +kernel
private def l12 : Leaf := ⟨2674,9216,27,32,15,[⟨⟨4635857620,5435817984⟩,26,false⟩,⟨⟨81489682,95551488⟩,17,true⟩,⟨⟨4024180,4718592⟩,19,true⟩,⟨⟨128771668,150994944⟩,24,false⟩,⟨⟨1158945076,1358954496⟩,24,true⟩,⟨⟨2012050,2359296⟩,18,false⟩,⟨⟨16096402,18874368⟩,21,true⟩]⟩
private theorem v12 : l12.Valid menu := by decide +kernel
private def l13 : Leaf := ⟨2674,9216,29,32,15,[⟨⟨1105674580,1207959552⟩,27,false⟩,⟨⟨552837268,603979776⟩,26,true⟩,⟨⟨10932436,11943936⟩,14,false⟩,⟨⟨3731605012,4076863488⟩,24,true⟩,⟨⟨1105660756,1207959552⟩,27,true⟩,⟨⟨138207700,150994944⟩,24,true⟩]⟩
private theorem v13 : l13.Valid menu := by decide +kernel
private def l14 : Leaf := ⟨2674,9216,0,64,16,[⟨⟨1369972,301989888⟩,25,false⟩,⟨⟨31209652,6879707136⟩,20,false⟩,⟨⟨731476,161243136⟩,13,true⟩,⟨⟨21394,4718592⟩,19,false⟩,⟨⟨171154,37748736⟩,22,true⟩]⟩
private theorem v14 : l14.Valid menu := by decide +kernel
private def l15 : Leaf := ⟨2674,9216,4,64,16,[⟨⟨20246644,301989888⟩,25,true⟩,⟨⟨45555220,679477248⟩,23,false⟩,⟨⟨182221012,2717908992⟩,25,true⟩,⟨⟨4270132,63700992⟩,18,false⟩,⟨⟨80974324,1207959552⟩,27,false⟩]⟩
private theorem v15 : l15.Valid menu := by decide +kernel
private def l16 : Leaf := ⟨2674,9216,12,64,16,[⟨⟨463946068,2415919104⟩,28,false⟩,⟨⟨5567353300,28991029248⟩,30,false⟩,⟨⟨231973012,1207959552⟩,27,true⟩,⟨⟨65242324,339738624⟩,22,false⟩,⟨⟨906130,4718592⟩,19,false⟩,⟨⟨7249042,37748736⟩,22,true⟩]⟩
private theorem v16 : l16.Valid menu := by decide +kernel
private def l17 : Leaf := ⟨2674,9216,19,64,16,[⟨⟨728187220,2415919104⟩,28,false⟩,⟨⟨364093588,1207959552⟩,27,true⟩,⟨⟨102401236,339738624⟩,22,false⟩,⟨⟨1422226,4718592⟩,19,false⟩,⟨⟨11377810,37748736⟩,22,true⟩]⟩
private theorem v17 : l17.Valid menu := by decide +kernel
private def l18 : Leaf := ⟨2674,9216,28,64,16,[⟨⟨8543418580,19327352832⟩,31,false⟩,⟨⟨901063666,2038431744⟩,23,false⟩,⟨⟨3041089876,6879707136⟩,20,true⟩,⟨⟨2085778,4718592⟩,19,false⟩,⟨⟨16686226,37748736⟩,22,true⟩]⟩
private theorem v18 : l18.Valid menu := by decide +kernel
private def l19 : Leaf := ⟨2674,9216,32,64,16,[⟨⟨152364916,301989888⟩,25,false⟩,⟨⟨3471063220,6879707136⟩,20,false⟩,⟨⟨81353044,161243136⟩,13,true⟩,⟨⟨2380690,4718592⟩,19,false⟩,⟨⟨85704850,169869312⟩,21,true⟩,⟨⟨10970221780,21743271936⟩,28,true⟩]⟩
private theorem v19 : l19.Valid menu := by decide +kernel
private def l20 : Leaf := ⟨2674,9216,36,64,16,[⟨⟨513717076,905969664⟩,25,false⟩,⟨⟨2739813076,4831838208⟩,29,false⟩,⟨⟨3082289716,5435817984⟩,26,true⟩,⟨⟨288964756,509607936⟩,21,false⟩,⟨⟨3467577106,6115295232⟩,23,true⟩,⟨⟨8219442034,14495514624⟩,29,true⟩]⟩
private theorem v20 : l20.Valid menu := by decide +kernel
private def l21 : Leaf := ⟨2674,9216,44,64,16,[⟨⟨1671905620,2415919104⟩,28,false⟩,⟨⟨52247026,75497472⟩,23,false⟩,⟨⟨20062858708,28991029248⟩,30,true⟩,⟨⟨3265426,4718592⟩,19,false⟩,⟨⟨26123410,37748736⟩,22,true⟩]⟩
private theorem v21 : l21.Valid menu := by decide +kernel
private def l22 : Leaf := ⟨2674,9216,51,64,16,[⟨⟨1452112084,1811939328⟩,26,false⟩,⟨⟨163547092,204073344⟩,7,false⟩,⟨⟨23233796308,28991029248⟩,30,true⟩,⟨⟨51050548,63700992⟩,18,false⟩,⟨⟨4900852594,6115295232⟩,23,true⟩,⟨⟨968069620,1207959552⟩,27,false⟩]⟩
private theorem v22 : l22.Valid menu := by decide +kernel
private def l23 : Leaf := ⟨2674,9216,60,64,16,[⟨⟨20002996,21233664⟩,18,false⟩,⟨⟨960143860,1019215872⟩,22,false⟩,⟨⟨18987220,20155392⟩,10,true⟩,⟨⟨1137938644,1207959552⟩,27,false⟩,⟨⟨27310527316,28991029248⟩,30,true⟩]⟩
private theorem v23 : l23.Valid menu := by decide +kernel
private def l24 : Leaf := ⟨2674,9216,16,128,17,[⟨⟨14412628,113246208⟩,22,false⟩,⟨⟨2459754964,19327352832⟩,31,false⟩,⟨⟨218891764,1719926784⟩,18,false⟩,⟨⟨194570452,1528823808⟩,21,true⟩,⟨⟨1201042,9437184⟩,20,false⟩,⟨⟨43237522,339738624⟩,22,true⟩,⟨⟨3689602516,28991029248⟩,30,true⟩]⟩
private theorem v24 : l24.Valid menu := by decide +kernel
private def l25 : Leaf := ⟨2674,9216,48,128,17,[⟨⟨683586388,1811939328⟩,26,false⟩,⟨⟨1459964116,3869835264⟩,16,false⟩,⟨⟨1822896820,4831838208⟩,29,true⟩,⟨⟨3560338,9437184⟩,20,false⟩,⟨⟨28482706,75497472⟩,23,true⟩]⟩
private theorem v25 : l25.Valid menu := by decide +kernel
private def l26 : Leaf := ⟨2674,9216,80,128,17,[⟨⟨24246930772,38654705664⟩,32,false⟩,⟨⟨4546299250,7247757312⟩,28,false⟩,⟨⟨119873044,191102976⟩,18,false⟩,⟨⟨5919634,9437184⟩,20,false⟩,⟨⟨213106834,339738624⟩,22,true⟩,⟨⟨18185117140,28991029248⟩,30,true⟩]⟩
private theorem v26 : l26.Valid menu := by decide +kernel
private def l27 : Leaf := ⟨2674,9216,112,128,17,[⟨⟨3179117908,3623878656⟩,27,false⟩,⟨⟨19074707218,21743271936⟩,28,false⟩,⟨⟨4238823826,4831838208⟩,29,true⟩,⟨⟨8278930,9437184⟩,20,false⟩,⟨⟨298041490,339738624⟩,22,true⟩,⟨⟨38149311700,43486543872⟩,29,true⟩]⟩
private theorem v27 : l27.Valid menu := by decide +kernel

private def ls : List Leaf := [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l12,l13,l14,l15,l16,l17,l18,l19,l20,l21,l22,l23,l24,l25,l26,l27]

private theorem valid : ∀ l ∈ ls, l.Valid menu ∧ l.base = 2674 ∧ l.step = 9216 := by
  intro l mem
  simp only [ls, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [⟨v0,rfl,rfl⟩,⟨v1,rfl,rfl⟩,⟨v2,rfl,rfl⟩,⟨v3,rfl,rfl⟩,⟨v4,rfl,rfl⟩,⟨v5,rfl,rfl⟩,⟨v6,rfl,rfl⟩,⟨v7,rfl,rfl⟩,⟨v8,rfl,rfl⟩,⟨v9,rfl,rfl⟩,⟨v10,rfl,rfl⟩,⟨v11,rfl,rfl⟩,⟨v12,rfl,rfl⟩,⟨v13,rfl,rfl⟩,⟨v14,rfl,rfl⟩,⟨v15,rfl,rfl⟩,⟨v16,rfl,rfl⟩,⟨v17,rfl,rfl⟩,⟨v18,rfl,rfl⟩,⟨v19,rfl,rfl⟩,⟨v20,rfl,rfl⟩,⟨v21,rfl,rfl⟩,⟨v22,rfl,rfl⟩,⟨v23,rfl,rfl⟩,⟨v24,rfl,rfl⟩,⟨v25,rfl,rfl⟩,⟨v26,rfl,rfl⟩,⟨v27,rfl,rfl⟩]

private def hit (r : ℕ) (l : Leaf) : Bool :=
  decide (128 % l.period = 0) && decide (r % l.period = l.seed)

private theorem all : (List.range 128).all (fun r => ls.any (hit r)) = true := by decide +kernel

/-- Every caller `2674+9216*t` is paid by a buyer of the menu. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (buy : Buy P menu (2674+9216*t)) : P (2674+9216*t) ↔ P (9*(2674+9216*t)-1) := by
  have row : (ls.any (hit (t % 128))) = true :=
    List.all_eq_true.mp all _ (List.mem_range.mpr (Nat.mod_lt t (by decide : 0 < 128)))
  obtain ⟨l, mem, h⟩ := List.any_eq_true.mp row
  unfold hit at h
  obtain ⟨d, e⟩ := Bool.and_eq_true_iff.mp h
  have dv : l.period ∣ 128 := Nat.dvd_of_mod_eq_zero (of_decide_eq_true d)
  have e' : t % 128 % l.period = l.seed := of_decide_eq_true e
  rw [Nat.mod_mod_of_dvd _ dv] at e'
  have shape : t = l.seed+l.period*(t/l.period) := by
    rw [← e']
    exact (Nat.mod_add_div t l.period).symm
  obtain ⟨ok, b, s⟩ := valid l mem
  have paid := Leaf.pays inv ok (t/l.period) (by rw [← shape, b, s]; exact buy)
  rwa [← shape, b, s] at paid

#print axioms pay
end CollatzConjecture.Row314ThreeClassBooks.J4

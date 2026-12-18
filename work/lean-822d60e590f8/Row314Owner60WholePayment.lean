import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314Owner60WholePayment
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open Row314AffineTerminals (Terminal)

private def caller (t : ℕ) := 2225797782693413404164454470034+2406555436370779254403897491456*t
private def parameter150 (t : ℕ) := 76775397094498264436+83010348331692982272*t
private def origin150 : Claim := ⟨⟨779698,1492992⟩,2594075858162648654⟩
private def parameter153 (t : ℕ) := 1561999452606165+1688849860263936*t
private def origin153 : Claim := ⟨⟨1286578,1492992⟩,127504151657738147677151⟩
private def parameter384 (t : ℕ) := 1939633+2097152*t
private def origin384 : Claim := ⟨⟨1197874,1492992⟩,102680037370152751596709323114025⟩
private def parameter1453 (t : ℕ) := 0+1*t
private def origin1453 : Claim := ⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩
private def Cases (i u t : ℕ) : Prop :=
  (i=150 ∧ u=parameter150 t) ∨ (i=153 ∧ u=parameter153 t) ∨ (i=384 ∧ u=parameter384 t) ∨ (i=1453 ∧ u=parameter1453 t)

private def sameClaim (a b : Claim) : Prop := a.form=b.form ∧ a.fee=b.fee
private instance (a b : Claim) : Decidable (sameClaim a b) := by
  unfold sameClaim
  infer_instance

private def apart (a b c d : ℕ) : Prop := a % Nat.gcd b d ≠ c % Nat.gcd b d
private instance (a b c d : ℕ) : Decidable (apart a b c d) := by
  unfold apart
  infer_instance

private theorem apart_ne {a b c d : ℕ} (h : apart a b c d) (u t : ℕ) :
    a+b*u ≠ c+d*t := by
  intro eq
  have hb := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left b d)
  have hd := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right b d)
  apply h
  have hm := congrArg (fun x => x % Nat.gcd b d) eq
  simpa [Nat.add_mod,Nat.mul_mod,hb,hd] using hm

private def primitiveOK (i : ℕ) (e : Edge) : Prop :=
  match e.prior with
  | none => apart e.gate.form.constant e.gate.form.slope
      2225797782693413404164454470034 2406555436370779254403897491456 ∨
      (i=150 ∧ e.gate.form=⟨15140245906,28991029248⟩)
  | some _ => True
private instance (i : ℕ) (e : Edge) : Decidable (primitiveOK i e) := by
  unfold primitiveOK
  split <;> infer_instance

private def reference150OK (header : Header) (i : ℕ) (n : Node) (e : Edge) : Prop :=
  match e.prior with
  | none => True
  | some k => match (n.claims header)[k]? with
    | none => True
    | some d => ¬sameClaim d origin150 ∨
        apart (offset d.form e.gate.form) (stride d.form e.gate.form) 76775397094498264436 83010348331692982272 ∨
        (i=153 ∧ offset d.form e.gate.form=42356 ∧ stride d.form e.gate.form=49152)
private instance (header : Header) (i : ℕ) (n : Node) (e : Edge) :
    Decidable (reference150OK header i n e) := by
  unfold reference150OK
  split
  · infer_instance
  · split <;> infer_instance

private def reference153OK (header : Header) (i : ℕ) (n : Node) (e : Edge) : Prop :=
  match e.prior with
  | none => True
  | some k => match (n.claims header)[k]? with
    | none => True
    | some d => ¬sameClaim d origin153 ∨
        apart (offset d.form e.gate.form) (stride d.form e.gate.form) 1561999452606165 1688849860263936 ∨
        (i=384 ∧ offset d.form e.gate.form=646123221 ∧ stride d.form e.gate.form=805306368)
private instance (header : Header) (i : ℕ) (n : Node) (e : Edge) :
    Decidable (reference153OK header i n e) := by
  unfold reference153OK
  split
  · infer_instance
  · split <;> infer_instance

private def reference384OK (header : Header) (i : ℕ) (n : Node) (e : Edge) : Prop :=
  match e.prior with
  | none => True
  | some k => match (n.claims header)[k]? with
    | none => True
    | some d => ¬sameClaim d origin384 ∨
        apart (offset d.form e.gate.form) (stride d.form e.gate.form) 1939633 2097152 ∨
        (i=1453 ∧ offset d.form e.gate.form=1939633 ∧ stride d.form e.gate.form=2097152)
private instance (header : Header) (i : ℕ) (n : Node) (e : Edge) :
    Decidable (reference384OK header i n e) := by
  unfold reference384OK
  split
  · infer_instance
  · split <;> infer_instance

private def reference1453OK (header : Header) (n : Node) (e : Edge) : Prop :=
  match e.prior with
  | none => True
  | some k => match (n.claims header)[k]? with
    | none => True
    | some d => ¬sameClaim d origin1453
private instance (header : Header) (n : Node) (e : Edge) :
    Decidable (reference1453OK header n e) := by
  unfold reference1453OK
  split
  · infer_instance
  · split <;> infer_instance

/-- Reference branches are skipped only when their actual child index is absent.
Terminal.via explicitly supplies that membership; all full Claim aliases are
still resolved through the selected prior and the exact header equality. -/
private def NodeOK (header : Header) (i : ℕ) (n : Node) : Prop :=
  n.edges.all (fun e => decide (primitiveOK i e))=true ∧
  (150 ∉ n.deps ∨ n.edges.all (fun e => decide (reference150OK header i n e))=true) ∧
  (153 ∉ n.deps ∨ n.edges.all (fun e => decide (reference153OK header i n e))=true) ∧
  (384 ∉ n.deps ∨ n.edges.all (fun e => decide (reference384OK header i n e))=true) ∧
  (1453 ∉ n.deps ∨ n.edges.all (fun e => decide (reference1453OK header n e))=true)
private instance (header : Header) (i : ℕ) (n : Node) : Decidable (NodeOK header i n) := by
  unfold NodeOK
  infer_instance

private def cn (header : Header) : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => decide (NodeOK header i n) && cn header (i+1) ns

private def GetOK (header : Header) (start : ℕ) (get : ℕ → Option Node) : Prop :=
  ∀ k n, get k=some n → NodeOK header (start+k) n

private theorem check_get {header : Header} {start : ℕ} {nodes : List Node}
    (ok : cn header start nodes=true) : GetOK header start (fun k => nodes[k]?) := by
  intro k n hit
  induction nodes generalizing start k with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have nx : x=n := by simpa using hit
      subst n
      simpa using of_decide_eq_true head
    | succ k =>
      have rest : xs[k]?=some n := by simpa using hit
      have result := ih tail k rest
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

private theorem append_get {header : Header} {start a : ℕ} {f g : ℕ → Option Node}
    (hf : GetOK header start f) (hg : GetOK header (start+a) g) :
    GetOK header start (fun k => if k<a then f k else g (k-a)) := by
  intro k n hit
  by_cases lt : k<a
  · exact hf k n (by simpa [lt] using hit)
  · have eq : start+a+(k-a)=start+k := by omega
    have result := hg (k-a) n (by simpa [lt] using hit)
    simpa only [eq] using result

private theorem terminal_cases {header : Header} {get : ℕ → Option Node}
    (ok : GetOK header 0 get)
    (h150 : header 150=some origin150)
    (h153 : header 153=some origin153)
    (h384 : header 384=some origin384)
    (h1453 : header 1453=some origin1453)
    {i u c : ℕ} (term : Terminal get header i u c) :
    ∀ t, c=caller t → Cases i u t := by
  induction term with
  | @primitive i u n e hit mem bare =>
    intro t eq
    have good : NodeOK header i n := by simpa using ok i n hit
    have safe : primitiveOK i e :=
      of_decide_eq_true (List.all_eq_true.mp good.1 e mem)
    simp only [primitiveOK,bare] at safe
    rcases safe with separate | ⟨hi,form⟩
    · exact False.elim (apart_ne separate u t eq)
    · apply Or.inl
      refine ⟨hi,?_⟩
      change value e.gate.form u=2225797782693413404164454470034+
        2406555436370779254403897491456*t at eq
      rw [form] at eq
      simp only [value] at eq
      unfold parameter150
      omega
  | @via i u n e k d j c hit mem ref dep member index below ih =>
    intro t eq
    have good : NodeOK header i n := by simpa using ok i n hit
    rcases ih t eq with ⟨rfl,hu⟩ | ⟨rfl,hu⟩ | ⟨rfl,hu⟩ | ⟨rfl,hu⟩
    · have dc : d=origin150 := by
        rw [h150] at index
        exact (Option.some.inj index).symm
      rcases good.2.1 with absent | edges
      · exact False.elim (absent member)
      have safe : reference150OK header i n e :=
        of_decide_eq_true (List.all_eq_true.mp edges e mem)
      simp only [reference150OK,ref,dep] at safe
      rcases safe with wrong | separate | ⟨hi,ho,hs⟩
      · exact False.elim (wrong (by rw [dc]; exact ⟨rfl,rfl⟩))
      · exact False.elim (apart_ne separate u t hu)
      · refine Or.inr (Or.inl ⟨hi,?_⟩)
        rw [ho,hs] at hu
        unfold parameter150 at hu
        unfold parameter153
        omega
    · have dc : d=origin153 := by
        rw [h153] at index
        exact (Option.some.inj index).symm
      rcases good.2.2.1 with absent | edges
      · exact False.elim (absent member)
      have safe : reference153OK header i n e :=
        of_decide_eq_true (List.all_eq_true.mp edges e mem)
      simp only [reference153OK,ref,dep] at safe
      rcases safe with wrong | separate | ⟨hi,ho,hs⟩
      · exact False.elim (wrong (by rw [dc]; exact ⟨rfl,rfl⟩))
      · exact False.elim (apart_ne separate u t hu)
      · refine Or.inr (Or.inr (Or.inl ⟨hi,?_⟩))
        rw [ho,hs] at hu
        unfold parameter153 at hu
        unfold parameter384
        omega
    · have dc : d=origin384 := by
        rw [h384] at index
        exact (Option.some.inj index).symm
      rcases good.2.2.2.1 with absent | edges
      · exact False.elim (absent member)
      have safe : reference384OK header i n e :=
        of_decide_eq_true (List.all_eq_true.mp edges e mem)
      simp only [reference384OK,ref,dep] at safe
      rcases safe with wrong | separate | ⟨hi,ho,hs⟩
      · exact False.elim (wrong (by rw [dc]; exact ⟨rfl,rfl⟩))
      · exact False.elim (apart_ne separate u t hu)
      · refine Or.inr (Or.inr (Or.inr ⟨hi,?_⟩))
        rw [ho,hs] at hu
        unfold parameter384 at hu
        unfold parameter1453
        omega
    · have dc : d=origin1453 := by
        rw [h1453] at index
        exact (Option.some.inj index).symm
      rcases good.2.2.2.2 with absent | edges
      · exact False.elim (absent member)
      have safe : reference1453OK header n e :=
        of_decide_eq_true (List.all_eq_true.mp edges e mem)
      simp only [reference1453OK,ref,dep] at safe
      exact False.elim (safe (by rw [dc]; exact ⟨rfl,rfl⟩))


open Row314CompFiveData
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
private theorem c0 : cn header 0 chunk0=true := by decide +kernel
private theorem c1 : cn header 20 chunk1=true := by decide +kernel
private theorem c2 : cn header 38 chunk2=true := by decide +kernel
private theorem c3 : cn header 52 chunk3=true := by decide +kernel
private theorem c4 : cn header 63 chunk4=true := by decide +kernel
private theorem c5 : cn header 78 chunk5=true := by decide +kernel
private theorem c6 : cn header 90 chunk6=true := by decide +kernel
private theorem c7 : cn header 94 chunk7=true := by decide +kernel
private theorem c8 : cn header 99 chunk8=true := by decide +kernel
private theorem c9 : cn header 104 chunk9=true := by decide +kernel
private theorem c10 : cn header 108 chunk10=true := by decide +kernel
private theorem c11 : cn header 113 chunk11=true := by decide +kernel
private theorem c12 : cn header 119 chunk12=true := by decide +kernel
private theorem c13 : cn header 125 chunk13=true := by decide +kernel
private theorem c14 : cn header 131 chunk14=true := by decide +kernel
private theorem c15 : cn header 137 chunk15=true := by decide +kernel
private theorem c16 : cn header 142 chunk16=true := by decide +kernel
private theorem c17 : cn header 147 chunk17=true := by decide +kernel
private theorem c18 : cn header 153 chunk18=true := by decide +kernel
private theorem c19 : cn header 158 chunk19=true := by decide +kernel
private theorem c20 : cn header 163 chunk20=true := by decide +kernel
private theorem c21 : cn header 169 chunk21=true := by decide +kernel
private theorem c22 : cn header 175 chunk22=true := by decide +kernel
private theorem c23 : cn header 183 chunk23=true := by decide +kernel
private theorem c24 : cn header 189 chunk24=true := by decide +kernel
private theorem c25 : cn header 194 chunk25=true := by decide +kernel
private theorem c26 : cn header 199 chunk26=true := by decide +kernel
private theorem c27 : cn header 205 chunk27=true := by decide +kernel
private theorem c28 : cn header 211 chunk28=true := by decide +kernel
private theorem c29 : cn header 216 chunk29=true := by decide +kernel
private theorem c30 : cn header 225 chunk30=true := by decide +kernel
private theorem c31 : cn header 232 chunk31=true := by decide +kernel
private theorem c32 : cn header 240 chunk32=true := by decide +kernel
private theorem c33 : cn header 248 chunk33=true := by decide +kernel
private theorem c34 : cn header 255 chunk34=true := by decide +kernel
private theorem c35 : cn header 261 chunk35=true := by decide +kernel
private theorem c36 : cn header 266 chunk36=true := by decide +kernel
private theorem c37 : cn header 273 chunk37=true := by decide +kernel
private theorem c38 : cn header 283 chunk38=true := by decide +kernel
private theorem c39 : cn header 288 chunk39=true := by decide +kernel
private theorem c40 : cn header 295 chunk40=true := by decide +kernel
private theorem c41 : cn header 312 chunk41=true := by decide +kernel
private theorem c42 : cn header 323 chunk42=true := by decide +kernel
private theorem c43 : cn header 339 chunk43=true := by decide +kernel
private theorem c44 : cn header 353 chunk44=true := by decide +kernel
private theorem c45 : cn header 366 chunk45=true := by decide +kernel
private theorem c46 : cn header 376 chunk46=true := by decide +kernel
private theorem c47 : cn header 383 chunk47=true := by decide +kernel
private theorem c48 : cn header 388 chunk48=true := by decide +kernel
private theorem c49 : cn header 393 chunk49=true := by decide +kernel
private theorem c50 : cn header 402 chunk50=true := by decide +kernel
private theorem c51 : cn header 420 chunk51=true := by decide +kernel
private theorem c52 : cn header 432 chunk52=true := by decide +kernel
private theorem c53 : cn header 438 chunk53=true := by decide +kernel
private theorem c54 : cn header 447 chunk54=true := by decide +kernel
private theorem c55 : cn header 464 chunk55=true := by decide +kernel
private theorem c56 : cn header 480 chunk56=true := by decide +kernel
private theorem c57 : cn header 491 chunk57=true := by decide +kernel
private theorem c58 : cn header 501 chunk58=true := by decide +kernel
private theorem c59 : cn header 516 chunk59=true := by decide +kernel
private theorem c60 : cn header 535 chunk60=true := by decide +kernel
private theorem c61 : cn header 545 chunk61=true := by decide +kernel
private theorem c62 : cn header 557 chunk62=true := by decide +kernel
private theorem c63 : cn header 574 chunk63=true := by decide +kernel
private theorem c64 : cn header 583 chunk64=true := by decide +kernel
private theorem c65 : cn header 591 chunk65=true := by decide +kernel
private theorem c66 : cn header 598 chunk66=true := by decide +kernel
private theorem c67 : cn header 606 chunk67=true := by decide +kernel
private theorem c68 : cn header 618 chunk68=true := by decide +kernel
private theorem c69 : cn header 629 chunk69=true := by decide +kernel
private theorem c70 : cn header 643 chunk70=true := by decide +kernel
private theorem c71 : cn header 658 chunk71=true := by decide +kernel
private theorem c72 : cn header 674 chunk72=true := by decide +kernel
private theorem c73 : cn header 687 chunk73=true := by decide +kernel
private theorem c74 : cn header 698 chunk74=true := by decide +kernel
private theorem c75 : cn header 712 chunk75=true := by decide +kernel
private theorem c76 : cn header 731 chunk76=true := by decide +kernel
private theorem c77 : cn header 740 chunk77=true := by decide +kernel
private theorem c78 : cn header 749 chunk78=true := by decide +kernel
private theorem c79 : cn header 756 chunk79=true := by decide +kernel
private theorem c80 : cn header 766 chunk80=true := by decide +kernel
private theorem c81 : cn header 776 chunk81=true := by decide +kernel
private theorem c82 : cn header 783 chunk82=true := by decide +kernel
private theorem c83 : cn header 790 chunk83=true := by decide +kernel
private theorem c84 : cn header 799 chunk84=true := by decide +kernel
private theorem c85 : cn header 808 chunk85=true := by decide +kernel
private theorem c86 : cn header 817 chunk86=true := by decide +kernel
private theorem c87 : cn header 827 chunk87=true := by decide +kernel
private theorem c88 : cn header 837 chunk88=true := by decide +kernel
private theorem c89 : cn header 846 chunk89=true := by decide +kernel
private theorem c90 : cn header 854 chunk90=true := by decide +kernel
private theorem c91 : cn header 863 chunk91=true := by decide +kernel
private theorem c92 : cn header 869 chunk92=true := by decide +kernel
private theorem c93 : cn header 876 chunk93=true := by decide +kernel
private theorem c94 : cn header 885 chunk94=true := by decide +kernel
private theorem c95 : cn header 897 chunk95=true := by decide +kernel
private theorem c96 : cn header 906 chunk96=true := by decide +kernel
private theorem c97 : cn header 911 chunk97=true := by decide +kernel
private theorem c98 : cn header 917 chunk98=true := by decide +kernel
private theorem c99 : cn header 930 chunk99=true := by decide +kernel
private theorem c100 : cn header 941 chunk100=true := by decide +kernel
private theorem c101 : cn header 954 chunk101=true := by decide +kernel
private theorem c102 : cn header 964 chunk102=true := by decide +kernel
private theorem c103 : cn header 983 chunk103=true := by decide +kernel
private theorem c104 : cn header 999 chunk104=true := by decide +kernel
private theorem c105 : cn header 1018 chunk105=true := by decide +kernel
private theorem c106 : cn header 1031 chunk106=true := by decide +kernel
private theorem c107 : cn header 1038 chunk107=true := by decide +kernel
private theorem c108 : cn header 1048 chunk108=true := by decide +kernel
private theorem c109 : cn header 1061 chunk109=true := by decide +kernel
private theorem c110 : cn header 1068 chunk110=true := by decide +kernel
private theorem c111 : cn header 1080 chunk111=true := by decide +kernel
private theorem c112 : cn header 1090 chunk112=true := by decide +kernel
private theorem c113 : cn header 1105 chunk113=true := by decide +kernel
private theorem c114 : cn header 1114 chunk114=true := by decide +kernel
private theorem c115 : cn header 1126 chunk115=true := by decide +kernel
private theorem c116 : cn header 1137 chunk116=true := by decide +kernel
private theorem c117 : cn header 1145 chunk117=true := by decide +kernel
private theorem c118 : cn header 1155 chunk118=true := by decide +kernel
private theorem c119 : cn header 1161 chunk119=true := by decide +kernel
private theorem c120 : cn header 1169 chunk120=true := by decide +kernel
private theorem c121 : cn header 1179 chunk121=true := by decide +kernel
private theorem c122 : cn header 1195 chunk122=true := by decide +kernel
private theorem c123 : cn header 1207 chunk123=true := by decide +kernel
private theorem c124 : cn header 1216 chunk124=true := by decide +kernel
private theorem c125 : cn header 1230 chunk125=true := by decide +kernel
private theorem c126 : cn header 1239 chunk126=true := by decide +kernel
private theorem c127 : cn header 1254 chunk127=true := by decide +kernel
private theorem c128 : cn header 1271 chunk128=true := by decide +kernel
private theorem c129 : cn header 1286 chunk129=true := by decide +kernel
private theorem c130 : cn header 1299 chunk130=true := by decide +kernel
private theorem c131 : cn header 1312 chunk131=true := by decide +kernel
private theorem c132 : cn header 1328 chunk132=true := by decide +kernel
private theorem c133 : cn header 1340 chunk133=true := by decide +kernel
private theorem c134 : cn header 1352 chunk134=true := by decide +kernel
private theorem c135 : cn header 1365 chunk135=true := by decide +kernel
private theorem c136 : cn header 1382 chunk136=true := by decide +kernel
private theorem c137 : cn header 1398 chunk137=true := by decide +kernel
private theorem c138 : cn header 1411 chunk138=true := by decide +kernel
private theorem c139 : cn header 1420 chunk139=true := by decide +kernel
private theorem c140 : cn header 1430 chunk140=true := by decide +kernel
private theorem c141 : cn header 1444 chunk141=true := by decide +kernel
private theorem c142 : cn header 1453 chunk142=true := by decide +kernel
private theorem c143 : cn header 1462 chunk143=true := by decide +kernel
private theorem c144 : cn header 1479 chunk144=true := by decide +kernel
private theorem c145 : cn header 1491 chunk145=true := by decide +kernel
private theorem c146 : cn header 1505 chunk146=true := by decide +kernel
private theorem c147 : cn header 1516 chunk147=true := by decide +kernel
private theorem c148 : cn header 1530 chunk148=true := by decide +kernel
private theorem c149 : cn header 1544 chunk149=true := by decide +kernel
private theorem c150 : cn header 1557 chunk150=true := by decide +kernel
private theorem c151 : cn header 1570 chunk151=true := by decide +kernel
private theorem c152 : cn header 1585 chunk152=true := by decide +kernel
private theorem c153 : cn header 1602 chunk153=true := by decide +kernel
private theorem c154 : cn header 1617 chunk154=true := by decide +kernel
private theorem c155 : cn header 1632 chunk155=true := by decide +kernel
private theorem c156 : cn header 1652 chunk156=true := by decide +kernel
private theorem c157 : cn header 1672 chunk157=true := by decide +kernel
private theorem c158 : cn header 1681 chunk158=true := by decide +kernel
private theorem c159 : cn header 1691 chunk159=true := by decide +kernel
private theorem c160 : cn header 1704 chunk160=true := by decide +kernel
private theorem c161 : cn header 1716 chunk161=true := by decide +kernel
private theorem c162 : cn header 1727 chunk162=true := by decide +kernel
private theorem c163 : cn header 1735 chunk163=true := by decide +kernel
private theorem c164 : cn header 1742 chunk164=true := by decide +kernel
private theorem c165 : cn header 1753 chunk165=true := by decide +kernel
private theorem c166 : cn header 1762 chunk166=true := by decide +kernel
private theorem c167 : cn header 1770 chunk167=true := by decide +kernel
private theorem c168 : cn header 1776 chunk168=true := by decide +kernel
private theorem c169 : cn header 1783 chunk169=true := by decide +kernel
private theorem c170 : cn header 1790 chunk170=true := by decide +kernel
private theorem c171 : cn header 1798 chunk171=true := by decide +kernel
private theorem c172 : cn header 1805 chunk172=true := by decide +kernel
private theorem c173 : cn header 1812 chunk173=true := by decide +kernel
private theorem c174 : cn header 1820 chunk174=true := by decide +kernel
private theorem c175 : cn header 1826 chunk175=true := by decide +kernel
private theorem c176 : cn header 1833 chunk176=true := by decide +kernel
private theorem c177 : cn header 1839 chunk177=true := by decide +kernel
private theorem c178 : cn header 1848 chunk178=true := by decide +kernel
private theorem c179 : cn header 1856 chunk179=true := by decide +kernel
private theorem c180 : cn header 1874 chunk180=true := by decide +kernel
private theorem c181 : cn header 1892 chunk181=true := by decide +kernel
private theorem c182 : cn header 1909 chunk182=true := by decide +kernel
private theorem c183 : cn header 1929 chunk183=true := by decide +kernel
private theorem c184 : cn header 1940 chunk184=true := by decide +kernel
private theorem c185 : cn header 1957 chunk185=true := by decide +kernel
private theorem c186 : cn header 1970 chunk186=true := by decide +kernel
private theorem c187 : cn header 1984 chunk187=true := by decide +kernel
private theorem c188 : cn header 1990 chunk188=true := by decide +kernel
private theorem c189 : cn header 1994 chunk189=true := by decide +kernel
private theorem c190 : cn header 2007 chunk190=true := by decide +kernel
private theorem c191 : cn header 2013 chunk191=true := by decide +kernel
private theorem c192 : cn header 2017 chunk192=true := by decide +kernel
private theorem c193 : cn header 2021 chunk193=true := by decide +kernel
private theorem c194 : cn header 2028 chunk194=true := by decide +kernel
private theorem c195 : cn header 2044 chunk195=true := by decide +kernel
private theorem c196 : cn header 2052 chunk196=true := by decide +kernel
private theorem c197 : cn header 2057 chunk197=true := by decide +kernel
private theorem c198 : cn header 2064 chunk198=true := by decide +kernel
private theorem c199 : cn header 2071 chunk199=true := by decide +kernel
private theorem c200 : cn header 2078 chunk200=true := by decide +kernel
private theorem c201 : cn header 2087 chunk201=true := by decide +kernel
private theorem c202 : cn header 2097 chunk202=true := by decide +kernel
private theorem c203 : cn header 2102 chunk203=true := by decide +kernel
private theorem c204 : cn header 2107 chunk204=true := by decide +kernel
private theorem c205 : cn header 2111 chunk205=true := by decide +kernel
private theorem c206 : cn header 2116 chunk206=true := by decide +kernel
private theorem c207 : cn header 2121 chunk207=true := by decide +kernel
private theorem c208 : cn header 2126 chunk208=true := by decide +kernel
private theorem c209 : cn header 2132 chunk209=true := by decide +kernel
private theorem c210 : cn header 2137 chunk210=true := by decide +kernel
private theorem c211 : cn header 2142 chunk211=true := by decide +kernel
private theorem c212 : cn header 2146 chunk212=true := by decide +kernel
private theorem c213 : cn header 2150 chunk213=true := by decide +kernel
private theorem c214 : cn header 2155 chunk214=true := by decide +kernel
private theorem c215 : cn header 2160 chunk215=true := by decide +kernel
private theorem c216 : cn header 2166 chunk216=true := by decide +kernel
private theorem c217 : cn header 2172 chunk217=true := by decide +kernel
private theorem c218 : cn header 2177 chunk218=true := by decide +kernel
private theorem c219 : cn header 2184 chunk219=true := by decide +kernel
private theorem c220 : cn header 2189 chunk220=true := by decide +kernel
private theorem c221 : cn header 2193 chunk221=true := by decide +kernel
private theorem c222 : cn header 2198 chunk222=true := by decide +kernel
private theorem c223 : cn header 2202 chunk223=true := by decide +kernel
private theorem c224 : cn header 2207 chunk224=true := by decide +kernel
private theorem c225 : cn header 2212 chunk225=true := by decide +kernel
private theorem c226 : cn header 2217 chunk226=true := by decide +kernel
private theorem c227 : cn header 2224 chunk227=true := by decide +kernel
private theorem c228 : cn header 2233 chunk228=true := by decide +kernel
private theorem c229 : cn header 2243 chunk229=true := by decide +kernel
private theorem c230 : cn header 2249 chunk230=true := by decide +kernel
private theorem c231 : cn header 2255 chunk231=true := by decide +kernel
private theorem c232 : cn header 2261 chunk232=true := by decide +kernel
private theorem c233 : cn header 2266 chunk233=true := by decide +kernel
private theorem c234 : cn header 2271 chunk234=true := by decide +kernel
private theorem c235 : cn header 2276 chunk235=true := by decide +kernel
private theorem c236 : cn header 2281 chunk236=true := by decide +kernel
private theorem c237 : cn header 2286 chunk237=true := by decide +kernel
private theorem c238 : cn header 2293 chunk238=true := by decide +kernel
private theorem c239 : cn header 2301 chunk239=true := by decide +kernel
private theorem c240 : cn header 2307 chunk240=true := by decide +kernel
private theorem c241 : cn header 2317 chunk241=true := by decide +kernel
private theorem c242 : cn header 2329 chunk242=true := by decide +kernel
private theorem c243 : cn header 2338 chunk243=true := by decide +kernel
private theorem c244 : cn header 2347 chunk244=true := by decide +kernel
private theorem c245 : cn header 2353 chunk245=true := by decide +kernel
private theorem c246 : cn header 2360 chunk246=true := by decide +kernel
private theorem c247 : cn header 2370 chunk247=true := by decide +kernel
private theorem c248 : cn header 2375 chunk248=true := by decide +kernel
private theorem c249 : cn header 2381 chunk249=true := by decide +kernel
private theorem c250 : cn header 2386 chunk250=true := by decide +kernel
private theorem c251 : cn header 2392 chunk251=true := by decide +kernel
private theorem c252 : cn header 2402 chunk252=true := by decide +kernel
private theorem c253 : cn header 2409 chunk253=true := by decide +kernel
private theorem c254 : cn header 2420 chunk254=true := by decide +kernel
private theorem c255 : cn header 2429 chunk255=true := by decide +kernel
private theorem c256 : cn header 2435 chunk256=true := by decide +kernel
private theorem c257 : cn header 2449 chunk257=true := by decide +kernel
private theorem c258 : cn header 2454 chunk258=true := by decide +kernel
private theorem c259 : cn header 2463 chunk259=true := by decide +kernel
private theorem c260 : cn header 2469 chunk260=true := by decide +kernel
private theorem c261 : cn header 2474 chunk261=true := by decide +kernel
private theorem c262 : cn header 2481 chunk262=true := by decide +kernel
private theorem c263 : cn header 2487 chunk263=true := by decide +kernel
private theorem c264 : cn header 2498 chunk264=true := by decide +kernel
private theorem c265 : cn header 2506 chunk265=true := by decide +kernel
private theorem c266 : cn header 2518 chunk266=true := by decide +kernel
private theorem c267 : cn header 2523 chunk267=true := by decide +kernel
private theorem c268 : cn header 2529 chunk268=true := by decide +kernel
private theorem c269 : cn header 2537 chunk269=true := by decide +kernel
private theorem c270 : cn header 2542 chunk270=true := by decide +kernel
private theorem c271 : cn header 2548 chunk271=true := by decide +kernel
private theorem c272 : cn header 2553 chunk272=true := by decide +kernel
private theorem c273 : cn header 2560 chunk273=true := by decide +kernel
private theorem c274 : cn header 2565 chunk274=true := by decide +kernel
private theorem c275 : cn header 2571 chunk275=true := by decide +kernel
private theorem c276 : cn header 2578 chunk276=true := by decide +kernel
private theorem c277 : cn header 2586 chunk277=true := by decide +kernel
private theorem c278 : cn header 2593 chunk278=true := by decide +kernel
private theorem c279 : cn header 2599 chunk279=true := by decide +kernel
private theorem c280 : cn header 2606 chunk280=true := by decide +kernel
private theorem c281 : cn header 2613 chunk281=true := by decide +kernel
private theorem c282 : cn header 2619 chunk282=true := by decide +kernel
private theorem c283 : cn header 2626 chunk283=true := by decide +kernel
private theorem c284 : cn header 2632 chunk284=true := by decide +kernel
private theorem c285 : cn header 2638 chunk285=true := by decide +kernel
private theorem c286 : cn header 2642 chunk286=true := by decide +kernel
private theorem c287 : cn header 2648 chunk287=true := by decide +kernel
private theorem c288 : cn header 2657 chunk288=true := by decide +kernel
private theorem c289 : cn header 2665 chunk289=true := by decide +kernel
private theorem c290 : cn header 2672 chunk290=true := by decide +kernel
private theorem c291 : cn header 2679 chunk291=true := by decide +kernel
private theorem c292 : cn header 2688 chunk292=true := by decide +kernel
private theorem c293 : cn header 2697 chunk293=true := by decide +kernel
private theorem c294 : cn header 2709 chunk294=true := by decide +kernel
private theorem c295 : cn header 2719 chunk295=true := by decide +kernel
private theorem c296 : cn header 2727 chunk296=true := by decide +kernel
private theorem c297 : cn header 2733 chunk297=true := by decide +kernel
private theorem c298 : cn header 2739 chunk298=true := by decide +kernel
private theorem c299 : cn header 2745 chunk299=true := by decide +kernel
private theorem c300 : cn header 2751 chunk300=true := by decide +kernel
private theorem c301 : cn header 2757 chunk301=true := by decide +kernel
private theorem c302 : cn header 2766 chunk302=true := by decide +kernel
private theorem c303 : cn header 2772 chunk303=true := by decide +kernel
private theorem c304 : cn header 2777 chunk304=true := by decide +kernel
private theorem c305 : cn header 2783 chunk305=true := by decide +kernel
private theorem c306 : cn header 2788 chunk306=true := by decide +kernel
private theorem c307 : cn header 2793 chunk307=true := by decide +kernel
private theorem c308 : cn header 2798 chunk308=true := by decide +kernel
private theorem c309 : cn header 2805 chunk309=true := by decide +kernel
private theorem c310 : cn header 2812 chunk310=true := by decide +kernel
private theorem c311 : cn header 2818 chunk311=true := by decide +kernel
private theorem c312 : cn header 2825 chunk312=true := by decide +kernel
private theorem c313 : cn header 2830 chunk313=true := by decide +kernel
private theorem c314 : cn header 2834 chunk314=true := by decide +kernel
private theorem c315 : cn header 2839 chunk315=true := by decide +kernel
private theorem c316 : cn header 2847 chunk316=true := by decide +kernel
private theorem c317 : cn header 2856 chunk317=true := by decide +kernel
private theorem c318 : cn header 2868 chunk318=true := by decide +kernel
private theorem c319 : cn header 2876 chunk319=true := by decide +kernel
private theorem c320 : cn header 2886 chunk320=true := by decide +kernel
private theorem c321 : cn header 2897 chunk321=true := by decide +kernel
private theorem c322 : cn header 2905 chunk322=true := by decide +kernel
private theorem c323 : cn header 2912 chunk323=true := by decide +kernel
private theorem c324 : cn header 2920 chunk324=true := by decide +kernel
private theorem c325 : cn header 2927 chunk325=true := by decide +kernel
private theorem c326 : cn header 2934 chunk326=true := by decide +kernel
private theorem c327 : cn header 2944 chunk327=true := by decide +kernel
private theorem c328 : cn header 2952 chunk328=true := by decide +kernel
private theorem c329 : cn header 2961 chunk329=true := by decide +kernel
private theorem c330 : cn header 2969 chunk330=true := by decide +kernel
private theorem c331 : cn header 2978 chunk331=true := by decide +kernel
private theorem c332 : cn header 2985 chunk332=true := by decide +kernel
private theorem c333 : cn header 2992 chunk333=true := by decide +kernel
private theorem c334 : cn header 3000 chunk334=true := by decide +kernel
private theorem c335 : cn header 3008 chunk335=true := by decide +kernel
private theorem c336 : cn header 3015 chunk336=true := by decide +kernel
private theorem c337 : cn header 3022 chunk337=true := by decide +kernel
private theorem c338 : cn header 3030 chunk338=true := by decide +kernel
private theorem c339 : cn header 3037 chunk339=true := by decide +kernel
private theorem c340 : cn header 3043 chunk340=true := by decide +kernel
private theorem c341 : cn header 3048 chunk341=true := by decide +kernel
private theorem c342 : cn header 3055 chunk342=true := by decide +kernel
private theorem c343 : cn header 3063 chunk343=true := by decide +kernel
private theorem c344 : cn header 3075 chunk344=true := by decide +kernel
private theorem c345 : cn header 3085 chunk345=true := by decide +kernel
private theorem c346 : cn header 3093 chunk346=true := by decide +kernel
private theorem c347 : cn header 3103 chunk347=true := by decide +kernel
private theorem c348 : cn header 3114 chunk348=true := by decide +kernel
private theorem c349 : cn header 3124 chunk349=true := by decide +kernel
private theorem c350 : cn header 3133 chunk350=true := by decide +kernel
private theorem c351 : cn header 3149 chunk351=true := by decide +kernel
private theorem c352 : cn header 3155 chunk352=true := by decide +kernel
private theorem c353 : cn header 3162 chunk353=true := by decide +kernel
private theorem c354 : cn header 3171 chunk354=true := by decide +kernel
private theorem c355 : cn header 3178 chunk355=true := by decide +kernel
private theorem c356 : cn header 3185 chunk356=true := by decide +kernel
private theorem c357 : cn header 3193 chunk357=true := by decide +kernel
private theorem c358 : cn header 3201 chunk358=true := by decide +kernel
private theorem c359 : cn header 3209 chunk359=true := by decide +kernel
private theorem c360 : cn header 3218 chunk360=true := by decide +kernel
private theorem c361 : cn header 3225 chunk361=true := by decide +kernel
private theorem c362 : cn header 3229 chunk362=true := by decide +kernel
private theorem c363 : cn header 3234 chunk363=true := by decide +kernel
private theorem c364 : cn header 3239 chunk364=true := by decide +kernel
private theorem c365 : cn header 3242 chunk365=true := by decide +kernel
private theorem c366 : cn header 3247 chunk366=true := by decide +kernel
private theorem c367 : cn header 3251 chunk367=true := by decide +kernel
private theorem c368 : cn header 3259 chunk368=true := by decide +kernel
private theorem c369 : cn header 3264 chunk369=true := by decide +kernel
private theorem c370 : cn header 3269 chunk370=true := by decide +kernel
private theorem c371 : cn header 3275 chunk371=true := by decide +kernel
private theorem c372 : cn header 3280 chunk372=true := by decide +kernel
private theorem c373 : cn header 3286 chunk373=true := by decide +kernel
private theorem c374 : cn header 3291 chunk374=true := by decide +kernel
private theorem c375 : cn header 3295 chunk375=true := by decide +kernel
private theorem c376 : cn header 3304 chunk376=true := by decide +kernel
private theorem c377 : cn header 3314 chunk377=true := by decide +kernel
private theorem c378 : cn header 3324 chunk378=true := by decide +kernel
private theorem c379 : cn header 3336 chunk379=true := by decide +kernel
private theorem c380 : cn header 3347 chunk380=true := by decide +kernel
private theorem c381 : cn header 3357 chunk381=true := by decide +kernel
private theorem c382 : cn header 3367 chunk382=true := by decide +kernel
private theorem c383 : cn header 3373 chunk383=true := by decide +kernel
private theorem c384 : cn header 3380 chunk384=true := by decide +kernel
private theorem c385 : cn header 3388 chunk385=true := by decide +kernel
private theorem c386 : cn header 3395 chunk386=true := by decide +kernel
private theorem c387 : cn header 3400 chunk387=true := by decide +kernel
private theorem c388 : cn header 3405 chunk388=true := by decide +kernel
private theorem c389 : cn header 3410 chunk389=true := by decide +kernel
private theorem c390 : cn header 3414 chunk390=true := by decide +kernel
private theorem c391 : cn header 3419 chunk391=true := by decide +kernel
private theorem c392 : cn header 3425 chunk392=true := by decide +kernel
private theorem c393 : cn header 3430 chunk393=true := by decide +kernel
private theorem c394 : cn header 3436 chunk394=true := by decide +kernel
private theorem c395 : cn header 3440 chunk395=true := by decide +kernel
private theorem c396 : cn header 3444 chunk396=true := by decide +kernel
private theorem c397 : cn header 3448 chunk397=true := by decide +kernel
private theorem c398 : cn header 3452 chunk398=true := by decide +kernel
private theorem c399 : cn header 3456 chunk399=true := by decide +kernel
private theorem c400 : cn header 3461 chunk400=true := by decide +kernel
private theorem c401 : cn header 3466 chunk401=true := by decide +kernel
private theorem c402 : cn header 3471 chunk402=true := by decide +kernel
private theorem c403 : cn header 3477 chunk403=true := by decide +kernel
private theorem c404 : cn header 3483 chunk404=true := by decide +kernel
private theorem c405 : cn header 3488 chunk405=true := by decide +kernel
private theorem c406 : cn header 3493 chunk406=true := by decide +kernel
private theorem c407 : cn header 3497 chunk407=true := by decide +kernel
private theorem c408 : cn header 3501 chunk408=true := by decide +kernel
private theorem c409 : cn header 3505 chunk409=true := by decide +kernel
private theorem c410 : cn header 3509 chunk410=true := by decide +kernel
private theorem c411 : cn header 3515 chunk411=true := by decide +kernel
private theorem c412 : cn header 3520 chunk412=true := by decide +kernel
private theorem c413 : cn header 3525 chunk413=true := by decide +kernel
private theorem c414 : cn header 3533 chunk414=true := by decide +kernel
private theorem c415 : cn header 3541 chunk415=true := by decide +kernel
private theorem c416 : cn header 3547 chunk416=true := by decide +kernel
private theorem c417 : cn header 3553 chunk417=true := by decide +kernel
private theorem c418 : cn header 3560 chunk418=true := by decide +kernel
private theorem c419 : cn header 3565 chunk419=true := by decide +kernel
private theorem c420 : cn header 3570 chunk420=true := by decide +kernel
private theorem c421 : cn header 3577 chunk421=true := by decide +kernel
private theorem c422 : cn header 3582 chunk422=true := by decide +kernel
private theorem c423 : cn header 3587 chunk423=true := by decide +kernel
private theorem c424 : cn header 3592 chunk424=true := by decide +kernel
private theorem c425 : cn header 3598 chunk425=true := by decide +kernel
private theorem c426 : cn header 3604 chunk426=true := by decide +kernel
private theorem c427 : cn header 3611 chunk427=true := by decide +kernel
private theorem c428 : cn header 3620 chunk428=true := by decide +kernel
private theorem c429 : cn header 3627 chunk429=true := by decide +kernel
private theorem c430 : cn header 3635 chunk430=true := by decide +kernel
private theorem c431 : cn header 3646 chunk431=true := by decide +kernel
private theorem c432 : cn header 3652 chunk432=true := by decide +kernel
private theorem c433 : cn header 3659 chunk433=true := by decide +kernel
private theorem c434 : cn header 3665 chunk434=true := by decide +kernel
private theorem c435 : cn header 3672 chunk435=true := by decide +kernel
private theorem c436 : cn header 3678 chunk436=true := by decide +kernel
private theorem c437 : cn header 3687 chunk437=true := by decide +kernel
private theorem c438 : cn header 3694 chunk438=true := by decide +kernel
private theorem c439 : cn header 3700 chunk439=true := by decide +kernel
private theorem c440 : cn header 3707 chunk440=true := by decide +kernel
private theorem c441 : cn header 3714 chunk441=true := by decide +kernel
private theorem c442 : cn header 3722 chunk442=true := by decide +kernel
private theorem c443 : cn header 3728 chunk443=true := by decide +kernel
private theorem c444 : cn header 3736 chunk444=true := by decide +kernel
private theorem c445 : cn header 3743 chunk445=true := by decide +kernel
private theorem c446 : cn header 3752 chunk446=true := by decide +kernel
private theorem c447 : cn header 3757 chunk447=true := by decide +kernel
private theorem c448 : cn header 3763 chunk448=true := by decide +kernel
private theorem c449 : cn header 3771 chunk449=true := by decide +kernel
private theorem c450 : cn header 3781 chunk450=true := by decide +kernel
private theorem c451 : cn header 3786 chunk451=true := by decide +kernel
private theorem c452 : cn header 3791 chunk452=true := by decide +kernel
private theorem c453 : cn header 3798 chunk453=true := by decide +kernel
private theorem c454 : cn header 3804 chunk454=true := by decide +kernel
private theorem c455 : cn header 3812 chunk455=true := by decide +kernel
private theorem c456 : cn header 3820 chunk456=true := by decide +kernel
private theorem c457 : cn header 3827 chunk457=true := by decide +kernel
private theorem c458 : cn header 3833 chunk458=true := by decide +kernel
private theorem c459 : cn header 3838 chunk459=true := by decide +kernel
private theorem c460 : cn header 3844 chunk460=true := by decide +kernel
private theorem c461 : cn header 3849 chunk461=true := by decide +kernel
private theorem c462 : cn header 3854 chunk462=true := by decide +kernel
private theorem c463 : cn header 3862 chunk463=true := by decide +kernel
private theorem c464 : cn header 3867 chunk464=true := by decide +kernel
private theorem c465 : cn header 3873 chunk465=true := by decide +kernel
private theorem c466 : cn header 3880 chunk466=true := by decide +kernel
private theorem c467 : cn header 3885 chunk467=true := by decide +kernel
private theorem c468 : cn header 3891 chunk468=true := by decide +kernel
private theorem c469 : cn header 3898 chunk469=true := by decide +kernel
private theorem c470 : cn header 3904 chunk470=true := by decide +kernel
private theorem c471 : cn header 3909 chunk471=true := by decide +kernel
private theorem c472 : cn header 3915 chunk472=true := by decide +kernel
private theorem c473 : cn header 3921 chunk473=true := by decide +kernel
private theorem c474 : cn header 3927 chunk474=true := by decide +kernel
private theorem c475 : cn header 3932 chunk475=true := by decide +kernel
private theorem c476 : cn header 3939 chunk476=true := by decide +kernel
private theorem c477 : cn header 3947 chunk477=true := by decide +kernel
private theorem c478 : cn header 3952 chunk478=true := by decide +kernel
private theorem c479 : cn header 3960 chunk479=true := by decide +kernel
private theorem c480 : cn header 3967 chunk480=true := by decide +kernel
private theorem c481 : cn header 3973 chunk481=true := by decide +kernel
private theorem c482 : cn header 3979 chunk482=true := by decide +kernel
private theorem c483 : cn header 3987 chunk483=true := by decide +kernel
private theorem c484 : cn header 3994 chunk484=true := by decide +kernel
private theorem c485 : cn header 4002 chunk485=true := by decide +kernel
private theorem c486 : cn header 4009 chunk486=true := by decide +kernel
private theorem c487 : cn header 4014 chunk487=true := by decide +kernel
private theorem c488 : cn header 4022 chunk488=true := by decide +kernel
private theorem c489 : cn header 4028 chunk489=true := by decide +kernel
private theorem c490 : cn header 4035 chunk490=true := by decide +kernel
private theorem c491 : cn header 4043 chunk491=true := by decide +kernel
private theorem c492 : cn header 4053 chunk492=true := by decide +kernel
private theorem c493 : cn header 4060 chunk493=true := by decide +kernel
private theorem c494 : cn header 4068 chunk494=true := by decide +kernel
private theorem c495 : cn header 4078 chunk495=true := by decide +kernel
private theorem c496 : cn header 4085 chunk496=true := by decide +kernel
private theorem c497 : cn header 4091 chunk497=true := by decide +kernel
private theorem c498 : cn header 4098 chunk498=true := by decide +kernel
private theorem c499 : cn header 4105 chunk499=true := by decide +kernel
private theorem c500 : cn header 4111 chunk500=true := by decide +kernel
private theorem c501 : cn header 4116 chunk501=true := by decide +kernel
private theorem c502 : cn header 4124 chunk502=true := by decide +kernel
private theorem c503 : cn header 4130 chunk503=true := by decide +kernel
private theorem c504 : cn header 4137 chunk504=true := by decide +kernel
private theorem c505 : cn header 4143 chunk505=true := by decide +kernel
private theorem c506 : cn header 4152 chunk506=true := by decide +kernel
private theorem c507 : cn header 4159 chunk507=true := by decide +kernel
private theorem c508 : cn header 4167 chunk508=true := by decide +kernel
private theorem c509 : cn header 4176 chunk509=true := by decide +kernel
private theorem c510 : cn header 4185 chunk510=true := by decide +kernel
private theorem c511 : cn header 4191 chunk511=true := by decide +kernel
private theorem c512 : cn header 4197 chunk512=true := by decide +kernel
private theorem c513 : cn header 4202 chunk513=true := by decide +kernel
private theorem c514 : cn header 4209 chunk514=true := by decide +kernel
private theorem c515 : cn header 4217 chunk515=true := by decide +kernel
private theorem c516 : cn header 4223 chunk516=true := by decide +kernel
private theorem c517 : cn header 4229 chunk517=true := by decide +kernel
private theorem c518 : cn header 4233 chunk518=true := by decide +kernel
private theorem c519 : cn header 4237 chunk519=true := by decide +kernel
private theorem c520 : cn header 4240 chunk520=true := by decide +kernel
private theorem c521 : cn header 4245 chunk521=true := by decide +kernel
private theorem c522 : cn header 4250 chunk522=true := by decide +kernel
private theorem c523 : cn header 4256 chunk523=true := by decide +kernel
private theorem c524 : cn header 4261 chunk524=true := by decide +kernel
private theorem c525 : cn header 4265 chunk525=true := by decide +kernel
private theorem c526 : cn header 4269 chunk526=true := by decide +kernel
private theorem c527 : cn header 4274 chunk527=true := by decide +kernel
private theorem c528 : cn header 4280 chunk528=true := by decide +kernel
private theorem c529 : cn header 4286 chunk529=true := by decide +kernel
private theorem c530 : cn header 4295 chunk530=true := by decide +kernel
private theorem c531 : cn header 4302 chunk531=true := by decide +kernel
private theorem c532 : cn header 4311 chunk532=true := by decide +kernel
private theorem c533 : cn header 4319 chunk533=true := by decide +kernel
private theorem c534 : cn header 4328 chunk534=true := by decide +kernel
private theorem c535 : cn header 4335 chunk535=true := by decide +kernel
private theorem c536 : cn header 4341 chunk536=true := by decide +kernel
private theorem c537 : cn header 4346 chunk537=true := by decide +kernel
private theorem c538 : cn header 4352 chunk538=true := by decide +kernel
private theorem c539 : cn header 4358 chunk539=true := by decide +kernel
private theorem c540 : cn header 4362 chunk540=true := by decide +kernel
private theorem c541 : cn header 4367 chunk541=true := by decide +kernel
private theorem c542 : cn header 4372 chunk542=true := by decide +kernel
private theorem c543 : cn header 4377 chunk543=true := by decide +kernel
private theorem c544 : cn header 4381 chunk544=true := by decide +kernel
private theorem c545 : cn header 4385 chunk545=true := by decide +kernel
private theorem c546 : cn header 4390 chunk546=true := by decide +kernel
private theorem c547 : cn header 4394 chunk547=true := by decide +kernel
private theorem c548 : cn header 4399 chunk548=true := by decide +kernel
private theorem c549 : cn header 4404 chunk549=true := by decide +kernel
private theorem c550 : cn header 4409 chunk550=true := by decide +kernel
private theorem c551 : cn header 4415 chunk551=true := by decide +kernel
private theorem c552 : cn header 4422 chunk552=true := by decide +kernel
private theorem c553 : cn header 4430 chunk553=true := by decide +kernel
private theorem c554 : cn header 4435 chunk554=true := by decide +kernel
private theorem c555 : cn header 4440 chunk555=true := by decide +kernel
private theorem c556 : cn header 4445 chunk556=true := by decide +kernel
private theorem c557 : cn header 4451 chunk557=true := by decide +kernel
private theorem c558 : cn header 4459 chunk558=true := by decide +kernel
private theorem c559 : cn header 4470 chunk559=true := by decide +kernel
private theorem c560 : cn header 4477 chunk560=true := by decide +kernel
private theorem c561 : cn header 4482 chunk561=true := by decide +kernel
private theorem c562 : cn header 4489 chunk562=true := by decide +kernel
private theorem c563 : cn header 4498 chunk563=true := by decide +kernel
private theorem c564 : cn header 4505 chunk564=true := by decide +kernel
private theorem c565 : cn header 4511 chunk565=true := by decide +kernel
private theorem c566 : cn header 4517 chunk566=true := by decide +kernel
private theorem c567 : cn header 4523 chunk567=true := by decide +kernel
private theorem c568 : cn header 4528 chunk568=true := by decide +kernel
private theorem c569 : cn header 4533 chunk569=true := by decide +kernel
private theorem c570 : cn header 4539 chunk570=true := by decide +kernel
private theorem c571 : cn header 4548 chunk571=true := by decide +kernel
private theorem c572 : cn header 4554 chunk572=true := by decide +kernel
private theorem c573 : cn header 4561 chunk573=true := by decide +kernel
private theorem c574 : cn header 4567 chunk574=true := by decide +kernel
private theorem c575 : cn header 4574 chunk575=true := by decide +kernel
private theorem c576 : cn header 4580 chunk576=true := by decide +kernel
private theorem c577 : cn header 4586 chunk577=true := by decide +kernel
private theorem c578 : cn header 4593 chunk578=true := by decide +kernel
private theorem c579 : cn header 4599 chunk579=true := by decide +kernel
private theorem c580 : cn header 4604 chunk580=true := by decide +kernel
private theorem c581 : cn header 4611 chunk581=true := by decide +kernel
private theorem c582 : cn header 4616 chunk582=true := by decide +kernel
private theorem c583 : cn header 4623 chunk583=true := by decide +kernel
private theorem c584 : cn header 4629 chunk584=true := by decide +kernel
private theorem c585 : cn header 4637 chunk585=true := by decide +kernel
private theorem c586 : cn header 4645 chunk586=true := by decide +kernel
private theorem c587 : cn header 4652 chunk587=true := by decide +kernel
private theorem c588 : cn header 4660 chunk588=true := by decide +kernel
private theorem c589 : cn header 4666 chunk589=true := by decide +kernel
private theorem c590 : cn header 4674 chunk590=true := by decide +kernel
private theorem c591 : cn header 4680 chunk591=true := by decide +kernel
private theorem c592 : cn header 4688 chunk592=true := by decide +kernel
private theorem c593 : cn header 4695 chunk593=true := by decide +kernel
private theorem c594 : cn header 4701 chunk594=true := by decide +kernel
private theorem c595 : cn header 4708 chunk595=true := by decide +kernel
private theorem c596 : cn header 4715 chunk596=true := by decide +kernel
private theorem c597 : cn header 4723 chunk597=true := by decide +kernel
private theorem c598 : cn header 4732 chunk598=true := by decide +kernel
private theorem c599 : cn header 4740 chunk599=true := by decide +kernel
private theorem c600 : cn header 4748 chunk600=true := by decide +kernel
private theorem c601 : cn header 4755 chunk601=true := by decide +kernel
private theorem c602 : cn header 4761 chunk602=true := by decide +kernel
private theorem c603 : cn header 4764 chunk603=true := by decide +kernel
private theorem c604 : cn header 4768 chunk604=true := by decide +kernel
private theorem c605 : cn header 4773 chunk605=true := by decide +kernel
private theorem c606 : cn header 4777 chunk606=true := by decide +kernel
private theorem c607 : cn header 4781 chunk607=true := by decide +kernel
private theorem c608 : cn header 4788 chunk608=true := by decide +kernel
private theorem c609 : cn header 4794 chunk609=true := by decide +kernel
private theorem c610 : cn header 4804 chunk610=true := by decide +kernel
private theorem c611 : cn header 4811 chunk611=true := by decide +kernel
private theorem c612 : cn header 4816 chunk612=true := by decide +kernel
private theorem c613 : cn header 4821 chunk613=true := by decide +kernel
private theorem c614 : cn header 4826 chunk614=true := by decide +kernel
private theorem c615 : cn header 4832 chunk615=true := by decide +kernel
private theorem c616 : cn header 4838 chunk616=true := by decide +kernel
private theorem c617 : cn header 4843 chunk617=true := by decide +kernel
private theorem c618 : cn header 4848 chunk618=true := by decide +kernel
private theorem c619 : cn header 4854 chunk619=true := by decide +kernel
private theorem c620 : cn header 4860 chunk620=true := by decide +kernel
private theorem partOK0 : GetOK header 0 Row314CompFiveGraph.part0.get := (append_get (a:=119) (append_get (a:=90) (append_get (a:=52) (append_get (a:=20) (check_get c0) (append_get (a:=18) (check_get c1) (check_get c2))) (append_get (a:=11) (check_get c3) (append_get (a:=15) (check_get c4) (check_get c5)))) (append_get (a:=14) (append_get (a:=4) (check_get c6) (append_get (a:=5) (check_get c7) (check_get c8))) (append_get (a:=4) (check_get c9) (append_get (a:=5) (check_get c10) (check_get c11))))) (append_get (a:=34) (append_get (a:=18) (append_get (a:=6) (check_get c12) (append_get (a:=6) (check_get c13) (check_get c14))) (append_get (a:=5) (check_get c15) (append_get (a:=5) (check_get c16) (check_get c17)))) (append_get (a:=16) (append_get (a:=5) (check_get c18) (append_get (a:=5) (check_get c19) (check_get c20))) (append_get (a:=6) (check_get c21) (append_get (a:=8) (check_get c22) (check_get c23))))))
private theorem partOK1 : GetOK header 189 Row314CompFiveGraph.part1.get := (append_get (a:=77) (append_get (a:=36) (append_get (a:=16) (append_get (a:=5) (check_get c24) (append_get (a:=5) (check_get c25) (check_get c26))) (append_get (a:=6) (check_get c27) (append_get (a:=5) (check_get c28) (check_get c29)))) (append_get (a:=23) (append_get (a:=7) (check_get c30) (append_get (a:=8) (check_get c31) (check_get c32))) (append_get (a:=7) (check_get c33) (append_get (a:=6) (check_get c34) (check_get c35))))) (append_get (a:=57) (append_get (a:=22) (append_get (a:=7) (check_get c36) (append_get (a:=10) (check_get c37) (check_get c38))) (append_get (a:=7) (check_get c39) (append_get (a:=17) (check_get c40) (check_get c41)))) (append_get (a:=43) (append_get (a:=16) (check_get c42) (append_get (a:=14) (check_get c43) (check_get c44))) (append_get (a:=10) (check_get c45) (append_get (a:=7) (check_get c46) (check_get c47))))))
private theorem partOK2 : GetOK header 388 Row314CompFiveGraph.part2.get := (append_get (a:=147) (append_get (a:=59) (append_get (a:=32) (append_get (a:=5) (check_get c48) (append_get (a:=9) (check_get c49) (check_get c50))) (append_get (a:=12) (check_get c51) (append_get (a:=6) (check_get c52) (check_get c53)))) (append_get (a:=44) (append_get (a:=17) (check_get c54) (append_get (a:=16) (check_get c55) (check_get c56))) (append_get (a:=10) (check_get c57) (append_get (a:=15) (check_get c58) (check_get c59))))) (append_get (a:=63) (append_get (a:=39) (append_get (a:=10) (check_get c60) (append_get (a:=12) (check_get c61) (check_get c62))) (append_get (a:=9) (check_get c63) (append_get (a:=8) (check_get c64) (check_get c65)))) (append_get (a:=31) (append_get (a:=8) (check_get c66) (append_get (a:=12) (check_get c67) (check_get c68))) (append_get (a:=14) (check_get c69) (append_get (a:=15) (check_get c70) (check_get c71))))))
private theorem partOK3 : GetOK header 674 Row314CompFiveGraph.part3.get := (append_get (a:=125) (append_get (a:=75) (append_get (a:=38) (append_get (a:=13) (check_get c72) (append_get (a:=11) (check_get c73) (check_get c74))) (append_get (a:=19) (check_get c75) (append_get (a:=9) (check_get c76) (check_get c77)))) (append_get (a:=27) (append_get (a:=7) (check_get c78) (append_get (a:=10) (check_get c79) (check_get c80))) (append_get (a:=7) (check_get c81) (append_get (a:=7) (check_get c82) (check_get c83))))) (append_get (a:=55) (append_get (a:=28) (append_get (a:=9) (check_get c84) (append_get (a:=9) (check_get c85) (check_get c86))) (append_get (a:=10) (check_get c87) (append_get (a:=9) (check_get c88) (check_get c89)))) (append_get (a:=22) (append_get (a:=9) (check_get c90) (append_get (a:=6) (check_get c91) (check_get c92))) (append_get (a:=9) (check_get c93) (append_get (a:=12) (check_get c94) (check_get c95))))))
private theorem partOK4 : GetOK header 906 Row314CompFiveGraph.part4.get := (append_get (a:=142) (append_get (a:=58) (append_get (a:=24) (append_get (a:=5) (check_get c96) (append_get (a:=6) (check_get c97) (check_get c98))) (append_get (a:=11) (check_get c99) (append_get (a:=13) (check_get c100) (check_get c101)))) (append_get (a:=54) (append_get (a:=19) (check_get c102) (append_get (a:=16) (check_get c103) (check_get c104))) (append_get (a:=13) (check_get c105) (append_get (a:=7) (check_get c106) (check_get c107))))) (append_get (a:=66) (append_get (a:=32) (append_get (a:=13) (check_get c108) (append_get (a:=7) (check_get c109) (check_get c110))) (append_get (a:=10) (check_get c111) (append_get (a:=15) (check_get c112) (check_get c113)))) (append_get (a:=31) (append_get (a:=12) (check_get c114) (append_get (a:=11) (check_get c115) (check_get c116))) (append_get (a:=10) (check_get c117) (append_get (a:=6) (check_get c118) (check_get c119))))))
private theorem partOK5 : GetOK header 1169 Row314CompFiveGraph.part5.get := (append_get (a:=159) (append_get (a:=70) (append_get (a:=38) (append_get (a:=10) (check_get c120) (append_get (a:=16) (check_get c121) (check_get c122))) (append_get (a:=9) (check_get c123) (append_get (a:=14) (check_get c124) (check_get c125)))) (append_get (a:=47) (append_get (a:=15) (check_get c126) (append_get (a:=17) (check_get c127) (check_get c128))) (append_get (a:=13) (check_get c129) (append_get (a:=13) (check_get c130) (check_get c131))))) (append_get (a:=83) (append_get (a:=37) (append_get (a:=12) (check_get c132) (append_get (a:=12) (check_get c133) (check_get c134))) (append_get (a:=17) (check_get c135) (append_get (a:=16) (check_get c136) (check_get c137)))) (append_get (a:=33) (append_get (a:=9) (check_get c138) (append_get (a:=10) (check_get c139) (check_get c140))) (append_get (a:=9) (check_get c141) (append_get (a:=9) (check_get c142) (check_get c143))))))
private theorem partOK6 : GetOK header 1479 Row314CompFiveGraph.part6.get := (append_get (a:=173) (append_get (a:=78) (append_get (a:=37) (append_get (a:=12) (check_get c144) (append_get (a:=14) (check_get c145) (check_get c146))) (append_get (a:=14) (check_get c147) (append_get (a:=14) (check_get c148) (check_get c149)))) (append_get (a:=45) (append_get (a:=13) (check_get c150) (append_get (a:=15) (check_get c151) (check_get c152))) (append_get (a:=15) (check_get c153) (append_get (a:=15) (check_get c154) (check_get c155))))) (append_get (a:=75) (append_get (a:=39) (append_get (a:=20) (check_get c156) (append_get (a:=9) (check_get c157) (check_get c158))) (append_get (a:=13) (check_get c159) (append_get (a:=12) (check_get c160) (check_get c161)))) (append_get (a:=26) (append_get (a:=8) (check_get c162) (append_get (a:=7) (check_get c163) (check_get c164))) (append_get (a:=9) (check_get c165) (append_get (a:=8) (check_get c166) (check_get c167))))))
private theorem partOK7 : GetOK header 1776 Row314CompFiveGraph.part7.get := (append_get (a:=98) (append_get (a:=44) (append_get (a:=22) (append_get (a:=7) (check_get c168) (append_get (a:=7) (check_get c169) (check_get c170))) (append_get (a:=7) (check_get c171) (append_get (a:=7) (check_get c172) (check_get c173)))) (append_get (a:=19) (append_get (a:=6) (check_get c174) (append_get (a:=7) (check_get c175) (check_get c176))) (append_get (a:=9) (check_get c177) (append_get (a:=8) (check_get c178) (check_get c179))))) (append_get (a:=96) (append_get (a:=55) (append_get (a:=18) (check_get c180) (append_get (a:=17) (check_get c181) (check_get c182))) (append_get (a:=11) (check_get c183) (append_get (a:=17) (check_get c184) (check_get c185)))) (append_get (a:=24) (append_get (a:=14) (check_get c186) (append_get (a:=6) (check_get c187) (check_get c188))) (append_get (a:=13) (check_get c189) (append_get (a:=6) (check_get c190) (check_get c191))))))
private theorem partOK8 : GetOK header 2017 Row314CompFiveGraph.part8.get := (append_get (a:=90) (append_get (a:=47) (append_get (a:=27) (append_get (a:=4) (check_get c192) (append_get (a:=7) (check_get c193) (check_get c194))) (append_get (a:=8) (check_get c195) (append_get (a:=5) (check_get c196) (check_get c197)))) (append_get (a:=23) (append_get (a:=7) (check_get c198) (append_get (a:=7) (check_get c199) (check_get c200))) (append_get (a:=10) (check_get c201) (append_get (a:=5) (check_get c202) (check_get c203))))) (append_get (a:=30) (append_get (a:=14) (append_get (a:=4) (check_get c204) (append_get (a:=5) (check_get c205) (check_get c206))) (append_get (a:=5) (check_get c207) (append_get (a:=6) (check_get c208) (check_get c209)))) (append_get (a:=13) (append_get (a:=5) (check_get c210) (append_get (a:=4) (check_get c211) (check_get c212))) (append_get (a:=5) (check_get c213) (append_get (a:=5) (check_get c214) (check_get c215))))))
private theorem partOK9 : GetOK header 2166 Row314CompFiveGraph.part9.get := (append_get (a:=67) (append_get (a:=32) (append_get (a:=18) (append_get (a:=6) (check_get c216) (append_get (a:=5) (check_get c217) (check_get c218))) (append_get (a:=5) (check_get c219) (append_get (a:=4) (check_get c220) (check_get c221)))) (append_get (a:=14) (append_get (a:=4) (check_get c222) (append_get (a:=5) (check_get c223) (check_get c224))) (append_get (a:=5) (check_get c225) (append_get (a:=7) (check_get c226) (check_get c227))))) (append_get (a:=38) (append_get (a:=22) (append_get (a:=10) (check_get c228) (append_get (a:=6) (check_get c229) (check_get c230))) (append_get (a:=6) (check_get c231) (append_get (a:=5) (check_get c232) (check_get c233)))) (append_get (a:=15) (append_get (a:=5) (check_get c234) (append_get (a:=5) (check_get c235) (check_get c236))) (append_get (a:=7) (check_get c237) (append_get (a:=8) (check_get c238) (check_get c239))))))
private theorem partOK10 : GetOK header 2307 Row314CompFiveGraph.part10.get := (append_get (a:=95) (append_get (a:=53) (append_get (a:=31) (append_get (a:=10) (check_get c240) (append_get (a:=12) (check_get c241) (check_get c242))) (append_get (a:=9) (check_get c243) (append_get (a:=6) (check_get c244) (check_get c245)))) (append_get (a:=21) (append_get (a:=10) (check_get c246) (append_get (a:=5) (check_get c247) (check_get c248))) (append_get (a:=5) (check_get c249) (append_get (a:=6) (check_get c250) (check_get c251))))) (append_get (a:=52) (append_get (a:=27) (append_get (a:=7) (check_get c252) (append_get (a:=11) (check_get c253) (check_get c254))) (append_get (a:=6) (check_get c255) (append_get (a:=14) (check_get c256) (check_get c257)))) (append_get (a:=20) (append_get (a:=9) (check_get c258) (append_get (a:=6) (check_get c259) (check_get c260))) (append_get (a:=7) (check_get c261) (append_get (a:=6) (check_get c262) (check_get c263))))))
private theorem partOK11 : GetOK header 2498 Row314CompFiveGraph.part11.get := (append_get (a:=80) (append_get (a:=44) (append_get (a:=25) (append_get (a:=8) (check_get c264) (append_get (a:=12) (check_get c265) (check_get c266))) (append_get (a:=6) (check_get c267) (append_get (a:=8) (check_get c268) (check_get c269)))) (append_get (a:=18) (append_get (a:=6) (check_get c270) (append_get (a:=5) (check_get c271) (check_get c272))) (append_get (a:=5) (check_get c273) (append_get (a:=6) (check_get c274) (check_get c275))))) (append_get (a:=41) (append_get (a:=21) (append_get (a:=8) (check_get c276) (append_get (a:=7) (check_get c277) (check_get c278))) (append_get (a:=7) (check_get c279) (append_get (a:=7) (check_get c280) (check_get c281)))) (append_get (a:=19) (append_get (a:=7) (check_get c282) (append_get (a:=6) (check_get c283) (check_get c284))) (append_get (a:=4) (check_get c285) (append_get (a:=6) (check_get c286) (check_get c287))))))
private theorem partOK12 : GetOK header 2657 Row314CompFiveGraph.part12.get := (append_get (a:=94) (append_get (a:=52) (append_get (a:=22) (append_get (a:=8) (check_get c288) (append_get (a:=7) (check_get c289) (check_get c290))) (append_get (a:=9) (check_get c291) (append_get (a:=9) (check_get c292) (check_get c293)))) (append_get (a:=24) (append_get (a:=10) (check_get c294) (append_get (a:=8) (check_get c295) (check_get c296))) (append_get (a:=6) (check_get c297) (append_get (a:=6) (check_get c298) (check_get c299))))) (append_get (a:=37) (append_get (a:=21) (append_get (a:=6) (check_get c300) (append_get (a:=9) (check_get c301) (check_get c302))) (append_get (a:=5) (check_get c303) (append_get (a:=6) (check_get c304) (check_get c305)))) (append_get (a:=17) (append_get (a:=5) (check_get c306) (append_get (a:=5) (check_get c307) (check_get c308))) (append_get (a:=7) (check_get c309) (append_get (a:=6) (check_get c310) (check_get c311))))))
private theorem partOK13 : GetOK header 2825 Row314CompFiveGraph.part13.get := (append_get (a:=95) (append_get (a:=43) (append_get (a:=14) (append_get (a:=5) (check_get c312) (append_get (a:=4) (check_get c313) (check_get c314))) (append_get (a:=8) (check_get c315) (append_get (a:=9) (check_get c316) (check_get c317)))) (append_get (a:=29) (append_get (a:=8) (check_get c318) (append_get (a:=10) (check_get c319) (check_get c320))) (append_get (a:=8) (check_get c321) (append_get (a:=7) (check_get c322) (check_get c323))))) (append_get (a:=49) (append_get (a:=24) (append_get (a:=7) (check_get c324) (append_get (a:=7) (check_get c325) (check_get c326))) (append_get (a:=8) (check_get c327) (append_get (a:=9) (check_get c328) (check_get c329)))) (append_get (a:=23) (append_get (a:=9) (check_get c330) (append_get (a:=7) (check_get c331) (check_get c332))) (append_get (a:=8) (check_get c333) (append_get (a:=8) (check_get c334) (check_get c335))))))
private theorem partOK14 : GetOK header 3015 Row314CompFiveGraph.part14.get := (append_get (a:=99) (append_get (a:=40) (append_get (a:=22) (append_get (a:=7) (check_get c336) (append_get (a:=8) (check_get c337) (check_get c338))) (append_get (a:=6) (check_get c339) (append_get (a:=5) (check_get c340) (check_get c341)))) (append_get (a:=30) (append_get (a:=8) (check_get c342) (append_get (a:=12) (check_get c343) (check_get c344))) (append_get (a:=8) (check_get c345) (append_get (a:=10) (check_get c346) (check_get c347))))) (append_get (a:=57) (append_get (a:=35) (append_get (a:=10) (check_get c348) (append_get (a:=9) (check_get c349) (check_get c350))) (append_get (a:=6) (check_get c351) (append_get (a:=7) (check_get c352) (check_get c353)))) (append_get (a:=22) (append_get (a:=7) (check_get c354) (append_get (a:=7) (check_get c355) (check_get c356))) (append_get (a:=8) (check_get c357) (append_get (a:=8) (check_get c358) (check_get c359))))))
private theorem partOK15 : GetOK header 3218 Row314CompFiveGraph.part15.get := (append_get (a:=62) (append_get (a:=29) (append_get (a:=16) (append_get (a:=7) (check_get c360) (append_get (a:=4) (check_get c361) (check_get c362))) (append_get (a:=5) (check_get c363) (append_get (a:=3) (check_get c364) (check_get c365)))) (append_get (a:=17) (append_get (a:=4) (check_get c366) (append_get (a:=8) (check_get c367) (check_get c368))) (append_get (a:=5) (check_get c369) (append_get (a:=6) (check_get c370) (check_get c371))))) (append_get (a:=44) (append_get (a:=15) (append_get (a:=6) (check_get c372) (append_get (a:=5) (check_get c373) (check_get c374))) (append_get (a:=9) (check_get c375) (append_get (a:=10) (check_get c376) (check_get c377)))) (append_get (a:=33) (append_get (a:=12) (check_get c378) (append_get (a:=11) (check_get c379) (check_get c380))) (append_get (a:=10) (check_get c381) (append_get (a:=6) (check_get c382) (check_get c383))))))
private theorem partOK16 : GetOK header 3380 Row314CompFiveGraph.part16.get := (append_get (a:=64) (append_get (a:=34) (append_get (a:=20) (append_get (a:=8) (check_get c384) (append_get (a:=7) (check_get c385) (check_get c386))) (append_get (a:=5) (check_get c387) (append_get (a:=5) (check_get c388) (check_get c389)))) (append_get (a:=16) (append_get (a:=5) (check_get c390) (append_get (a:=6) (check_get c391) (check_get c392))) (append_get (a:=6) (check_get c393) (append_get (a:=4) (check_get c394) (check_get c395))))) (append_get (a:=27) (append_get (a:=12) (append_get (a:=4) (check_get c396) (append_get (a:=4) (check_get c397) (check_get c398))) (append_get (a:=5) (check_get c399) (append_get (a:=5) (check_get c400) (check_get c401)))) (append_get (a:=17) (append_get (a:=6) (check_get c402) (append_get (a:=6) (check_get c403) (check_get c404))) (append_get (a:=5) (check_get c405) (append_get (a:=4) (check_get c406) (check_get c407))))))
private theorem partOK17 : GetOK header 3501 Row314CompFiveGraph.part17.get := (append_get (a:=69) (append_get (a:=32) (append_get (a:=14) (append_get (a:=4) (check_get c408) (append_get (a:=4) (check_get c409) (check_get c410))) (append_get (a:=5) (check_get c411) (append_get (a:=5) (check_get c412) (check_get c413)))) (append_get (a:=20) (append_get (a:=8) (check_get c414) (append_get (a:=6) (check_get c415) (check_get c416))) (append_get (a:=7) (check_get c417) (append_get (a:=5) (check_get c418) (check_get c419))))) (append_get (a:=34) (append_get (a:=17) (append_get (a:=7) (check_get c420) (append_get (a:=5) (check_get c421) (check_get c422))) (append_get (a:=5) (check_get c423) (append_get (a:=6) (check_get c424) (check_get c425)))) (append_get (a:=23) (append_get (a:=7) (check_get c426) (append_get (a:=9) (check_get c427) (check_get c428))) (append_get (a:=8) (check_get c429) (append_get (a:=11) (check_get c430) (check_get c431))))))
private theorem partOK18 : GetOK header 3652 Row314CompFiveGraph.part18.get := (append_get (a:=84) (append_get (a:=42) (append_get (a:=20) (append_get (a:=7) (check_get c432) (append_get (a:=6) (check_get c433) (check_get c434))) (append_get (a:=6) (check_get c435) (append_get (a:=9) (check_get c436) (check_get c437)))) (append_get (a:=20) (append_get (a:=6) (check_get c438) (append_get (a:=7) (check_get c439) (check_get c440))) (append_get (a:=8) (check_get c441) (append_get (a:=6) (check_get c442) (check_get c443))))) (append_get (a:=45) (append_get (a:=21) (append_get (a:=7) (check_get c444) (append_get (a:=9) (check_get c445) (check_get c446))) (append_get (a:=6) (check_get c447) (append_get (a:=8) (check_get c448) (check_get c449)))) (append_get (a:=17) (append_get (a:=5) (check_get c450) (append_get (a:=5) (check_get c451) (check_get c452))) (append_get (a:=6) (check_get c453) (append_get (a:=8) (check_get c454) (check_get c455))))))
private theorem partOK19 : GetOK header 3820 Row314CompFiveGraph.part19.get := (append_get (a:=71) (append_get (a:=34) (append_get (a:=18) (append_get (a:=7) (check_get c456) (append_get (a:=6) (check_get c457) (check_get c458))) (append_get (a:=6) (check_get c459) (append_get (a:=5) (check_get c460) (check_get c461)))) (append_get (a:=19) (append_get (a:=8) (check_get c462) (append_get (a:=5) (check_get c463) (check_get c464))) (append_get (a:=7) (check_get c465) (append_get (a:=5) (check_get c466) (check_get c467))))) (append_get (a:=36) (append_get (a:=18) (append_get (a:=7) (check_get c468) (append_get (a:=6) (check_get c469) (check_get c470))) (append_get (a:=6) (check_get c471) (append_get (a:=6) (check_get c472) (check_get c473)))) (append_get (a:=20) (append_get (a:=5) (check_get c474) (append_get (a:=7) (check_get c475) (check_get c476))) (append_get (a:=5) (check_get c477) (append_get (a:=8) (check_get c478) (check_get c479))))))
private theorem partOK20 : GetOK header 3967 Row314CompFiveGraph.part20.get := (append_get (a:=86) (append_get (a:=42) (append_get (a:=20) (append_get (a:=6) (check_get c480) (append_get (a:=6) (check_get c481) (check_get c482))) (append_get (a:=7) (check_get c483) (append_get (a:=8) (check_get c484) (check_get c485)))) (append_get (a:=19) (append_get (a:=5) (check_get c486) (append_get (a:=8) (check_get c487) (check_get c488))) (append_get (a:=7) (check_get c489) (append_get (a:=8) (check_get c490) (check_get c491))))) (append_get (a:=45) (append_get (a:=25) (append_get (a:=7) (check_get c492) (append_get (a:=8) (check_get c493) (check_get c494))) (append_get (a:=7) (check_get c495) (append_get (a:=6) (check_get c496) (check_get c497)))) (append_get (a:=18) (append_get (a:=7) (check_get c498) (append_get (a:=6) (check_get c499) (check_get c500))) (append_get (a:=8) (check_get c501) (append_get (a:=6) (check_get c502) (check_get c503))))))
private theorem partOK21 : GetOK header 4137 Row314CompFiveGraph.part21.get := (append_get (a:=86) (append_get (a:=48) (append_get (a:=22) (append_get (a:=6) (check_get c504) (append_get (a:=9) (check_get c505) (check_get c506))) (append_get (a:=8) (check_get c507) (append_get (a:=9) (check_get c508) (check_get c509)))) (append_get (a:=17) (append_get (a:=6) (check_get c510) (append_get (a:=6) (check_get c511) (check_get c512))) (append_get (a:=7) (check_get c513) (append_get (a:=8) (check_get c514) (check_get c515))))) (append_get (a:=27) (append_get (a:=14) (append_get (a:=6) (check_get c516) (append_get (a:=4) (check_get c517) (check_get c518))) (append_get (a:=3) (check_get c519) (append_get (a:=5) (check_get c520) (check_get c521)))) (append_get (a:=15) (append_get (a:=6) (check_get c522) (append_get (a:=5) (check_get c523) (check_get c524))) (append_get (a:=4) (check_get c525) (append_get (a:=5) (check_get c526) (check_get c527))))))
private theorem partOK22 : GetOK header 4280 Row314CompFiveGraph.part22.get := (append_get (a:=82) (append_get (a:=48) (append_get (a:=22) (append_get (a:=6) (check_get c528) (append_get (a:=9) (check_get c529) (check_get c530))) (append_get (a:=9) (check_get c531) (append_get (a:=8) (check_get c532) (check_get c533)))) (append_get (a:=18) (append_get (a:=7) (check_get c534) (append_get (a:=6) (check_get c535) (check_get c536))) (append_get (a:=6) (check_get c537) (append_get (a:=6) (check_get c538) (check_get c539))))) (append_get (a:=28) (append_get (a:=15) (append_get (a:=5) (check_get c540) (append_get (a:=5) (check_get c541) (check_get c542))) (append_get (a:=4) (check_get c543) (append_get (a:=4) (check_get c544) (check_get c545)))) (append_get (a:=14) (append_get (a:=4) (check_get c546) (append_get (a:=5) (check_get c547) (check_get c548))) (append_get (a:=5) (check_get c549) (append_get (a:=6) (check_get c550) (check_get c551))))))
private theorem partOK23 : GetOK header 4422 Row314CompFiveGraph.part23.get := (append_get (a:=83) (append_get (a:=37) (append_get (a:=18) (append_get (a:=8) (check_get c552) (append_get (a:=5) (check_get c553) (check_get c554))) (append_get (a:=5) (check_get c555) (append_get (a:=6) (check_get c556) (check_get c557)))) (append_get (a:=23) (append_get (a:=11) (check_get c558) (append_get (a:=7) (check_get c559) (check_get c560))) (append_get (a:=7) (check_get c561) (append_get (a:=9) (check_get c562) (check_get c563))))) (append_get (a:=34) (append_get (a:=18) (append_get (a:=6) (check_get c564) (append_get (a:=6) (check_get c565) (check_get c566))) (append_get (a:=5) (check_get c567) (append_get (a:=5) (check_get c568) (check_get c569)))) (append_get (a:=22) (append_get (a:=9) (check_get c570) (append_get (a:=6) (check_get c571) (check_get c572))) (append_get (a:=6) (check_get c573) (append_get (a:=7) (check_get c574) (check_get c575))))))
private theorem partOK24 : GetOK header 4580 Row314CompFiveGraph.part24.get := (append_get (a:=80) (append_get (a:=36) (append_get (a:=19) (append_get (a:=6) (check_get c576) (append_get (a:=7) (check_get c577) (check_get c578))) (append_get (a:=5) (check_get c579) (append_get (a:=7) (check_get c580) (check_get c581)))) (append_get (a:=21) (append_get (a:=7) (check_get c582) (append_get (a:=6) (check_get c583) (check_get c584))) (append_get (a:=8) (check_get c585) (append_get (a:=7) (check_get c586) (check_get c587))))) (append_get (a:=41) (append_get (a:=20) (append_get (a:=6) (check_get c588) (append_get (a:=8) (check_get c589) (check_get c590))) (append_get (a:=8) (check_get c591) (append_get (a:=7) (check_get c592) (check_get c593)))) (append_get (a:=22) (append_get (a:=7) (check_get c594) (append_get (a:=7) (check_get c595) (check_get c596))) (append_get (a:=9) (check_get c597) (append_get (a:=8) (check_get c598) (check_get c599))))))
private theorem partOK25 : GetOK header 4748 Row314CompFiveGraph.part25.get := (append_get (a:=56) (append_get (a:=25) (append_get (a:=13) (append_get (a:=7) (check_get c600) (check_get c601)) (append_get (a:=3) (check_get c602) (append_get (a:=4) (check_get c603) (check_get c604)))) (append_get (a:=8) (append_get (a:=4) (check_get c605) (check_get c606)) (append_get (a:=7) (check_get c607) (append_get (a:=6) (check_get c608) (check_get c609))))) (append_get (a:=28) (append_get (a:=12) (append_get (a:=7) (check_get c610) (check_get c611)) (append_get (a:=5) (check_get c612) (append_get (a:=5) (check_get c613) (check_get c614)))) (append_get (a:=16) (append_get (a:=6) (check_get c615) (append_get (a:=5) (check_get c616) (check_get c617))) (append_get (a:=6) (check_get c618) (append_get (a:=6) (check_get c619) (check_get c620))))))
private theorem bookOK : GetOK header 0 Row314CompFiveGraph.book.get := (append_get (a:=2825) (append_get (a:=1479) (append_get (a:=674) (append_get (a:=189) partOK0 (append_get (a:=199) partOK1 partOK2)) (append_get (a:=232) partOK3 (append_get (a:=263) partOK4 partOK5))) (append_get (a:=687) (append_get (a:=297) partOK6 (append_get (a:=241) partOK7 partOK8)) (append_get (a:=332) (append_get (a:=141) partOK9 partOK10) (append_get (a:=159) partOK11 partOK12)))) (append_get (a:=995) (append_get (a:=555) (append_get (a:=190) partOK13 (append_get (a:=203) partOK14 partOK15)) (append_get (a:=121) partOK16 (append_get (a:=151) partOK17 partOK18))) (append_get (a:=460) (append_get (a:=147) partOK19 (append_get (a:=170) partOK20 partOK21)) (append_get (a:=300) (append_get (a:=142) partOK22 partOK23) (append_get (a:=168) partOK24 partOK25)))))

private theorem header150_checked : header 150=some origin150 := by rfl
private theorem header153_checked : header 153=some origin153 := by rfl
private theorem header384_checked : header 384=some origin384 := by rfl
private theorem header1453_checked : header 1453=some origin1453 := by rfl
private theorem used_cases_scoped {i u t : ℕ}
    (hit : Row314AffineTerminals.Terminal Row314CompFiveGraph.book.get header i u (caller t)) :
    Cases i u t :=
  terminal_cases bookOK header150_checked header153_checked header384_checked header1453_checked hit t rfl
private abbrev Used := Terminal Row314CompFiveGraph.book.get header
private def first (t : ℕ) := 4347261294323073055008700114+4700303586661678231257612288*t
private def second (t : ℕ) := 458500214635636611270443410+495735143905723875952951296*t
private def owner (t : ℕ) := 24855346+26873856*t
private def n1453 : Node := ⟨⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩,12,[384],[⟨⟨⟨17875665298,19327352832⟩,31,false⟩,none⟩,⟨⟨⟨143005322386,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨80440493842,86973087744⟩,30,false⟩,none⟩,⟨⟨⟨160880987026,173946175488⟩,31,false⟩,none⟩,⟨⟨⟨7722287378578,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨4343786623378,4696546738176⟩,31,false⟩,none⟩,⟨⟨⟨34750292987026,37572373905408⟩,34,true⟩,none⟩,⟨⟨⟨241321479058,260919263232⟩,30,true⟩,none⟩,⟨⟨⟨2895857749810,3131031158784⟩,32,false⟩,some 0⟩,⟨⟨⟨50903749522,55037657088⟩,23,true⟩,none⟩]⟩
private theorem lookup1453 : Row314CompFiveGraph.book.get 1453=some n1453 := by rfl
private def n384 : Node := ⟨⟨⟨1197874,1492992⟩,102680037370152751596709323114025⟩,11,[153, 126, 127],[⟨⟨⟨496222634386,618475290624⟩,36,false⟩,none⟩,⟨⟨⟨1627858352115730,2028908190892032⟩,35,false⟩,none⟩,⟨⟨⟨964656801253810,1202315964973056⟩,39,true⟩,some 0⟩,⟨⟨⟨180873150263218,225434243432448⟩,35,true⟩,some 1⟩,⟨⟨⟨88316967826,110075314176⟩,24,false⟩,none⟩,⟨⟨⟨11304571882258,14089640214528⟩,31,true⟩,none⟩,⟨⟨⟨992445268114,1236950581248⟩,37,false⟩,none⟩,⟨⟨⟨129370546,161243136⟩,13,false⟩,some 2⟩,⟨⟨⟨484592338,603979776⟩,26,false⟩,none⟩,⟨⟨⟨3876738706,4831838208⟩,29,true⟩,none⟩,⟨⟨⟨17036434,21233664⟩,18,false⟩,none⟩]⟩
private theorem lookup384 : Row314CompFiveGraph.book.get 384=some n384 := by rfl
private def n153 : Node := ⟨⟨⟨1286578,1492992⟩,127504151657738147677151⟩,11,[87, 150, 11],[⟨⟨⟨2081907730,2415919104⟩,28,false⟩,none⟩,⟨⟨⟨599589426322,695784701952⟩,33,false⟩,none⟩,⟨⟨⟨31618973746,36691771392⟩,24,false⟩,some 0⟩,⟨⟨⟨7026438610,8153726976⟩,25,true⟩,none⟩,⟨⟨⟨63237948850,73383542784⟩,25,true⟩,some 1⟩,⟨⟨⟨5269829266,6115295232⟩,23,true⟩,none⟩,⟨⟨⟨138950578,161243136⟩,13,true⟩,some 2⟩]⟩
private theorem lookup153 : Row314CompFiveGraph.book.get 153=some n153 := by rfl
private def n150 : Node := ⟨⟨⟨779698,1492992⟩,2594075858162648654⟩,11,[96],[⟨⟨⟨1261687186,2415919104⟩,28,false⟩,none⟩,⟨⟨⟨10093497490,19327352832⟩,31,true⟩,none⟩,⟨⟨⟨4258194130,8153726976⟩,25,false⟩,none⟩,⟨⟨⟨161495955154,309237645312⟩,35,true⟩,none⟩,⟨⟨⟨26162344757170,50096498540544⟩,36,true⟩,some 0⟩,⟨⟨⟨306589977298,587068342272⟩,28,false⟩,none⟩,⟨⟨⟨726731797906,1391569403904⟩,34,false⟩,none⟩,⟨⟨⟨15140245906,28991029248⟩,30,true⟩,none⟩,⟨⟨⟨29570770,56623104⟩,21,false⟩,none⟩]⟩
private theorem lookup150 : Row314CompFiveGraph.book.get 150=some n150 := by rfl
private def n87 : Node := ⟨⟨⟨15922,124416⟩,5435931856⟩,9,[],[⟨⟨⟨28306,221184⟩,13,false⟩,none⟩,⟨⟨⟨226450,1769472⟩,16,true⟩,none⟩,⟨⟨⟨127378,995328⟩,12,false⟩,none⟩,⟨⟨⟨1019026,7962624⟩,15,true⟩,none⟩,⟨⟨⟨9661906,75497472⟩,23,false⟩,none⟩,⟨⟨⟨380350663570,2972033482752⟩,24,false⟩,none⟩,⟨⟨⟨13692623888530,106993205379072⟩,26,true⟩,none⟩,⟨⟨⟨5409431659666,42268920643584⟩,31,true⟩,none⟩,⟨⟨⟨1352357914258,10567230160896⟩,29,false⟩,none⟩,⟨⟨⟨89044142482,695784701952⟩,33,true⟩,none⟩,⟨⟨⟨86550907006738,676302730297344⟩,35,false⟩,none⟩,⟨⟨⟨19233534890386,150289495621632⟩,36,true⟩,none⟩,⟨⟨⟨9893793682,77309411328⟩,33,true⟩,none⟩]⟩
private theorem lookup87 : Row314CompFiveGraph.book.get 87=some n87 := by rfl
private def e1453_8 : Edge := ⟨⟨⟨2895857749810,3131031158784⟩,32,false⟩,some 0⟩
private def d1453_8 : Claim := ⟨⟨1197874,1492992⟩,102680037370152751596709323114025⟩
private theorem via1453_8 (u c : ℕ)
    (hit : Used 384 (1939633+2097152*u) c) : Used 1453 u c := by
  apply Terminal.via lookup1453 (show e1453_8 ∈ n1453.edges by simp [e1453_8,n1453])
    (k:=0) (d:=d1453_8) (j:=384) (by rfl) (by rfl) (by simp [n1453]) (by rfl)
  exact hit
private def e384_2 : Edge := ⟨⟨⟨964656801253810,1202315964973056⟩,39,true⟩,some 0⟩
private def d384_2 : Claim := ⟨⟨1286578,1492992⟩,127504151657738147677151⟩
private theorem via384_2 (u c : ℕ)
    (hit : Used 153 (646123221+805306368*u) c) : Used 384 u c := by
  apply Terminal.via lookup384 (show e384_2 ∈ n384.edges by simp [e384_2,n384])
    (k:=0) (d:=d384_2) (j:=153) (by rfl) (by rfl) (by simp [n384]) (by rfl)
  exact hit
private def e153_4 : Edge := ⟨⟨⟨63237948850,73383542784⟩,25,true⟩,some 1⟩
private def d153_4 : Claim := ⟨⟨779698,1492992⟩,2594075858162648654⟩
private theorem via153_4 (u c : ℕ)
    (hit : Used 150 (42356+49152*u) c) : Used 153 u c := by
  apply Terminal.via lookup153 (show e153_4 ∈ n153.edges by simp [e153_4,n153])
    (k:=1) (d:=d153_4) (j:=150) (by rfl) (by rfl) (by simp [n153]) (by rfl)
  exact hit
private def e153_2 : Edge := ⟨⟨⟨31618973746,36691771392⟩,24,false⟩,some 0⟩
private def d153_2 : Claim := ⟨⟨15922,124416⟩,5435931856⟩
private theorem via153_2 (u c : ℕ)
    (hit : Used 87 (254139+294912*u) c) : Used 153 u c := by
  apply Terminal.via lookup153 (show e153_2 ∈ n153.edges by simp [e153_2,n153])
    (k:=0) (d:=d153_2) (j:=87) (by rfl) (by rfl) (by simp [n153]) (by rfl)
  exact hit
private def callerEdge : Edge := ⟨⟨⟨15140245906,28991029248⟩,30,true⟩,none⟩
private theorem caller_used (t : ℕ) : Used 1453 t (caller t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  have hit := Terminal.primitive (header:=header) lookup150
    (show callerEdge ∈ n150.edges by simp [callerEdge,n150])
    (show callerEdge.prior=none by rfl) (u:=(76775397094498264436+83010348331692982272*t))
  convert hit using 1 <;> (try dsimp [caller,callerEdge,value]) <;> ring
private def firstEdge : Edge := ⟨⟨⟨29570770,56623104⟩,21,false⟩,none⟩
private theorem first_used (t : ℕ) : Used 1453 t (first t) := by
  apply via1453_8
  apply via384_2
  apply via153_4
  have hit := Terminal.primitive (header:=header) lookup150
    (show firstEdge ∈ n150.edges by simp [firstEdge,n150])
    (show firstEdge.prior=none by rfl) (u:=(76775397094498264436+83010348331692982272*t))
  convert hit using 1 <;> (try dsimp [first,firstEdge,value]) <;> ring
private def secondEdge : Edge := ⟨⟨⟨127378,995328⟩,12,false⟩,none⟩
private theorem second_used (t : ℕ) : Used 1453 t (second t) := by
  apply via1453_8
  apply via384_2
  apply via153_2
  have hit := Terminal.primitive (header:=header) lookup87
    (show secondEdge ∈ n87.edges by simp [secondEdge,n87])
    (show secondEdge.prior=none by rfl) (u:=(460652382566989586619+498062089990157893632*t))
  convert hit using 1 <;> (try dsimp [second,secondEdge,value]) <;> ring
private theorem first384 (t : ℕ) : Used 384 (parameter384 t) (first t) := by
  apply via384_2
  apply via153_4
  have hit := Terminal.primitive (header:=header) lookup150
    (show firstEdge ∈ n150.edges by simp [firstEdge,n150])
    (show firstEdge.prior=none by rfl) (u:=parameter150 t)
  convert hit using 1 <;> (try dsimp [first,firstEdge,value,parameter150,parameter384]) <;> ring

private theorem second384 (t : ℕ) : Used 384 (parameter384 t) (second t) := by
  apply via384_2
  apply via153_2
  have hit := Terminal.primitive (header:=header) lookup87
    (show secondEdge ∈ n87.edges by simp [secondEdge,n87])
    (show secondEdge.prior=none by rfl)
    (u:=460652382566989586619+498062089990157893632*t)
  convert hit using 1 <;> (try dsimp [second,secondEdge,value,parameter384]) <;> ring

private theorem selected_facts {i u t : ℕ} {d : Claim}
    (used : Used i u (caller t)) (hdr : header i=some d)
    (phase : value d.form u%2304=2098) :
    Used i u (first t) ∧ Used i u (second t) ∧ 2^35*value d.form u ≤ second t := by
  rcases used_cases_scoped used with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [header150_checked] at hdr
    have hd : d=origin150 := (Option.some.inj hdr).symm
    rw [hd] at phase
    dsimp [value,origin150,parameter150] at phase
    omega
  · rw [header153_checked] at hdr
    have hd : d=origin153 := (Option.some.inj hdr).symm
    rw [hd] at phase
    dsimp [value,origin153,parameter153] at phase
    omega
  · rw [header384_checked] at hdr
    have hd : d=origin384 := (Option.some.inj hdr).symm
    refine ⟨first384 t,second384 t,?_⟩
    rw [hd]
    dsimp [value,origin384,parameter384,second]
    omega
  · rw [header1453_checked] at hdr
    have hd : d=origin1453 := (Option.some.inj hdr).symm
    refine ⟨?_,?_,?_⟩
    · simpa [parameter1453] using first_used t
    · simpa [parameter1453] using second_used t
    · rw [hd]
      dsimp [value,origin1453,parameter1453,second]
      omega
private theorem numerical (t : ℕ) :
    0<second t ∧ second t<first t ∧ first t<caller t ∧
    first t%9=1 ∧ second t%9=1 ∧
    caller t%576=82 ∧ caller t%147456≠65170 ∧
    first t%576=82 ∧ first t%147456≠65170 ∧
    second t%576=82 ∧ second t%147456≠65170 ∧
    2^35*owner t ≤ second t ∧
    caller t≤11963091641095531612990885141314414153*owner t := by
  dsimp [caller,first,second,owner]
  omega
open AffineHelperChain (Chain Hop)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
private def cf : Form := ⟨2225797782693413404164454470034,2406555436370779254403897491456⟩
private def ff : Form := ⟨4347261294323073055008700114,4700303586661678231257612288⟩
private def sf : Form := ⟨458500214635636611270443410,495735143905723875952951296⟩
private def certificate : Chain := ⟨cf,93,[⟨ff,false,84,84⟩,⟨sf,false,76,76⟩],93⟩
private theorem certificate_valid : certificate.Valid := by decide +kernel
private theorem comparison {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (q1 : Q P (first t)) (q2 : Q P (second t)) : Q P (caller t) := by
  apply Chain.sound (C:=certificate) inv certificate_valid t
  intro g mem
  simp only [certificate,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact q1
  · exact q2
open ThreeHeightSixGateCertificates (Gate)
open Row314FootRank (Foot CompanionBook)
private def avoids (m r : ℕ) (gs : List Gate) : Bool := gs.all fun g =>
  decide (r % Nat.gcd m g.form.slope ≠ g.form.constant % Nat.gcd m g.form.slope)

private theorem all_foot_checks {gs : List Gate} (known : CompanionBook gs) :
    avoids 2406555436370779254403897491456 2225797782693413404164454470034 gs=true := by
  cases known <;> decide +kernel

private theorem hull_apart {m r b s a : ℕ}
    (apart : r % Nat.gcd m s ≠ a % Nat.gcd m s)
    (phase : b % m=r) (hit : b % s=a % s) : False := by
  have eq₁ : b % Nat.gcd m s=r % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) phase
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m s)] at e
    exact e
  have eq₂ : b % Nat.gcd m s=a % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

private theorem no_foot_of {m r b : ℕ}
    (checks : ∀ gs, CompanionBook gs → avoids m r gs=true)
    (phase : b % m=r) : ¬Foot b := by
  rintro ⟨gs,known,g,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp (checks gs known) g mem)
  exact hull_apart apart phase hit

private theorem caller_not_foot (t : ℕ) : ¬Foot (caller t) := by
  apply no_foot_of (fun _ h => all_foot_checks h)
  unfold caller
  omega
open Row314CommonRank (Guard Below parent)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BatchSiblingCircuits (stock)
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private unmarked_unshielded no_shield from Collatz.Community.Ledger.Row314CrossBranch3247Payment
private abbrev Base (extra : ℕ → Prop) :=
  Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep extra
private noncomputable abbrev Mark (extra : ℕ → Prop) :=
  Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
private noncomputable abbrev price (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra

private theorem marked_helpers {extra : ℕ → Prop}
    (includes : ∀ h,Row314BatchPointed.Extra h → extra h) (t : ℕ)
    (marked : Mark extra (caller t)) : Mark extra (first t) ∧ Mark extra (second t) := by
  obtain ⟨_,h,guard,base,five,⟨z,chosen,used,cap⟩,_⟩ := marked
  obtain ⟨contact,selected,hdr,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  have physical : value z.claim.form z.parameter=parent h :=
    address.trans (by unfold parent; omega)
  have phase : value z.claim.form z.parameter%2304=2098 := by
    rw [physical]
    unfold parent
    omega
  obtain ⟨uf,us,budget⟩ := selected_facts used hdr phase
  have big : 2^35*parent h ≤ second t := by simpa only [physical] using budget
  obtain ⟨sp,sf,fc,fu,su,co,cs,fo,fs,so,ss,_,_⟩ := numerical t
  have old : Row314BatchPointed.Residual h :=
    ⟨base.1,base.2.1,base.2.2.1,base.2.2.2.1,fun p => base.2.2.2.2 (includes h p)⟩
  have qualifies (c : ℕ) (own : OwnOne c) (term : Used z.index z.parameter c)
      (large : 2^35*parent h ≤ c) (small : c ≤ caller t) : Mark extra c := by
    refine ⟨own,h,guard,base,five,⟨z,chosen,term,small.trans cap⟩,?_⟩
    calc
      _ ≤ 2^65*parent h := Row314BatchSiblingCircuits.fiveUpper guard old five
      _ = 2^30*(2^35*parent h) := by norm_num [← Nat.mul_assoc]
      _ ≤ 2^30*c := Nat.mul_le_mul_left _ large
      _ ≤ _ := oneLower c own.1
  exact ⟨qualifies _ ⟨fo,fs⟩ uf (big.trans sf.le) fc.le,
    qualifies _ ⟨so,ss⟩ us big (sf.trans fc).le⟩

theorem caller_paid {extra P : ℕ → Prop}
    (includes : ∀ h,Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : Row314CommonRank.Below
      (Row314CostedPointed.weight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield
        Row314TwoFamilyIndependentPointed.Keep extra) P
      (2225797782693413404164454470034+2406555436370779254403897491456*t)) :
    ThreeLowPairRank.Q P
      (2225797782693413404164454470034+2406555436370779254403897491456*t) := by
  classical
  change Q P (caller t)
  change Below (price extra) P (caller t) at below
  obtain ⟨sp,sf,fc,fu,su,co,cs,fo,fs,so,ss,_,_⟩ := numerical t
  by_cases marked : Mark extra (caller t)
  · obtain ⟨m1,m2⟩ := marked_helpers includes t marked
    have wc : price extra (caller t)=caller t := Row314CostlyTerminalLift.at_discount marked
    have w1 : price extra (first t)=first t := Row314CostlyTerminalLift.at_discount m1
    have w2 : price extra (second t)=second t := Row314CostlyTerminalLift.at_discount m2
    have q1 := below (first t) (sp.trans sf) fu (by rw [w1,wc]; exact fc)
    have q2 := below (second t) sp su (by rw [w2,wc]; exact sf.trans fc)
    exact comparison inv t q1 q2
  · exact unmarked_unshielded inv ⟨co,cs⟩ (no_shield (caller_not_foot t)) marked below

#print axioms caller_paid
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem open_steps_iff_remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ h : ℕ, Row314CommonRank.Guard h → Row314BatchPointed.Callback h →
      ¬Row314CommonRank.Paid Row314BatchPointed.weight h →
      ¬Row314BatchSeedCriterion.Covered h →
      (¬∃ u : ℕ,Row314CommonRank.parent h=
        3897238274136643644007641497808658+4158527794048706551609934865235968*u) →
      (¬∃ t : ℕ,Row314CommonRank.parent h=
        2225797782693413404164454470034+2406555436370779254403897491456*t) →
      Row314CommonRank.Below Row314BatchPointed.weight ReachesOne (Row314CommonRank.parent h) →
      ThreeLowPairRank.Q ReachesOne (Row314CommonRank.parent h) := by
  apply Row314CrossBranch3247Payment.open_steps_iff_remaining.trans
  constructor
  · intro prior h guard callback unpaid uncovered priorCut _ below
    exact prior h guard callback unpaid uncovered priorCut below
  · intro remaining h guard callback unpaid uncovered priorCut below
    classical
    by_cases hit : ∃ t : ℕ,Row314CommonRank.parent h=
      2225797782693413404164454470034+2406555436370779254403897491456*t
    · obtain ⟨t,address⟩ := hit
      change ThreeLowPairRank.Q ReachesOne (Row314CommonRank.parent h)
      rw [address]
      apply caller_paid (extra:=Row314BatchPointed.Extra) (fun _ member => member) invariant t
      change Row314CommonRank.Below Row314BatchPointed.weight ReachesOne
        (2225797782693413404164454470034+2406555436370779254403897491456*t)
      simpa only [address] using below
    · exact remaining h guard callback unpaid uncovered priorCut hit below

#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314Owner60WholePayment

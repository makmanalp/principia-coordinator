import Collatz.Community.Ledger.ThreeCompanionSevenRank

namespace CollatzConjecture.ThreeHeightSixGateCertificates
open Function TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightFourNineRank (Nine)

set_option maxRecDepth 20000
set_option maxHeartbeats 2300000

structure Form where
  constant : ℕ
  slope : ℕ
  deriving DecidableEq

def value (f : Form) (k : ℕ) : ℕ := f.constant+f.slope*k

def upper (f : Form) : Form := ⟨9*f.constant-1,9*f.slope⟩

def endpoint (f : Form) (j : ℕ) : Form :=
  ⟨shortcutStep^[j] f.constant,shortcutSlope j f.constant*(f.slope/2^j)⟩

private theorem endpoint_value (f : Form) (j k : ℕ) (precise : 2^j∣f.slope) :
    shortcutStep^[j] (value f k)=value (endpoint f j) k := by
  obtain ⟨b,hb⟩:=precise
  have q : f.slope/2^j=b := by
    rw [hb,Nat.mul_comm, Nat.mul_div_cancel]
    exact Nat.two_pow_pos j
  unfold value endpoint
  dsimp only
  rw [q,show f.constant+f.slope*k=f.constant+2^j*(b*k) by rw [hb];ring,
    shortcutIterate_add_pow]
  ring

private theorem upper_value (f : Form) (k : ℕ) (pos : 0<f.constant) :
    value (upper f) k=9*value f k-1 := by
  unfold value upper
  dsimp only
  rw [Nat.mul_add]
  have h : (9*f.slope)*k=9*(f.slope*k) := by ring
  omega

private theorem mod_val (f : Form) (k m r : ℕ)
    (row : f.constant%m=r) (flat : f.slope%m=0) : value f k%m=r := by
  obtain ⟨u,hu⟩:=Nat.dvd_of_mod_eq_zero flat
  unfold value
  rw [hu,Nat.mul_assoc,Nat.add_mul_mod_self_left,row]

def Avoids (a b modulus residue : ℕ) : Prop :=
  a%(Nat.gcd b modulus)≠residue%(Nat.gcd b modulus)

instance (a b modulus residue : ℕ) : Decidable (Avoids a b modulus residue) := by
  unfold Avoids
  infer_instance

private theorem avoids_at {a b modulus residue : ℕ}
    (different : Avoids a b modulus residue) (k : ℕ) :
    (a+b*k)%modulus≠residue := by
  intro e
  let g := Nat.gcd b modulus
  have d1 : g∣b := Nat.gcd_dvd_left b modulus
  have d2 : g∣modulus := Nat.gcd_dvd_right b modulus
  obtain ⟨u,hu⟩ := d1
  apply different
  change a%g=residue%g
  calc
    _ = (a+b*k)%g := by rw [hu,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    _ = ((a+b*k)%modulus)%g := (Nat.mod_mod_of_dvd _ d2).symm
    _ = _ := by rw [e]

def Height6 (c : ℕ) : Prop :=
  c%144=91 ∧ 2^6∣3*c-1 ∧ ¬2^7∣3*c-1

def Safe (f : Form) : Prop :=
  (f.constant%288=244 ∧ f.slope%288=0 ∧ Avoids f.constant f.slope 1024 20) ∨
  (f.constant%144=91 ∧ f.slope%144=0 ∧ Avoids (3*f.constant) (3*f.slope) 64 1 ∧
    Avoids f.constant f.slope 82944 11035 ∧
    [1819,11035,57115,66331,93979,158491,167707,176923,241435].all
      (fun r => decide (Avoids f.constant f.slope 248832 r))=true) ∨
  (f.constant%288=82 ∧ f.slope%288=0 ∧ 278≤3*f.constant ∧
    Avoids (9*f.constant) (9*f.slope) 1024 2 ∧
    Avoids (3*f.constant) (3*f.slope) 512 22 ∧
    Avoids (3*f.constant) (3*f.slope) 4194304 278)

instance (f : Form) : Decidable (Safe f) := by
  unfold Safe
  infer_instance

theorem safe_at {f : Form} (safe : Safe f) (k : ℕ) :
    Cheap7 (value f k) ∧ ¬Height6 (value f k) ∧ value f k%9=1 := by
  let c:=value f k
  have mul (x : ℕ) : x*c=x*f.constant+(x*f.slope)*k := by
    unfold c value
    ring
  rcases safe with ⟨start,stride,a⟩|⟨start,stride,a,b,thin⟩|
    ⟨start,stride,big,a,b,d⟩
  · have row := mod_val f k _ _ start stride
    change c%288=244 at row
    have hm := avoids_at a k
    change c%1024≠20 at hm
    have low : ¬2^8∣56+72*(c/288) := by
      rintro ⟨u,hu⟩
      change 56+72*(c/288)=256*u at hu
      exact hm (by omega)
    exact ⟨Or.inl ⟨row,low⟩,by rintro ⟨bad,_,_⟩;omega,by omega⟩
  · have row := mod_val f k _ _ start stride
    change c%144=91 at row
    have sm := avoids_at a k
    rw [←mul 3] at sm
    have low : ¬2^6∣3*c-1 := by
      rintro ⟨u,hu⟩
      change 3*c-1=64*u at hu
      exact sm (by omega)
    have mark := avoids_at b k
    change c%82944≠11035 at mark
    have noNine : ¬ Nine c := by
      intro hit
      unfold Nine at hit
      exact (avoids_at (of_decide_eq_true (List.all_eq_true.mp thin _ hit)) k) rfl
    have under : ¬2^7∣3*c-1 := fun h => low ((by decide : (2:ℕ)^6∣2^7).trans h)
    exact ⟨Or.inr (Or.inl ⟨row,under,mark,noNine⟩),by rintro ⟨_,bad,_⟩;exact low bad,by omega⟩
  · have row := mod_val f k _ _ start stride
    change c%288=82 at row
    have am := avoids_at a k
    have bm := avoids_at b k
    have dm := avoids_at d k
    rw [←mul 9] at am
    rw [←mul 3] at bm dm
    have own : ¬2^6∣46+162*(c/288) := by
      rintro ⟨u,hu⟩
      change 46+162*(c/288)=64*u at hu
      exact am (by omega)
    have comp : ¬2^7∣56+216*(c/288) := by
      rintro ⟨u,hu⟩
      change 56+216*(c/288)=128*u at hu
      exact bm (by omega)
    have coll : 278≤3*c := by
      rw [mul 3]
      omega
    have seed : ¬2^22∣3*c-278 := by
      rintro ⟨u,hu⟩
      change 3*c-278=4194304*u at hu
      exact dm (by omega)
    exact ⟨Or.inr (Or.inr ⟨row,own,comp,seed⟩),by rintro ⟨bad,_,_⟩;omega,by omega⟩

structure Gate where
  form : Form
  clocks : ℕ
  backwards : Bool

def Gate.entry (g : Gate) : Form :=
  endpoint (if g.backwards then upper g.form else g.form) g.clocks

def Gate.exit (g : Gate) : Form :=
  endpoint (if g.backwards then g.form else upper g.form) g.clocks

def Gate.Valid (source : Form) (g : Gate) : Prop :=
  0<g.form.constant ∧ 2^g.clocks∣g.form.slope ∧ Safe g.form ∧
    g.form.constant≤2^34*source.constant ∧ g.form.slope≤2^34*source.slope

instance (source : Form) (g : Gate) : Decidable (g.Valid source) := by
  unfold Gate.Valid
  infer_instance

def connects : Form → List Gate → Form → Bool
  | x,[],y => decide (x=y)
  | x,g::gs,y => decide (x=g.entry) && connects g.exit gs y

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem endpoints_labels {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {j k : ℕ} (pos : 0<f.constant) (precise : 2^j∣f.slope) :
    (P (value f k) ↔ P (value (endpoint f j) k)) ∧
    (P (9*value f k-1) ↔ P (value (endpoint (upper f) j) k)) := by
  have first := label inv j (value f k)
  have second := label inv j (value (upper f) k)
  rw [endpoint_value _ _ _ precise] at first
  have twice : 2^j∣(upper f).slope := dvd_mul_of_dvd_right precise _
  rw [endpoint_value _ _ _ twice,upper_value _ _ pos] at second
  exact ⟨first,second⟩

private theorem Gate.sound {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : g.Valid source) (k : ℕ)
    (buy : ∀ n, Cheap7 n → ¬Height6 n → 0<n → n%9=1 →
      n≤2^34*value source k → (P n ↔ P (9*n-1))) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨pos,precise,safe,base,step⟩:=ok
  obtain ⟨cheap,away,unit⟩:=safe_at safe k
  have bound : value g.form k≤2^34*value source k := calc
    _ ≤ 2^34*source.constant+(2^34*source.slope)*k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k step)
    _ = _ := by unfold value;ring
  have pay := buy (value g.form k) cheap away (by unfold value;omega) unit bound
  obtain ⟨low,high⟩:=endpoints_labels inv (k:=k) pos precise
  have same := low.symm.trans (pay.trans high)
  cases h : g.backwards
  · simpa [Gate.entry,Gate.exit,h] using same
  · simpa [Gate.entry,Gate.exit,h] using same.symm

private theorem connects_sound {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (g.Valid source))=true) (path : connects x gs y=true)
    (k : ℕ) (buy : ∀ n, Cheap7 n → ¬Height6 n → 0<n → n%9=1 →
      n≤2^34*value source k → (P n ↔ P (9*n-1))) :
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
    exact (Gate.sound inv (of_decide_eq_true first) k buy).trans (ih rest next)

structure Leaf where
  seed : ℕ
  period : ℕ
  clocks : ℕ
  gates : List Gate

def Leaf.source (l : Leaf) : Form := ⟨235+1152*l.seed,1152*l.period⟩

def Leaf.Valid (l : Leaf) : Prop :=
  2^l.clocks∣l.source.slope ∧
  (l.gates.all fun g => decide (g.Valid l.source))=true ∧
  connects (endpoint l.source l.clocks) l.gates (endpoint (upper l.source) l.clocks)=true

instance (l : Leaf) : Decidable (l.Valid) := by
  unfold Leaf.Valid
  infer_instance

theorem Leaf.sound {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : l.Valid) (k : ℕ)
    (buy : ∀ n, Cheap7 n → ¬Height6 n → 0<n → n%9=1 →
      n≤2^34*value l.source k → (P n ↔ P (9*n-1))) :
    P (value l.source k) ↔ P (9*value l.source k-1) := by
  obtain ⟨precise,checked,path⟩:=valid
  obtain ⟨left,right⟩:=endpoints_labels inv (k:=k) (show 0<l.source.constant by change 0<235+1152*l.seed;omega) precise
  exact left.trans ((connects_sound inv checked path k buy).trans right.symm)

#print axioms safe_at
#print axioms Leaf.sound
end CollatzConjecture.ThreeHeightSixGateCertificates

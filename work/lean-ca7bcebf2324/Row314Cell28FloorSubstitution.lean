import Collatz.Community.Ledger.Row314MiddleThreeFloorCuts
import Collatz.Community.Ledger.TwoHelperCatalog

namespace CollatzConjecture.Row314Cell28FloorSubstitution
open ThreeHeightSixGateCertificates (Form value upper endpoint Safe)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private endpoints_labels mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private labels from Collatz.Community.Ledger.TwoHelperPath
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

def parameter (z : ℕ) := 119+2^418*z
def caller : Form := ⟨60097067914421090352178,504857282956046106624*2^418⟩
def intermediateD : Form := ⟨2673996735205870048018,22463437455746924544*2^418⟩
def intermediateE : Form := ⟨21391973881646960384146,179707499645975396352*2^418⟩
def donorD : Form := ⟨7172879864626,2^481*3^3⟩
def donorE : Form := ⟨238248317746,2^385*3^64⟩

private theorem original (z : ℕ) :
    TwoHelperCatalog.B 4 (parameter z)=value caller z ∧
    TwoHelperCatalog.D 4 (parameter z)=value intermediateD z ∧
    TwoHelperCatalog.E 4 (parameter z)=value intermediateE z := by
  change 19051242651603663922+504857282956046106624*(119+2^418*z)=_ ∧
    847677971986027282+22463437455746924544*(119+2^418*z)=_ ∧
    6781423775888218258+179707499645975396352*(119+2^418*z)=_
  simp only [value, caller, intermediateD, intermediateE]
  constructor
  · ring
  constructor <;> ring

private theorem from_matching {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a c : Form} {i j k l : ℕ} (z : ℕ) (pa : 0<a.constant) (pc : 0<c.constant)
    (ai : 2^i ∣ a.slope) (cj : 2^j ∣ c.slope) (ak : 2^k ∣ a.slope) (cl : 2^l ∣ c.slope)
    (left : endpoint a i=endpoint c j) (right : endpoint (upper a) k=endpoint (upper c) l) :
    Q P (value c z) → Q P (value a z) := by
  have x := (endpoints_labels inv (f:=a) (j:=i) (k:=z) pa ai).1
  have y := (endpoints_labels inv (f:=c) (j:=j) (k:=z) pc cj).1
  have v := (endpoints_labels inv (f:=a) (j:=k) (k:=z) pa ak).2
  have w := (endpoints_labels inv (f:=c) (j:=l) (k:=z) pc cl).2
  rw [left] at x
  rw [right] at v
  intro q
  exact (x.trans y.symm).trans (q.trans (w.trans v.symm))

private theorem innerD {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Q P (value donorD z) → Q P (value intermediateD z) :=
  from_matching (i:=248) (j:=280) (k:=389) (l:=421) inv z
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem innerE {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Q P (value donorE z) → Q P (value intermediateE z) :=
  from_matching (i:=452) (j:=385) (k:=392) (l:=325) inv z
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem path_labels {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b d e : ℕ} {a c : Bool} (p : TwoHelperPath.Path b d e a c)
    (qd : Q P d) (qe : Q P e) : Q P b := by
  obtain ⟨x,y,z⟩ := p
  have rev {n} (s : Bool) (q : Q P n) :
      P (TwoHelperPath.limb n s) ↔ P (TwoHelperPath.limb n (!s)) := by
    cases s
    · exact q
    · exact q.symm
  exact (labels inv x).trans ((rev a qd).trans ((labels inv y).trans ((rev c qe).symm.trans (labels inv z))))

theorem from_floor {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (dg : Q P (value donorD z)) (eg : Q P (value donorE z)) : Q P (value caller z) := by
  have p := TwoHelperCatalog.contacts 4 (parameter z)
  obtain ⟨b,d,e⟩ := original z
  rw [b,d,e] at p
  exact path_labels inv p (innerD inv z dg) (innerE inv z eg)

private theorem ownedD (z : ℕ) : Row314DirectSupport.Donors (value donorD z) := by
  have e : value donorD z = 678889313074+463856467968*(14+(donorD.slope/463856467968)*z) := by
    have rate : donorD.slope=463856467968*(donorD.slope/463856467968) := by decide +kernel
    change 7172879864626+donorD.slope*z = _
    conv_lhs => rw [rate]
    rw [Nat.mul_add,Nat.mul_assoc]
    omega
  rw [e]
  exact .gate9 _

private theorem ownedE (z : ℕ) : Row314DirectSupport.Donors (value donorE z) := by
  have e : value donorE z = 64302142258+57982058496*(3+(donorE.slope/57982058496)*z) := by
    have rate : donorE.slope=57982058496*(donorE.slope/57982058496) := by decide +kernel
    change 238248317746+donorE.slope*z = _
    conv_lhs => rw [rate]
    rw [Nat.mul_add,Nat.mul_assoc]
    omega
  rw [e]
  exact .gate2 _

private theorem buy_floor {U : ℕ → Prop} {L z : ℕ} {P : ℕ → Prop} {f : Form}
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight U L) P (value caller z))
    (live : Live (value f z)) (row : (value f z)%288=82) (ds : Row314DirectSupport.Donors (value f z))
    (head : f.constant<caller.constant) (rate : f.slope≤caller.slope) : Q P (value f z) := by
  have alive : Live (value caller z) := ThreeRow224Price.live_of_cheap
    (ThreeHeightSixGateCertificates.safe_at (f:=caller) (by decide +kernel) z).1
    (Or.inr (mod_val caller z _ _ (by decide) (by decide +kernel)))
  have cap := Row314MiddleThreeFloorCuts.caller_lower (E:=U) L alive
    (mod_val caller z _ _ (by decide) (by decide +kernel))
  apply below _ (by omega) (by omega)
  rw [Row314MiddleThreeFloorCuts.direct_key L live ds]
  exact (Nat.add_lt_add_of_lt_of_le head (Nat.mul_le_mul_right z rate)).trans_le cap

/-- Both intermediate H1 labels come from unit-fee gates below the original buyer. -/
theorem paid {U : ℕ → Prop} {L : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight U L) P (value caller z)) :
    Q P (value caller z) := by
  apply from_floor inv z
  · have r : (value donorD z)%288=82 := mod_val donorD z _ _ (by decide) (by decide +kernel)
    exact buy_floor below (ThreeRow224Price.live_of_cheap
      (ThreeHeightSixGateCertificates.safe_at (f:=donorD) (by decide +kernel) z).1 (Or.inr r))
      r (ownedD z) (by decide) (by decide +kernel)
  · have r : (value donorE z)%288=82 := mod_val donorE z _ _ (by decide) (by decide +kernel)
    exact buy_floor below (ThreeRow224Price.live_of_cheap
      (ThreeHeightSixGateCertificates.safe_at (f:=donorE) (by decide +kernel) z).1 (Or.inr r))
      r (ownedE z) (by decide) (by decide +kernel)

theorem centre_opposite : ¬ OriginalPaidRayResidual.Merged (value caller 0) := by
  apply not_merged_of_phases (s:=463)
  exact Or.inl (by decide +kernel)

#print axioms from_floor
#print axioms paid
#print axioms centre_opposite

end CollatzConjecture.Row314Cell28FloorSubstitution

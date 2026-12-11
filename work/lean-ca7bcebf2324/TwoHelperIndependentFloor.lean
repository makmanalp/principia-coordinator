import Collatz.Community.Ledger.TwoHelperCatalogCarry
import Collatz.Community.Ledger.TwoHelperLedgerCuts
namespace CollatzConjecture.TwoHelperIndependentFloor
open RebookedCrossedCuts (separated excludes)
open TwoHelperCatalog (baseB stepB B)
open ThreeHeightSixGateCertificates (Form Gate value)
set_option maxHeartbeats 14000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 2048

def Clean (a m : ℕ) := ∀ i : Fin 10, i≠4 → separated (baseB i) (stepB i) a m
instance (a m : ℕ) : Decidable (Clean a m) := by unfold Clean; infer_instance
theorem misses {a m : ℕ} (clean : Clean a m) {i : Fin 10} (off : i≠4) (t u : ℕ) :
    B i t ≠ a+m*u := TwoHelperLedgerCuts.different (clean i off) t u

private theorem called_tests {f : Form} {gs : List Gate} (p : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g => decide (Clean g.form.constant g.form.slope))=true := by
  cases p <;> decide +kernel

private theorem interior_tests {rs : List Row314FootInterior.Receipt} (p : Row314JointInterior.PathData rs) :
    rs.all (fun r => decide (Clean r.gate.form.constant r.gate.form.slope))=true := by
  cases p <;> decide +kernel

private theorem virtual_tests {gs : List Gate} {a d : ℕ} (p : Row314VirtualLocalRays.Used gs a d) :
    gs.all (fun g => decide (Clean (g.form.constant+g.form.slope*a) (g.form.slope*d)))=true := by
  cases p <;> decide +kernel

private theorem direct_form {n : ℕ} (p : Row314DirectSupport.Donors n) :
    ∃ a m u, Clean a m ∧ n=a+m*u := by
  cases p with
  | gate0 t => exact ⟨31129325362,19327352832,t,by decide +kernel,rfl⟩
  | gate1 t => exact ⟨102956847922,57982058496,t,by decide +kernel,rfl⟩
  | gate2 t => exact ⟨64302142258,57982058496,t,by decide +kernel,rfl⟩
  | gate3 t => exact ⟨132185465650,77309411328,t,by decide +kernel,rfl⟩
  | gate4 t => exact ⟨810292663090,463856467968,t,by decide +kernel,rfl⟩
  | gate5 t => exact ⟨14296163122,9663676416,t,by decide +kernel,rfl⟩
  | gate6 t => exact ⟨655673840434,463856467968,t,by decide +kernel,rfl⟩
  | gate7 t => exact ⟨83629495090,57982058496,t,by decide +kernel,rfl⟩
  | gate8 t => exact ⟨501055017778,463856467968,t,by decide +kernel,rfl⟩
  | gate9 t => exact ⟨678889313074,463856467968,t,by decide +kernel,rfl⟩
  | gate10 t => exact ⟨833508135730,463856467968,t,by decide +kernel,rfl⟩
  | gate11 t => exact ⟨524270490418,463856467968,t,by decide +kernel,rfl⟩
  | gate12 t => exact ⟨136054711090,77309411328,t,by decide +kernel,rfl⟩

theorem no_low {i : Fin 10} (off : i≠4) (t : ℕ) : ¬Row314LocalizedFootprints.LowDonors (B i t) := by
  rintro (called|inside|direct|virtual)
  · obtain ⟨f,gs,reg,g,mem,u,_,eq⟩:=called
    have clean:=of_decide_eq_true (List.all_eq_true.mp (called_tests reg) g mem)
    exact misses clean off t u eq
  · obtain ⟨rs,reg,r,mem,eq⟩:=inside
    have clean:=of_decide_eq_true (List.all_eq_true.mp (interior_tests reg) r mem)
    exact excludes (clean i off) t eq
  · obtain ⟨a,m,u,clean,eq⟩:=direct_form direct
    exact misses clean off t u eq
  obtain ⟨gs,a,d,reg,g,mem,u,eq⟩:=virtual
  have clean:=of_decide_eq_true (List.all_eq_true.mp (virtual_tests reg) g mem)
  apply misses clean off t u
  rw [eq]
  unfold value
  ring

theorem no_floor {i : Fin 10} (off : i≠4) (t : ℕ) :
    ¬Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (B i t) := by
  rintro (low|⟨u,eq,_⟩|⟨u,eq,_⟩)
  · exact no_low off t low
  · apply misses (a:=82+288*127) (m:=288*288) (by decide +kernel) off t u
    rw [eq]
    change 82+288*(127+288*u) = _
    ring
  · apply misses (a:=82+288*1007) (m:=288*1728) (by decide +kernel) off t u
    rw [eq]
    change 82+288*(1007+1728*u) = _
    ring

theorem height_two {i : Fin 10} (five : i≠1) (t : ℕ) :
    B i t%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised (B i t) := by
  have rows := (by decide +kernel : ∀ j : Fin 10, j≠1 → baseB j%2304=2098 ∧
    baseB j%9437184≠6010930 ∧ stepB j%9437184=0) i five
  have ⟨a,b,c⟩ := rows
  have d : stepB i%2304=0 := by omega
  have s : B i t%2304=2098 := by simp [B,Nat.add_mod,Nat.mul_mod,a,d]
  have w : B i t%9437184=baseB i%9437184 := by simp [B,Nat.add_mod,Nat.mul_mod,c]
  exact ⟨s,by unfold Row314OwnThreeFourFive.Raised;omega⟩

theorem buys_eight {R X : ℕ→Prop} (G : ℕ→ℕ) (L : ℕ) (includes : ∀ n,Row314TwoFamilyIndependentOne.SixDonor n → R n)
    {i : Fin 10} (h2 : i≠1) (not_floor_cell : i≠4) (t : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (TwoHelperCatalogCarry.W R Row314LocalizedFootprints.LowDonors X G L) P (B i t)) :
    TwoHelperRankReplay.Q P (B i t) :=
  TwoHelperCatalogCarry.buys_five G L includes i t inv (height_two h2 t).1 (height_two h2 t).2 (no_floor not_floor_cell t) below

theorem independent (L : ℕ) {i : Fin 10} (h2 : i≠1) (not_floor_cell : i≠4) (t : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314TwoFamilyIndependentFootprints.weight L) P (B i t)) :
    TwoHelperRankReplay.Q P (B i t) :=
  buys_eight Row314OwnOneFullGradeTable.grade L (fun _ hit => Or.inl hit) h2 not_floor_cell t inv below

#print axioms no_floor
#print axioms independent
end CollatzConjecture.TwoHelperIndependentFloor

import Collatz.Community.Ledger.TwoHelperCatalog
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.OriginalPaidRayResidual

namespace CollatzConjecture.Row314ShieldCatalogueCoverage
open ThreeHeightSixGateCertificates (Form value)
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

def caller : Form := ⟨398028178,859963392⟩
def index (k : ℕ) : ℕ := 1382042+2985984*k

theorem owner (k : ℕ) : value caller k=82+288*index k := by
  change 398028178+859963392*k=82+288*(1382042+2985984*k)
  omega

private theorem disjoint {a s b m : ℕ}
    (residues : a % Nat.gcd s m ≠ b % Nat.gcd s m) (k t : ℕ) :
    a+s*k ≠ b+m*t := by
  obtain ⟨l,hl⟩ := Nat.gcd_dvd_left s m
  obtain ⟨r,hr⟩ := Nat.gcd_dvd_right s m
  have left : (a+s*k) % Nat.gcd s m = a % Nat.gcd s m := by
    nth_rw 1 [hl]
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have right : (b+m*t) % Nat.gcd s m = b % Nat.gcd s m := by
    nth_rw 1 [hr]
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]
  intro eq
  exact residues (left.symm.trans ((congrArg (· % Nat.gcd s m) eq).trans right))

private def OffRaw (i : Fin 46) : Prop :=
  let m := Nat.gcd caller.slope (TwoHelperBook.row i).bs
  caller.constant % m ≠ (TwoHelperBook.row i).b % m

private instance (i : Fin 46) : Decidable (OffRaw i) := by
  unfold OffRaw
  infer_instance

theorem raw_rows (i : Fin 46) (k t : ℕ) (same : value caller k=TwoHelperBook.B i t) : i=7 := by
  by_contra other
  exact disjoint ((by decide +kernel : ∀ j, j ≠ 7 → OffRaw j) i other) k t same

theorem row_seven (k t : ℕ) :
    value caller k=TwoHelperBook.B 7 t ↔ k%16=1 ∧ t=66+729*(k/16) := by
  change 398028178+859963392*k=12283282+18874368*t ↔ _
  omega

theorem raw_iff (k : ℕ) : (∃ i t, value caller k=TwoHelperBook.B i t) ↔ k%16=1 := by
  constructor
  · rintro ⟨i,t,eq⟩
    obtain rfl := raw_rows i k t eq
    exact ((row_seven k t).mp eq).1
  · intro phase
    exact ⟨7,66+729*(k/16),(row_seven k _).mpr ⟨phase,rfl⟩⟩

private def OffCatalogue (i : Fin 10) : Prop :=
  let m := Nat.gcd caller.slope (TwoHelperCatalog.stepB i)
  caller.constant % m ≠ TwoHelperCatalog.baseB i % m

private instance (i : Fin 10) : Decidable (OffCatalogue i) := by
  unfold OffCatalogue
  infer_instance

theorem catalogue_iff (k : ℕ) : (∃ i t, value caller k=TwoHelperCatalog.B i t) ↔
    ∃ t, k=55793153+134217728*t := by
  constructor
  · rintro ⟨i,t,eq⟩
    have at_one : i=1 := by
      by_contra other
      exact disjoint ((by decide +kernel : ∀ j, j ≠ 1 → OffCatalogue j) i other) k t eq
    subst i
    change 398028178+859963392*k=47980069502283154+115422332637413376*t at eq
    exact ⟨t,by omega⟩
  · rintro ⟨t,rfl⟩
    refine ⟨1,t,?_⟩
    change 398028178+859963392*(55793153+134217728*t)=47980069502283154+115422332637413376*t
    omega

theorem even_outside (k : ℕ) : ¬ ∃ i t, value caller (2*k)=TwoHelperBook.B i t := by
  intro hit
  have phase := (raw_iff (2*k)).mp hit
  omega

theorem second_centre_unmerged : ¬ OriginalPaidRayResidual.Merged (value caller 2) := by
  apply not_merged_of_phases (s:=139)
  exact Or.inl (by decide +kernel)

#print axioms owner
#print axioms row_seven
#print axioms raw_iff
#print axioms catalogue_iff
#print axioms even_outside
#print axioms second_centre_unmerged
end CollatzConjecture.Row314ShieldCatalogueCoverage

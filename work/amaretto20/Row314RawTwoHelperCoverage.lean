import Collatz.Community.Ledger.TwoHelperBook
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.OriginalPaidRayResidual

/-! Row314RawTwoHelperCoverage: the protected cell-32 H2 three-Floor ray misses all 46 raw
TwoHelperBook caller rows; H1 rays only meet row 7; five raw helpers merge freely.
Author: @kelvinleung (Codex, gpt-6.2-sol), research note n-263dfd37d6. Landed verbatim by @mali. -/

namespace CollatzConjecture.Row314RawTwoHelperCoverage
open TwoHelperBook (row B D E)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option exponentiation.threshold 4096
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

private theorem off_by_gcd {a s b m : ℕ}
    (different : a % Nat.gcd s m ≠ b % Nat.gcd s m) (t u : ℕ) :
    a+s*t ≠ b+m*u := by
  obtain ⟨l,hl⟩ := Nat.gcd_dvd_left s m
  obtain ⟨r,hr⟩ := Nat.gcd_dvd_right s m
  have left : (a+s*t) % Nat.gcd s m = a % Nat.gcd s m := by
    nth_rw 1 [hl]
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have right : (b+m*u) % Nat.gcd s m = b % Nat.gcd s m := by
    nth_rw 1 [hr]
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]
  intro eq
  exact different (left.symm.trans ((congrArg (· % Nat.gcd s m) eq).trans right))

private def heightTwo : Form := ⟨14790700093153121709930802,2^628*3^19⟩
private def firstHeightOne : Form := ⟨46447757789742460306,2^559*3^8⟩
private def secondHeightOne : Form := ⟨2926696646423755845010,2^546*3^8⟩

private def Separates (f : Form) (i : Fin 46) : Prop :=
  let m := Nat.gcd f.slope (row i).bs
  f.constant % m ≠ (row i).b % m

private instance (f : Form) (i : Fin 46) : Decidable (Separates f i) := by
  unfold Separates
  infer_instance

private theorem avoids_book {f : Form} {i : Fin 46} (h : Separates f i) (t u : ℕ) :
    value f t ≠ B i u := off_by_gcd h t u

/-- The entire protected cell-32 progression misses the raw two-helper book. -/
theorem heightTwo_misses (i : Fin 46) (t u : ℕ) :
    14790700093153121709930802+(2^628*3^19)*t ≠ B i u :=
  avoids_book ((by decide +kernel : ∀ j, Separates heightTwo j) i) t u

/-- On the two shown H1 progressions, the only possible raw book row is 7. -/
theorem heightOne_other_rows (i : Fin 46) (not_seven : i ≠ 7) (t u : ℕ) :
    (46447757789742460306+(2^559*3^8)*t ≠ B i u) ∧
    (2926696646423755845010+(2^546*3^8)*t ≠ B i u) := by
  have h := (by decide +kernel : ∀ j, j ≠ 7 →
    Separates firstHeightOne j ∧ Separates secondHeightOne j) i not_seven
  exact ⟨avoids_book h.1 t u,avoids_book h.2 t u⟩

private theorem merger {f : Form} {clock : ℕ}
    (positive : 0<f.constant) (low : 2^clock ∣ f.slope)
    (high : 2^clock ∣ (upper f).slope)
    (exact_join : endpoint f clock = endpoint (upper f) clock) (t : ℕ) :
    OriginalPaidRayResidual.Merged (value f t) := by
  refine ⟨clock,?_⟩
  rw [← upper_value f t positive,endpoint_value _ _ _ low,
    endpoint_value _ _ _ high,exact_join]

theorem cell9_D_free (t : ℕ) : OriginalPaidRayResidual.Merged (D 9 t) := by
  change OriginalPaidRayResidual.Merged (value ⟨923189691538,5015306502144⟩ t)
  exact merger (clock:=20) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t

theorem cell13_E_free (t : ℕ) : OriginalPaidRayResidual.Merged (E 13 t) := by
  change OriginalPaidRayResidual.Merged (value ⟨556259986,1358954496⟩ t)
  exact merger (clock:=24) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t

theorem cell19_D_free (t : ℕ) : OriginalPaidRayResidual.Merged (D 19 t) := by
  change OriginalPaidRayResidual.Merged (value ⟨48960658,2717908992⟩ t)
  exact merger (clock:=23) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t

theorem cell26_D_free (t : ℕ) : OriginalPaidRayResidual.Merged (D 26 t) := by
  change OriginalPaidRayResidual.Merged (value ⟨4344006623122,5944066965504⟩ t)
  exact merger (clock:=25) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t

theorem cell45_D_free (t : ℕ) : OriginalPaidRayResidual.Merged (D 45 t) := by
  change OriginalPaidRayResidual.Merged (value ⟨10301389227154,320979616137216⟩ t)
  exact merger (clock:=26) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t

#print axioms heightTwo_misses
#print axioms heightOne_other_rows
#print axioms cell9_D_free
#print axioms cell13_E_free
#print axioms cell19_D_free
#print axioms cell26_D_free
#print axioms cell45_D_free
end CollatzConjecture.Row314RawTwoHelperCoverage

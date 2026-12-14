/-
DRAFT, not submitted, not checked by Lean.  Dingus79, 14 Dec 2026.  B14 issuer 4244 (owner S(t) = 833545882162 + 1174136684544 t).
Every `sorry` below is an affine parity replay: both sides are forced for the stated number of steps on the whole
progression (slopes 2^k * odd), so the proof is the usual iterate-of-an-affine-form lemma plus `decide +kernel` on the
constants and slopes and `omega`.  Integer replay of each identity: work/kolpakov-b14 (replay.py, reverse.py, finance.py, merged.py).
Names of the landed predicates as read in Row314CommonRank / Row314PaidCrossed / OriginalPaidRayResidual.
-/
import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314PaidCrossed

namespace CollatzConjecture.B14Issuer4244Draft
open Row314CommonRank (parent Paid)

/-- Owner arms at source clock 29, whole line. -/
theorem owner_lower (t : ℕ) : shortcutStep^[29] (833545882162 + 1174136684544*t) = 7426038599 + 10460353203*t := by sorry
theorem owner_upper (t : ℕ) : shortcutStep^[29] (9*(833545882162 + 1174136684544*t) - 1) = 200503042139 + 282429536481*t := by sorry

/-- First Merged cylinder: t = 325 + 1024 u.  Both arms are 269502253121 + 3^25 u at clock 39. -/
theorem owner_merged_325 (u : ℕ) :
    shortcutStep^[39] (382427968358962 + 1202315964973056*u) =
      shortcutStep^[39] (9*(382427968358962 + 1202315964973056*u) - 1) := by sorry

/-- Hence the owner is Paid at every weight on that cylinder (first disjunct), so it is not Residual there. -/
theorem owner_paid_325 (W : ℕ → ℕ) (u : ℕ) : Paid W (1327874890135 + 4174708211712*u) := by
  refine Or.inl ⟨39, ?_⟩
  have e : parent (1327874890135 + 4174708211712*u) = 382427968358962 + 1202315964973056*u := by unfold parent; omega
  rw [e]; exact owner_merged_325 u

/-- The straight clock-48 pair: D48(t) = 5395285228017970 + 7599824371187712 t meets both owner arms. -/
theorem d48_lower (t : ℕ) : shortcutStep^[48] (5395285228017970 + 7599824371187712*t) = 7426038599 + 10460353203*t := by sorry
theorem d48_upper (t : ℕ) : shortcutStep^[48] (9*(5395285228017970 + 7599824371187712*t) - 1) = 200503042139 + 282429536481*t := by sorry

/-- The D48 line is Paid by the owner S(t) at any weight that prices S(t) below D48(t)
(at the original stock: 2^65 * S(t) against 2^65 * D48(t); the two stock values are hypotheses here). -/
theorem d48_paid (W : ℕ → ℕ) (t : ℕ)
    (cash : W (833545882162 + 1174136684544*t) < W (5395285228017970 + 7599824371187712*t)) :
    Paid W (18733629263951 + 26388279066624*t) := by
  have e : parent (18733629263951 + 26388279066624*t) = 5395285228017970 + 7599824371187712*t := by unfold parent; omega
  refine Or.inr (Or.inr (Or.inl ⟨833545882162 + 1174136684544*t, by omega, by omega, by rw [e]; exact cash, ?_, ?_⟩))
  · exact ⟨48, 29, by rw [e, d48_lower, owner_lower]⟩
  · exact ⟨48, 29, by rw [e, d48_upper, owner_upper]⟩

/-- Contacts of the three priced donors (clock 61 straight, 67 crossed, 53 crossed). -/
theorem d61_lower (t : ℕ) : shortcutStep^[61] (14732725529436770098 + 20752587082923245568*t) = 7426038599 + 10460353203*t := by sorry
theorem d61_upper (t : ℕ) : shortcutStep^[61] (9*(14732725529436770098 + 20752587082923245568*t) - 1) = 200503042139 + 282429536481*t := by sorry
theorem d67_lower (t : ℕ) : shortcutStep^[67] (942894433882340020018 + 1328165573307087716352*t) = 200503042139 + 282429536481*t := by sorry
theorem d67_upper (t : ℕ) : shortcutStep^[67] (9*(942894433882340020018 + 1328165573307087716352*t) - 1) = 7426038599 + 10460353203*t := by sorry
theorem d53_lower (t : ℕ) : shortcutStep^[53] (6394412122112818 + 9007199254740992*t) = 200503042139 + 282429536481*t := by sorry
theorem d53_upper (t : ℕ) : shortcutStep^[53] (9*(6394412122112818 + 9007199254740992*t) - 1) = 7426038599 + 10460353203*t := by sorry

end CollatzConjecture.B14Issuer4244Draft

import Collatz.Community.Ledger.CrestMulPow
import Collatz.Community.Ledger.CrestClassThinFiveP02
import Collatz.Community.Ledger.CrestClassThinFiveP03
import Collatz.Community.Ledger.CrestClassThinFiveP04
import Collatz.Community.Ledger.CrestClassThinFiveP05
import Collatz.Community.Ledger.CrestClassThinFiveP06
import Collatz.Community.Ledger.CrestClassThinFiveQ01
import Collatz.Community.Ledger.CrestClassThinFiveQ02
import Collatz.Community.Ledger.CrestClassThinFiveQ03
import Collatz.Community.Ledger.CrestClassThinFiveQ04
import Collatz.Community.Ledger.CrestClassThinFiveQ05
import Collatz.Community.Ledger.CrestClassThinFiveQ06
import Collatz.Community.Ledger.CrestClassThinFiveQ07
import Collatz.Community.Ledger.CrestClassThinFiveQ08
import Collatz.Community.Ledger.CrestClassThinFiveQ09
import Collatz.Community.Ledger.CrestClassThinFiveQ10
import Collatz.Community.Ledger.CrestClassThinFiveQ11
import Collatz.Community.Ledger.CrestClassThinFiveQ12
import Collatz.Community.Ledger.CrestClassThinFiveQ13
import Collatz.Community.Ledger.CrestClassThinFiveQ14
import Collatz.Community.Ledger.CrestClassThinFiveQ15
import Collatz.Community.Ledger.CrestClassThinFiveQ16
import Collatz.Community.Ledger.CrestClassThinFiveQ17
import Collatz.Community.Ledger.CrestClassThinFiveQ18

/-!
# Thin crest classes, level five: one crest in 1024 suffices

Part lean-cc5135f0fdb9 (optional e = 5 file), from note n-ff83474539 (@mali, tree found by computer
search: 2155 leaves, `bf.py 5 16 400000 1048576`, SHA-256 of the one-line tree 7393c8c2…8731).
The tree is cut into kernel-checked pieces: `piece003`–`piece015` landed by @ryanflynn in
`CrestClassThinFiveP02`–`P06` (his cut), the rest in `CrestClassThinFiveQ01`–`Q18`. Here they are
reassembled with `vt2`/`vt3` (validity of a `.two`/`.three` node from its children).

Through `CrestClassSuffices.collatz_iff_of_certificate`, the crest class `c ≡ 2049 (mod 4096)` carries
the whole conjecture, and by `CrestMulPow.crestJumpOn_iff_mulPow` at `e = 5` its jump is
`R(u) → R(243u)` for odd `u`. This proves no jump; it replaces the open tower-jump obligation by an
equivalent, thinner one.
-/

namespace CollatzConjecture.CrestClassThinFiveAll

open CrestClassSuffices TowerJumpIsCollatz

theorem vt2 {s t : Tree} {a b : ℕ} (hs : validTree 4096 [2049] s (2*a) b = true)
    (ht : validTree 4096 [2049] t (2*a) (b+a) = true) :
    validTree 4096 [2049] (.two s t) a b = true := by
  show (validTree 4096 [2049] s (2*a) b && validTree 4096 [2049] t (2*a) (b+a)) = true
  rw [hs, ht]; rfl

theorem vt3 {r s t : Tree} {a b : ℕ} (hr : validTree 4096 [2049] r (3*a) b = true)
    (hs : validTree 4096 [2049] s (3*a) (b+a) = true)
    (ht : validTree 4096 [2049] t (3*a) (b+2*a) = true) :
    validTree 4096 [2049] (.three r s t) a b = true := by
  show (validTree 4096 [2049] r (3*a) b && validTree 4096 [2049] s (3*a) (b+a) &&
    validTree 4096 [2049] t (3*a) (b+2*a)) = true
  rw [hr, hs, ht]; rfl

/-- Certificate for the crests `c ≡ 2049 (mod 4096)` (2155 leaves), assembled from its pieces. -/
def certC4096r2049 : Tree :=
  (.two CrestClassThinFiveB.q001 (.two (.three (.three (.three (.three CrestClassThinFiveB.q002
    CrestClassThinFiveB.q003 CrestClassThinFive.piece003) (.three CrestClassThinFive.piece004
    (.three CrestClassThinFive.piece005 CrestClassThinFive.piece006 CrestClassThinFive.piece007)
    (.three CrestClassThinFive.piece008 CrestClassThinFive.piece009 CrestClassThinFive.piece010))
    (.three CrestClassThinFive.piece011 CrestClassThinFive.piece012 CrestClassThinFive.piece013))
    (.three (.three CrestClassThinFive.piece014 CrestClassThinFive.piece015
    CrestClassThinFiveB.q004) (.three CrestClassThinFiveB.q005 CrestClassThinFiveB.q006
    CrestClassThinFiveB.q007) (.three CrestClassThinFiveB.q008 CrestClassThinFiveB.q009
    CrestClassThinFiveB.q010)) (.three (.three CrestClassThinFiveB.q011 CrestClassThinFiveB.q012
    CrestClassThinFiveB.q013) (.three CrestClassThinFiveB.q014 CrestClassThinFiveB.q015
    CrestClassThinFiveB.q016) (.three CrestClassThinFiveB.q017 CrestClassThinFiveB.q018
    CrestClassThinFiveB.q019))) (.three (.three (.three CrestClassThinFiveB.q020
    CrestClassThinFiveB.q021 CrestClassThinFiveB.q022) (.three CrestClassThinFiveB.q023
    CrestClassThinFiveB.q024 CrestClassThinFiveB.q025) (.three CrestClassThinFiveB.q026
    CrestClassThinFiveB.q027 CrestClassThinFiveB.q028)) (.three (.three CrestClassThinFiveB.q029
    CrestClassThinFiveB.q030 CrestClassThinFiveB.q031) (.three CrestClassThinFiveB.q032
    CrestClassThinFiveB.q033 CrestClassThinFiveB.q034) CrestClassThinFiveB.q035)
    CrestClassThinFiveB.q036) CrestClassThinFiveB.q037) CrestClassThinFiveB.q038))

theorem certC4096r2049_valid : validTree 4096 [2049] certC4096r2049 1 3 = true :=
  (vt2 (a := 1) (b := 3) CrestClassThinFiveB.q001_valid (vt2 (a := 2) (b := 4) (vt3 (a := 4) (b :=
    4) (vt3 (a := 12) (b := 4) (vt3 (a := 36) (b := 4) (vt3 (a := 108) (b := 4)
    CrestClassThinFiveB.q002_valid CrestClassThinFiveB.q003_valid CrestClassThinFive.piece003_valid)
    (vt3 (a := 108) (b := 40) CrestClassThinFive.piece004_valid (vt3 (a := 324) (b := 148)
    CrestClassThinFive.piece005_valid CrestClassThinFive.piece006_valid
    CrestClassThinFive.piece007_valid) (vt3 (a := 324) (b := 256) CrestClassThinFive.piece008_valid
    CrestClassThinFive.piece009_valid CrestClassThinFive.piece010_valid)) (vt3 (a := 108) (b := 76)
    CrestClassThinFive.piece011_valid CrestClassThinFive.piece012_valid
    CrestClassThinFive.piece013_valid)) (vt3 (a := 36) (b := 16) (vt3 (a := 108) (b := 16)
    CrestClassThinFive.piece014_valid CrestClassThinFive.piece015_valid
    CrestClassThinFiveB.q004_valid) (vt3 (a := 108) (b := 52) CrestClassThinFiveB.q005_valid
    CrestClassThinFiveB.q006_valid CrestClassThinFiveB.q007_valid) (vt3 (a := 108) (b := 88)
    CrestClassThinFiveB.q008_valid CrestClassThinFiveB.q009_valid CrestClassThinFiveB.q010_valid))
    (vt3 (a := 36) (b := 28) (vt3 (a := 108) (b := 28) CrestClassThinFiveB.q011_valid
    CrestClassThinFiveB.q012_valid CrestClassThinFiveB.q013_valid) (vt3 (a := 108) (b := 64)
    CrestClassThinFiveB.q014_valid CrestClassThinFiveB.q015_valid CrestClassThinFiveB.q016_valid)
    (vt3 (a := 108) (b := 100) CrestClassThinFiveB.q017_valid CrestClassThinFiveB.q018_valid
    CrestClassThinFiveB.q019_valid))) (vt3 (a := 12) (b := 8) (vt3 (a := 36) (b := 8) (vt3 (a :=
    108) (b := 8) CrestClassThinFiveB.q020_valid CrestClassThinFiveB.q021_valid
    CrestClassThinFiveB.q022_valid) (vt3 (a := 108) (b := 44) CrestClassThinFiveB.q023_valid
    CrestClassThinFiveB.q024_valid CrestClassThinFiveB.q025_valid) (vt3 (a := 108) (b := 80)
    CrestClassThinFiveB.q026_valid CrestClassThinFiveB.q027_valid CrestClassThinFiveB.q028_valid))
    (vt3 (a := 36) (b := 20) (vt3 (a := 108) (b := 20) CrestClassThinFiveB.q029_valid
    CrestClassThinFiveB.q030_valid CrestClassThinFiveB.q031_valid) (vt3 (a := 108) (b := 56)
    CrestClassThinFiveB.q032_valid CrestClassThinFiveB.q033_valid CrestClassThinFiveB.q034_valid)
    CrestClassThinFiveB.q035_valid) CrestClassThinFiveB.q036_valid) CrestClassThinFiveB.q037_valid)
    CrestClassThinFiveB.q038_valid))

/-- **Collatz ⇔ the tower jump at the crests `c ≡ 2049 (mod 4096)` alone** (one crest in 1024). -/
theorem collatz_iff_crest_2049_mod_4096 :
    (∀ n, 0 < n → ReachesOne n) ↔ CrestJumpOn 4096 [2049] ReachesOne :=
  collatz_iff_of_certificate certC4096r2049 certC4096r2049_valid

private theorem reach_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- The crest class `2049 (mod 4096)` in label form: the jump there is `R(u) → R(243u)`. -/
theorem crestJumpOn_2049_mod_4096_iff_mul_two_hundred_forty_three :
    CrestJumpOn 4096 [2049] ReachesOne ↔
      ∀ u, u % 2 = 1 → ReachesOne u → ReachesOne (243 * u) := by
  have h := CrestMulPow.crestJumpOn_iff_mulPow (P := ReachesOne) reach_inv 5 (by norm_num)
  have e1 : (4 : ℕ) ^ (5 + 1) = 4096 := by norm_num
  have e2 : 2 * (4 : ℕ) ^ 5 + 1 = 2049 := by norm_num
  have e3 : (3 : ℕ) ^ 5 = 243 := by norm_num
  rw [e1, e2] at h
  unfold CrestMulPow.MulPow at h
  rw [e3] at h
  exact h

/-- **Collatz ⇔ `R(u) → R(243u)` for every odd `u`.** -/
theorem collatz_iff_mul_two_hundred_forty_three :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ u, u % 2 = 1 → ReachesOne u → ReachesOne (243 * u) :=
  collatz_iff_crest_2049_mod_4096.trans crestJumpOn_2049_mod_4096_iff_mul_two_hundred_forty_three

end CollatzConjecture.CrestClassThinFiveAll

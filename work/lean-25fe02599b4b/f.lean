import Collatz.Community.Ledger.MixedSecondPositivePurchase

/-! Eleven pairwise-disjoint shared-anchor second-gate purchases at the original
rank `W = ThreeLow224RankWindow.W 1` and under any dominated rank `R ≤ W` with
the original purse `W (B t) ≤ R C`.

Uses the sharper parent floor `4 * W (B t) ≥ 7 * 81000 * 2^(m t)` (since
`B t = 2 * 2^(m t) - 12` and `2^(m t) ≥ 48`) to reduce the odd-tail lengths `J`
and extend `MixedSecondCofinalPurchase` from 1 class mod `3^184` (27 classes
mod `3^187`) to eleven pairwise-disjoint progressions occupying exactly
`2979` of the `3^187` classes, subsuming the original `MixedSecondCofinalPurchase.Phase`
and preserving all prior receipt coverage.
-/
namespace CollatzConjecture.MixedSecondElevenAnchors
open Function Finset TriplingNineStackedThree
open MixedNamedEvenHelper (a B)
open MixedSecondTrajectory (m d)
open EvenCoverActualParent (W)
open ExactEvenGatePrice (rate)
open IndependentParentFrontier (Menu Refines Q)
open MixedSecondCofinalPurchase (modularCertificate)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private evaluate from Collatz.Community.Ledger.PredecessorMixedPhase

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096

structure AnchorRow where
  r : ℕ
  bPos : ℕ
  jL : ℕ
  cL : ℕ
  jU : ℕ
  cU : ℕ
  J : ℕ
  t0 : ℕ

def AnchorRow.Phase (row : AnchorRow) (t : ℕ) : Prop :=
  (2 : ℕ) ^ (m t + row.bPos) % 3 ^ row.J = row.r

instance (row : AnchorRow) (t : ℕ) : Decidable (row.Phase t) := by
  unfold AnchorRow.Phase
  infer_instance

def AnchorRow.stride (row : AnchorRow) : ℕ := 3 ^ (row.J - 2)
def AnchorRow.index (row : AnchorRow) (z : ℕ) : ℕ := row.t0 + row.stride * z

structure AnchorCert (row : AnchorRow) : Prop where
  hbL : row.bPos + 19 ≤ row.jL
  hbU : row.bPos + 24 ≤ row.jU
  hcL : row.cL = 2 ^ (row.jL - 19 - row.bPos) * row.r + 1
  hcU : row.cU = 2 ^ (row.jU - 24 - row.bPos) * row.r + 1
  hrepL : row.cL < 2 ^ row.jL
  hrepU : row.cU < 2 ^ row.jU
  hstepL : shortcutStep^[row.jL] (2 ^ row.jL - row.cL) = 1594306
  hslopeL : shortcutSlope row.jL (2 ^ row.jL - row.cL) = 1594323
  hstepU : shortcutStep^[row.jU] (2 ^ row.jU - row.cU) = 14348902
  hslopeU : shortcutSlope row.jU (2 ^ row.jU - row.cU) = 14348907
  hbudget : 4 * (rate * 196609) * 2 ^ (row.J + max (row.jL - 19) (row.jU - 24)) ≤
      7 * 81000 * 3 ^ row.J
  hJ2 : 2 ≤ row.J
  hJbig : row.r < 2 ^ (769 + row.bPos)
  hrLt : row.r < 3 ^ row.J
  hphase0 : (2 : ℕ) ^ (769 + row.bPos + 6 * row.t0) % 3 ^ row.J = row.r
  hperiod : (2 : ℕ) ^ (6 * 3 ^ (row.J - 2)) % 3 ^ row.J = 1

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

private theorem ofContact {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i j x y : ℕ} (hit : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y := by
  have hl := label inv i x
  rw [hit] at hl
  exact hl.trans (label inv j y).symm

private theorem parentPriceBound74 (t : ℕ) : 7 * 81000 * (2 : ℕ) ^ (m t) ≤ 4 * W (B t) := by
  have shape : B t = 2 * 2 ^ (m t) - 12 := by
    unfold B
    have same : a t = m t + 1 := by unfold a m; omega
    rw [same, pow_succ, Nat.mul_comm ((2 : ℕ) ^ (m t)) 2]
  have px : (48 : ℕ) ≤ 2 ^ (m t) :=
    (by decide : (48 : ℕ) ≤ 2 ^ 6).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show (6 : ℕ) ≤ m t by unfold m; omega))
  rw [MixedPhysicalMember.price t, shape]
  omega

theorem AnchorCert.phase {row : AnchorRow} (cert : AnchorCert row) (z : ℕ) :
    row.Phase (row.index z) := by
  induction z with
  | zero =>
    unfold AnchorRow.Phase AnchorRow.index
    have eq : m (row.t0 + row.stride * 0) + row.bPos = 769 + row.bPos + 6 * row.t0 := by
      unfold m; omega
    rw [eq]
    exact cert.hphase0
  | succ z ih =>
    unfold AnchorRow.Phase at ih ⊢
    have eq : m (row.index (z + 1)) + row.bPos =
        (m (row.index z) + row.bPos) + 6 * 3 ^ (row.J - 2) := by
      unfold AnchorRow.index AnchorRow.stride m
      rw [Nat.mul_succ]
      ring
    rw [eq, pow_add, Nat.mul_mod, ih, cert.hperiod, Nat.mul_one, Nat.mod_eq_of_lt cert.hrLt]

private theorem AnchorCert.lowerPrefix {row : AnchorRow} (cert : AnchorCert row) (t : ℕ) :
    shortcutStep^[row.jL] (2 ^ (m t + (row.jL - 19)) - row.cL) = shortcutStep^[19] (d t) := by
  let p := (2 : ℕ) ^ (m t - 19)
  have pp : 0 < p := Nat.two_pow_pos _
  have fact : (2 : ℕ) ^ (m t + (row.jL - 19)) = 2 ^ row.jL * p := by
    dsimp [p]
    rw [← pow_add]
    congr 1
    have := cert.hbL
    unfold m
    omega
  have form : 2 ^ (m t + (row.jL - 19)) - row.cL = (2 ^ row.jL - row.cL) + 2 ^ row.jL * (p - 1) := by
    rw [fact]
    have h1 : 1 ≤ p := pp
    have h2 : row.cL ≤ 2 ^ row.jL := cert.hrepL.le
    have hmul : 2 ^ row.jL * p = 2 ^ row.jL + 2 ^ row.jL * (p - 1) := by
      calc 2 ^ row.jL * p = 2 ^ row.jL * (1 + (p - 1)) := by congr 1; omega
        _ = 2 ^ row.jL + 2 ^ row.jL * (p - 1) := by ring
    omega
  rw [form, shortcutIterate_add_pow, MixedSecondTrajectory.lower19, cert.hstepL, cert.hslopeL]
  change 1594306 + 1594323 * (p - 1) = 1594323 * p - 17
  omega

private theorem AnchorCert.upperPrefix {row : AnchorRow} (cert : AnchorCert row) (t : ℕ) :
    shortcutStep^[row.jU] (2 ^ (m t + (row.jU - 24)) - row.cU) = shortcutStep^[24] (9 * d t - 1) := by
  let p := (2 : ℕ) ^ (m t - 24)
  have pp : 0 < p := Nat.two_pow_pos _
  have fact : (2 : ℕ) ^ (m t + (row.jU - 24)) = 2 ^ row.jU * p := by
    dsimp [p]
    rw [← pow_add]
    congr 1
    have := cert.hbU
    unfold m
    omega
  have form : 2 ^ (m t + (row.jU - 24)) - row.cU = (2 ^ row.jU - row.cU) + 2 ^ row.jU * (p - 1) := by
    rw [fact]
    have h1 : 1 ≤ p := pp
    have h2 : row.cU ≤ 2 ^ row.jU := cert.hrepU.le
    have hmul : 2 ^ row.jU * p = 2 ^ row.jU + 2 ^ row.jU * (p - 1) := by
      calc 2 ^ row.jU * p = 2 ^ row.jU * (1 + (p - 1)) := by congr 1; omega
        _ = 2 ^ row.jU + 2 ^ row.jU * (p - 1) := by ring
    omega
  rw [form, shortcutIterate_add_pow, MixedSecondTrajectory.upper24, cert.hstepU, cert.hslopeU]
  change 14348902 + 14348907 * (p - 1) = 14348907 * p - 5
  omega

private theorem AnchorCert.quotient {row : AnchorRow} (cert : AnchorCert row)
    {t : ℕ} (hp : row.Phase t) :
    ∃ q : ℕ, 0 < q ∧
      (2 : ℕ) ^ (m t + row.bPos) = row.r + 3 ^ row.J * q ∧
      2 ^ (m t + (row.jL - 19)) - row.cL = 3 ^ row.J * (2 ^ (row.jL - 19 - row.bPos) * q) - 1 ∧
      2 ^ (m t + (row.jU - 24)) - row.cU = 3 ^ row.J * (2 ^ (row.jU - 24 - row.bPos) * q) - 1 := by
  unfold AnchorRow.Phase at hp
  let q := (2 : ℕ) ^ (m t + row.bPos) / 3 ^ row.J
  have form : (2 : ℕ) ^ (m t + row.bPos) = row.r + 3 ^ row.J * q := by
    have h := Nat.mod_add_div ((2 : ℕ) ^ (m t + row.bPos)) (3 ^ row.J)
    rw [hp] at h
    exact h.symm
  have big : row.r < (2 : ℕ) ^ (m t + row.bPos) :=
    cert.hJbig.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by unfold m; omega))
  have pos : 0 < q := by
    by_contra stop
    have z : q = 0 := Nat.eq_zero_of_not_pos stop
    rw [z, Nat.mul_zero, Nat.add_zero] at form
    rw [form] at big
    exact Nat.lt_irrefl _ big
  have shiftL : (2 : ℕ) ^ (m t + (row.jL - 19)) =
      2 ^ (row.jL - 19 - row.bPos) * 2 ^ (m t + row.bPos) := by
    rw [← pow_add]; congr 1; have := cert.hbL; omega
  have shiftU : (2 : ℕ) ^ (m t + (row.jU - 24)) =
      2 ^ (row.jU - 24 - row.bPos) * 2 ^ (m t + row.bPos) := by
    rw [← pow_add]; congr 1; have := cert.hbU; omega
  refine ⟨q, pos, form, ?_, ?_⟩
  · rw [shiftL, form, cert.hcL]
    have e : 2 ^ (row.jL - 19 - row.bPos) * (row.r + 3 ^ row.J * q) =
        2 ^ (row.jL - 19 - row.bPos) * row.r + 3 ^ row.J * (2 ^ (row.jL - 19 - row.bPos) * q) := by
      ring
    rw [e]
    have h1 : 1 ≤ 3 ^ row.J * (2 ^ (row.jL - 19 - row.bPos) * q) :=
      Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.two_pow_pos _) pos)
    omega
  · rw [shiftU, form, cert.hcU]
    have e : 2 ^ (row.jU - 24 - row.bPos) * (row.r + 3 ^ row.J * q) =
        2 ^ (row.jU - 24 - row.bPos) * row.r + 3 ^ row.J * (2 ^ (row.jU - 24 - row.bPos) * q) := by
      ring
    rw [e]
    have h1 : 1 ≤ 3 ^ row.J * (2 ^ (row.jU - 24 - row.bPos) * q) :=
      Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.two_pow_pos _) pos)
    omega

private theorem AnchorCert.elementCost {row : AnchorRow} (cert : AnchorCert row)
    {t q d : ℕ} (hd : d ≤ max (row.jL - 19) (row.jU - 24) - row.bPos)
    (qform : (2 : ℕ) ^ (m t + row.bPos) = row.r + 3 ^ row.J * q) :
    rate * 196609 * (2 ^ row.J * (2 ^ d * q)) ≤ W (B t) := by
  let M : ℕ := 3 ^ row.J
  let X : ℕ := 2 ^ (m t)
  have hM : 0 < 4 * M := Nat.mul_pos (by decide) (by positivity)
  have hq : M * q ≤ 2 ^ row.bPos * X := by
    have h1 : M * q ≤ 2 ^ (m t + row.bPos) := by dsimp [M]; omega
    have h2 : (2 : ℕ) ^ (m t + row.bPos) = 2 ^ row.bPos * X := by
      dsimp [X]; rw [Nat.add_comm, pow_add]
    exact h1.trans_eq h2
  have hpow : 2 ^ row.J * 2 ^ d * 2 ^ row.bPos ≤
      2 ^ (row.J + max (row.jL - 19) (row.jU - 24)) := by
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    have := cert.hbL
    omega
  apply Nat.le_of_mul_le_mul_left _ hM
  calc
    4 * M * (rate * 196609 * (2 ^ row.J * (2 ^ d * q)))
      = (4 * (rate * 196609) * (2 ^ row.J * 2 ^ d)) * (M * q) := by ring
    _ ≤ (4 * (rate * 196609) * (2 ^ row.J * 2 ^ d)) * (2 ^ row.bPos * X) :=
        Nat.mul_le_mul_left _ hq
    _ = (4 * (rate * 196609) * (2 ^ row.J * 2 ^ d * 2 ^ row.bPos)) * X := by ring
    _ ≤ (4 * (rate * 196609) * 2 ^ (row.J + max (row.jL - 19) (row.jU - 24))) * X :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ ≤ (7 * 81000 * M) * X := Nat.mul_le_mul_right _ cert.hbudget
    _ = M * (7 * 81000 * X) := by ring
    _ ≤ M * (4 * W (B t)) := Nat.mul_le_mul_left _ (parentPriceBound74 t)
    _ = 4 * M * W (B t) := by ring

theorem AnchorCert.receipts {row : AnchorRow} (cert : AnchorCert row)
    {t : ℕ} (hp : row.Phase t) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      rate * 196609 * x ≤ W (B t) ∧ rate * 196609 * y ≤ W (B t) ∧
      shortcutStep^[row.jL + row.J] x = shortcutStep^[19] (d t) ∧
      shortcutStep^[row.jU + row.J] y = shortcutStep^[24] (9 * d t - 1) := by
  obtain ⟨q, pos, size, lo, hi⟩ := cert.quotient hp
  let dL := row.jL - 19 - row.bPos
  let dU := row.jU - 24 - row.bPos
  let x : ℕ := 2 ^ row.J * (2 ^ dL * q) - 1
  let y : ℕ := 2 ^ row.J * (2 ^ dU * q) - 1
  have h2J : (1 : ℕ) < 2 ^ row.J := by
    have := cert.hJ2
    exact (by decide : (1 : ℕ) < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) this)
  have qL : 0 < 2 ^ dL * q := Nat.mul_pos (Nat.two_pow_pos _) pos
  have qU : 0 < 2 ^ dU * q := Nat.mul_pos (Nat.two_pow_pos _) pos
  have px : 0 < x := Nat.sub_pos_of_lt (h2J.trans_le (Nat.le_mul_of_pos_right _ qL))
  have py : 0 < y := Nat.sub_pos_of_lt (h2J.trans_le (Nat.le_mul_of_pos_right _ qU))
  have bx : rate * 196609 * x ≤ W (B t) :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
      (cert.elementCost (d := dL) (by dsimp [dL]; omega) size)
  have byy : rate * 196609 * y ≤ W (B t) :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
      (cert.elementCost (d := dU) (by dsimp [dU]; omega) size)
  refine ⟨x, y, px, py, bx, byy, ?_, ?_⟩
  · rw [iterate_add_apply, show shortcutStep^[row.J] x = 3 ^ row.J * (2 ^ dL * q) - 1 from run _ _ qL, ← lo]
    exact cert.lowerPrefix t
  · rw [iterate_add_apply, show shortcutStep^[row.J] y = 3 ^ row.J * (2 ^ dU * q) - 1 from run _ _ qU, ← hi]
    exact cert.upperPrefix t

theorem AnchorCert.ofBudget {row : AnchorRow} (cert : AnchorCert row)
    {R : ℕ → ℕ} (dominated : ∀ n, R n ≤ W n) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {t C : ℕ}
    (hp : row.Phase t) (purse : W (B t) ≤ R C)
    (below : TriplingAgreementBelowWith R P C) :
    P (d t) ↔ P (9 * d t - 1) := by
  obtain ⟨x, y, px, py, bx, byy, l, r⟩ := cert.receipts hp
  have buy {n : ℕ} (pos : 0 < n) (b : rate * 196609 * n ≤ W (B t)) : P n ↔ P 1 := by
    apply EvenCoverActualParent.wallet inv below pos
    intro k h
    apply (dominated _).trans_lt
    rw [ExactEvenGatePrice.price]
    have fee := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < rate)
    have bound : rate * (196609 * n) ≤ W (B t) := by
      simpa only [Nat.mul_assoc] using b
    exact (fee.trans_le bound).trans_le purse
  have left := ofContact inv l
  have right := ofContact inv r
  exact left.symm.trans ((buy px bx).trans ((buy py byy).symm.trans right))

/-! Shared period certificates for the five distinct odd-tail lengths `J ∈ {182, 184, 186, 188, 189}`. -/

private theorem period182 : (2 : ℕ) ^ (6 * 3 ^ 180) % 3 ^ 182 = 1 := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem period184 : (2 : ℕ) ^ (6 * 3 ^ 182) % 3 ^ 184 = 1 := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem period186 : (2 : ℕ) ^ (6 * 3 ^ 184) % 3 ^ 186 = 1 := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem period188 : (2 : ℕ) ^ (6 * 3 ^ 186) % 3 ^ 188 = 1 := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem period189 : (2 : ℕ) ^ (6 * 3 ^ 187) % 3 ^ 189 = 1 := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

/-! The eleven disjoint shared-anchor rows. -/

def row0 : AnchorRow := ⟨23987, 12, 31, 23988, 39, 191897, 184,
  603147274599382276479288150238852585786154190407670000503939319476428820468114247195541⟩

def row1 : AnchorRow := ⟨25175, 12, 31, 25176, 39, 201401, 184,
  364457770266697635102495917884120415397380561430651012055832228175705411977326573039789⟩

def row2 : AnchorRow := ⟨47983, 13, 32, 47984, 40, 383865, 186,
  3364134821745807375556024720303908648348825579375711803750853415015188726888997932111536⟩

def row3 : AnchorRow := ⟨48235, 13, 32, 48236, 38, 96471, 182,
  24510758709811633059527265514454251592745159451394592908887186844035427267960106122544⟩

def row4 : AnchorRow := ⟨96479, 14, 33, 96480, 39, 192959, 184,
  676781302020364408035734234686339952403001059077044128139920376078406353166911682144900⟩

def row5 : AnchorRow := ⟨201463, 15, 35, 402927, 39, 201464, 186,
  4928357529702249663950637996909989345166514593931345481475526307745386732015701789907792⟩

def row6 : AnchorRow := ⟨385691, 16, 35, 385692, 41, 771383, 188,
  49410018607786153880165426512154847729981802120320957955963934053017507153984248348084970⟩

def row7 : AnchorRow := ⟨403295, 16, 35, 403296, 41, 806591, 188,
  35156802711095935500342810919803083583611196200834169633563689993969032000255954200825439⟩

def row8 : AnchorRow := ⟨767575, 17, 36, 767576, 42, 1535151, 189,
  40611065830704593234406910893652847680110264309239236200086919761916698577156588991280373⟩

def row9 : AnchorRow := ⟨771679, 17, 36, 771680, 42, 1543359, 189,
  26384571215023120602949615494165897847585079119038698736715227196602140208252131329872648⟩

def row10 : AnchorRow := ⟨806527, 17, 36, 806528, 42, 1613055, 189,
  58016451458858091974642024055478080030708423354504034588637748129409981944017397966476411⟩

def anchor : Fin 11 → AnchorRow
  | ⟨0, _⟩ => row0
  | ⟨1, _⟩ => row1
  | ⟨2, _⟩ => row2
  | ⟨3, _⟩ => row3
  | ⟨4, _⟩ => row4
  | ⟨5, _⟩ => row5
  | ⟨6, _⟩ => row6
  | ⟨7, _⟩ => row7
  | ⟨8, _⟩ => row8
  | ⟨9, _⟩ => row9
  | ⟨10, _⟩ => row10

private theorem phase0_0 : (2 : ℕ) ^ (769 + row0.bPos + 6 * row0.t0) % 3 ^ row0.J = row0.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem phase0_1 : (2 : ℕ) ^ (769 + row1.bPos + 6 * row1.t0) % 3 ^ row1.J = row1.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem phase0_2 : (2 : ℕ) ^ (769 + row2.bPos + 6 * row2.t0) % 3 ^ row2.J = row2.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem phase0_3 : (2 : ℕ) ^ (769 + row3.bPos + 6 * row3.t0) % 3 ^ row3.J = row3.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem phase0_4 : (2 : ℕ) ^ (769 + row4.bPos + 6 * row4.t0) % 3 ^ row4.J = row4.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem phase0_5 : (2 : ℕ) ^ (769 + row5.bPos + 6 * row5.t0) % 3 ^ row5.J = row5.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem phase0_6 : (2 : ℕ) ^ (769 + row6.bPos + 6 * row6.t0) % 3 ^ row6.J = row6.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem phase0_7 : (2 : ℕ) ^ (769 + row7.bPos + 6 * row7.t0) % 3 ^ row7.J = row7.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem phase0_8 : (2 : ℕ) ^ (769 + row8.bPos + 6 * row8.t0) % 3 ^ row8.J = row8.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem phase0_9 : (2 : ℕ) ^ (769 + row9.bPos + 6 * row9.t0) % 3 ^ row9.J = row9.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem phase0_10 : (2 : ℕ) ^ (769 + row10.bPos + 6 * row10.t0) % 3 ^ row10.J = row10.r := by
  apply modularCertificate (by decide +kernel) ?_ (by decide +kernel)
  decide_cbv

private theorem cert0 : AnchorCert row0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_0, by rw [show row0.J = 184 from rfl, show (184 : ℕ) - 2 = 182 from rfl]; exact period184⟩

private theorem cert1 : AnchorCert row1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_1, by rw [show row1.J = 184 from rfl, show (184 : ℕ) - 2 = 182 from rfl]; exact period184⟩

private theorem cert2 : AnchorCert row2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_2, by rw [show row2.J = 186 from rfl, show (186 : ℕ) - 2 = 184 from rfl]; exact period186⟩

private theorem cert3 : AnchorCert row3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_3, by rw [show row3.J = 182 from rfl, show (182 : ℕ) - 2 = 180 from rfl]; exact period182⟩

private theorem cert4 : AnchorCert row4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_4, by rw [show row4.J = 184 from rfl, show (184 : ℕ) - 2 = 182 from rfl]; exact period184⟩

private theorem cert5 : AnchorCert row5 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_5, by rw [show row5.J = 186 from rfl, show (186 : ℕ) - 2 = 184 from rfl]; exact period186⟩

private theorem cert6 : AnchorCert row6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_6, by rw [show row6.J = 188 from rfl, show (188 : ℕ) - 2 = 186 from rfl]; exact period188⟩

private theorem cert7 : AnchorCert row7 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_7, by rw [show row7.J = 188 from rfl, show (188 : ℕ) - 2 = 186 from rfl]; exact period188⟩

private theorem cert8 : AnchorCert row8 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_8, by rw [show row8.J = 189 from rfl, show (189 : ℕ) - 2 = 187 from rfl]; exact period189⟩

private theorem cert9 : AnchorCert row9 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_9, by rw [show row9.J = 189 from rfl, show (189 : ℕ) - 2 = 187 from rfl]; exact period189⟩

private theorem cert10 : AnchorCert row10 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide, by decide +kernel, by decide +kernel,
   phase0_10, by rw [show row10.J = 189 from rfl, show (189 : ℕ) - 2 = 187 from rfl]; exact period189⟩

theorem cert (i : Fin 11) : AnchorCert (anchor i) := by
  fin_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10

/-- Disjunction of the eleven shared-anchor phase conditions. -/
def AnyPhase (t : ℕ) : Prop := ∃ i : Fin 11, (anchor i).Phase t

instance (t : ℕ) : Decidable (AnyPhase t) := by
  unfold AnyPhase
  infer_instance

theorem phase_of_index (i : Fin 11) (z : ℕ) : AnyPhase ((anchor i).index z) :=
  ⟨i, (cert i).phase z⟩

/-- Row 0 (`mod 3^184`) strictly subsumes the original `MixedSecondCofinalPurchase.Phase` (`mod 3^186`). -/
theorem subsumes_first {t : ℕ} (h : MixedSecondCofinalPurchase.Phase t) : AnyPhase t := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  change (2 : ℕ) ^ (m t + 12) % 3 ^ 184 = 23987
  unfold MixedSecondCofinalPurchase.Phase at h
  have hdvd : (3 : ℕ) ^ 184 ∣ 3 ^ 186 := Nat.pow_dvd_pow 3 (by decide)
  calc
    (2 : ℕ) ^ (m t + 12) % 3 ^ 184
      = ((2 : ℕ) ^ (m t + 12) % 3 ^ 186) % 3 ^ 184 := (Nat.mod_mod_of_dvd _ hdvd).symm
    _ = 23987 % 3 ^ 184 := by rw [h]
    _ = 23987 := Nat.mod_eq_of_lt (by decide +kernel)

/-- Generic purse adapter: any dominated rank `R ≤ W` with caller purse at least `W (B t)`
buys `Q (d t)` whenever `AnyPhase t` holds. -/
theorem ofBudget {R : ℕ → ℕ} (dominated : ∀ n, R n ≤ W n) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {t C : ℕ}
    (hp : AnyPhase t) (purse : W (B t) ≤ R C)
    (below : TriplingAgreementBelowWith R P C) :
    P (d t) ↔ P (9 * d t - 1) := by
  obtain ⟨i, hi⟩ := hp
  exact (cert i).ofBudget dominated inv hi purse below

/-- At the original rank `W`, every index in all eleven progressions buys `Q (d t)`. -/
theorem atOriginalRank {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i : Fin 11) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (B ((anchor i).index z))) :
    P (d ((anchor i).index z)) ↔ P (9 * d ((anchor i).index z) - 1) :=
  ofBudget (fun _ => le_rfl) inv (phase_of_index i z) le_rfl below

/-- All eleven progressions are pairwise disjoint (already separated modulo `81 = 3^4`). -/
theorem pairwise_disjoint (i j : Fin 11) (hne : i ≠ j) (z₁ z₂ : ℕ) :
    (anchor i).index z₁ ≠ (anchor j).index z₂ := by
  have hdvd (k : Fin 11) : 81 ∣ (anchor k).stride := by
    have h4 : 4 ≤ (anchor k).J - 2 := by fin_cases k <;> decide
    exact (by decide : (81 : ℕ) = 3 ^ 4) ▸ Nat.pow_dvd_pow 3 h4
  have hmod (k : Fin 11) (z : ℕ) : (anchor k).index z % 81 = (anchor k).t0 % 81 := by
    obtain ⟨q, hq⟩ := hdvd k
    unfold AnchorRow.index
    rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  intro heq
  have hres : (anchor i).t0 % 81 = (anchor j).t0 % 81 := by
    rw [← hmod i z₁, ← hmod j z₂, heq]
  have hsep : (anchor i).t0 % 81 ≠ (anchor j).t0 % 81 := by
    fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | decide +kernel
  exact hsep hres

/-- Each seed `t0` is canonical (`t0 < 3^(J - 2)`), and the eleven disjoint progressions
occupy exactly `2979` of the `3^187` residue classes modulo `3^187`. -/
theorem seed_canonical (i : Fin 11) : (anchor i).t0 < (anchor i).stride := by
  fin_cases i <;> decide +kernel

theorem class_count_mod_3_187 :
    (Finset.univ.sum fun i : Fin 11 => 3 ^ (187 - ((anchor i).J - 2))) = 2979 := by
  decide

/-! Combined guarded criterion extending `MixedSecondGuardedCriterion` with all eleven anchors. -/

def Buy (R : ℕ → ℕ) (b n : ℕ) : Prop :=
  n = d (MixedSecondGuardedCriterion.index n) ∧
    AnyPhase (MixedSecondGuardedCriterion.index n) ∧
    W (B (MixedSecondGuardedCriterion.index n)) ≤ R b

instance (R : ℕ → ℕ) (b n : ℕ) : Decidable (Buy R b n) := by
  unfold Buy
  infer_instance

theorem paid {R : ℕ → ℕ} (domination : ∀ n, R n ≤ W n)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b n : ℕ} (below : TriplingAgreementBelowWith R P b) (buy : Buy R b n) : Q P n := by
  obtain ⟨form, phase, purse⟩ := buy
  have pay := ofBudget domination inv phase purse below
  exact form.symm ▸ pay

def filter (R : ℕ → ℕ) (F : Menu) (b : ℕ) : Finset ℕ :=
  (F b).filter fun n => ¬ Buy R b n

theorem refines (F : Menu) : Refines F (filter W F) := by
  apply IndependentParentFrontier.filter_paid F (Buy W)
  intro P inv b below n buy
  exact paid (fun _ => le_rfl) inv below buy

def frontier :=
  TernaryDonorGuard.combined (filter W SingleBottomPrice.frontier) (fun _ => false)

theorem combined_criterion {F : Menu} (current : Refines ScaledResidualRecursion.frontier F)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (previous : ℕ → Bool)
    (old : ∀ b, Bottom b → TriplingAgreementBelowWith W P b → previous b = true → Q P b) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
      (∀ b, Bottom b → TriplingAgreementBelowWith W P b →
        ∀ n ∈ TernaryDonorGuard.combined (filter W F) previous b, Q P n) :=
  TernaryDonorGuard.combined_criterion
    (IndependentParentFrontier.trans current (refines F)) inv previous old

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
      (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ n ∈ frontier b, Q P n) :=
  combined_criterion IndependentTypedFrontier.receipts inv (fun _ => false) (by simp)

/-- Preserves all earlier receipt coverage: every element surviving our eleven-anchor
frontier also survived `MixedSecondGuardedCriterion.frontier`. -/
theorem subset_previous (b : ℕ) : frontier b ⊆ MixedSecondGuardedCriterion.frontier b := by
  intro n mem
  by_cases root : TernaryDonorGuard.root b = true
  · simp [frontier, TernaryDonorGuard.combined, BoundedRepresentativePurchase.guarded, root] at mem
  have both : n ∈ filter W SingleBottomPrice.frontier b ∧
      n < 196609 * ReverseTypedFrontier.size b := by
    simpa [frontier, TernaryDonorGuard.combined, BoundedRepresentativePurchase.guarded,
      BoundedRepresentativePurchase.cut, root] using mem
  obtain ⟨inBase, notBuy11⟩ := mem_filter.mp both.1
  have notBuy1 : ¬ MixedSecondGuardedCriterion.Buy W b n := by
    rintro ⟨hform, hphase1, hpurse⟩
    exact notBuy11 ⟨hform, subsumes_first hphase1, hpurse⟩
  have inOldFilter : n ∈ MixedSecondGuardedCriterion.filter W SingleBottomPrice.frontier b :=
    mem_filter.mpr ⟨inBase, notBuy1⟩
  simpa [MixedSecondGuardedCriterion.frontier, TernaryDonorGuard.combined,
    BoundedRepresentativePurchase.guarded, BoundedRepresentativePurchase.cut, root] using
    (show n ∈ MixedSecondGuardedCriterion.filter W SingleBottomPrice.frontier b ∧
      n < 196609 * ReverseTypedFrontier.size b from ⟨inOldFilter, both.2⟩)

#print axioms cert
#print axioms phase_of_index
#print axioms subsumes_first
#print axioms ofBudget
#print axioms atOriginalRank
#print axioms pairwise_disjoint
#print axioms seed_canonical
#print axioms class_count_mod_3_187
#print axioms paid
#print axioms refines
#print axioms combined_criterion
#print axioms criterion
#print axioms subset_previous

end CollatzConjecture.MixedSecondElevenAnchors

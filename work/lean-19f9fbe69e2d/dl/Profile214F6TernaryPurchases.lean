import Collatz.Community.Ledger.Profile214GapThreeF6
import Collatz.Community.Ledger.OriginalSparseSharpSourcePrice

/-! A signed odd-denominator reference for arbitrarily long positive prefixes. -/
namespace CollatzConjecture.F6SignedReplay

open Function
open TowerJumpIsCollatz (ss_even ss_odd)

def reference (den z : ℤ) : ℤ :=
  if z % 2 = 0 then z / 2 else (3*z+den) / 2

def slope (den : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 1
  | i+1, z => (if z % 2 = 0 then 1 else 3) * slope den i (reference den z)

theorem slope_add (den z : ℤ) (i j : ℕ) :
    slope den (i+j) z = slope den i z * slope den j ((reference den)^[i] z) := by
  induction i generalizing z with
  | zero => simp [slope]
  | succ i ih =>
    rw [show i+1+j = (i+j)+1 by omega, slope, iterate_succ_apply, ih, slope, mul_assoc]

theorem slope_le (den z : ℤ) (i : ℕ) : slope den i z ≤ 3^i := by
  induction i generalizing z with
  | zero => simp [slope]
  | succ i ih =>
    rw [slope, pow_succ]
    have le := ih (reference den z)
    split_ifs <;> omega

private theorem parity_match {den z k : ℤ} {y : ℕ}
    (odd : den % 2 = 1) (diff : den*(y:ℤ) = z+2*k) :
    (y:ℤ) % 2 = z % 2 := by
  have par := congrArg (· % (2:ℤ)) diff
  rw [Int.mul_emod, odd, one_mul, Int.emod_emod, Int.add_emod, Int.mul_emod] at par
  simpa using par

private theorem step_match {den z k : ℤ} {y : ℕ}
    (odd : den % 2 = 1) (diff : den*(y:ℤ) = z+2*k) :
    den * (shortcutStep y : ℤ) = reference den z + (if z%2=0 then 1 else 3)*k ∧
    2 * shortcutStep y = (if z%2=0 then 1 else 3)*y + (if z%2=0 then 0 else 1) := by
  have par := parity_match odd diff
  by_cases zero : z % 2 = 0
  · have ey : y % 2 = 0 := by exact_mod_cast par.trans zero
    simp only [reference, if_pos zero, one_mul, add_zero, ss_even _ ey]
    have yn : 2*(y/2) = y := by omega
    have yn' : (2:ℤ)*((y/2:ℕ):ℤ) = (y:ℤ) := by exact_mod_cast yn
    constructor
    · apply (mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide))
      have hz : 2*(z/2) = z := by omega
      rw [mul_add, ← mul_assoc, mul_comm (2:ℤ) den, mul_assoc, yn', hz, diff]
    · exact yn
  · have pz : z % 2 = 1 := by omega
    have oy : y % 2 = 1 := by exact_mod_cast par.trans pz
    simp only [reference, if_neg zero, ss_odd _ oy]
    have yn : 2*((3*y+1)/2) = 3*y+1 := by omega
    have yn' : (2:ℤ)*(((3*y+1)/2:ℕ):ℤ) = 3*(y:ℤ)+1 := by exact_mod_cast yn
    have hz : 2*((3*z+den)/2) = 3*z+den := by omega
    constructor
    · apply (mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide))
      rw [mul_add, ← mul_assoc, mul_comm (2:ℤ) den, mul_assoc, yn', hz]
      calc
        den*(3*(y:ℤ)+1) = 3*(den*y)+den := by ring
        _ = 3*z+den+2*(3*k) := by rw [diff]; ring
    · exact yn

theorem replay_bounds {den z k : ℤ} {y i : ℕ}
    (odd : den%2=1) (diff : den*(y:ℤ) = z+2^i*k) :
    slope den i z*y ≤ 2^i*shortcutStep^[i] y ∧
    2^i*shortcutStep^[i] y+2^i ≤ slope den i z*y+3^i := by
  induction i generalizing y z k with
  | zero => simp [slope]
  | succ i ih =>
    have evenDiff : den*(y:ℤ) = z+2*(2^i*k) := by rw [diff, pow_succ]; ring
    obtain ⟨step, stepNat⟩ := step_match odd evenDiff
    rw [show (if z%2=0 then (1:ℤ) else 3)*(2^i*k) =
      2^i*((if z%2=0 then 1 else 3)*k) by ring] at step
    obtain ⟨lo, hi⟩ := ih step
    rw [iterate_succ_apply, pow_succ, pow_succ, slope]
    have bound := slope_le den (reference den z) i
    set a := slope den i (reference den z)
    generalize shortcutStep^[i] (shortcutStep y) = x at lo hi ⊢
    by_cases p : z%2=0
    · simp only [if_pos p, one_mul, add_zero] at stepNat ⊢
      rw [← stepNat]
      constructor <;> nlinarith only [lo, hi, Nat.zero_le (3^i)]
    · simp only [if_neg p] at stepNat ⊢
      have prod := congrArg (a * ·) stepNat
      simp only [mul_add, mul_one] at prod
      constructor <;> nlinarith only [lo, hi, bound, prod]

theorem replay_bounds_le {den z k : ℤ} {y h i : ℕ}
    (odd : den%2=1) (diff : den*(y:ℤ) = z+2^h*k) (i_le : i ≤ h) :
    slope den i z*y ≤ 2^i*shortcutStep^[i] y ∧
    2^i*shortcutStep^[i] y+2^i ≤ slope den i z*y+3^i := by
  apply replay_bounds odd (k := 2^(h-i)*k)
  rw [diff, ← mul_assoc, ← pow_add, Nat.add_sub_of_le i_le]

private theorem step_half (y : ℕ) : y ≤ 2*shortcutStep y := by
  by_cases p : y % 2 = 0
  · rw [ss_even _ p]; omega
  · rw [ss_odd _ (by omega)]; omega

theorem iterate_half (i y : ℕ) : y ≤ 2^i*shortcutStep^[i] y := by
  induction i generalizing y with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply, pow_succ, mul_comm (2^i) 2, mul_assoc]
    exact (step_half y).trans (Nat.mul_le_mul_left 2 (ih _))

theorem periodic_power {den z : ℤ} {p : ℕ}
    (back : (reference den)^[p] z = z) (n : ℕ) :
    (reference den)^[p*n] z = z ∧ slope den (p*n) z = (slope den p z)^n := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    simp [Nat.mul_succ, iterate_add_apply, slope_add, ih.1, ih.2, back, pow_succ]

theorem insert_periods {den z : ℤ} {a p : ℕ}
    (back : (reference den)^[p] ((reference den)^[a] z) = (reference den)^[a] z)
    (n r : ℕ) :
    slope den (a+p*n+r) z =
      (slope den p ((reference den)^[a] z))^n * slope den (a+r) z := by
  obtain ⟨backN, slopeN⟩ := periodic_power back n
  rw [Nat.add_assoc a (p*n) r, slope_add den z a, slope_add den ((reference den)^[a] z) (p*n),
    backN, slopeN, slope_add den z a]
  ac_rfl

theorem stays_above {den z : ℤ} {a p : ℕ} (p_pos : 0 < p)
    (back : (reference den)^[p] ((reference den)^[a] z) = (reference den)^[a] z)
    (expands : 2^p ≤ slope den p ((reference den)^[a] z))
    (initial : ∀ i ≤ a+p, 2^i ≤ slope den i z) (i : ℕ) : 2^i ≤ slope den i z := by
  by_cases early : i ≤ a
  · exact initial _ (by omega)
  let n := (i-a)/p
  let r := (i-a)%p
  have r_lt : r < p := Nat.mod_lt _ p_pos
  have decomp : i = a+p*n+r := by
    have eq := Nat.mod_add_div (i-a) p
    change (i-a)%p+p*((i-a)/p) = i-a at eq
    dsimp [n,r]
    omega
  rw [decomp, insert_periods back, Nat.add_assoc, Nat.add_comm (p*n) r, ← Nat.add_assoc,
    pow_add, pow_mul, mul_comm (2^(a+r))]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left expands _) (initial _ (by omega))

theorem slope_reserve {den z : ℤ} {a p h : ℕ} (p_pos : 0 < p) (height : a ≤ h)
    (back : (reference den)^[p] ((reference den)^[a] z) = (reference den)^[a] z)
    (expands : 2^(p+1) ≤ slope den p ((reference den)^[a] z))
    (initial : ∀ i, 2^i ≤ slope den i z) :
    2^h*2^((h-a)/p) ≤ slope den h z := by
  let n := (h-a)/p
  let r := (h-a)%p
  have decomp : h = a+p*n+r := by
    have eq := Nat.mod_add_div (h-a) p
    dsimp [n,r]
    omega
  change 2^h*2^n ≤ _
  rw [decomp, insert_periods back]
  have product := Nat.mul_le_mul (Nat.pow_le_pow_left expands n) (initial (a+r))
  rw [← pow_mul, Nat.add_mul, one_mul, pow_add, pow_add] at product
  rw [pow_add, pow_add]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using product

theorem contracts {den z k : ℤ} {y h i : ℕ} (odd : den%2=1)
    (diff : den*(y:ℤ) = z+2^h*k) (i_le : i ≤ h)
    (smaller : slope den i z < 2^i) (large : 3^i < y) : shortcutStep^[i] y < y := by
  have upper := (replay_bounds_le odd diff i_le).2
  by_contra! failed
  have noDrop := Nat.mul_le_mul_left (2^i) failed
  have gap := Nat.mul_le_mul_right y (show slope den i z+1 ≤ 2^i by omega)
  rw [add_mul, one_mul] at gap
  omega

theorem live_of_reserve {den z k : ℤ} {y h q : ℕ} (odd : den%2=1)
    (diff : den*(y:ℤ) = z+2^h*k) (initial : ∀ i ≤ h, 2^i ≤ slope den i z)
    (reserve : 2^h*2^q ≤ slope den h z) {i : ℕ} (length : i ≤ h+q) :
    y ≤ shortcutStep^[i] y := by
  by_cases near : i ≤ h
  · have lower := (Nat.mul_le_mul_right y (initial _ near)).trans (replay_bounds_le odd diff near).1
    exact Nat.le_of_mul_le_mul_left lower (by positivity)
  have lower := (Nat.mul_le_mul_right y reserve).trans (replay_bounds odd diff).1
  rw [mul_assoc] at lower
  have bank : 2^q*y ≤ shortcutStep^[h] y := Nat.le_of_mul_le_mul_left lower (by positivity)
  have hEq : i = (i-h)+h := by omega
  have larger := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show i-h ≤ q by omega)
  have spend := (Nat.mul_le_mul_right y larger).trans (bank.trans (iterate_half (i-h) _))
  have small : y ≤ shortcutStep^[i-h] (shortcutStep^[h] y) :=
    Nat.le_of_mul_le_mul_left spend (by positivity)
  rwa [← iterate_add_apply, ← hEq] at small

end CollatzConjecture.F6SignedReplay

/-! Geometry and signed clock certificates for the original request rays. -/
namespace CollatzConjecture.F6Request

open Function
open F6SignedReplay
open TriplingOneFamilySparseRequests (RequestRay source)
open Profile214GapThreeF6 (mass helper)

def index (j : ℕ) : ℕ := 1326135+2097152*j
def base (row : RequestRay) : ℕ := row.parentBase / 144
def stride (row : RequestRay) : ℕ := row.parentStride / 144
def factor (row : RequestRay) : ℕ := (stride row).gcd 2097152
def period (row : RequestRay) : ℕ := stride row / factor row
def scale (row : RequestRay) : ℕ := 2097152 / factor row

def compatible (row : RequestRay) : Prop := base row % factor row = 1326135 % factor row
instance (row : RequestRay) : Decidable (compatible row) := inferInstanceAs (Decidable (_ = _))

def displacement (row : RequestRay) : ℤ := ((base row : ℤ)-1326135)/(factor row : ℤ)
def residue (row : RequestRay) : ℕ :=
  ((displacement row * Int.gcdA (scale row) (period row)) % (period row : ℤ)).toNat

def denom (row : RequestRay) : ℕ := period row * 177147
def coeff (row : RequestRay) : ℕ := row.sourceStride * scale row
def center (row : RequestRay) : ℤ :=
  (denom row : ℤ)*row.sourceBase-(row.sourceStride : ℤ)*displacement row*177147-
    (coeff row : ℤ)*112019

def Geometry (row : RequestRay) : Prop :=
  row.parentBase % 144 = 10 ∧ row.parentStride % 144 = 0 ∧ 0 < stride row ∧
    base row ≤ 3772076195658
instance (row : RequestRay) : Decidable (Geometry row) := inferInstanceAs (Decidable (_ ∧ _))

def Candidate (row : RequestRay) : Prop :=
  0 < period row ∧ residue row < period row ∧ period row ∣ (4782969:ℕ) ∧
  3^(Nat.log 3 (period row)) = period row ∧
  index (residue row) ≡ base row [MOD stride row]
instance (row : RequestRay) : Decidable (Candidate row) := inferInstanceAs (Decidable (_ ∧ _))

def SourceBounds (row : RequestRay) : Prop :=
  0 < denom row ∧ (denom row : ℤ)%2=1 ∧ denom row ≤ coeff row ∧ coeff row < 8192*denom row ∧
  -81*(denom row : ℤ) < center row ∧ center row < 81*(denom row : ℤ)
instance (row : RequestRay) : Decidable (SourceBounds row) := inferInstanceAs (Decidable (_ ∧ _))

inductive SignedClock where
  | contract (clock : ℕ)
  | grow (preperiod : ℕ) (long : Bool)
  | unresolved
  deriving DecidableEq

def cycleLength (long : Bool) : ℕ := if long then 11 else 1
def cycleOdds (long : Bool) : ℕ := if long then 7 else 1
def cycleState (den : ℤ) (long : Bool) : ℤ := if long then -61*den else -den

def seek (den : ℤ) : ℕ → ℕ → ℤ → ℕ → SignedClock
  | 0, _, _, _ => .unresolved
  | fuel+1, i, z, s =>
    if s < 2^i then .contract i
    else if z = -den then .grow i false
    else if z = -61*den then .grow i true
    else seek den fuel (i+1) (reference den z) ((if z%2=0 then 1 else 3)*s)

def clock (row : RequestRay) : SignedClock := seek (denom row) 44 0 (center row) 1

def ClockValid (den z : ℤ) : SignedClock → Prop
  | .contract i => i ≤ 40 ∧ slope den i z < 2^i
  | .grow pre long =>
    let p := cycleLength long
    let origin := (reference den)^[pre] z
    pre ≤ 32 ∧ origin = cycleState den long ∧ (reference den)^[p] origin = origin ∧
    slope den p origin = 3^(cycleOdds long) ∧
    ∀ i : Fin (pre+p+1), 2^(i:ℕ) ≤ slope den i z
  | .unresolved => False

instance (den z : ℤ) (claim : SignedClock) : Decidable (ClockValid den z claim) := by
  cases claim <;> unfold ClockValid <;> infer_instance

def Valid (row : RequestRay) : Prop :=
  Geometry row ∧ (if compatible row then
    Candidate row ∧ SourceBounds row ∧ ClockValid (denom row) (center row) (clock row)
    else True)
instance (row : RequestRay) : Decidable (Valid row) := inferInstanceAs (Decidable (_ ∧ _))

theorem candidate_valid {row : RequestRay} (valid : Valid row) (hit : compatible row) :
    Candidate row ∧ SourceBounds row ∧ ClockValid (denom row) (center row) (clock row) := by
  simpa only [if_pos hit] using valid.2

theorem index_shape (j : ℕ) : helper j = 10+144*index j := by
  dsimp [helper, index]
  omega

theorem parent_shape {row : RequestRay} (ok : Geometry row) (t : ℕ) :
    TriplingOneFamilySparseRequests.parent row t = 10+144*(base row+stride row*t) := by
  have a := Nat.mod_add_div row.parentBase 144
  have b := Nat.mod_add_div row.parentStride 144
  rw [ok.1, ← base] at a
  rw [ok.2.1, zero_add, ← stride] at b
  unfold TriplingOneFamilySparseRequests.parent
  rw [← a, ← b]
  ring

theorem occurrence_iff {row : RequestRay} (ok : Geometry row) (j t : ℕ) :
    TriplingOneFamilySparseRequests.parent row t = helper j ↔ base row+stride row*t = index j := by
  rw [parent_shape ok, index_shape]
  omega

private theorem factorizations {row : RequestRay} :
    factor row*period row = stride row ∧ factor row*scale row = 2097152 := by
  unfold period scale factor
  exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩

theorem compatible_of_occurrence {row : RequestRay} {j t : ℕ}
    (occur : base row+stride row*t = index j) : compatible row := by
  obtain ⟨dEq,cEq⟩ := factorizations (row := row)
  have eq := congrArg (· % factor row) occur
  unfold index at eq
  rw [← dEq, ← cEq] at eq
  simpa [compatible, Nat.mul_assoc] using eq

theorem incidence_iff {row : RequestRay} {j : ℕ} (ok : Geometry row) (cand : Candidate row)
    (large : base row ≤ index j) :
    (∃ t, base row+stride row*t = index j) ↔ j%period row=residue row := by
  have md : 0 < stride row := ok.2.2.1
  have candidateMod : index (residue row) ≡ base row [MOD stride row] := cand.2.2.2.2
  have cancel : (index j ≡ index (residue row) [MOD stride row]) ↔
      (j ≡ residue row [MOD period row]) := by
    unfold index
    rw [Nat.ModEq.add_iff_left (Nat.ModEq.refl 1326135)]
    constructor
    · exact Nat.ModEq.cancel_left_div_gcd md
    · intro same
      have c := same.mul_left' 2097152
      have dv : stride row ∣ 2097152 * period row := by
        obtain ⟨deq,ceq⟩ := factorizations (row := row)
        refine ⟨scale row,?_⟩
        rw [← deq, ← ceq]
        ring
      exact c.of_dvd dv
  constructor
  · rintro ⟨t, ht⟩
    have congr : index j ≡ base row [MOD stride row] := by
      rw [← ht]
      simp [Nat.ModEq]
    have hit := cancel.mp (congr.trans candidateMod.symm)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt cand.2.1] at hit
  · intro hit
    have modulo : j ≡ residue row [MOD period row] := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt cand.2.1]
    have congr := (cancel.mpr modulo).trans candidateMod
    obtain ⟨t, q⟩ := (Nat.modEq_iff_dvd' large).mp congr.symm
    exact ⟨t, by omega⟩

theorem source_equation {row : RequestRay} {j t : ℕ} (hit : compatible row)
    (occur : base row+stride row*t = index j) :
    (denom row : ℤ)*(source row t : ℤ) = (coeff row : ℤ)*(mass j : ℤ)+center row := by
  obtain ⟨deq,ceq⟩ := factorizations (row := row)
  have fp : (factor row : ℤ) ≠ 0 := by
    have po := Nat.gcd_pos_of_pos_right (stride row) (show 0 < (2097152:ℕ) by decide)
    exact_mod_cast po.ne'
  have off : (factor row : ℤ) * displacement row = (base row : ℤ)-1326135 := by
    have h : 1326135 ≡ base row [MOD factor row] := hit.symm
    unfold displacement
    have dvd : (factor row : ℤ) ∣ (base row : ℤ)-1326135 := by
      simpa only [Nat.cast_ofNat] using h.dvd
    exact (mul_comm _ _).trans (Int.ediv_mul_cancel dvd)
  have zEq : (displacement row : ℤ)+(period row : ℤ)*t = (scale row : ℤ)*j := by
    apply (mul_left_cancel₀ fp)
    have dz : (factor row : ℤ)*(period row : ℤ)=(stride row : ℤ) := by exact_mod_cast deq
    have cz : (factor row : ℤ)*(scale row : ℤ)=2097152 := by exact_mod_cast ceq
    have occ : (base row : ℤ)+(stride row : ℤ)*t=1326135+2097152*(j:ℤ) := by
      unfold index at occur
      exact_mod_cast occur
    rw [mul_add, off, ← mul_assoc, dz, ← mul_assoc, cz]
    linarith only [occ]
  have multi := congrArg (fun x : ℤ => x*((row.sourceStride : ℤ)*177147)) zEq
  simp only [denom, coeff, center, source, mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [multi]

end CollatzConjecture.F6Request

namespace CollatzConjecture.F6Request

open Function F6SignedReplay
open TriplingOneFamilySparseRequests (RequestRay source drops)
open Profile214GapThreeF6 (mass helper)

private theorem shortcut_pos {n : ℕ} (pos : 0 < n) : 0 < shortcutStep n := by
  by_cases p : n%2=0
  · rw [TowerJumpIsCollatz.ss_even _ p]; omega
  · rw [TowerJumpIsCollatz.ss_odd _ (by omega)]; omega

private theorem iterate_pos {n : ℕ} (pos : 0 < n) (i : ℕ) : 0 < shortcutStep^[i] n := by
  induction i generalizing n with
  | zero => exact pos
  | succ i ih => rw [iterate_succ_apply]; exact ih (shortcut_pos pos)

private theorem drops_false_iff {n y f : ℕ} (pos : 0 < y) :
    drops n f y = false ↔ ∀ i ≤ f, n ≤ shortcutStep^[i] y := by
  induction f generalizing y with
  | zero => simp [drops, pos, Nat.le_zero]
  | succ f ih =>
    rw [drops, Bool.or_eq_false_iff, ih (shortcut_pos pos)]
    simp only [decide_eq_false_iff_not, pos, true_and, Nat.not_lt]
    constructor
    · rintro ⟨start, later⟩ i hi
      cases i with
      | zero => exact start
      | succ i => rw [iterate_succ_apply]; exact later i (by omega)
    · intro all
      refine ⟨all 0 (by omega), fun i hi => ?_⟩
      rw [← iterate_succ_apply]
      exact all (i+1) (by omega)

def Phase (j h w : ℕ) : Prop :=
  mass j = 2^h*w ∧ 8192 ≤ h ∧ Odd w ∧ 1 ≤ w ∧ w ≤ 2^(h/256)

theorem phase_mass_bounds {j h w : ℕ} (ph : Phase j h w) :
    2^h ≤ mass j ∧ mass j ≤ 2^(h+h/256) := by
  obtain ⟨eq,_,_,pos,up⟩ := ph
  rw [eq, pow_add]
  exact ⟨Nat.le_mul_of_pos_right _ pos,Nat.mul_le_mul_left _ up⟩

theorem phase_index_large {j h w : ℕ} (ph : Phase j h w) : 3772076195658 < index j := by
  have big : (3772076195658:ℕ) < 2^42 := by decide +kernel
  have mid := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 42 ≤ h from le_trans (by decide) ph.2.1)
  have l := (big.trans_le mid).trans_le (phase_mass_bounds ph).1
  unfold index mass at *
  omega

private theorem source_lifetime {row : RequestRay} {j h w t : ℕ} (ph : Phase j h w)
    (bounds : SourceBounds row)
    (eq : (denom row : ℤ)*(source row t : ℤ) = (coeff row : ℤ)*(mass j : ℤ)+center row) :
    h ≤ (source row t).size ∧ (source row t).size ≤ h+h/256+14 ∧ 3^40 < source row t := by
  obtain ⟨denPos,_,ale,aup,blo,bhi⟩ := bounds
  obtain ⟨massLo,massHi⟩ := phase_mass_bounds ph
  have massPos : 0 < mass j := lt_of_lt_of_le (by positivity) massLo
  have denZ : (0:ℤ) < (denom row : ℤ) := by exact_mod_cast denPos
  have aloZ : (denom row : ℤ) ≤ (coeff row : ℤ) := by exact_mod_cast ale
  have aupZ : (coeff row : ℤ) ≤ 8192*(denom row : ℤ) := by exact_mod_cast aup.le
  have massZ : (0:ℤ) < (mass j : ℤ) := by exact_mod_cast massPos
  have lowerMul := mul_le_mul_of_nonneg_right aloZ massZ.le
  have upperMul := mul_le_mul_of_nonneg_right aupZ massZ.le
  have m81 : (81:ℤ) ≤ 8192*(mass j : ℤ) := by omega
  have ylo : (mass j : ℤ)-81 < (source row t : ℤ) := by
    apply lt_of_mul_lt_mul_left _ denZ.le
    linarith only [eq,blo,lowerMul]
  have yhi : (source row t : ℤ) < 16384*(mass j : ℤ) := by
    apply lt_of_mul_lt_mul_left _ denZ.le
    have extra := mul_le_mul_of_nonneg_left m81 denZ.le
    linarith only [eq,bhi,upperMul,extra]
  have yhiNat : source row t < 16384*mass j := by exact_mod_cast yhi
  have powGap : 2^(h-1)+81 ≤ 2^h := by
    have before : 7 ≤ h-1 := by have := ph.2.1; omega
    have pos81 := (show (81:ℕ) ≤ 2^7 by decide).trans
      (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) before)
    nth_rw 2 [show h = (h-1)+1 by have := ph.2.1; omega]
    rw [pow_succ]
    omega
  have lowNat : 2^(h-1) < source row t := by
    have hcast : (2:ℤ)^(h-1)+81 ≤ (mass j : ℤ) := by exact_mod_cast powGap.trans massLo
    exact_mod_cast (show (2:ℤ)^(h-1) < (source row t : ℤ) by linarith only [hcast,ylo])
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.lt_size.mpr (Nat.le_of_lt lowNat)
    have := ph.2.1
    omega
  · apply Nat.size_le.mpr
    rw [pow_add]
    exact yhiNat.trans_le (by simpa [mul_comm] using Nat.mul_le_mul_left 16384 massHi)
  · have n : 64 ≤ h-1 := by have := ph.2.1; omega
    have c : (3:ℕ)^40 < 2^64 := by decide +kernel
    exact (c.trans_le (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) n)).trans lowNat

private theorem cycle_reserves {den z : ℤ} {a : ℕ} {long : Bool}
    (certificate : ClockValid den z (.grow a long)) {h : ℕ} (big : 8192 ≤ h) :
    (∀ i, 2^i ≤ slope den i z) ∧ 2^h*2^(h/256+14) ≤ slope den h z := by
  obtain ⟨aBound,_,back,s,checks⟩ := certificate
  have lp : 0 < cycleLength long := by cases long <;> decide
  have expands : 2^(cycleLength long) ≤ slope den (cycleLength long) ((reference den)^[a] z) := by
    rw [s]; cases long <;> decide
  have all := stays_above lp back expands (fun i hi => checks ⟨i, Nat.lt_succ_of_le hi⟩)
  let laps := if long then 11 else 121
  have product : cycleLength long * laps = 121 := by cases long <;> decide
  obtain ⟨backMany,slopeMany⟩ := periodic_power back laps
  rw [product] at backMany slopeMany
  have evenBigger : 2^(121+1) ≤ slope den 121 ((reference den)^[a] z) := by
    rw [slopeMany,s]
    cases long <;> decide +kernel
  have a_le : a ≤ h := by omega
  have room : h/256+14 ≤ (h-a)/121 := by omega
  refine ⟨all, ?_⟩
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) room)).trans ?_
  exact slope_reserve (by decide : 0 < (121:ℕ)) a_le backMany evenBigger all

def growing (row : RequestRay) : Prop := ∃ a long, clock row = .grow a long

theorem survives_iff {row : RequestRay} {j h w t : ℕ} (valid : Valid row)
    (ph : Phase j h w) (occur : base row+stride row*t = index j) :
    drops (source row t) (source row t).size (source row t) = false ↔ growing row := by
  have hit := compatible_of_occurrence occur
  obtain ⟨_,bounds,checked⟩ := candidate_valid valid hit
  have eq := source_equation hit occur
  obtain ⟨fuelLo,fuelHi,large⟩ := source_lifetime ph bounds eq
  have positive : 0 < source row t := lt_of_le_of_lt (by decide) large
  have delta : (denom row : ℤ)*(source row t : ℤ) = center row+2^h*((coeff row : ℤ)*w) := by
    rw [eq, ph.1]
    push_cast
    ring
  rw [drops_false_iff positive]
  unfold growing
  cases evaluation : clock row with
  | unresolved => rw [evaluation] at checked; exact False.elim checked
  | contract i =>
    rw [evaluation] at checked
    obtain ⟨depth,smaller⟩ := checked
    have clock_le : i ≤ h := by have := ph.2.1; omega
    have lim : 3^i < source row t :=
      (Nat.pow_le_pow_right (show 0 < (3:ℕ) by decide) depth).trans_lt large
    have fell := contracts bounds.2.1 delta clock_le smaller lim
    constructor
    · intro live
      exact False.elim ((Nat.not_le_of_gt fell) (live i (clock_le.trans fuelLo)))
    · rintro ⟨a,long,bad⟩; cases bad
  | grow a long =>
    rw [evaluation] at checked
    obtain ⟨all,save⟩ := cycle_reserves checked ph.2.1
    constructor
    · exact fun _ => ⟨a,long,rfl⟩
    · intro _ i hi
      exact live_of_reserve bounds.2.1 delta (fun i _ => all i) save (by omega)

end CollatzConjecture.F6Request

namespace CollatzConjecture.F6TernaryTrie

inductive Trie where
  | empty
  | full
  | branch (zero one two : Trie)
  deriving DecidableEq

def Trie.contains : Trie → ℕ → Bool
  | .empty, _ => false
  | .full, _ => true
  | .branch a b c, j =>
    if j%3=0 then a.contains (j/3) else if j%3=1 then b.contains (j/3) else c.contains (j/3)

def Trie.children : Trie → Trie × Trie × Trie
  | .branch a b c => (a,b,c)
  | .empty => (.empty,.empty,.empty)
  | .full => (.full,.full,.full)

def combine : Trie → Trie → Trie → Trie
  | .full, .full, .full => .full
  | a,b,c => .branch a b c

theorem combine_contains (a b c : Trie) (j : ℕ) :
    (combine a b c).contains j = (Trie.branch a b c).contains j := by
  cases a <;> cases b <;> cases c <;> simp [combine,Trie.contains]

theorem child_contains (t : Trie) (j : ℕ) :
    (Trie.branch t.children.1 t.children.2.1 t.children.2.2).contains j=t.contains j := by
  cases t <;> simp [Trie.children,Trie.contains]

def insert : ℕ → ℕ → Trie → Trie
  | 0, _, _ => .full
  | k+1, r, t =>
    let (a,b,c) := t.children
    if r%3=0 then combine (insert k (r/3) a) b c
    else if r%3=1 then combine a (insert k (r/3) b) c
    else combine a b (insert k (r/3) c)

private theorem mod_split (j r k : ℕ) :
    (j ≡ r [MOD 3^(k+1)]) ↔ j%3=r%3 ∧ (j/3 ≡ r/3 [MOD 3^k]) := by
  unfold Nat.ModEq
  rw [pow_succ', Nat.mod_mul, Nat.mod_mul]
  have hj := Nat.mod_lt j (show 0 < (3:ℕ) by decide)
  have hr := Nat.mod_lt r (show 0 < (3:ℕ) by decide)
  omega

theorem contains_insert (k r j : ℕ) (t : Trie) :
    (insert k r t).contains j=true ↔ (j ≡ r [MOD 3^k]) ∨ t.contains j=true := by
  induction k generalizing r j t with
  | zero => simp [insert,Trie.contains,Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    cases parts : t.children with
    | mk a bc =>
      cases bc with
      | mk b c =>
        have old := child_contains t j
        rw [parts] at old
        rw [← old, mod_split]
        simp only [insert, parts, Trie.contains]
        have hj := Nat.mod_lt j (show 0 < (3:ℕ) by decide)
        have hr := Nat.mod_lt r (show 0 < (3:ℕ) by decide)
        split_ifs <;> simp only [combine_contains, Trie.contains] <;>
          split_ifs <;> first
          | rw [ih]
            simp only [show j%3=r%3 by omega, true_and]
          | simp only [show j%3 ≠ r%3 by omega, false_and, false_or]

abbrev ResidueClass := ℕ × ℕ

def build : List ResidueClass → Trie
  | [] => .empty
  | (k,r)::classes => insert k r (build classes)

theorem contains_build (classes : List ResidueClass) (j : ℕ) :
    (build classes).contains j = true ↔ ∃ c∈classes, j ≡ c.2 [MOD 3^c.1] := by
  induction classes with
  | nil => simp [build,Trie.contains]
  | cons c cs ih =>
    obtain ⟨k,r⟩ := c
    simp [build, contains_insert, ih]

end CollatzConjecture.F6TernaryTrie

/-! The original request data, checked one decoded chunk at a time. -/
namespace CollatzConjecture.F6Request

open TriplingOneFamilySparseRequests (RequestRay)
open TriplingMersenneSupport (chunks initialRequests paperRequests)
open OneFamilyPaperRequestBounds (decodeChunk)
open F6TernaryTrie (ResidueClass build contains_build)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

private def ternary (r : RequestRay) : ResidueClass := (Nat.log 3 (period r),residue r)

private def rowClass (r : RequestRay) : List ResidueClass :=
  if compatible r then
    match clock r with
    | .grow _ _ => [ternary r]
    | _ => []
  else []

private structure Summary where
  classes : List ResidueClass
  contracts : ℕ
  shortCycles : ℕ
  longCycles : ℕ
  deriving DecidableEq, Inhabited

private def summarize : List RequestRay → Summary
  | [] => ⟨[],0,0,0⟩
  | r::rs =>
    let acc := summarize rs
    if compatible r then
      match clock r with
      | .contract _ => { acc with contracts := acc.contracts+1 }
      | .grow _ false => { acc with classes := ternary r::acc.classes, shortCycles := acc.shortCycles+1 }
      | .grow _ true => { acc with classes := ternary r::acc.classes, longCycles := acc.longCycles+1 }
      | .unresolved => acc
    else acc

private theorem summarize_classes (rows : List RequestRay) :
    (summarize rows).classes = rows.flatMap rowClass := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases hit : compatible r
    · cases ck : clock r with
      | grow a long => cases long <;> simp [summarize, rowClass, hit, ck, ih]
      | contract | unresolved => simp [summarize, rowClass, hit, ck, ih]
    · simp [summarize, rowClass, hit, ih]

private def certificates : List Summary := [
  ⟨[],1,0,0⟩,
  ⟨[(5,44),(6,340),(7,547)],0,2,1⟩,
  ⟨[(8,5055),(8,681),(8,5784),(8,1410),(8,3597),(8,2139),(8,4326),(8,6513),(8,924),(8,3111),(8,5298),(8,1653),(8,3840),(8,6027),(8,4569),(8,195),(8,2382),(2,2),(7,89),(2,5),(7,818),(2,8),(7,1547),(2,6),(7,1790),(2,0)],0,22,4⟩,
  ⟨[(7,332),(2,4),(7,2033),(2,7),(7,575),(2,1),(7,1304),(8,3354),(8,5541),(8,1167),(8,6270),(8,1896),(8,4083),(8,438),(8,2625),(8,1815),(8,4002),(8,6189),(8,4731),(8,2544),(8,1086),(8,3273),(8,5460),(8,5946),(8,1572),(8,3759),(8,4488),(8,114)],0,24,4⟩,
  ⟨[(8,3030),(8,5217),(8,843),(5,191),(5,29),(5,110),(9,3921)],0,4,3⟩,
  ⟨[],0,0,0⟩,
  ⟨[(6,50),(6,158),(6,275)],0,0,3⟩,
  ⟨[(4,4)],0,0,1⟩,
  ⟨[(9,19351),(7,1637),(7,1799)],0,1,2⟩,
  ⟨[(10,6108),(10,46932)],0,2,0⟩,
  ⟨[(10,24333),(10,54951),(10,50820),(10,22389)],1,4,0⟩,
  ⟨[(10,3544),(10,42910),(10,23227)],0,3,0⟩,
  ⟨[],3,0,0⟩,
  ⟨[],4,0,0⟩,
  ⟨[(6,338),(6,581),(6,95)],0,0,3⟩,
  ⟨[(8,6248)],0,0,1⟩,
  ⟨[],0,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,53116),(10,33433),(10,13750)],1,3,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(6,185),(6,428)],0,0,2⟩,
  ⟨[(6,320)],0,0,1⟩,
  ⟨[(6,194)],2,0,1⟩,
  ⟨[],0,0,0⟩,
  ⟨[(9,3373),(9,9934),(9,16495),(6,5),(6,86)],0,3,2⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],8,0,0⟩,
  ⟨[],3,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(6,623)],0,0,1⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,32947),(10,52630),(10,19825),(10,142),(10,39508)],0,5,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(9,19270)],0,1,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(8,1891),(7,2078)],0,0,2⟩,
  ⟨[(10,53998)],0,1,0⟩,
  ⟨[(10,51811),(10,32128)],0,2,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(9,13195)],0,1,0⟩,
  ⟨[(9,7363),(9,802),(9,18298),(9,5176),(9,11737),(8,2998),(8,811)],0,5,2⟩,
  ⟨[(8,5185)],0,0,1⟩,
  ⟨[(8,3970),(8,2512)],0,0,2⟩,
  ⟨[(8,5347),(8,3160),(8,973)],0,0,3⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(7,854)],1,0,1⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(8,3085)],1,1,0⟩,
  ⟨[],3,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,30165),(10,10482),(10,49848),(10,17043),(10,56409),(10,36726)],0,6,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,35997),(10,14127)],0,2,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(11,98530)],0,1,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(11,124774)],0,1,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,33081),(10,13398),(10,52764),(10,26520),(10,6837),(10,46203),(10,39642),(10,19959),(10,276)],0,9,0⟩,
  ⟨[(10,17772)],0,1,0⟩,
  ⟨[(10,57138),(10,37455),(10,11211),(10,50577),(10,30894),(10,4650),(10,44016),(10,2463),(10,41829),(10,22146),(9,14290),(10,35268),(10,15585),(10,48390),(10,28707),(10,9024)],0,16,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,3435)],0,1,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,42072)],0,1,0⟩,
  ⟨[(10,48633)],0,1,0⟩,
  ⟨[(11,11779),(11,103633),(11,44584),(11,162682)],1,4,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(8,4435)],0,1,0⟩,
  ⟨[(8,223),(8,4597)],0,2,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,51658)],0,1,0⟩,
  ⟨[],5,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(8,1145),(8,3818),(8,1631),(8,6005),(8,902),(8,659),(8,2846)],0,0,7⟩,
  ⟨[(8,2117),(8,1388),(8,5762),(8,1550),(8,4952),(8,2036),(8,6410),(8,4223),(8,3494),(8,5681)],0,0,10⟩,
  ⟨[],0,0,0⟩,
  ⟨[(6,23),(6,590)],0,0,2⟩,
  ⟨[],0,0,0⟩,
  ⟨[(6,491),(6,329),(6,653),(6,167)],0,0,4⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(8,5843),(8,3656),(8,1469),(8,5114),(8,2927)],0,0,5⟩,
  ⟨[(8,11),(8,4385),(8,4142),(8,6329),(8,3413),(8,1226),(8,5600),(8,4871)],0,0,8⟩,
  ⟨[(8,2441),(8,4628),(8,1712),(8,3899)],0,0,4⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(8,6194),(8,4007)],0,0,2⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(8,1162)],0,0,1⟩,
  ⟨[],0,0,0⟩,
  ⟨[(7,539)],0,0,1⟩,
  ⟨[],0,0,0⟩,
  ⟨[(8,4699)],0,0,1⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(7,1664)],0,0,1⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(8,6406),(8,2032)],0,2,0⟩,
  ⟨[(8,6163),(8,1789),(8,3976)],2,3,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,38913),(10,19230),(10,58596)],0,3,0⟩,
  ⟨[(9,4327),(9,17449),(9,12346),(9,18907),(9,1411),(9,14533),(9,7972),(10,40371)],0,8,0⟩,
  ⟨[(10,18501)],0,1,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],3,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,27492),(10,7809)],0,2,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(9,15343),(9,2221)],0,2,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(11,51145),(11,123316),(11,64267),(11,5218)],0,4,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[(10,2545)],0,1,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[(8,5083)],4,1,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[(10,45564),(10,8385),(10,47751)],1,3,0⟩,
  ⟨[(10,38517)],0,1,0⟩,
  ⟨[(10,45807),(10,32251)],0,2,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(11,88971)],0,1,0⟩,
  ⟨[(10,45474),(10,52035),(10,12669)],0,3,0⟩,
  ⟨[(10,9753),(10,55680),(10,20688),(10,1005)],0,4,0⟩,
  ⟨[(11,143646)],1,1,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,18015),(11,110194)],0,2,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(9,17875),(9,11314),(9,10585),(9,4024),(10,43672),(10,4306)],0,2,4⟩,
  ⟨[(7,1202),(7,473)],0,0,2⟩,
  ⟨[(7,1364),(7,635)],0,0,2⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(12,49605)],0,1,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(11,123761)],0,1,0⟩,
  ⟨[(13,382111)],0,1,0⟩,
  ⟨[(12,115)],0,1,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(11,74675)],0,1,0⟩,
  ⟨[(11,162884)],0,1,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(10,42478)],0,1,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[(10,13015)],3,0,1⟩,
  ⟨[(10,40256)],0,0,1⟩,
  ⟨[],0,0,0⟩,
  ⟨[(12,16800),(12,500938)],0,2,0⟩,
  ⟨[(12,422206),(12,471999),(12,255486),(12,137388),(12,312348),(12,489495),(12,135201),(12,261744),(12,242061),(12,64914),(12,419208)],0,11,0⟩,
  ⟨[(12,137896),(12,315043),(12,492190),(12,229750),(12,406897)],0,5,0⟩,
  ⟨[(12,40210)],0,1,0⟩,
  ⟨[(12,210796),(12,328894),(12,503854)],0,3,0⟩,
  ⟨[(12,444805),(12,90511),(12,306942)],0,3,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(14,3116508)],0,1,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],2,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(14,1195167),(14,984183),(14,1515624),(14,4704270),(14,3641388),(14,3637014),(14,2042691)],1,7,0⟩,
  ⟨[],1,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[],0,0,0⟩,
  ⟨[(14,1918753),(14,324430)],0,0,2⟩,
  ⟨[],0,0,0⟩
]


private def rowsAt : ℕ → List RequestRay
  | 0 => initialRequests
  | i+1 => decodeChunk (chunks[i]!)

private def checkAt (i : ℕ) : Bool :=
  (rowsAt i).all (fun r => decide (Valid r)) && decide (summarize (rowsAt i) = certificates[i]!)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

private theorem block_00 (r : Fin 8) : checkAt (0+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_01 (r : Fin 8) : checkAt (8+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_02 (r : Fin 8) : checkAt (16+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_03 (r : Fin 8) : checkAt (24+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_04 (r : Fin 8) : checkAt (32+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_05 (r : Fin 8) : checkAt (40+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_06 (r : Fin 8) : checkAt (48+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_07 (r : Fin 8) : checkAt (56+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_08 (r : Fin 8) : checkAt (64+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_09 (r : Fin 8) : checkAt (72+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_10 (r : Fin 8) : checkAt (80+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_11 (r : Fin 8) : checkAt (88+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_12 (r : Fin 8) : checkAt (96+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_13 (r : Fin 8) : checkAt (104+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_14 (r : Fin 8) : checkAt (112+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_15 (r : Fin 8) : checkAt (120+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_16 (r : Fin 8) : checkAt (128+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_17 (r : Fin 8) : checkAt (136+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_18 (r : Fin 8) : checkAt (144+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_19 (r : Fin 8) : checkAt (152+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_20 (r : Fin 8) : checkAt (160+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_21 (r : Fin 8) : checkAt (168+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_22 (r : Fin 8) : checkAt (176+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_23 (r : Fin 8) : checkAt (184+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_24 (r : Fin 8) : checkAt (192+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_25 (r : Fin 8) : checkAt (200+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_26 (r : Fin 8) : checkAt (208+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_27 (r : Fin 8) : checkAt (216+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_28 (r : Fin 8) : checkAt (224+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_29 (r : Fin 8) : checkAt (232+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_30 (r : Fin 8) : checkAt (240+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_31 (r : Fin 8) : checkAt (248+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_32 (r : Fin 8) : checkAt (256+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_33 (r : Fin 8) : checkAt (264+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_34 (r : Fin 8) : checkAt (272+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_35 (r : Fin 8) : checkAt (280+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_36 (r : Fin 8) : checkAt (288+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem checkedBlock (q : Fin 37) (r : Fin 8) : checkAt (8*q.val+r.val) = true := by
  fin_cases q
  · exact block_00 r
  · exact block_01 r
  · exact block_02 r
  · exact block_03 r
  · exact block_04 r
  · exact block_05 r
  · exact block_06 r
  · exact block_07 r
  · exact block_08 r
  · exact block_09 r
  · exact block_10 r
  · exact block_11 r
  · exact block_12 r
  · exact block_13 r
  · exact block_14 r
  · exact block_15 r
  · exact block_16 r
  · exact block_17 r
  · exact block_18 r
  · exact block_19 r
  · exact block_20 r
  · exact block_21 r
  · exact block_22 r
  · exact block_23 r
  · exact block_24 r
  · exact block_25 r
  · exact block_26 r
  · exact block_27 r
  · exact block_28 r
  · exact block_29 r
  · exact block_30 r
  · exact block_31 r
  · exact block_32 r
  · exact block_33 r
  · exact block_34 r
  · exact block_35 r
  · exact block_36 r

private theorem length_chunks : chunks.length = 295 := by decide +kernel

private def physicalChunks : List (List RequestRay) := initialRequests::chunks.map decodeChunk

private theorem length_physical : physicalChunks.length = 296 := by
  simp [physicalChunks,length_chunks]

private theorem physical_get (i : ℕ) (hi : i < physicalChunks.length) : physicalChunks[i] = rowsAt i := by
  cases i with
  | zero => rfl
  | succ i =>
    have ci : i < chunks.length := by simp [physicalChunks] at hi; omega
    change (chunks.map decodeChunk)[i]'(by simpa using ci) = decodeChunk chunks[i]!
    rw [List.getElem_map, getElem!_pos chunks i ci]

private theorem checkedAt (i : Fin 296) : checkAt i.val = true := by
  let q : Fin 37 := ⟨i.val/8, by have := i.isLt; omega⟩
  let r : Fin 8 := ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  have indexEq : 8*q.val+r.val=i.val := Nat.div_add_mod i.val 8
  simpa only [indexEq] using checkedBlock q r

private theorem get_check {i : ℕ} (hi : i < physicalChunks.length) :
    (physicalChunks[i]).all (fun r => decide (Valid r)) = true ∧
    summarize physicalChunks[i] = certificates[i]! := by
  have iSmall : i < 296 := by simpa only [length_physical] using hi
  have check := checkedAt ⟨i,iSmall⟩
  change checkAt i=true at check
  rw [checkAt, ← physical_get i hi, Bool.and_eq_true] at check
  exact ⟨check.1, of_decide_eq_true check.2⟩

private theorem flatten_chunks : physicalChunks.flatten=paperRequests := by
  change (initialRequests::chunks.map decodeChunk).flatten = initialRequests++chunks.flatMap decodeChunk
  simp [List.flatMap]

theorem valid_of_original {r : RequestRay} (mem : r ∈ paperRequests) : Valid r := by
  rw [← flatten_chunks, List.mem_flatten] at mem
  obtain ⟨rows,found,ofRows⟩ := mem
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp found
  have good := (get_check hi).1
  rw [eq] at good
  exact of_decide_eq_true (List.all_eq_true.mp good _ ofRows)

private theorem chunk_summaries : physicalChunks.map summarize=certificates := by
  have lc : certificates.length=296 := by decide +kernel
  apply List.ext_getElem
  · simp [length_physical,lc]
  · intro i hi hc
    have pi : i < physicalChunks.length := by simpa only [List.length_map] using hi
    simpa only [List.getElem_map, getElem!_pos certificates i hc] using (get_check pi).2

/-- The exact counts by type of signed stopping certificate, on the literal request list. -/
theorem original_clock_counts :
    ((physicalChunks.map summarize).map Summary.contracts).sum = 88 ∧
    ((physicalChunks.map summarize).map Summary.shortCycles).sum = 217 ∧
    ((physicalChunks.map summarize).map Summary.longCycles).sum = 98 := by
  rw [chunk_summaries]
  decide +kernel

private def compressed : List ResidueClass :=
  [(1,1),(1,2),(2,0),(2,6),(11,135201),(12,137388),(12,255486),(12,471999),(14,1195167)]

private theorem all_classes : paperRequests.flatMap rowClass = certificates.flatMap Summary.classes := by
  rw [← chunk_summaries, List.flatMap_map, ← flatten_chunks, List.flatten_eq_flatMap, List.flatMap_assoc]
  simp only [summarize_classes, id_eq]

def PaysAt (j : ℕ) : Prop :=
  j%3=1 ∨ j%3=2 ∨ j%9=0 ∨ j%9=6 ∨ j%177147=135201 ∨ j%531441=137388 ∨
    j%531441=255486 ∨ j%531441=471999 ∨ j%4782969=1195167

private theorem compressed_iff (j : ℕ) :
    (∃ c∈compressed, j ≡ c.2 [MOD 3^c.1]) ↔ PaysAt j := by
  simp [compressed, PaysAt, Nat.ModEq, Nat.reducePow]

private theorem trie_eq : build (certificates.flatMap Summary.classes) = build compressed := by
  decide +kernel

theorem language_iff (j : ℕ) :
    (∃ r∈paperRequests, compatible r ∧ growing r ∧ j%period r=residue r) ↔ PaysAt j := by
  rw [← compressed_iff, ← contains_build, ← trie_eq, ← all_classes, contains_build]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨r,mem,hit,⟨a,long,ck⟩,modulo⟩
    have data := (candidate_valid (valid_of_original mem) hit).1
    refine ⟨ternary r, ⟨r,mem,?_⟩,?_⟩
    · simp [rowClass,hit,ck]
    · change j % (3^(Nat.log 3 (period r))) = residue r % (3^(Nat.log 3 (period r)))
      rwa [data.2.2.2.1, Nat.mod_eq_of_lt data.2.1]
  · rintro ⟨c,⟨r,mem,cls⟩,modulo⟩
    have hit : compatible r := by by_contra miss; simp [rowClass,miss] at cls
    have data := (candidate_valid (valid_of_original mem) hit).1
    cases ck : clock r with
    | unresolved | contract => simp [rowClass,hit,ck] at cls
    | grow a long =>
      have same : c=ternary r := by simpa [rowClass,hit,ck] using cls
      subst c
      refine ⟨r,mem,hit,⟨a,long,ck⟩,?_⟩
      change j % (3^(Nat.log 3 (period r))) = residue r % (3^(Nat.log 3 (period r))) at modulo
      rwa [data.2.2.2.1, Nat.mod_eq_of_lt data.2.1] at modulo

end CollatzConjecture.F6Request

namespace CollatzConjecture.Profile214F6TernaryPurchases

open Function
open F6Request (Phase PaysAt)
open F6SignedReplay (iterate_half)
open Profile214GapThreeF6 (mass parent helper helper_admission)
open OriginalSparseFirstFailure (Sparse)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (RequestRay source rank rank_at_sparse drops sparse_iff Q)
open TriplingMersenneSupport (paperRequests initialRequests)

private theorem extra_growth {a q : ℕ} (small : 2*q ≤ a) : 2^(a+q) ≤ (3:ℕ)^a := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le small
  rw [eq, show 2*q+r+q=3*q+r by omega, pow_add (2:ℕ) (3*q) r,
    pow_add (3:ℕ) (2*q) r, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (2:ℕ)^3 ≤ 3^2) q)
    (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) r)

private theorem parent_source_lives {j h w : ℕ} (ph : Phase j h w) :
    let x := 256*mass j-1
    drops x x.size x = false := by
  obtain ⟨mass_eq,big,_,wp,wb⟩ := ph
  let a := h+8
  let q := h/256
  let x := 256*mass j-1
  change drops x x.size x = false
  have xEq : x = 2^a*w-1 := by
    dsimp only [x,a]
    rw [mass_eq,pow_add]
    ring_nf
  have large : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ a by omega)
  have pos : 0 < x := by rw [xEq]; have := Nat.le_mul_of_pos_right (2^a) wp; omega
  have small : x.size ≤ a+q := by
    apply Nat.size_le.mpr
    rw [xEq,pow_add (2:ℕ) a q]
    have below : 2^a*w ≤ 2^a*2^q := Nat.mul_le_mul_left (2^a) wb
    have := Nat.le_mul_of_pos_right (2^a) wp
    omega
  have initial (i : ℕ) (lim : i ≤ a) : x ≤ shortcutStep^[i] x := by
    let u := 2^(a-i)*w
    have up : 0 < u := by dsimp [u]; positivity
    have form : x = 2^i*u-1 := by
      rw [xEq]
      dsimp only [u]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le lim]
    rw [form, AdjacentMergeRow18717.odd_run _ _ up]
    exact Nat.sub_le_sub_right
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) _)) _
  have reserve : 2^q*x ≤ shortcutStep^[a] x := by
    have growth := extra_growth (a := a) (q := q) (by dsimp [a,q]; omega)
    rw [xEq, AdjacentMergeRow18717.odd_run _ _ wp, Nat.mul_sub_left_distrib, mul_one]
    have poly := Nat.mul_le_mul_right w growth
    rw [pow_add, mul_comm (2^a) (2^q), mul_assoc] at poly
    have posQ : 0 < 2^q := by positivity
    omega
  apply (F6Request.drops_false_iff pos).mpr
  intro i hi
  by_cases near : i ≤ a
  · exact initial i near
  · have extra : i-a ≤ q := by omega
    have le := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) extra
    have haveSpend := (Nat.mul_le_mul_right x le).trans (reserve.trans (iterate_half (i-a) _))
    have kept : x ≤ shortcutStep^[i-a] (shortcutStep^[a] x) :=
      Nat.le_of_mul_le_mul_left haveSpend (by positivity)
    rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega : a ≤ i)] at kept

/-- Every parent in the large phase has a live request in the literal original set. -/
theorem parent_sparse {j h w : ℕ} (ph : Phase j h w) : Sparse (parent j) := by
  let r : RequestRay := ⟨12799,6912,136522,73728⟩
  let t := 4147+6561*j
  have mem : r ∈ paperRequests := by
    change r ∈ initialRequests ++ TriplingMersenneSupport.chunks.flatMap OneFamilyPaperRequestBounds.decodeChunk
    exact List.mem_append.mpr (Or.inl (by decide +kernel))
  have occurrence : TriplingOneFamilySparseRequests.parent r t=parent j := by
    dsimp [r,t,TriplingOneFamilySparseRequests.parent,parent]
    omega
  have sourceEq : source r t=256*mass j-1 := by
    dsimp [r,t,source,mass]
    omega
  have profile : parent j%144=10 := by rw [Profile214GapThreeF6.parent_shape]; omega
  change TriplingMersenneSupport.S (parent j)
  exact sparse_iff.mpr ⟨r,mem,t,by decide,occurrence,profile,by rw [sourceEq]; exact parent_source_lives ph⟩

/-- Original helper membership is given exactly by the nine ternary classes. -/
theorem helper_sparse_iff {j h w : ℕ} (ph : Phase j h w) : Sparse (helper j) ↔ PaysAt j := by
  change TriplingMersenneSupport.S (helper j) ↔ PaysAt j
  rw [← F6Request.language_iff]
  constructor
  · intro s
    obtain ⟨r,mem,t,_,eq,_,live⟩ := sparse_iff.mp s
    have checked := F6Request.valid_of_original mem
    have ok := checked.1
    have occ := (F6Request.occurrence_iff ok j t).mp eq
    have hit := F6Request.compatible_of_occurrence occ
    have cand := (F6Request.candidate_valid checked hit).1
    have high : F6Request.base r ≤ F6Request.index j :=
      ok.2.2.2.trans (F6Request.phase_index_large ph).le
    exact ⟨r,mem,hit,(F6Request.survives_iff checked ph occ).mp live,
      (F6Request.incidence_iff ok cand high).mp ⟨t,occ⟩⟩
  · rintro ⟨r,mem,hit,grows,congr⟩
    have checked := F6Request.valid_of_original mem
    have ok := checked.1
    have cand := (F6Request.candidate_valid checked hit).1
    have high : F6Request.base r ≤ F6Request.index j :=
      ok.2.2.2.trans (F6Request.phase_index_large ph).le
    obtain ⟨t,occ⟩ := (F6Request.incidence_iff ok cand high).mpr congr
    have step : 0 < r.parentStride := by
      have bound := ok.2.2.1
      unfold F6Request.stride at bound
      omega
    exact sparse_iff.mpr ⟨r,mem,t,step,(F6Request.occurrence_iff ok j t).mpr occ,
      (helper_admission j).2.1,(F6Request.survives_iff checked ph occ).mpr grows⟩

/-- The original tariff makes the exact sparse helper language the payment language. -/
theorem helper_price_iff {j h w : ℕ} (ph : Phase j h w) : V (helper j) < V (parent j) ↔ PaysAt j := by
  have pRank : V (parent j)=parent j := rank_at_sparse (parent_sparse ph)
  have positive : 0 < helper j := (helper_admission j).1
  have near : parent j < 2*helper j := by dsimp [parent,helper]; omega
  rw [pRank, ← helper_sparse_iff ph]
  constructor
  · intro less
    by_contra miss
    have fee : V (helper j) = 1769481*helper j := by
      change ¬TriplingOneFamilySparseRequests.sparse Nat.size paperRequests (helper j) = true at miss
      unfold V rank
      rw [if_neg miss]
    rw [fee] at less
    omega
  · intro sparse
    have helperRank : V (helper j) = helper j := rank_at_sparse sparse
    rw [helperRank]
    exact (helper_admission j).2.2

/-- The ordinary F6 two-arm transfer pays under the original Below at the exact classes. -/
theorem callback {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {j h w : ℕ}
    (ph : Phase j h w) (pay : PaysAt j)
    (below : TriplingAgreementBelowWith V P (parent j)) : Q P (parent j) :=
  Profile214GapThreeF6.callback_of_sparse_helper inv j ((helper_sparse_iff ph).mpr pay) below

#print axioms parent_sparse
#print axioms helper_sparse_iff
#print axioms helper_price_iff
#print axioms callback

end CollatzConjecture.Profile214F6TernaryPurchases

import Collatz.Ledger.TriplingLowerPositiveProfiles
import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 700

/-- A cofactor enters each point of a return path through an affine form. -/
structure TriplingLowerAffineForm where
  seed : ℕ
  stride : ℕ

namespace TriplingLowerAffineForm

def value (a : TriplingLowerAffineForm) (x : ℕ) : ℕ := a.seed + a.stride * x

def upper (a : TriplingLowerAffineForm) : TriplingLowerAffineForm :=
  ⟨9 * a.seed - 1, 9 * a.stride⟩

private theorem upper_value {a : TriplingLowerAffineForm} (ha : 0 < a.seed) (x : ℕ) :
    a.upper.value x = 9 * a.value x - 1 := by
  simp only [upper, value]
  rw [mul_assoc, mul_add]
  omega

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n a b : ℕ} (h : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem iterate_value (a : TriplingLowerAffineForm) (n x : ℕ)
    (h : 2 ^ n ∣ a.stride) :
    shortcutStep^[n] (a.value x) =
      shortcutStep^[n] a.seed + (shortcutSlope n a.seed * (a.stride / 2 ^ n)) * x := by
  obtain ⟨c, hc⟩ := h
  rw [value, hc, mul_assoc, shortcutIterate_add_pow, Nat.mul_div_cancel_left c (by positivity),
    mul_assoc]

/-- Each replay clock must fit its stride. The two affine endpoints must agree. -/
def Joins (a b : TriplingLowerAffineForm) (l r : ℕ) : Prop :=
  2 ^ l ∣ a.stride ∧ 2 ^ r ∣ b.stride ∧ shortcutStep^[l] a.seed = shortcutStep^[r] b.seed ∧
    shortcutSlope l a.seed * (a.stride / 2 ^ l) = shortcutSlope r b.seed * (b.stride / 2 ^ r)

instance (a b : TriplingLowerAffineForm) (l r : ℕ) : Decidable (a.Joins b l r) := by
  unfold Joins
  infer_instance

private theorem join_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b : TriplingLowerAffineForm} {l r : ℕ} (h : a.Joins b l r) (x : ℕ) :
    P (a.value x) ↔ P (b.value x) := by
  obtain ⟨hl, hr, hb, hs⟩ := h
  have he : shortcutStep^[l] (a.value x) = shortcutStep^[r] (b.value x) := by
    rw [a.iterate_value l x hl, b.iterate_value r x hr, hb, hs]
  exact (label hp he).trans (label hp (rfl : shortcutStep^[r] (b.value x) =
    shortcutStep^[r] (b.value x))).symm

private theorem mod_value (a : TriplingLowerAffineForm) {m : ℕ} (hm : m ∣ a.stride) (x : ℕ) :
    a.value x % m = a.seed % m := by
  have hz := Nat.mod_eq_zero_of_dvd (hm.trans (dvd_mul_right _ x))
  rw [value, Nat.add_mod, hz, add_zero, Nat.mod_mod]

def Avoids (a : TriplingLowerAffineForm) (m r : ℕ) : Prop :=
  a.seed % Nat.gcd a.stride m ≠ r % Nat.gcd a.stride m

instance (a : TriplingLowerAffineForm) (m r : ℕ) : Decidable (a.Avoids m r) := by
  unfold Avoids
  infer_instance

private theorem avoids_value {a : TriplingLowerAffineForm} {m r : ℕ} (h : a.Avoids m r)
    (x : ℕ) : a.value x % m ≠ r := by
  intro he
  apply h
  have hs := a.mod_value (Nat.gcd_dvd_left a.stride m) x
  rw [← Nat.mod_mod_of_dvd (a.value x) (Nat.gcd_dvd_right a.stride m), he] at hs
  exact hs.symm

/-- These uniform guards permit price one for the entire affine family. -/
def Light (a : TriplingLowerAffineForm) : Prop :=
  a.Avoids 4 1 ∧ a.Avoids 8192 2031 ∧ a.Avoids 1099511627776 0 ∧
    a.Avoids 1099511627776 1099511627775 ∧ a.Avoids 1099511627776 1099511627768 ∧
    a.Avoids 1099511627776 1099511627759 ∧ a.Avoids 4782969 1 ∧
    a.Avoids 4782969 4782952 ∧ a.Avoids 262144 194543

instance (a : TriplingLowerAffineForm) : Decidable a.Light := by
  unfold Light
  infer_instance

private theorem light_price {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a : TriplingLowerAffineForm} (h : a.Light) (x : ℕ) : W (a.value x) ≤ a.value x := by
  obtain ⟨h4, h13, h0, hneg, h8, h17, h1, ht, he⟩ := h
  have hb := avoids_value h4 x
  have h16 : a.value x % 16 ≠ 1 := by
    intro h16
    apply hb
    rw [← Nat.mod_mod_of_dvd (a.value x) (by decide : 4 ∣ 16), h16]
  have hs : extendedTriplingWeight (a.value x) = a.value x := by
    simp only [extendedTriplingWeight, h16, avoids_value h13 x, avoids_value h0 x,
      avoids_value hneg x, avoids_value h8 x, avoids_value h17 x, avoids_value h1 x,
      avoids_value ht x, ite_false, one_mul]
  exact hW.2.2 _ hs (Or.inl hb) (avoids_value he x)

end TriplingLowerAffineForm

/-- A comparison can be used in either direction after the indicated free merger. -/
structure TriplingLowerAffineStep where
  helper : TriplingLowerAffineForm
  reverse : Bool
  currentClock : ℕ
  entryClock : ℕ
  cap : Bool := false

namespace TriplingLowerAffineStep

def entry (a : TriplingLowerAffineStep) : TriplingLowerAffineForm :=
  if a.reverse then a.helper.upper else a.helper

def exit (a : TriplingLowerAffineStep) : TriplingLowerAffineForm :=
  if a.reverse then a.helper else a.helper.upper

def multiplier (a : TriplingLowerAffineStep) : ℕ := if a.cap then 1048576 else 1

def Paid (a : TriplingLowerAffineStep) (budget : ℕ) : Prop :=
  0 < a.helper.seed ∧ a.helper.seed % 9 = 1 ∧ 9 ∣ a.helper.stride ∧
    a.multiplier * (a.helper.seed + a.helper.stride) < budget ∧ (a.cap = true ∨ a.helper.Light)

instance (a : TriplingLowerAffineStep) (budget : ℕ) : Decidable (a.Paid budget) := by
  unfold Paid
  infer_instance

private theorem paid_label {P : ℕ → Prop} {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a : TriplingLowerAffineStep} {budget b x : ℕ} (h : a.Paid budget) (hx : 0 < x)
    (hfund : budget * x ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (a.entry.value x) ↔ P (a.exit.value x) := by
  obtain ⟨hpos, hres, hstride, hcost, hguard⟩ := h
  have hz : a.helper.value x ≤ (a.helper.seed + a.helper.stride) * x := by
    rw [TriplingLowerAffineForm.value, add_mul]
    exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left a.helper.seed hx) _
  have hc : W (a.helper.value x) ≤ a.multiplier * a.helper.value x := by
    cases hc : a.cap
    · rcases hguard with hbad | hl
      · simp [hc] at hbad
      · simpa [multiplier, hc] using TriplingLowerAffineForm.light_price hW hl x
    · simpa [multiplier, hc] using hW.2.1 (a.helper.value x)
  have hpay := hbelow (a.helper.value x) (hpos.trans_le (Nat.le_add_right _ _))
    ((a.helper.mod_value hstride x).trans hres)
    (hc.trans_lt ((Nat.mul_le_mul_left a.multiplier hz).trans_lt (by
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right hcost hx).trans_le
        (hfund.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))))
  rw [← a.helper.upper_value hpos x] at hpay
  cases hr : a.reverse
  · simpa [entry, exit, hr] using hpay
  · simpa [entry, exit, hr] using hpay.symm

end TriplingLowerAffineStep

/-- The entire path is certified by exact affine mergers and prices at unit cofactor. -/
def triplingLowerAffineCheck (budget : ℕ) (finish : TriplingLowerAffineForm) (l r : ℕ) :
    TriplingLowerAffineForm → List TriplingLowerAffineStep → Bool
  | start, [] => decide (start.Joins finish l r)
  | start, a :: path =>
    decide (a.Paid budget ∧ start.Joins a.entry a.currentClock a.entryClock) &&
      triplingLowerAffineCheck budget finish l r a.exit path

theorem triplingLowerAffinePath_labels {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {start finish : TriplingLowerAffineForm} {path : List TriplingLowerAffineStep}
    {budget l r b x : ℕ} (h : triplingLowerAffineCheck budget finish l r start path = true)
    (hx : 0 < x) (hfund : budget * x ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (start.value x) ↔ P (finish.value x) := by
  induction path generalizing start with
  | nil =>
    exact TriplingLowerAffineForm.join_labels hp (of_decide_eq_true h) x
  | cons a path ih =>
    simp only [triplingLowerAffineCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (TriplingLowerAffineForm.join_labels hp h.1.2 x).trans
      ((TriplingLowerAffineStep.paid_label hW h.1.1 hx hfund hbelow).trans (ih h.2))

private structure LowerAffineTemplate where
  seed : ℕ
  precision : ℕ
  exponent : ℕ
  currentClock : ℕ
  entryClock : ℕ

private def LowerAffineTemplate.step (a : LowerAffineTemplate) (bound δ : ℕ) :
    TriplingLowerAffineStep :=
  { helper := ⟨a.seed, 2 ^ (bound - a.precision) * 3 ^ (a.exponent - δ)⟩
    reverse := true
    currentClock := a.currentClock
    entryClock := a.entryClock }

private structure LowerAffineProfile where
  depth : ℕ
  clock : ℕ
  oddCount : ℕ
  destination : ℕ
  terminalPrecision : ℕ
  terminalExponent : ℕ
  finalLeft : ℕ
  finalRight : ℕ
  path : List LowerAffineTemplate

private def lowerAffineSharedPath : List LowerAffineTemplate :=
  [⟨101084572, 143, 107, 0, 16⟩, ⟨64705051, 85, 70, 3, 61⟩,
   ⟨107720119, 70, 61, 0, 15⟩, ⟨447821938, 41, 44, 0, 29⟩,
   ⟨3935935, 51, 46, 15, 5⟩, ⟨1166203, 48, 43, 0, 3⟩,
   ⟨38785780, 16, 26, 0, 32⟩, ⟨8181379, 23, 29, 14, 7⟩]

private def lowerAffineShared (depth clock odds : ℕ) : LowerAffineProfile :=
  ⟨depth, clock, odds, 91078841, 68, 43, 46, 1, lowerAffineSharedPath⟩

private def lowerAffineShort (M depth clock odds : ℕ) : LowerAffineProfile :=
  ⟨depth, clock, odds, 1, depth + clock, M + odds, 0, 0, []⟩

private def lowerAffineSchedule : ℕ → LowerAffineProfile
  | 2 => lowerAffineShort 2 3 0 0
  | 4 => lowerAffineShort 4 4 4 1
  | 6 => lowerAffineShort 6 3 59 33
  | 8 => lowerAffineShort 8 5 19 7
  | 10 => lowerAffineShort 10 3 29 10
  | 12 => lowerAffineShort 12 4 85 44
  | 14 => lowerAffineShort 14 3 86 42
  | 16 => lowerAffineShort 16 6 64 28
  | 18 => lowerAffineShort 18 3 124 62
  | 20 => lowerAffineShort 20 4 93 41
  | 22 => ⟨3, 127, 65, 251, 127, 80, 12, 0, [⟨46, 115, 76, 0, 15⟩]⟩
  | 24 => ⟨5, 130, 72, 146081, 127, 80, 34, 0, [⟨84250, 93, 69, 0, 42⟩]⟩
  | 26 => ⟨3, 127, 67, 173132, 149, 94, 35, 0, [⟨192151, 114, 83, 0, 16⟩]⟩
  | 28 => ⟨4, 126, 63, 19273, 127, 80, 43, 0, [⟨6571, 84, 61, 0, 46⟩]⟩
  | 30 => ⟨3, 127, 63, 173132, 149, 94, 35, 0, [⟨192151, 114, 83, 0, 16⟩]⟩
  | 32 => ⟨7, 123, 61, 173132, 149, 94, 35, 0, [⟨192151, 114, 83, 0, 16⟩]⟩
  | 34 => lowerAffineShared 3 156 83
  | 36 => lowerAffineShared 4 155 81
  | 38 => lowerAffineShared 3 156 79
  | 40 => lowerAffineShared 5 154 77
  | 42 => lowerAffineShared 3 156 75
  | _ => lowerAffineShort 0 0 0 0

private def LowerAffineProfile.seed (p : LowerAffineProfile) (M : ℕ) : ℕ := (3 ^ M - 1) / 2 ^ p.depth

private def LowerAffineProfile.start (p : LowerAffineProfile) (B M δ : ℕ) : TriplingLowerAffineForm :=
  ⟨p.destination, 2 ^ (B - (p.depth + p.clock)) * 3 ^ (M + p.oddCount - δ)⟩

private def LowerAffineProfile.finish (p : LowerAffineProfile) (B δ : ℕ) : TriplingLowerAffineForm :=
  ⟨1, 2 ^ (B - p.terminalPrecision) * 3 ^ (p.terminalExponent - δ)⟩

private def lowerAffineIndex (h e s : ℕ) : ℕ := max (s / 2 - 1) ((s - h) / 2 + e - 1)

private def LowerAffineProfile.Valid (p : LowerAffineProfile) (B M δ : ℕ) : Prop :=
  2 ≤ p.depth ∧ 3 ^ M = 1 + 2 ^ p.depth * p.seed M ∧
    shortcutStep^[p.clock] (p.seed M) = p.destination ∧ shortcutSlope p.clock (p.seed M) = 3 ^ p.oddCount ∧
    p.depth + p.clock ≤ B ∧ p.terminalPrecision ≤ B ∧
    13 ≤ (B - p.terminalPrecision) / 2 + (p.terminalExponent - 1) - 1 ∧
    triplingPositiveMixedProxy (lowerAffineIndex p.terminalPrecision p.terminalExponent B) 1 < 2 ^ (B + (M - 4)) ∧
    triplingPositiveMixedProxy (lowerAffineIndex p.terminalPrecision p.terminalExponent (B + 1)) 1 <
      2 ^ (B + 1 + (M - 4)) ∧
    triplingLowerAffineCheck (2 ^ (B + (M - 4))) (p.finish B δ) p.finalLeft p.finalRight
      (p.start B M δ) (p.path.map (fun a => a.step B δ)) = true

private instance (p : LowerAffineProfile) (B M δ : ℕ) : Decidable (p.Valid B M δ) := by
  unfold LowerAffineProfile.Valid
  infer_instance

private theorem lowerAffineSchedule_valid {M δ : ℕ} (hmin : 2 ≤ M) (hmax : M ≤ 42)
    (he : Even M) (hδ : δ ≤ 1) : (lowerAffineSchedule M).Valid 159 M δ := by
  have hm := Nat.even_iff.mp he
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;>
    interval_cases M <;> first | decide | norm_num at hm

private theorem lowerAffineWindowPrice {B M h e s t : ℕ} (hB : 30 ≤ B) (hh : h ≤ B)
    (h0 : triplingPositiveMixedProxy (lowerAffineIndex h e B) 1 < 2 ^ (B + (M - 4)))
    (h1 : triplingPositiveMixedProxy (lowerAffineIndex h e (B + 1)) 1 < 2 ^ (B + 1 + (M - 4)))
    (hs : B ≤ s) (ht : 0 < t) : triplingPositiveMixedProxy (lowerAffineIndex h e s) t < 2 ^ (s + (M - 4)) * t := by
  let S := if s % 2 = B % 2 then B else B + 1
  let k := (s - S) / 2
  let J := lowerAffineIndex h e S
  have hS : B ≤ S := by dsimp [S]; split_ifs <;> omega
  have hsEq : s = S + 2 * k := by dsimp only [S, k]; split_ifs <;> omega
  have hJ : 9 ≤ J := (show 9 ≤ S / 2 - 1 by omega).trans (le_max_left _ _)
  have hidx : lowerAffineIndex h e s = J + k := by
    dsimp [J, lowerAffineIndex]
    omega
  have hbase : triplingPositiveMixedProxy J 1 < 2 ^ (S + (M - 4)) := by
    dsimp only [J, S]
    split_ifs <;> assumption
  rw [hidx, triplingPositiveMixedProxy, show J + k - 9 = (J - 9) + k by omega, pow_add]
  let A := (2 : ℕ) ^ 24 * 3 ^ (J - 9)
  have hX : 0 < (4 : ℕ) ^ k * t := by positivity
  have h172 : 172 ≤ 172 * (4 ^ k * t) := by simpa only [mul_one] using Nat.mul_le_mul_left 172 hX
  have h3 : 3 ^ k * t ≤ (4 : ℕ) ^ k * t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  calc
    _ = 172 + A * (3 ^ k * t) := by dsimp [A]; ring
    _ ≤ (172 + A) * (4 ^ k * t) := by rw [add_mul]; exact Nat.add_le_add h172 (Nat.mul_le_mul_left _ h3)
    _ < 2 ^ (S + (M - 4)) * (4 ^ k * t) :=
      Nat.mul_lt_mul_of_pos_right (by simpa [triplingPositiveMixedProxy, A] using hbase) hX
    _ = _ := by
      rw [show s + (M - 4) = (S + (M - 4)) + 2 * k by omega,
        pow_add (2 : ℕ) (S + (M - 4)) (2 * k), pow_mul]
      ring

private theorem lowerAffineFunding {M d δ u s t : ℕ} (hM : M ≤ d + 4)
    (hu : u = 3 ^ δ + 2 ^ s * t) : 2 ^ (s + (M - 4)) * t ≤ 2 ^ d * u := by
  have hs : 2 ^ s * t ≤ u := by rw [hu]; exact Nat.le_add_left _ _
  rw [add_comm s, pow_add, mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hs

private theorem lowerAffineApply {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {B d D δ u s t : ℕ} (p : LowerAffineProfile) (hc : p.Valid B (D + δ) δ) (hB : 35 ≤ B)
    (hδ : δ ≤ 1) (hd : D = d + 2 ∨ D = d + 3) (hs : B ≤ s)
    (hu : u = 3 ^ δ + 2 ^ s * t) (ht : Odd t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let M := D + δ
  let X := 2 ^ (s - B) * t
  let x := s - 5 * δ
  let y := s - p.terminalPrecision
  let i := x / 2 + 2 * δ - 1
  let j := y / 2 + (p.terminalExponent - δ) - 1
  let v := p.seed M + 2 ^ (s - p.depth) * (3 ^ D * t)
  obtain ⟨ha, hfactor, hdest, hsl, hclock, hterm, hminimum, hp0, hp1, hpath⟩ := hc
  have hM : M ≤ d + 4 := by dsimp [M]; omega
  have hfund := lowerAffineFunding hM hu
  have ht' := ht.pos
  have hX : 0 < X := by dsimp [X]; positivity
  have hbudget : 2 ^ (B + (M - 4)) * X ≤ 2 ^ d * u := by
    dsimp only [X]
    rw [← mul_assoc, ← pow_add, show B + (M - 4) + (s - B) = s + (M - 4) by omega]
    exact hfund
  have hshape : 3 ^ D * u = 1 + 2 ^ p.depth * v := by
    rw [hu, mul_add, ← pow_add, hfactor]
    dsimp only [v, M]
    rw [show (2 : ℕ) ^ s = 2 ^ p.depth * 2 ^ (s - p.depth) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    ring
  have hupper := triplingUpperHalving_upperLabel hp (by rw [hu]; positivity) ha hd hshape
  have hstart : shortcutStep^[p.clock] v = (p.start B M δ).value X := by
    dsimp only [v, LowerAffineProfile.start, TriplingLowerAffineForm.value, X, M]
    rw [show s - p.depth = p.clock + ((B - (p.depth + p.clock)) + (s - B)) by omega,
      pow_add, mul_assoc, shortcutIterate_add_pow, hdest, hsl, pow_add]
    rw [show D + δ + p.oddCount - δ = p.oddCount + D by omega, pow_add (3 : ℕ) p.oddCount D]
    ring
  have hfinish : (p.finish B δ).value X = 1 + 2 ^ y * (3 ^ (p.terminalExponent - δ) * t) := by
    dsimp only [LowerAffineProfile.finish, TriplingLowerAffineForm.value, X, y]
    rw [show s - p.terminalPrecision = (B - p.terminalPrecision) + (s - B) by omega,
      pow_add]
    ring
  have hright := triplingLowerAffinePath_labels hp hW hpath hX hbudget hbelow
  rw [hfinish] at hright
  have hleft : shortcutStep^[5 * δ] u = 1 + 2 ^ x * (3 ^ (2 * δ) * t) := by
    have hc : shortcutStep^[5 * δ] (3 ^ δ) = 1 ∧ shortcutSlope (5 * δ) (3 ^ δ) = 3 ^ (2 * δ) := by
      rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
    rw [hu, show s = 5 * δ + x by dsimp [x]; omega, pow_add, mul_assoc,
      shortcutIterate_add_pow, hc.1, hc.2]
    ring
  have hi : 13 ≤ i := by dsimp [i, x]; omega
  have hj : 13 ≤ j := by dsimp [j, y]; omega
  have hJ : max i j ≤ lowerAffineIndex p.terminalPrecision p.terminalExponent s := by
    dsimp [i, j, x, y, lowerAffineIndex]
    omega
  have hmon : triplingPositiveMixedProxy (max i j) t ≤
      triplingPositiveMixedProxy (lowerAffineIndex p.terminalPrecision p.terminalExponent s) t := by
    unfold triplingPositiveMixedProxy
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega)))) _
  have hprice := hmon.trans_lt ((lowerAffineWindowPrice (by omega) hterm hp0 hp1 hs ht').trans_le hfund)
  have hL := (TriplingLowerAffineForm.label hp hleft).trans
    (triplingRationalBridgePhase hp (i := i) ht (by dsimp [i]; omega))
  have hR := hupper.trans ((TriplingLowerAffineForm.label hp hstart).trans (hright.trans
    (triplingRationalBridgePhase hp (i := j) ht (by dsimp [j]; omega))))
  have hwindow := triplingPositive_protectedPhaseWindow hp hW (i := i) (j := j) (e := x % 2) (f := y % 2)
    hi hj (by omega) (by omega) ht hprice hbelow
  exact (TriplingLowerAffineForm.label hp (shortcutFork_halvings d u)).trans (hL.trans (hwindow.trans hR.symm))

/-- All lower-positive profiles have an affine return when the lower precision is at least 159. -/
def TriplingLowerPositiveAffineCovered (b : ℕ) : Prop :=
  ∃ d D δ u s t : ℕ, d ≤ 39 ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧ Even (D + δ) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ s * t ∧ Odd t ∧ 159 ≤ s

theorem triplingAgreement_of_lowerPositiveAffineCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPositiveAffineCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, s, t, h39, hδ, hd, he, rfl, hu, ht, hs⟩ := hc
  have hmax : D + δ ≤ 42 := by have hh := Nat.even_iff.mp he; omega
  exact lowerAffineApply hp hW _ (lowerAffineSchedule_valid (by omega) hmax he hδ)
    (by decide) hδ hd hs hu ht hbelow

#print axioms triplingLowerAffinePath_labels
#print axioms triplingAgreement_of_lowerPositiveAffineCovered

end CollatzConjecture

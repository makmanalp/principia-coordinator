import Collatz.Community.Ledger.Row224InsertedLevels
import Collatz.Community.Ledger.MeetBookGates
import Collatz.Community.Ledger.SingleHeightTowerElimination

/-! Two fixed row-224 helpers for height-three descent.

The helper centred at 2548 increases the exponent of 3 by one. The helper
centred at 32500 changes the cycle point. Both stay at height three.
Only smaller helpers are used, so no global rank bound enters the test.
See n-e4520b2e99 §6 for the 3700 family and SingleHeightTowerElimination
for the earlier positive-anchor construction using unrestricted helpers.
-/
namespace CollatzConjecture.Row224TwoAnchorDescent

open Function
open ThreeLowPairRank (Q)
open SingleHeightTowerElimination (spin12_even spin12_odd shortcut_add_pow_exists
  exists_three_four_dominance)

set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

abbrev Smaller (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c, c % 576 = 244 → c < b → Q P c

def up (v : ℕ) := 2548 + 2^48 * (9*v)
def flip (v : ℕ) := 32500 + 2^50 * (9*v)
def delta (v : ℕ) := 3^24 * v

theorem up_orbits (v : ℕ) :
    shortcutStep^[48] (up v) = 1 + delta v ∧
    shortcutStep^[48] (9*up v-1) = 1 + delta (3*v) := by
  have a : 9*up v-1 = 22931 + 2^48*(81*v) := by unfold up; omega
  rw [a]
  unfold up delta
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[48] 2548 = 1 by decide +kernel,
      show shortcutStep^[48] 22931 = 1 by decide +kernel,
      show shortcutSlope 48 2548 = 3^22 by decide +kernel,
      show shortcutSlope 48 22931 = 3^21 by decide +kernel]
  constructor <;> ring

theorem flip_orbits (v : ℕ) :
    shortcutStep^[50] (flip v) = 2 + delta v ∧
    shortcutStep^[50] (9*flip v-1) = 1 + delta v := by
  have a : 9*flip v-1 = 292499 + 2^50*(81*v) := by unfold flip; omega
  rw [a]
  unfold flip delta
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[50] 32500 = 2 by decide +kernel,
      show shortcutStep^[50] 292499 = 1 by decide +kernel,
      show shortcutSlope 50 32500 = 3^22 by decide +kernel,
      show shortcutSlope 50 292499 = 3^20 by decide +kernel]
  constructor <;> ring

private theorem orbit {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (n k : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

theorem up_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b v : ℕ} (fund : Smaller P b) (lt : up v < b) :
    P (1 + delta v) ↔ P (1 + delta (3*v)) := by
  rw [← (up_orbits v).1, ← (up_orbits v).2, ← orbit inv, ← orbit inv]
  exact fund _ (by unfold up; omega) lt

theorem flip_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b v : ℕ} (fund : Smaller P b) (lt : flip v < b) :
    P (2 + delta v) ↔ P (1 + delta v) := by
  rw [← (flip_orbits v).1, ← (flip_orbits v).2, ← orbit inv, ← orbit inv]
  exact fund _ (by unfold flip; omega) lt

/-- Iterate the first move within the caller's price bound. -/
theorem span {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (fund : Smaller P b) (w k : ℕ)
    (cap : ∀ i, i < k → up (3^i*w) < b) :
    P (1 + delta w) ↔ P (1 + delta (3^k*w)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (ih fun i hi => cap i (by omega)).trans (up_step inv fund (cap k (by omega)))

/-- A finite trajectory segment ending at either cycle point displaced by
a multiple of 3^24. The coefficient w is shared by the two segments. -/
def Side (b w x : ℕ) : Prop :=
  ∃ t k : ℕ, (∀ i, i < k → up (3^i*w) < b) ∧
    (shortcutStep^[t] x = 1 + delta (3^k*w) ∨
     (shortcutStep^[t] x = 2 + delta (3^k*w) ∧ flip (3^k*w) < b))

def Covered (b : ℕ) : Prop := ∃ w, 0 < w ∧ Side b w b ∧ Side b w (9*b-1)

theorem side_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b w x : ℕ} (fund : Smaller P b) (s : Side b w x) :
    P x ↔ P (1 + delta w) := by
  obtain ⟨t, k, cap, arm⟩ := s
  refine (orbit inv x t).trans (Iff.trans ?_ (span inv fund w k cap).symm)
  rcases arm with eq | ⟨eq, lt⟩
  · rw [eq]
  · rw [eq]; exact flip_step inv fund lt

theorem covered_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (fund : Smaller P b) (h : Covered b) : Q P b := by
  obtain ⟨w, _, lo, hi⟩ := h
  exact (side_paid inv fund lo).trans (side_paid inv fund hi).symm

/-- The offending positive centre in n-e4520b2e99 and all its lifts.
The three smaller gates are centred at 2548 and use exponents 19, 20, 21. -/
theorem clash_sides (r : ℕ) :
    let b := 3700 + 2^85*r
    Side b (3^19*r) b ∧ Side b (3^19*r) (9*b-1) := by
  dsimp only
  constructor
  · refine ⟨85, 3, ?_, Or.inl ?_⟩
    · intro i hi
      unfold up
      interval_cases i <;> omega
    · rw [shortcutIterate_add_pow, show shortcutStep^[85] 3700 = 1 by decide +kernel,
          show shortcutSlope 85 3700 = 3^46 by decide +kernel]
      unfold delta
      ring
  · refine ⟨85, 0, by omega, Or.inl ?_⟩
    rw [show 9*(3700+2^85*r)-1 = 33299+2^85*(9*r) by omega,
        shortcutIterate_add_pow, show shortcutStep^[85] 33299 = 1 by decide +kernel,
        show shortcutSlope 85 33299 = 3^41 by decide +kernel]
    unfold delta
    ring

theorem clash_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (r : ℕ) (fund : Smaller P (3700 + 2^85*r)) : Q P (3700 + 2^85*r) :=
  (side_paid inv fund (clash_sides r).1).trans (side_paid inv fund (clash_sides r).2).symm

/-- After splitting j modulo nine, a cheaper first contact on j = 9t.
This supplies only one link. -/
theorem first_contact (t : ℕ) :
    let b := 3700+1990656*(9*t)
    let c := 244+1179648*t
    c % 576 = 244 ∧ c < b ∧ shortcutStep^[9] b = shortcutStep^[13] (9*c-1) := by
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  rw [show 3700+1990656*(9*t) = 3700+2^9*(34992*t) by omega,
      show 9*(244+1179648*t)-1 = 2195+2^13*(1296*t) by omega,
      shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[9] 3700 = 587 by decide +kernel,
      show shortcutStep^[13] 2195 = 587 by decide +kernel,
      show shortcutSlope 9 3700 = 3^4 by decide +kernel,
      show shortcutSlope 13 2195 = 3^7 by decide +kernel]
  ring

private theorem cycle_exit {a A g : ℕ} (stop : shortcutStep^[A] a = 1)
    (later : A + 48 ≤ g) (w : ℕ) :
    ∃ n, 24 ≤ n ∧ n ≤ g/2 + A + 1 ∧
      (shortcutStep^[g] (a + 2^g*w) = 1 + 3^n*w ∨
       shortcutStep^[g] (a + 2^g*w) = 2 + 3^n*w) := by
  obtain ⟨o, small, lift⟩ := shortcut_add_pow_exists A a
  let d := (g-A)/2
  have cases : g = 2*d+A ∨ g = 2*d+1+A := by dsimp [d]; omega
  have four : 2^(2*d) = (4:ℕ)^d := by rw [pow_mul]; rfl
  rcases cases with even | odd
  · refine ⟨d+o, by dsimp [d]; omega, by dsimp [d]; omega, Or.inl ?_⟩
    rw [even, iterate_add_apply, pow_add, four,
        show 4^d*2^A*w = 2^A*(4^d*w) by ring, lift, stop,
        show 3^o*(4^d*w) = 4^d*(3^o*w) by ring, spin12_even, pow_add, mul_assoc]
  · refine ⟨d+1+o, by dsimp [d]; omega, by dsimp [d]; omega, Or.inr ?_⟩
    rw [odd, iterate_add_apply, pow_add, pow_succ, four,
        show 4^d*2*2^A*w = 2^A*(2*4^d*w) by ring, lift, stop,
        show 3^o*(2*4^d*w) = 2*4^d*(3^o*w) by ring, spin12_odd,
        pow_add (3 : ℕ) (d+1) o, mul_assoc]

private theorem side_of_exit {b w x g n N : ℕ} (lo : 24 ≤ n) (hi : n ≤ N)
    (hit : shortcutStep^[g] x = 1 + 3^n*w ∨ shortcutStep^[g] x = 2 + 3^n*w)
    (cap : flip (3^N*w) < b) : Side b w x := by
  have small (i : ℕ) (le : i ≤ n) : flip (3^i*w) < b := by
    have cmp := Nat.mul_le_mul_right w
      (Nat.pow_le_pow_right (by decide : 0 < 3) (le.trans hi))
    unfold flip at cap ⊢
    omega
  have eq : delta (3^(n-24)*w) = 3^n*w := by
    unfold delta
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le lo]
  refine ⟨g, n-24, ?_, ?_⟩
  · intro i lt
    have sub := small i (by omega)
    unfold up
    unfold flip at sub
    omega
  · rw [eq]
    exact hit.imp_right fun h => ⟨h, small _ (by omega)⟩

/-- A sufficient threshold expressed entirely in terms of the two stopping
clocks. The cofactor is arbitrary and the rank multiplier never appears. -/
theorem covered_of_clocks {a A B g w : ℕ} (pos : 0 < a) (wp : 0 < w)
    (low : shortcutStep^[A] a = 1) (high : shortcutStep^[B] (9*a-1) = 1)
    (later : max A B + 48 ≤ g)
    (price : (32500 + 2^50*9*3^(max A B+3)) * 3^(g/2) < 2^g) :
    Covered (a + 2^g*w) := by
  let M := max A B + 3
  have cap : flip (3^(g/2+M)*w) < a + 2^g*w := by
    have ge : 1 ≤ 3^(g/2)*w := Nat.mul_pos (by positivity) wp
    calc
      flip (3^(g/2+M)*w)
        ≤ 32500*(3^(g/2)*w) + 2^50*(9*(3^(g/2+M)*w)) :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ge) _
      _ = (32500+2^50*9*3^M) * 3^(g/2) * w := by rw [pow_add]; ring
      _ < 2^g*w := Nat.mul_lt_mul_of_pos_right price wp
      _ ≤ a + 2^g*w := by omega
  refine ⟨w, wp, ?_, ?_⟩
  · obtain ⟨n, lo, hi, arm⟩ := cycle_exit low (g := g) (by omega) w
    exact side_of_exit lo (by dsimp [M]; omega) arm cap
  · obtain ⟨n, lo, hi, arm⟩ := cycle_exit high (g := g) (by omega) (9*w)
    have arg : 9*a-1 + 2^g*(9*w) = 9*(a+2^g*w)-1 := by
      rw [show 2^g*(9*w) = 9*(2^g*w) by ring]
      omega
    have rhs : 3^n*(9*w) = 3^(n+2)*w := by rw [pow_add]; ring
    rw [arg, rhs] at arm
    exact side_of_exit (by omega) (by dsimp [M]; omega) arm cap

/-- For every terminating positive centre there is a whole punctured
dyadic neighbourhood paid exclusively by strictly smaller height-three
helpers. No termination assumption is made about the lifted caller. -/
theorem eventual_cover {a : ℕ} (pos : 0 < a) (low : ReachesOne a)
    (high : ReachesOne (9*a-1)) :
    ∃ G, ∀ g ≥ G, ∀ w : ℕ, 0 < w → Covered (a + 2^g*w) := by
  obtain ⟨A, hA⟩ := (reachesOne_iff_shortcut a).mp low
  obtain ⟨B, hB⟩ := (reachesOne_iff_shortcut (9*a-1)).mp high
  obtain ⟨H, dom⟩ := exists_three_four_dominance (32500+2^50*9*3^(max A B+3))
  refine ⟨max (max A B+48) (2*H), fun g hg w hw =>
    covered_of_clocks pos hw hA hB (by omega) ?_⟩
  apply lt_of_lt_of_le (dom (g/2) (by omega))
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-! A signed-centre test on the same two-cycle family. The index at a
centre is -j. The source stride is 243 * 2^p, so the positive lifts have
index -j + 2^(p-13)*(t+1). The helper stays in height three but can leave
the narrower subprogression. Both orientations are allowed. -/
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

structure Transfer where
  j : ℕ
  p : ℕ
  q : ℕ
  s : ℕ
  magnitude : ℕ

def Transfer.src (r : Transfer) : Form :=
  ⟨3700 + 243*2^r.p - 1990656*r.j, 243*2^r.p⟩

def Transfer.aux (r : Transfer) : Form :=
  ⟨3^(5+r.s)*2^r.q - r.magnitude, 3^(5+r.s)*2^r.q⟩

def Transfer.Valid (r : Transfer) : Prop :=
  0 < r.aux.constant ∧ r.aux.constant % 576 = 244 ∧ 576 ∣ r.aux.slope ∧
  r.aux.constant < r.src.constant ∧ r.aux.slope < r.src.slope ∧
  2^r.p ∣ r.src.slope ∧ 2^r.q ∣ r.aux.slope ∧
  ((endpoint r.src r.p = endpoint r.aux r.q ∧
    endpoint (upper r.src) r.p = endpoint (upper r.aux) r.q) ∨
   (endpoint r.src r.p = endpoint (upper r.aux) r.q ∧
    endpoint (upper r.src) r.p = endpoint r.aux r.q))

instance (r : Transfer) : Decidable r.Valid := by
  unfold Transfer.Valid
  infer_instance

def towers : List Transfer := [
  ⟨1, 112, 74, 22, 211148⟩, ⟨2, 109, 53, 29, 3788⟩,
  ⟨4, 137, 70, 36, 8396⟩, ⟨5, 131, 101, 17, 1208780⟩,
  ⟨13, 88, 54, 14, 7244⟩, ⟨59, 94, 66, 13, 686924⟩]

theorem towers_valid {r : Transfer} (mem : r ∈ towers) : r.Valid := by
  have all : towers.all (fun t => decide t.Valid) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r mem)

def Signed (b : ℕ) : Prop := ∃ r ∈ towers, ∃ k, b = value r.src k

theorem signed_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (fund : Smaller P b) (hit : Signed b) : Q P b := by
  obtain ⟨r, mem, k, rfl⟩ := hit
  obtain ⟨pos, phase, dvd, small, slope, p, q, hit⟩ := towers_valid mem
  have row : value r.aux k % 576 = 244 := by
    unfold value
    rw [Nat.add_mod, phase, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd k)]
  have lt := Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right k slope.le)
  have pay := fund (value r.aux k) row lt
  obtain ⟨lo, hi⟩ := endpoints_labels inv (k := k) (pos.trans small) p
  obtain ⟨a, z⟩ := endpoints_labels inv (k := k) pos q
  have mid := a.symm.trans (pay.trans z)
  unfold Q
  rw [lo, hi]
  rcases hit with ⟨l,h⟩ | ⟨l,h⟩
  · rw [l,h]; exact mid
  · rw [l,h]; exact mid.symm

/-! Two rank interfaces. Each proof compares real prices on row 224. -/

def Cut (b : ℕ) : Prop := b % 2^85 = 3700 ∨ Covered b ∨ Signed b

theorem cut_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (cut : Cut b) (fund : Smaller P b) : Q P b := by
  rcases cut with h | cov | signed
  · have eq : b = 3700 + 2^85*(b/2^85) := by rw [← h, Nat.mod_add_div]
    rw [eq] at fund ⊢
    exact clash_paid inv _ fund
  · exact covered_paid inv fund cov
  · exact signed_paid inv fund signed

private theorem invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) :=
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

theorem level_price {b : ℕ} (row : b % 576 = 244) :
    Row224InsertedLevels.weight b = 4617*b := by
  change ThreeLowPairRank.step ThreeFourLevelRank.budget ^ Row224InsertedLevels.level b *
    ThreeHeightSixRank.W b = _
  rw [Row224InsertedLevels.height_three row, pow_zero, one_mul]
  have eq : b = 244 + 288 * (2 * (b / 576)) := by omega
  rw [eq]
  exact MeetBookGates.caller224 _ (by omega)

theorem level_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (row : b % 576 = 244) (cut : Cut b)
    (below : TriplingAgreementBelowWith Row224InsertedLevels.weight P b) : Q P b := by
  apply cut_paid inv cut
  intro c h lt
  apply below c (by omega) (by omega)
  rw [level_price h, level_price row]
  omega

/-- On the dependency pair B = 1234 + 663552j and b = 3B-2 the new
payment replaces the old reverse purchase for every j divisible by 2^72. -/
theorem cycle_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j : ℕ} (dv : 2^72 ∣ j) :
    let b := 3*(1234+663552*j)-2
    TriplingAgreementBelowWith Row224InsertedLevels.weight P b → Q P b := by
  obtain ⟨r, rfl⟩ := dv
  dsimp only
  exact level_paid inv (by omega) (Or.inl (by omega))

def Rest (b : ℕ) : Prop :=
  Row224InsertedLevels.Rest b ∧ ¬(b % 576 = 244 ∧ Cut b)

theorem open_steps_iff_rest :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ b, Rest b → TriplingAgreementBelowWith Row224InsertedLevels.weight ReachesOne b →
      Q ReachesOne b) := by
  rw [Row224InsertedLevels.open_steps_iff_rest]
  refine ⟨fun f b r => f b r.1, ?_⟩
  intro f b op below
  by_cases cut : b % 576 = 244 ∧ Cut b
  · exact level_paid invariant cut.1 cut.2 below
  · exact f b ⟨op, cut⟩ below

open CollatzSingleHeightReduction (weight)
open SingleHeightTowerElimination (InAnchorTower weight_h3 open_steps_iff_off_towers)

theorem single_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L t : ℕ} (cut : Cut (244+576*t))
    (below : TriplingAgreementBelowWith (weight L) P (244+576*t)) : Q P (244+576*t) := by
  apply cut_paid inv cut
  intro c h lt
  apply below c (by omega) (by omega)
  have eq : c = 244+576*(c/576) := by omega
  rw [eq, weight_h3, weight_h3]
  omega

theorem open_steps_iff_single {L : ℕ} (big : 2^31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ t, ¬InAnchorTower L t → ¬Cut (244+576*t) →
      TriplingAgreementBelowWith (weight L) ReachesOne (244+576*t) →
      Q ReachesOne (244+576*t)) := by
  rw [open_steps_iff_off_towers big]
  refine ⟨fun f t off _ => f t off, ?_⟩
  intro f t off below
  by_cases cut : Cut (244+576*t)
  · exact single_paid invariant cut below
  · exact f t off cut below

private theorem stop_bound {x k : ℕ} (stop : shortcutStep^[k] x = 1) : x ≤ 2^k := by
  induction k generalizing x with
  | zero => simpa using stop.le
  | succ k ih =>
    rw [iterate_succ_apply] at stop
    have bound := ih stop
    have one : x ≤ 2 * shortcutStep x := by
      unfold shortcutStep
      split_ifs with h
      · obtain ⟨r, hr⟩ := h
        omega
      · omega
    rw [pow_succ]
    omega

/-- The change at 3700 is strict for each of the two specified residuals. -/
theorem strict (L : ℕ) :
    Row224InsertedLevels.Rest 3700 ∧ ¬InAnchorTower L 6 ∧ Cut 3700 ∧ ¬Rest 3700 := by
  have row : 3700 % 576 = 244 := by decide
  have cut : Cut 3700 := Or.inl (by decide)
  refine ⟨Or.inl row, ?_, cut, fun h => h.2 ⟨row, cut⟩⟩
  rintro ⟨a, A, B, g, w, ha, hw, _, stop, long, _, eq⟩
  have le := (Nat.le_mul_of_pos_right (2^g) hw)
  have bound := stop_bound stop
  have more : 2^(B+6) ≤ (2:ℕ)^g := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at more
  omega

#print axioms first_contact
#print axioms clash_paid
#print axioms cycle_class
#print axioms eventual_cover
#print axioms towers_valid
#print axioms strict
#print axioms open_steps_iff_rest
#print axioms open_steps_iff_single

end CollatzConjecture.Row224TwoAnchorDescent

import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.Row314OwnTwoLift

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314CommonRank (parent Guard Below)

def OwnOne (b : ℕ) : Prop := b % 576 = 82 ∧ b % 147456 ≠ 65170
instance (b : ℕ) : Decidable (OwnOne b) := by unfold OwnOne; infer_instance

private theorem guard_one (t : ℕ) : Guard (2*t) := by
  intro bad
  rcases bad with own | comp | ⟨g,w,eq,_⟩
  · change (64 : ℕ) ∣ 46+162*(2*t) at own
    omega
  · change (128 : ℕ) ∣ 56+216*(2*t) at comp
    omega
  · have div : (4:ℕ)^3 ∣ 4^(g+11) := pow_dvd_pow 4 (by omega)
    obtain ⟨m, hm⟩ := div
    norm_num at hm
    rw [hm, Nat.mul_assoc] at eq
    change 3*(82+288*(2*t)) = 278+64*(m*w) at eq
    omega

private theorem live_of_guard {h : ℕ} (guard : Guard h) : Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h,rfl,guard⟩), Or.inr (by unfold parent; omega)⟩

section General

variable (cheap : ℕ → Prop) [DecidablePred cheap]

def subsetFee (fee : ℕ → ℕ) (K b : ℕ) : ℕ := if cheap b then 1 else K*fee b

noncomputable abbrev subsetWeight (L : ℕ) (fee : ℕ → ℕ) (C K : ℕ) :=
  ThreeRow314Price.weight L (subsetFee cheap fee K) (K*C)

variable {cheap}

abbrev Admissible (cheap : ℕ → Prop) : Prop := ∀ b, cheap b → ∃ h, b=parent h ∧ Guard h

theorem subset_at_cheap {L C K b : ℕ} {fee : ℕ → ℕ} (admissible : Admissible cheap) (one : cheap b) :
    subsetWeight cheap L fee C K b = b := by
  obtain ⟨k, eq, guard⟩ := admissible b one
  have row : b % 288 = 82 := by rw [eq]; unfold parent; omega
  have live : Live b := by rw [eq]; exact live_of_guard guard
  rw [subsetWeight, ThreeRow314Price.at_open314 live row]
  simp [subsetFee, one]

theorem subset_at_protected {L C K b : ℕ} {fee : ℕ → ℕ} (keep : ¬cheap b) :
    subsetWeight cheap L fee C K b = K * ThreeRow314Price.weight L fee C b := by
  classical
  by_cases live : Live b
  · rw [subsetWeight, ThreeRow314Price.weight, ThreeRow314Price.weight,
      ThreeRow224Price.at_live live, ThreeRow224Price.at_live live]
    unfold ThreeRow314Price.coefficient
    by_cases row : b % 288 = 82
    · simp only [if_pos row, subsetFee, if_neg keep, Nat.mul_assoc]
    · simp only [if_neg row, Nat.mul_assoc]
  · simp only [subsetWeight, ThreeRow314Price.weight, ThreeRow224Price.W, if_neg live, Nat.mul_assoc]

theorem subset_weight_le {L C K : ℕ} {fee : ℕ → ℕ}
    (admissible : Admissible cheap) (kp : 0<K) (posFee : ∀ h, Guard h → 0 < fee (parent h)) (b : ℕ) :
    subsetWeight cheap L fee C K b ≤ K * ThreeRow314Price.weight L fee C b := by
  by_cases one : cheap b
  · obtain ⟨k, eq, guard⟩ := admissible b one
    have row : b % 288 = 82 := by rw [eq]; unfold parent; omega
    have live : Live b := by rw [eq]; exact live_of_guard guard
    rw [subset_at_cheap admissible one, ThreeRow314Price.at_open314 live row]
    have pf : 0 < fee b := by rw [eq]; exact posFee _ guard
    exact (Nat.le_mul_of_pos_left _ pf).trans (Nat.le_mul_of_pos_left _ kp)
  · exact (subset_at_protected one).le

theorem subset_old_below {P : ℕ → Prop} {L C K b : ℕ} {fee : ℕ → ℕ}
    (admissible : Admissible cheap) (kp : 0<K) (posFee : ∀ h, Guard h → 0 < fee (parent h))
    (keep : ¬cheap b) (below : Below (subsetWeight cheap L fee C K) P b) :
    Below (ThreeRow314Price.weight L fee C) P b := by
  intro c pos unit lt
  apply below c pos unit
  calc
    subsetWeight cheap L fee C K c ≤ K * ThreeRow314Price.weight L fee C c := subset_weight_le admissible kp posFee c
    _ < K * ThreeRow314Price.weight L fee C b := Nat.mul_lt_mul_of_pos_left lt kp
    _ = subsetWeight cheap L fee C K b := (subset_at_protected keep).symm

abbrev BuySubset (D : ℕ) (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c, cheap c → c ≤ D*b → Q P c

theorem subset_buy {P : ℕ → Prop} {L C K D h : ℕ} {fee : ℕ → ℕ}
    (admissible : Admissible cheap) (margin : D<K) (guard : Guard h) (keep : ¬cheap (parent h))
    (posFee : 0 < fee (parent h))
    (below : Below (subsetWeight cheap L fee C K) P (parent h)) :
    BuySubset (cheap := cheap) D P (parent h) := by
  intro c one size
  obtain ⟨k, eq, _⟩ := admissible c one
  have cp : 0<c := by rw [eq]; unfold parent; omega
  have unit : c%9=1 := by rw [eq]; unfold parent; omega
  apply below c cp unit
  rw [subset_at_cheap admissible one, subset_at_protected keep,
    ThreeRow314Price.at_open314 (live_of_guard guard) (by unfold parent; omega)]
  exact (size.trans_lt (Nat.mul_lt_mul_of_pos_right margin (by unfold parent; omega))).trans_le
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ posFee))

/-- Preserve the authenticated old callback on every protected case outside
the residual. The expensive residual can buy any eligible cheap donor. -/
theorem subset_criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L C K D : ℕ} {fee : ℕ → ℕ} {remaining : ℕ → Prop}
    (lp : 0<L) (cp : 0<C) (margin : D<K)
    (bound : ∀ c, fee c ≤ C) (posFee : ∀ h, Guard h → 0<fee (parent h))
    (admissible : Admissible cheap) (eligible : ∀ h, cheap (parent h) → remaining h)
    (settled224 : ∀ k, Below (Row224FourHeights.weight L) P (244+288*k) → Q P (244+288*k))
    (oldPaid : ∀ h, Guard h → ¬remaining h →
      Below (ThreeRow314Price.weight L fee C) P (parent h) → Q P (parent h))
    (expensive : ∀ h, Guard h → remaining h → ¬cheap (parent h) →
      Below (subsetWeight cheap L fee C K) P (parent h) →
      BuySubset (cheap := cheap) D P (parent h) → Q P (parent h)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔
    ∀ h, Guard h → cheap (parent h) → Below (subsetWeight cheap L fee C K) P (parent h) →
      Q P (parent h) := by
  classical
  constructor
  · intro all h _ _ _
    exact all _ (by unfold parent; omega) (by unfold parent; omega)
  intro cheapStep
  have kp : 0<K := by omega
  have cap (b : ℕ) : subsetFee cheap fee K b ≤ K*C := by
    unfold subsetFee
    split
    · exact Nat.mul_pos kp cp
    · exact Nat.mul_le_mul_left _ (bound b)
  apply (ThreeRow314Price.criterion inv lp (Nat.mul_pos kp cp) cap settled224).mpr
  intro h guard below
  by_cases hit : cheap (parent h)
  · exact cheapStep h guard hit below
  by_cases needed : remaining h
  · exact expensive h guard needed hit below (subset_buy admissible margin guard hit (posFee h guard) below)
  · exact oldPaid h guard needed
      (subset_old_below admissible kp posFee (fun ch => needed (eligible h ch)) below)

end General

def liftedFee := subsetFee OwnOne

noncomputable abbrev weight (L : ℕ) (fee : ℕ → ℕ) (C K : ℕ) :=
  subsetWeight OwnOne L fee C K

private theorem ownOne_admissible : Admissible OwnOne := by
  intro b own
  have eq : b = parent (2*(b/576)) := by unfold OwnOne at own; unfold parent; omega
  exact ⟨2*(b/576), eq, guard_one _⟩

theorem at_one {L C K b : ℕ} {fee : ℕ → ℕ} (one : OwnOne b) :
    weight L fee C K b = b :=
  subset_at_cheap ownOne_admissible one

theorem at_protected {L C K b : ℕ} {fee : ℕ → ℕ} (keep : ¬OwnOne b) :
    weight L fee C K b = K * ThreeRow314Price.weight L fee C b :=
  subset_at_protected keep

theorem weight_le {L C K : ℕ} {fee : ℕ → ℕ}
    (kp : 0<K) (posFee : ∀ h, Guard h → 0<fee (parent h)) (b : ℕ) :
    weight L fee C K b ≤ K * ThreeRow314Price.weight L fee C b :=
  subset_weight_le ownOne_admissible kp posFee b

theorem old_below {P : ℕ → Prop} {L C K b : ℕ} {fee : ℕ → ℕ}
    (kp : 0<K) (posFee : ∀ h, Guard h → 0<fee (parent h))
    (keep : ¬OwnOne b) (below : Below (weight L fee C K) P b) :
    Below (ThreeRow314Price.weight L fee C) P b :=
  subset_old_below ownOne_admissible kp posFee keep below

abbrev BuyOne := BuySubset (cheap := OwnOne)

theorem buy_one {P : ℕ → Prop} {L C K D h : ℕ} {fee : ℕ → ℕ}
    (margin : D<K) (guard : Guard h) (odd : h%2=1)
    (posFee : 0<fee (parent h))
    (below : Below (weight L fee C K) P (parent h)) :
    BuyOne D P (parent h) := by
  have keep : ¬OwnOne (parent h) := by unfold OwnOne parent; omega
  exact subset_buy ownOne_admissible margin guard keep posFee below

/-- Preserve every old guarded case outside two disjoint frontiers. The older
proof supplies its actual guard cuts through the `paid` callback. -/
theorem criterion_partition {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L C K D : ℕ} {fee : ℕ → ℕ} {cut : ℕ → Prop}
    (lp : 0<L) (cp : 0<C) (margin : D<K)
    (bound : ∀ c, fee c ≤ C) (posFee : ∀ h, Guard h → 0<fee (parent h))
    (settled224 : ∀ k, Below (Row224FourHeights.weight L) P (244+288*k) → Q P (244+288*k))
    (paid : ∀ h, Guard h → (h%512=226 ∨ (h%2=1 ∧ ¬cut h)) →
      Below (ThreeRow314Price.weight L fee C) P (parent h) → Q P (parent h))
    (solve : ∀ h, Guard h → h%2=1 → cut h →
      Below (weight L fee C K) P (parent h) → BuyOne D P (parent h) → Q P (parent h)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔
    ∀ t, t%256≠113 → Below (weight L fee C K) P (parent (2*t)) → Q P (parent (2*t)) := by
  classical
  constructor
  · intro all t _ _
    exact all _ (by unfold parent; omega) (by unfold parent; omega)
  intro one
  have kp : 0<K := by omega
  have cap (b : ℕ) : liftedFee fee K b ≤ K*C := by
    unfold liftedFee subsetFee
    split
    · exact Nat.mul_pos kp cp
    · exact Nat.mul_le_mul_left _ (bound b)
  apply (ThreeRow314Price.criterion inv lp (Nat.mul_pos kp cp) cap settled224).mpr
  intro h guard below
  rcases (show h%2=0 ∨ h%2=1 by omega) with even | odd
  · by_cases preserved : h%512=226
    · have keep : ¬OwnOne (parent h) := by unfold OwnOne parent; omega
      exact paid h guard (Or.inl preserved) (old_below kp posFee keep below)
    · have eq : h = 2*(h/2) := by omega
      have residual : (h/2)%256≠113 := by omega
      rw [eq] at below ⊢
      exact one _ residual below
  have keep : ¬OwnOne (parent h) := by unfold OwnOne parent; omega
  by_cases hit : cut h
  · exact solve h guard odd hit below (buy_one margin guard odd (posFee h guard) below)
  · exact paid h guard (Or.inr ⟨odd,hit⟩) (old_below kp posFee keep below)

theorem compFive_parent {h : ℕ} (hit : h%8=7) :
    parent h = 2098+2304*(h/8) := by
  unfold parent
  omega

#print axioms subset_buy
#print axioms subset_criterion

#print axioms criterion_partition

#print axioms buy_one
end CollatzConjecture.Row314OwnTwoLift

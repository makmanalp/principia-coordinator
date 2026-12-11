import Collatz.Community.Ledger.TriplingProfile214LowFive
import Collatz.Community.Ledger.MersenneCuts



namespace CollatzConjecture.TriplingProfile214MersennePurchase

open Function TriplingProfile214CompensatedReceiver

def parent (z : Nat) : Nat := 7951690 + 573308928 * z
def helper (z : Nat) : Nat := 4188538 + 301989888 * z

theorem parent_orbit (z : Nat) :
    shortcutStep^[5] (parent z) = 745471 + 53747712 * z := by
  rw [show parent z = 7951690 + 2 ^ 5 * (17915904 * z) by unfold parent; ring,
    shortcutIterate_add_pow, show shortcutStep^[5] 7951690 = 745471 by decide,
    show shortcutSlope 5 7951690 = 3 by decide]
  ring

theorem parent_right_orbit (z : Nat) :
    shortcutStep^[13] (9 * parent z - 1) = 707615 + 51018336 * z := by
  rw [show 9 * parent z - 1 = 71565209 + 2 ^ 13 * (629856 * z) by
      unfold parent; omega,
    shortcutIterate_add_pow, show shortcutStep^[13] 71565209 = 707615 by decide,
    show shortcutSlope 13 71565209 = 81 by decide]
  ring

theorem helper_orbit (z : Nat) :
    shortcutStep^[12] (helper z) = 745471 + 53747712 * z := by
  rw [show helper z = 4188538 + 2 ^ 12 * (73728 * z) by unfold helper; ring,
    shortcutIterate_add_pow, show shortcutStep^[12] 4188538 = 745471 by decide,
    show shortcutSlope 12 4188538 = 729 by decide]
  ring

theorem helper_right_orbit (z : Nat) :
    shortcutStep^[21] (9 * helper z - 1) = 353807 + 25509168 * z := by
  rw [show 9 * helper z - 1 = 37696841 + 2 ^ 21 * (1296 * z) by
      unfold helper; omega,
    shortcutIterate_add_pow, show shortcutStep^[21] 37696841 = 353807 by decide,
    show shortcutSlope 21 37696841 = 19683 by decide]
  ring

theorem lower_mersenne_orbit (z : Nat) :
    shortcutStep^[5] (46591 + 3359232 * z) = 353807 + 25509168 * z := by
  rw [show 46591 + 3359232 * z = 46591 + 2 ^ 5 * (104976 * z) by ring,
    shortcutIterate_add_pow, show shortcutStep^[5] 46591 = 353807 by decide,
    show shortcutSlope 5 46591 = 243 by decide]
  ring

theorem upper_mersenne_orbit (z : Nat) :
    shortcutStep^[5] (93183 + 6718464 * z) = 707615 + 51018336 * z := by
  rw [show 93183 + 6718464 * z = 93183 + 2 ^ 5 * (209952 * z) by ring,
    shortcutIterate_add_pow, show shortcutStep^[5] 93183 = 707615 by decide,
    show shortcutSlope 5 93183 = 243 by decide]
  ring

theorem iterate_label {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a x y : Nat) (he : shortcutStep^[a] x = y) : P x ↔ P y := by
  subst y
  induction a with
  | zero => rfl
  | succ a ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem odd_power_mod_four (n : Nat) (odd : n % 2 = 1) : 3 ^ n % 4 = 3 := by
  have hn : n = 2 * (n / 2) + 1 := by omega
  rw [hn, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (3 ^ 2) (n / 2) 4]
  norm_num

/-- The existing ordinary free phase applied after the two full odd runs.
It has no comparison or global-Q premise. -/
theorem odd_mersenne_successor {P : Nat → Prop} (L : OrdinaryLaws P)
    (n : Nat) (odd : n % 2 = 1) : P (2 ^ n - 1) ↔ P (2 ^ (n + 1) - 1) := by
  have hpow : 0 < 3 ^ n := pow_pos (by decide) _
  have hmod := odd_power_mod_four n odd
  have hm : (3 ^ n - 1) % 4 = 2 := by omega
  have hend : 3 * (3 ^ n - 1) + 2 = 3 ^ (n + 1) - 1 := by rw [pow_succ]; omega
  have step : P (3 ^ n - 1) ↔ P (3 ^ (n + 1) - 1) := by
    simpa only [hend] using crest_companion L (3 ^ n - 1) hm
  have left : P (2 ^ n - 1) ↔ P (3 ^ n - 1) := by
    simpa only [Nat.mul_one] using odd_tower L n 1 (by decide)
  have right : P (2 ^ (n + 1) - 1) ↔ P (3 ^ (n + 1) - 1) := by
    simpa only [Nat.mul_one] using odd_tower L (n + 1) 1 (by decide)
  exact left.trans (step.trans right.symm)

theorem cofactor_identities (J z : Nat) (large : 4 ≤ J)
    (power : 2 ^ J - 1 = 745471 + 53747712 * z) :
    2 ^ (J - 4) - 1 = 46591 + 3359232 * z ∧
      2 ^ (J - 3) - 1 = 93183 + 6718464 * z := by
  have hp : 0 < 2 ^ J := pow_pos (by decide) _
  have h4 : 2 ^ J = 16 * 2 ^ (J - 4) := by
    calc
      2 ^ J = 2 ^ ((J - 4) + 4) := by congr 1; omega
      _ = 16 * 2 ^ (J - 4) := by rw [pow_add]; ring
  have h3 : 2 ^ J = 8 * 2 ^ (J - 3) := by
    calc
      2 ^ J = 2 ^ ((J - 3) + 3) := by congr 1; omega
      _ = 8 * 2 ^ (J - 3) := by rw [pow_add]; ring
  constructor <;> omega

theorem purchase_closes {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (J z : Nat) (large : 4 ≤ J) (odd : J % 2 = 1)
    (power : 2 ^ J - 1 = 745471 + 53747712 * z)
    (gate : P (helper z) ↔ P (9 * helper z - 1)) :
    P (parent z) ↔ P (9 * parent z - 1) := by
  obtain ⟨hm4, hm3⟩ := cofactor_identities J z large power
  have parentPath : P (parent z) ↔ P (2 ^ J - 1) := by
    rw [power]
    exact iterate_label hp 5 _ _ (parent_orbit z)
  have helperPath : P (helper z) ↔ P (2 ^ J - 1) := by
    rw [power]
    exact iterate_label hp 12 _ _ (helper_orbit z)
  have helperRight : P (9 * helper z - 1) ↔ P (2 ^ (J - 4) - 1) := by
    rw [hm4]
    exact (iterate_label hp 21 _ _ (helper_right_orbit z)).trans
      (iterate_label hp 5 _ _ (lower_mersenne_orbit z)).symm
  have parentRight : P (9 * parent z - 1) ↔ P (2 ^ (J - 3) - 1) := by
    rw [hm3]
    exact (iterate_label hp 13 _ _ (parent_right_orbit z)).trans
      (iterate_label hp 5 _ _ (upper_mersenne_orbit z)).symm
  have exponent : (J - 4) + 1 = J - 3 := by omega
  have bridge : P (2 ^ (J - 4) - 1) ↔ P (2 ^ (J - 3) - 1) := by
    rw [← exponent]
    exact odd_mersenne_successor (TriplingProfile214LowFive.ordinary_of_hp hp) (J - 4) (by omega)
  exact parentPath.trans (helperPath.symm.trans (gate.trans (helperRight.trans
    (bridge.trans parentRight.symm))))

theorem helper_physical_and_smaller (z : Nat) :
    0 < helper z ∧ helper z % 144 = 10 ∧ helper z < parent z := by
  unfold helper parent
  omega

theorem affine_prices (z : Nat) :
    helper z = 10 + 144 * (29087 + 2097152 * z) ∧
      parent z = 10 + 144 * (55220 + 3981312 * z) := by
  unfold helper parent
  constructor <;> ring

#print axioms odd_mersenne_successor
#print axioms purchase_closes

end CollatzConjecture.TriplingProfile214MersennePurchase


namespace CollatzConjecture.TriplingProfile214MersennePurchase

def exponent (t : Nat) : Nat := 253 + 4374 * t
def target (t : Nat) : Nat := (32 * 2 ^ (exponent t) - 34) / 3
def gateParent (t : Nat) : Nat := (4096 * 2 ^ (exponent t) - 9110) / 729

theorem coordinate_formulas (J z : Nat)
    (power : 2 ^ J - 1 = 745471 + 53747712 * z) :
    parent z = (32 * 2 ^ J - 34) / 3 ∧
      helper z = (4096 * 2 ^ J - 9110) / 729 := by
  have hp : 0 < 2 ^ J := pow_pos (by decide) _
  have he : 2 ^ J = 745472 + 53747712 * z := by omega
  unfold parent helper
  rw [he]
  constructor <;> omega

theorem closes_of_coordinates {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : Nat) (coordinates : ∃ z, 2 ^ (exponent t) - 1 = 745471 + 53747712 * z)
    (gate : P (gateParent t) ↔ P (9 * gateParent t - 1)) :
    P (target t) ↔ P (9 * target t - 1) := by
  obtain ⟨z, power⟩ := coordinates
  obtain ⟨hB, hc⟩ := coordinate_formulas (exponent t) z power
  change parent z = target t at hB
  change helper z = gateParent t at hc
  rw [← hB]
  apply purchase_closes hp (exponent t) z (by unfold exponent; omega)
    (by unfold exponent; omega) power
  rw [hc]
  exact gate

theorem price_of_coordinates (t : Nat)
    (coordinates : ∃ z, 2 ^ (exponent t) - 1 = 745471 + 53747712 * z) :
    0 < gateParent t ∧ gateParent t % 144 = 10 ∧ gateParent t < target t := by
  obtain ⟨z, power⟩ := coordinates
  obtain ⟨hB, hc⟩ := coordinate_formulas (exponent t) z power
  have h := helper_physical_and_smaller z
  change parent z = target t at hB
  change helper z = gateParent t at hc
  rw [hB, hc] at h
  exact h

theorem from_original_below_of_coordinates {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat)
    (coordinates : ∃ z, 2 ^ (exponent t) - 1 = 745471 + 53747712 * z)
    (below : ∀ c : Nat, 0 < c → c % 9 = 1 → V c < V (target t) →
      (P c ↔ P (9 * c - 1)))
    (actualPrice : V (gateParent t) < V (target t)) :
    P (target t) ↔ P (9 * target t - 1) := by
  have h := price_of_coordinates t coordinates
  have admit : gateParent t % 9 = 1 := by omega
  exact closes_of_coordinates hp t coordinates
    (below (gateParent t) h.1 admit actualPrice)

#print axioms closes_of_coordinates
#print axioms from_original_below_of_coordinates

end CollatzConjecture.TriplingProfile214MersennePurchase


namespace CollatzConjecture.TriplingProfile214MersennePurchase

theorem progression_coordinates (t : Nat) :
    ∃ z, 2 ^ (exponent t) - 1 = 745471 + 53747712 * z := by
  obtain ⟨z, h, _⟩ := OneFamilyMersenneCuts.powers109 t
  exact ⟨z, h⟩

/-- One explicit comparison, not global agreement, closes this whole exponent
progression. The variable-clock ordinary bridge is proved in the core. -/
theorem gate_implies_target {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : Nat) (gate : P (gateParent t) ↔ P (9 * gateParent t - 1)) :
    P (target t) ↔ P (9 * target t - 1) :=
  closes_of_coordinates hp t (progression_coordinates t) gate

theorem helper_bounds (t : Nat) :
    0 < gateParent t ∧ gateParent t % 144 = 10 ∧ gateParent t < target t :=
  price_of_coordinates t (progression_coordinates t)

/-- Exact original-parent price. No membership in any sparse cheap set is
assumed from the helper's physical admission. -/
theorem from_original_below {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat)
    (below : TriplingAgreementBelowWith V P (target t))
    (actualPrice : V (gateParent t) < V (target t)) :
    P (target t) ↔ P (9 * target t - 1) :=
  from_original_below_of_coordinates hp t (progression_coordinates t) below actualPrice

theorem from_face_prices {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat)
    (below : TriplingAgreementBelowWith V P (target t))
    (parentPrice : V (target t) = target t) (helperPrice : V (gateParent t) = gateParent t) :
    P (target t) ↔ P (9 * target t - 1) := by
  apply from_original_below hp t below
  rw [parentPrice, helperPrice]
  exact (helper_bounds t).2.2

theorem canonical_gate_implies_target (t : Nat)
    (gate : ReachesOne (gateParent t) ↔ ReachesOne (9 * gateParent t - 1)) :
    ReachesOne (target t) ↔ ReachesOne (9 * target t - 1) :=
  gate_implies_target TriplingProfile214LowFive.reachesOne_invariant t gate

theorem canonical_from_original_below {V : Nat → Nat} (t : Nat)
    (below : TriplingAgreementBelowWith V ReachesOne (target t))
    (actualPrice : V (gateParent t) < V (target t)) :
    ReachesOne (target t) ↔ ReachesOne (9 * target t - 1) :=
  from_original_below TriplingProfile214LowFive.reachesOne_invariant t below actualPrice

#print axioms gate_implies_target
#print axioms from_original_below
#print axioms canonical_gate_implies_target
#print axioms canonical_from_original_below

end CollatzConjecture.TriplingProfile214MersennePurchase

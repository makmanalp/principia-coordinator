import Collatz.Community.Ledger.SuffixSafeBandGate

/-! A length-controlled return across the smaller cutoff. A replacement can
end anywhere at or below the cutoff vertex and reuse a safe suffix there. -/

namespace CollatzConjecture.SuffixSafeWallet.BandGate

private theorem safe_join_above {m x y z : Nat} (pref : Walk x y) (tail : Walk y z)
    (hp : pref.allBelow (cutoff m)) (ha : verticesAbove m pref)
    (hb : tail.allBelow (cutoff m)) (hs : tail.safe) :
    (join pref tail).safe := by
  induction pref with
  | nil _ => exact hs
  | @cons x w y d rest ih =>
    have cap : cutoff m ≤ cutoff x := Nat.mul_le_mul_left _ (Nat.le_of_lt ha.1)
    have restBelow := (allBelow_join rest tail _).mpr ⟨hp.2, hb⟩
    exact ⟨lt_of_lt_of_le hp.1 cap, Walk.allBelow_mono _ cap restBelow, ih tail hp.2 ha.2 hb hs⟩

private theorem safe_join_to_lower {m x y z : Nat} (q : Walk x y) (tail : Walk y z)
    (below : q.allBelow (cutoff m)) (last : y ≤ m)
    (above : ∃ (v : Nat) (pref : Walk x v) (d : Dart v y),
      q = join pref (.cons d (.nil y)) ∧ verticesAbove m pref)
    (safe : tail.safe) : (join q tail).safe := by
  obtain ⟨v, pref, d, rfl, h⟩ := above
  have tailBelow := tail.allBelow_mono (Nat.mul_le_mul_left _ last) (tail.allBelow_of_safe safe)
  have parts := (allBelow_join pref (.cons d (.nil y)) _).mp below
  have dBelow : d.col.price < cutoff m := parts.2.1
  have hend : ∀ {x y : Nat}, (p : Walk x y) → verticesAbove m p → m < y := by
    intro x y p
    induction p with
    | nil _ => exact id
    | cons _ _ ih => exact fun hp => ih hp.2
  have cap : cutoff m ≤ cutoff v := Nat.mul_le_mul_left _ (Nat.le_of_lt (hend pref h))
  have hs : (Walk.cons d tail).safe :=
    ⟨lt_of_lt_of_le dBelow cap, tail.allBelow_mono cap tailBelow, safe⟩
  rw [join_assoc]
  exact safe_join_above pref (.cons d tail) parts.1 h ⟨dBelow, tailBelow⟩ hs

/-- A first return at the smaller cutoff pays the doubling defect, with cost
equal to the replacement length plus the distance at its landing vertex. -/
theorem bound_of_first_return (R : Reachability) {m y : Nat}
    (positive : 0 < m) (q : Walk (2*m) y) (last : y ≤ m)
    (below : q.allBelow (cutoff m))
    (above : ∃ (v : Nat) (pref : Walk (2*m) v) (d : Dart v y),
      q = join pref (.cons d (.nil y)) ∧ verticesAbove m pref) :
    distance R m ≤ q.length + distance R y + 1 := by
  have ypos : 0 < y := by
    obtain ⟨_, _, d, _, _⟩ := above
    exact d.end_pos
  obtain ⟨tail, hs, hl⟩ := minimizing_walk R ypos
  have safe := safe_join_to_lower q tail below last above hs
  have h := distance_half_le R positive (join q tail) safe q tail rfl below last ypos
  rwa [join_length, hl] at h

/-- A detour can share the original suffix after the first return. The
length test uses only the discarded and replacement prefix lengths. -/
theorem bound_of_shared_suffix (R : Reachability) {m y C : Nat}
    (positive : 0 < m) (original detour : Walk (2*m) y) (tail : Walk y 1)
    (safe : (join original tail).safe) (last : y ≤ m)
    (below : detour.allBelow (cutoff m))
    (above : ∃ (v : Nat) (pref : Walk (2*m) v) (d : Dart v y),
      detour = join pref (.cons d (.nil y)) ∧ verticesAbove m pref)
    (cost : detour.length ≤ original.length + C) :
    distance R m ≤ (join original tail).length + (C+1) := by
  have hy : 0 < y := by
    obtain ⟨_, _, d, _, _⟩ := above
    exact d.end_pos
  have htail := distance_le R hy tail (safe_of_join original tail safe)
  have hreturn := bound_of_first_return R positive detour last below above
  rw [join_length]
  omega

/-- A first return cost budget combines the paid prefix length and the
minimum safe suffix length at its landing vertex. -/
def FirstReturnCost (R : Reachability) (m L : Nat) : Prop :=
  ∃ (y : Nat) (q : Walk (2*m) y), y ≤ m ∧ q.allBelow (cutoff m) ∧
    (∃ (w : Nat) (pref : Walk (2*m) w) (e : Dart w y),
      q = join pref (.cons e (.nil y)) ∧ verticesAbove m pref) ∧
    q.length + distance R y ≤ L

/-- The return is required only in the band cases identified by
`defect_band_gate`. The original smaller cutoff is used for every dart
of the replacement prefix. -/
def BandReturnBound (R : Reachability) (C : Nat) : Prop :=
  ∀ (m : Nat), 0 < m →
    ∀ (u v : Nat) (p₁ : Walk (2*m) u) (d : Dart u v) (p₂ : Walk v 1),
      (join p₁ (.cons d p₂)).safe →
      (join p₁ (.cons d p₂)).length = distance R (2*m) →
      (∃ (B : Nat) (pos : 0 < B) (sparse : TriplingMersenneSupport.S B),
        d.col = .gate B pos sparse) →
      cutoff m ≤ d.col.price → d.col.price < cutoff (2*m) →
      p₁.allBelow (cutoff m) → verticesAbove m p₁ →
      FirstReturnCost R m (distance R (2*m) + C)

/-- Finding such returns at all band gates bounds the uniform defect by
one more than the return budget allowance. -/
theorem defect_of_band_returns (R : Reachability) {C : Nat}
    (returns : BandReturnBound R C) :
    ∀ m, 0 < m → distance R m ≤ distance R (2*m) + (C+1) := by
  intro m positive
  by_contra! bad
  obtain ⟨p, safe, len⟩ := minimizing_walk R (n := 2*m) (by omega)
  have gap : distance R (2*m) + 1 < distance R m := by omega
  obtain ⟨u,v,p₁,d,p₂,eq,gate,lo,hi,below,above⟩ :=
    defect_band_gate R positive gap p safe len
  obtain ⟨y,q,le,qbelow,qabove,qcost⟩ :=
    returns m positive u v p₁ d p₂ (eq ▸ safe) (eq ▸ len) gate lo hi below above
  have := bound_of_first_return R positive q le qbelow qabove
  omega

/-- A bound on the defect gives a return budget using the first halving
and a shortest safe suffix from the smaller vertex. -/
theorem band_returns_of_defect (R : Reachability) {D : Nat}
    (bound : ∀ m, 0 < m → distance R m ≤ distance R (2*m) + D) :
    BandReturnBound R (D+1) := by
  intro m hm u v p₁ d p₂ hs hlen hgate hlo hhi hbelow habove
  let c := Column.ordinary (2*m) (by omega)
  have even : Even (2*m) := Nat.even_iff.mpr (by omega)
  have out : c.output = m := by
    change shortcutStep (2*m) = m
    rw [shortcutStep, ite_eq_left even]
    omega
  let q : Walk (2*m) c.output := .cons (.forward c) (.nil c.output)
  refine ⟨c.output, q, out.le, ⟨?_, trivial⟩, ⟨2*m, .nil _, .forward c, rfl, ?_⟩, ?_⟩
  · exact Nat.mul_pos (by decide : 0 < 196609) hm
  · change m < 2*m
    omega
  · change 1 + distance R c.output ≤ distance R (2*m) + (D+1)
    rw [out]
    have := bound m hm
    omega

/-- Existence of a uniform return allowance at band gates is exactly the
remaining even-column weight condition for the suffix-safe construction. -/
theorem even_columns_iff_band_returns (R : Reachability) :
    (∃ C : Nat, ∀ m, 0 < m →
      weight R (2*m) + weight R m ≤ C * weight R (2*m)) ↔
    ∃ C : Nat, BandReturnBound R C := by
  rw [even_columns_bounded_iff]
  exact ⟨fun ⟨D, h⟩ => ⟨D+1, band_returns_of_defect R h⟩,
    fun ⟨C, h⟩ => ⟨C+1, defect_of_band_returns R h⟩⟩

#print axioms bound_of_first_return
#print axioms bound_of_shared_suffix
#print axioms defect_of_band_returns
#print axioms band_returns_of_defect
#print axioms even_columns_iff_band_returns

end CollatzConjecture.SuffixSafeWallet.BandGate

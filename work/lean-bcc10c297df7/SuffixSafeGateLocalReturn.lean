import Collatz.Community.Ledger.SuffixSafeBandReturn

/-! # Gate-local returns imply `BandReturnBound` (lean-83073c9098d0)

`GateLocalReturns R C` asks, at every band configuration of `BandReturnBound`
(minimal safe walk `p₁ · (u → v) · p₂` from `2*m` through a sparse gate priced in
`[cutoff m, cutoff (2*m))`, with `p₁` priced below `cutoff m` and above `m`), only for a
safe walk `w` from the gate's entry vertex `u` to `1`, priced below `cutoff m`, of length
at most `distance R v + 1 + C`. This removes the access prefix `p₁` from the requirement:
`band_returns_of_gate_local` shows that it gives `BandReturnBound R C` with the same `C`.
-/

namespace CollatzConjecture.SuffixSafeWallet.BandGate

theorem verticesAbove_end {m : Nat} (p : Walk x y) (h : verticesAbove m p) : m < y := by
  induction p with
  | nil _ => exact h
  | cons _ _ ih => exact ih h.2

theorem verticesAbove_join {m : Nat} (p : Walk x y) (q : Walk y z)
    (hp : verticesAbove m p) (hq : verticesAbove m q) : verticesAbove m (join p q) := by
  induction p with
  | nil _ => exact hq
  | cons d tail ih => exact ⟨hp.1, ih q hp.2 hq⟩

/-- Gate-local return condition: at every band configuration, a safe walk from the
gate entry `u` to `1`, priced below `cutoff m`, at most `C` longer than the gate plus a
shortest suffix from its exit `v`. -/
def GateLocalReturns (R : Reachability) (C : Nat) : Prop :=
  ∀ (m : Nat), 0 < m →
    ∀ (u v : Nat) (p₁ : Walk (2*m) u) (d : Dart u v) (p₂ : Walk v 1),
      (join p₁ (.cons d p₂)).safe →
      (join p₁ (.cons d p₂)).length = distance R (2*m) →
      (∃ (B : Nat) (pos : 0 < B) (sparse : TriplingMersenneSupport.S B),
        d.col = .gate B pos sparse) →
      cutoff m ≤ d.col.price → d.col.price < cutoff (2*m) →
      p₁.allBelow (cutoff m) → verticesAbove m p₁ →
      ∃ w : Walk u 1, w.safe ∧ w.allBelow (cutoff m) ∧ w.length ≤ distance R v + 1 + C

/-- Gate-local returns give the band return budget with the same allowance. -/
theorem band_returns_of_gate_local (R : Reachability) {C : Nat}
    (glc : GateLocalReturns R C) : BandReturnBound R C := by
  intro m hm u v p₁ d p₂ hs hlen hgate hlo hhi hbelow habove
  obtain ⟨w, ws, wb, wl⟩ := glc m hm u v p₁ d p₂ hs hlen hgate hlo hhi hbelow habove
  have hu : m < u := verticesAbove_end p₁ habove
  obtain ⟨a, y, q1, e, q2, eq, qb, qa, stop⟩ := first_exit m w hu (by omega)
  subst eq
  have wparts := (allBelow_join q1 (.cons e q2) _).mp wb
  have eb : e.col.price < cutoff m := wparts.2.1
  have hy : y ≤ m := by
    rcases stop with h | h
    · omega
    · exact h
  have es : (Walk.cons e q2).safe := safe_of_join q1 _ ws
  have dy := distance_le R e.end_pos q2 es.2.2
  have ds : (Walk.cons d p₂).safe := safe_of_join p₁ _ hs
  have dv := distance_le R d.end_pos p₂ ds.2.2
  have L1 : (Walk.cons d p₂).length = p₂.length + 1 := rfl
  have L2 : (Walk.cons e q2).length = q2.length + 1 := rfl
  have L3 : (Walk.cons e (Walk.nil y)).length = 0 + 1 := rfl
  refine ⟨y, join (join p₁ q1) (.cons e (.nil y)), hy, ?_,
    ⟨a, join p₁ q1, e, rfl, verticesAbove_join p₁ q1 habove qa⟩, ?_⟩
  · exact (allBelow_join _ _ _).mpr ⟨(allBelow_join _ _ _).mpr ⟨hbelow, qb⟩, ⟨eb, trivial⟩⟩
  · rw [join_length, join_length, L3]
    rw [join_length, L2] at wl
    rw [join_length, L1] at hlen
    omega

/-- Hence gate-local returns give the uniform even-column weight bound. -/
theorem even_columns_of_gate_local (R : Reachability) {C : Nat}
    (glc : GateLocalReturns R C) :
    ∃ C' : Nat, ∀ m, 0 < m → weight R (2*m) + weight R m ≤ C' * weight R (2*m) :=
  (even_columns_iff_band_returns R).mpr ⟨C, band_returns_of_gate_local R glc⟩

#print axioms band_returns_of_gate_local
#print axioms even_columns_of_gate_local

end CollatzConjecture.SuffixSafeWallet.BandGate

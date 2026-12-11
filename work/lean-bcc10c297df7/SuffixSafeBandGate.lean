import Collatz.Community.Ledger.SuffixSafeWallet

/-! # The doubling defect of `SuffixSafeWallet.distance` sits at band gates

If a safe walk from `2*m` reaches some `y ≤ m` while every price before it is
below `cutoff m`, then prepending the backward ordinary column `m → 2*m` gives a
safe walk from `m`, so `distance R m ≤ p.length + 1`. Hence, when
`distance R m > distance R (2*m) + 1`, every minimal safe walk from `2*m` must
use a sparse gate whose price lies in the band `[cutoff m, cutoff (2*m))`
before any vertex `≤ m`.
-/

namespace CollatzConjecture.SuffixSafeWallet.BandGate

open CollatzConjecture.SuffixSafeWallet

/-- Concatenation of walks (`p1 ++ p2`). -/
def join : Walk x y → Walk y z → Walk x z
  | .nil _, q => q
  | .cons d tail, q => .cons d (join tail q)

/-- Every vertex of the walk, including both endpoints, is above `m`. -/
def verticesAbove (m : Nat) : Walk x y → Prop
  | .nil x => m < x
  | .cons (x := x) _ tail => m < x ∧ verticesAbove m tail

theorem join_length (p : Walk x y) (q : Walk y z) :
    (join p q).length = p.length + q.length := by
  induction p with
  | nil _ =>
    show q.length = 0 + q.length
    omega
  | cons d tail ih =>
    show (join tail q).length + 1 = (tail.length + 1) + q.length
    rw [ih]
    omega

theorem join_assoc (p : Walk w x) (q : Walk x y) (r : Walk y z) :
    join (join p q) r = join p (join q r) := by
  induction p with
  | nil _ => rfl
  | cons d tail ih =>
    show Walk.cons d (join (join tail q) r) = Walk.cons d (join tail (join q r))
    rw [ih]

theorem allBelow_join (p : Walk x y) (q : Walk y z) (L : Nat) :
    (join p q).allBelow L ↔ p.allBelow L ∧ q.allBelow L := by
  induction p with
  | nil _ =>
    show q.allBelow L ↔ True ∧ q.allBelow L
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons d tail ih =>
    show (d.col.price < L ∧ (join tail q).allBelow L) ↔
      (d.col.price < L ∧ tail.allBelow L) ∧ q.allBelow L
    rw [ih]
    exact and_assoc.symm

/-- A suffix of a safe walk is safe. -/
theorem safe_of_join (p : Walk x y) (q : Walk y z) (h : (join p q).safe) : q.safe := by
  revert h
  induction p with
  | nil _ => exact fun h => h
  | cons d tail ih => exact fun h => ih _ h.2.2

private theorem shortcut_double' (m : Nat) : shortcutStep (2*m) = m := by
  have even : Even (2*m) := Nat.even_iff.mpr (by omega)
  rw [shortcutStep, ite_eq_left even]
  omega

/-- Localised doubling bound: a safe walk from `2*m` that reaches `y ≤ m` through a
prefix priced below `cutoff m` bounds `distance R m` by its length plus one. -/
theorem distance_half_le (R : Reachability) {m y : Nat} (positive : 0 < m)
    (p : Walk (2*m) 1) (safe : p.safe) (p1 : Walk (2*m) y) (p2 : Walk y 1)
    (split : p = join p1 p2) (below : p1.allBelow (cutoff m)) (le : y ≤ m)
    (ypos : 0 < y) : distance R m ≤ p.length + 1 := by
  have _ := ypos
  subst split
  have h2 : 0 < 2*m := by omega
  have out : (Column.ordinary (2*m) h2).output = m := shortcut_double' m
  have s2 : p2.safe := safe_of_join p1 p2 safe
  have b2 : p2.allBelow (cutoff m) :=
    p2.allBelow_mono (Nat.mul_le_mul_left _ le) (p2.allBelow_of_safe s2)
  have bm : (join p1 p2).allBelow (cutoff m) := (allBelow_join p1 p2 _).mpr ⟨below, b2⟩
  have bo : (join p1 p2).allBelow (cutoff (Column.ordinary (2*m) h2).output) := by
    rw [out]
    exact bm
  have hs : (Walk.cons (Dart.backward (Column.ordinary (2*m) h2)) (join p1 p2)).safe :=
    ⟨(Column.ordinary (2*m) h2).price_lt_output_cutoff, bo, safe⟩
  have bound := distance_le R (Column.ordinary (2*m) h2).output_pos _ hs
  change distance R (Column.ordinary (2*m) h2).output ≤ (join p1 p2).length + 1 at bound
  have eq : distance R (Column.ordinary (2*m) h2).output = distance R m := congrArg _ out
  omega

/-- Scan a walk from above `m` to at most `m` up to its first dart that either is
priced at least `cutoff m` or lands at or below `m`. -/
theorem first_exit (m : Nat) (q : Walk x z) (above : m < x) (low : z ≤ m) :
    ∃ (u v : Nat) (q1 : Walk x u) (d : Dart u v) (q2 : Walk v z),
      q = join q1 (.cons d q2) ∧ q1.allBelow (cutoff m) ∧ verticesAbove m q1 ∧
      (cutoff m ≤ d.col.price ∨ v ≤ m) := by
  revert above low
  induction q with
  | nil x => intro above low; omega
  | @cons x y z d tail ih =>
    intro above low
    by_cases stop : cutoff m ≤ d.col.price ∨ y ≤ m
    · exact ⟨x, y, .nil x, d, tail, rfl, trivial, above, stop⟩
    · have h1 : d.col.price < cutoff m := by omega
      have h2 : m < y := by omega
      obtain ⟨u, v, q1, d', q2, e, b, va, hp⟩ := ih h2 low
      subst e
      exact ⟨u, v, .cons d q1, d', q2, rfl, ⟨h1, b⟩, ⟨above, va⟩, hp⟩

/-- Corollary: a doubling defect above one forces every minimal safe walk from `2*m`
through a sparse gate priced in `[cutoff m, cutoff (2*m))`, with every earlier vertex
above `m` and every earlier price below `cutoff m`. -/
theorem defect_band_gate (R : Reachability) {m : Nat} (positive : 0 < m)
    (defect : distance R (2*m) + 1 < distance R m)
    (p : Walk (2*m) 1) (safe : p.safe) (minimal : p.length = distance R (2*m)) :
    ∃ (u v : Nat) (p1 : Walk (2*m) u) (d : Dart u v) (p2 : Walk v 1),
      p = join p1 (.cons d p2) ∧
      (∃ (B : Nat) (pos : 0 < B) (sparse : TriplingMersenneSupport.S B),
        d.col = .gate B pos sparse) ∧
      cutoff m ≤ d.col.price ∧ d.col.price < cutoff (2*m) ∧
      p1.allBelow (cutoff m) ∧ verticesAbove m p1 := by
  obtain ⟨u, v, q1, d, q2, e, b, va, hp⟩ := first_exit m p (by omega) (by omega)
  have hc : cutoff m ≤ d.col.price := by
    by_contra hlt
    have hlt' : d.col.price < cutoff m := by omega
    rcases hp with hc | hv
    · omega
    · have split : p = join (join q1 (.cons d (.nil v))) q2 := by
        rw [join_assoc]
        exact e
      have below : (join q1 (.cons d (.nil v))).allBelow (cutoff m) :=
        (allBelow_join _ _ _).mpr ⟨b, ⟨hlt', trivial⟩⟩
      have bound := distance_half_le R positive p safe _ q2 split below hv d.end_pos
      omega
  have up : d.col.price < cutoff (2*m) := by
    have all := p.allBelow_of_safe safe
    rw [e] at all
    exact ((allBelow_join _ _ _).mp all).2.1
  have gate : ∃ (B : Nat) (pos : 0 < B) (sparse : TriplingMersenneSupport.S B),
      d.col = .gate B pos sparse := by
    cases hcol : d.col with
    | ordinary n h =>
      rw [hcol] at hc
      change 196609 * m ≤ 0 at hc
      omega
    | gate B pB sB => exact ⟨B, pB, sB, rfl⟩
  exact ⟨u, v, q1, d, q2, e, gate, hc, up, b, va⟩

end CollatzConjecture.SuffixSafeWallet.BandGate

import Collatz.Community.Ledger.TwoHelperCatalog

/-! Side-entrant Interior Floor donor on the cell-28 progression `t v := 4806023 + 16777216 * v`
(period `2^24`, 32 times coarser than `Cell28UnitPivot`'s `2^29` class; source: `n-ed6d84609a`).

For every `v : ℕ`, with `b v := TwoHelperCatalog.B 4 (t v)` and
`h v := 43822515210985181252307250 + 152978834596752938093248512 * v`:
- `contacts`: `T^[57](b v) = T^[10](h v)` and `T^[57](9 * b v - 1) = T^[10](9 * h v - 1)`,
  meeting at `10399288277606835004209632 + 36302594538096644488925184 * v` and
  `31197864832820505012628892 + 108907783614289933466775552 * v` respectively.
- `geometry`: `0 < h v`, `h v % 9 = 1`, `55 * h v < b v`, `h v % 339738624 = 831932722 % 339738624`
  (Interior gate `b41472_18610[0]`), `h v % 2304 = 2098`, and `h v % 9437184 ≠ 6010930` (nonspecial).
- `buy`: for any shortcut-invariant `P` and rank `W` with `W (h v) < W (b v)`, the old-below
  hypothesis `TriplingAgreementBelowWith W P (b v)` discharges `P (b v) ↔ P (9 * b v - 1)`. -/

namespace CollatzConjecture.Cell28SideEntrant

open Function
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

def t (v : ℕ) := 4806023 + 16777216 * v
def b (v : ℕ) := TwoHelperCatalog.B 4 (t v)
def h (v : ℕ) := 43822515210985181252307250 + 152978834596752938093248512 * v

theorem contacts (v : ℕ) :
    shortcutStep^[57] (b v) = shortcutStep^[10] (h v) ∧
      shortcutStep^[57] (9 * b v - 1) = shortcutStep^[10] (9 * h v - 1) := by
  let B0 := 19051242651603663922 + 504857282956046106624 * 4806023
  let BS := 504857282956046106624 * 16777216
  let H0 := 43822515210985181252307250
  let HS := 152978834596752938093248512
  let M0 := 10399288277606835004209632
  let MS := 36302594538096644488925184
  let U0 := 31197864832820505012628892
  let US := 108907783614289933466775552
  have bv : b v = B0 + BS * v := by
    change 19051242651603663922 + 504857282956046106624 * t v = B0 + BS * v
    unfold B0 BS t; omega
  have hv : h v = H0 + HS * v := rfl
  have lb : pair 57 0 B0 M0 BS MS := by decide +kernel
  have lh : pair 10 0 H0 M0 HS MS := by decide +kernel
  have ub : pair 57 0 (9 * B0 - 1) U0 (9 * BS) US := by decide +kernel
  have uh : pair 10 0 (9 * H0 - 1) U0 (9 * HS) US := by decide +kernel
  constructor
  · rw [bv, hv]
    exact (lift lb v).trans (lift lh v).symm
  · have form (a s : ℕ) (ha : 0 < a) : 9 * (a + s * v) - 1 = (9 * a - 1) + (9 * s) * v := by
      rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    rw [bv, hv, form _ _ (by decide), form _ _ (by decide)]
    exact (lift ub v).trans (lift uh v).symm

theorem equivalence {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    (P (b v) ↔ P (9 * b v - 1)) ↔ (P (h v) ↔ P (9 * h v - 1)) := by
  obtain ⟨lo, hi⟩ := contacts v
  have ab := OriginalGate54Contacts.labels inv 57 (b v)
  have ah := OriginalGate54Contacts.labels inv 10 (h v)
  have cb := OriginalGate54Contacts.labels inv 57 (9 * b v - 1)
  have ch := OriginalGate54Contacts.labels inv 10 (9 * h v - 1)
  rw [lo] at ab
  rw [hi] at cb
  have e1 : P (b v) ↔ P (h v) := ab.trans ah.symm
  have e2 : P (9 * b v - 1) ↔ P (9 * h v - 1) := cb.trans ch.symm
  exact ⟨fun g => e1.symm.trans (g.trans e2), fun g => e1.trans (g.trans e2.symm)⟩

theorem geometry (v : ℕ) :
    0 < h v ∧ h v % 9 = 1 ∧ 55 * h v < b v ∧
      h v % 339738624 = 831932722 % 339738624 ∧
      h v % 2304 = 2098 ∧ h v % 9437184 ≠ 6010930 := by
  refine ⟨by unfold h; omega, ?_, ?_, ?_, ?_, ?_⟩
  · unfold h
    rw [show 152978834596752938093248512 * v = 9 * (16997648288528104232583168 * v) by ring,
      Nat.add_mul_mod_self_left]
  · change 55 * h v < 19051242651603663922 + 504857282956046106624 * t v
    unfold h t; omega
  · unfold h
    rw [show 152978834596752938093248512 * v = 339738624 * (450283905890997363 * v) by ring,
      Nat.add_mul_mod_self_left]
  · unfold h
    rw [show 152978834596752938093248512 * v = 2304 * (66397063627062907158528 * v) by ring,
      Nat.add_mul_mod_self_left]
  · unfold h
    rw [show 152978834596752938093248512 * v = 9437184 * (16210220612075905068 * v) by ring,
      Nat.add_mul_mod_self_left]
    decide

theorem buy {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (cheap : W (h v) < W (b v)) (below : TriplingAgreementBelowWith W P (b v)) :
    P (b v) ↔ P (9 * b v - 1) :=
  (equivalence inv v).mpr (below _ (geometry v).1 (geometry v).2.1 cheap)

#print axioms contacts
#print axioms equivalence
#print axioms geometry
#print axioms buy

end CollatzConjecture.Cell28SideEntrant

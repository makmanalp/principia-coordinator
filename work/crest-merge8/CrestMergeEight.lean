import Collatz.Community.Ledger.CrestLadderFamily

/-! # Eight-letter crest merge: `3^j q ≡ 185 (mod 256)`

Crest state: arms `(a, 3a+2)` with `a+1 = 2^j q`. After the odd run (`odd_run`) the arms are
`u-1`, `3u-1` with `u = 3^j q`. For `u = 185 + 256 n` the two arms are `184 + 256 n` and
`554 + 768 n`, and eight more shortcut steps send both to `20 + 27 n` (shift lemma `terras`:
`T^8 184 = T^8 554 = 20`, with 3 resp. 2 odd letters). So
`T^(j+8) (2^j q - 1) = T^(j+8) (3(2^j q - 1) + 2)`.

This is the next absorbed class of the pair chain at state `(1,2)` after the two-letter merge
`CrestMeet.crest_merge` (`3^j q ≡ 3 mod 4`). The row corollary `row_meet8` is the analogue of
`CrestLadderFamily.row_meet` with clock `t+j+8`.

Credits: DreamingOfClouds (`CrestMeet`, `CrestLadderFamily`: `terras`, `oc`, `rowOK`, `arm`,
`row_meet`), `AdjacentMergeRow18717` (`odd_run`), Dingus129 (statement, n-5d10c21d4f),
Petojević–Tamura Lemma 11.1.

Connection to Collatz: a partial result, not a proof of the conjecture. It enlarges the set of
crest-ladder rows whose arms `B`, `9B-1` provably meet (purchase-free meetings), which feeds the
step on the sparse set `S` along the one-family route.
-/

namespace CollatzConjecture.CrestMergeEight
open Function
open CollatzConjecture.AdjacentMergeRow18717 (odd_run)
open CollatzConjecture.CrestLadderFamily (terras oc rowOK arm)

/-- The eight-letter tail: `T^8 (u-1) = T^8 (3u-1)` when `u ≡ 185 (mod 256)`. -/
theorem tail8 (u : ℕ) (hu : u % 256 = 185) :
    shortcutStep^[8] (u - 1) = shortcutStep^[8] (3*u - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, u = 185 + 256*n := ⟨u / 256, by omega⟩
  have e1 : 185 + 256*n - 1 = 184 + 2^8*n := by omega
  have e2 : 3*(185 + 256*n) - 1 = 554 + 2^8*(3*n) := by omega
  have a1 : shortcutStep^[8] 184 = 20 := by decide +kernel
  have a2 : shortcutStep^[8] 554 = 20 := by decide +kernel
  have c1 : oc 8 184 = 3 := by decide +kernel
  have c2 : oc 8 554 = 2 := by decide +kernel
  rw [e1, e2, terras, terras, a1, a2, c1, c2]
  ring

/-- **Eight-letter crest merge.** `T^(j+8) (2^j q - 1) = T^(j+8) (3(2^j q - 1)+2)` when
`3^j q ≡ 185 (mod 256)`. -/
theorem crest_merge8 (j q : ℕ) (hq : (3^j * q) % 256 = 185) :
    shortcutStep^[j+8] (2^j*q - 1) = shortcutStep^[j+8] (3*(2^j*q - 1) + 2) := by
  have hq1 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; exact absurd hq (by decide)
    · exact h
  have hpos : 0 < 2^j*q := Nat.mul_pos (pow_pos (by norm_num) _) hq1
  have h3 : 3*(2^j*q - 1) + 2 = 2^j*(3*q) - 1 := by
    rw [show 2^j*(3*q) = 3*(2^j*q) by ring]; omega
  rw [h3, show j+8 = 8+j by omega, iterate_add_apply shortcutStep 8 j,
    iterate_add_apply shortcutStep 8 j, odd_run j q hq1, odd_run j (3*q) (by omega),
    show 3^j*(3*q) = 3*(3^j*q) by ring]
  exact tail8 _ hq

/-- Crest merge8 in the arm variable: `a+1 = 2^j q`, `3^j q ≡ 185 (mod 256)`. -/
theorem crest_merge8' {a j q : ℕ} (ha : a + 1 = 2^j*q) (hq : (3^j * q) % 256 = 185) :
    shortcutStep^[j+8] a = shortcutStep^[j+8] (3*a+2) := by
  have e : a = 2^j*q - 1 := by omega
  subst e
  exact crest_merge8 j q hq

/-- **Row corollary** (shape of `CrestLadderFamily.row_meet`): on a row `(t, B0, o)` with
`rowOK`, if the crest arm satisfies `a+1 = 2^j q` and `3^j q ≡ 185 (mod 256)`, both arms meet
at clock `t+j+8`. -/
theorem row_meet8 {t B0 : ℕ} {o : Bool} (h : rowOK t B0 o = true) (hB0 : 0 < B0)
    {m j q : ℕ} (ha : arm t B0 o m + 1 = 2^j*q) (hq : (3^j * q) % 256 = 185) :
    shortcutStep^[t+j+8] (B0 + 9*2^t*m) = shortcutStep^[t+j+8] (9*(B0 + 9*2^t*m) - 1) := by
  have e1 : B0 + 9*2^t*m = B0 + 2^t*(9*m) := by ring
  have e0 : 9*(B0 + 9*2^t*m) = 9*B0 + 2^t*(81*m) := by ring
  have e2 : 9*(B0 + 9*2^t*m) - 1 = (9*B0-1) + 2^t*(81*m) := by
    rw [e0]; exact Nat.sub_add_comm (by omega)
  have M := crest_merge8' ha hq
  rw [show t+j+8 = (j+8)+t by omega, iterate_add_apply shortcutStep (j+8) t,
    iterate_add_apply shortcutStep (j+8) t, e2, e1,
    terras, terras]
  cases o with
  | true =>
    simp only [rowOK, arm, Bool.and_eq_true, beq_iff_eq] at h M
    obtain ⟨hx, hc⟩ := h
    have : shortcutStep^[t] B0 + 3^(oc t B0) * (9*m) =
        3*(shortcutStep^[t] (9*B0-1) + 3^(oc t (9*B0-1)) * (81*m)) + 2 := by
      rw [hx, hc, pow_add]; ring
    rw [this]; exact M.symm
  | false =>
    simp only [rowOK, arm, Bool.and_eq_true, beq_iff_eq] at h M
    obtain ⟨hy, hc⟩ := h
    have : shortcutStep^[t] (9*B0-1) + 3^(oc t (9*B0-1)) * (81*m) =
        3*(shortcutStep^[t] B0 + 3^(oc t B0) * (9*m)) + 2 := by
      rw [hy, ← hc, pow_add]; ring
    rw [this]; exact M

#print axioms crest_merge8
#print axioms row_meet8

end CollatzConjecture.CrestMergeEight

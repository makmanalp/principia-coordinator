import Collatz.Community.Ledger.ThreeDeepShiftRank

/-! # Dropping all four remaining height thresholds into single digits at one common rank

At the unchanged rank `W := ThreeDeepShiftRank.W`, this module closes:
* **Row 224 from height `8`**: `2^8 ∣ 56 + 72 * k` (5 more whole heights `8..12`, leaving only
  heights `3..7` open on row 224);
* **Row 314 companion from height `8`**: `2^8 ∣ 56 + 216 * h` (7 more whole heights `8..14`,
  leaving only companion heights `3..7` open on row 314);
* Combined with `ThreeDeepShiftRank.q303_from7` (row 303 `≥ 7`, leaving only heights `4, 5, 6`)
  and `ThreeDeepShiftRank.q314_from6` (row 314 own `≥ 6`, leaving only own heights `1..5`),
  `residue_agreement_iff_remaining` removes **22 additional whole height families** relative to
  `ThreeAllRowsDropRank` (92 total relative to `ThreeHeightFourNineRank`), all at one common rank.
-/

namespace CollatzConjecture.ThreeDeepDropRank

open TriplingNineStackedThree ThreeGradeLadder ThreeSourceNormalForms
open ThreeHeightFourNineRank (Nine)
open ThreeDeepShiftRank

private theorem run20 : shortcutStep^[6] 20 = 1 ∧ oddc 6 20 = 1 := by decide +kernel
private theorem run179_t : shortcutStep^[10] 179 = 44 ∧ oddc 10 179 = 5 := by decide +kernel
private theorem run65_t : shortcutStep^[10] 65 = 17 ∧ oddc 10 65 = 5 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem q224_from8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (k j n : ℕ) (hj : 8 ≤ j) (heq : 56 + 72 * k = 2^j * n)
    (below : TriplingAgreementBelowWith W P (244 + 288 * k)) :
    P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1) := by
  let B := 244 + 288 * k
  have hB : 0 < B := by dsimp [B]; omega
  have h8 : 2^8 ∣ 56 + 72 * k :=
    (Nat.pow_dvd_pow 2 hj).trans (heq ▸ dvd_mul_right _ _)
  have hnc : ¬ Cheap B := by
    rintro (⟨_, lo⟩ | ⟨bad, _, _, _⟩ | ⟨bad, _, _, _⟩)
    · apply lo; simpa only [show B / 288 = k by dsimp [B]; omega] using h8
    · dsimp [B] at bad; omega
    · dsimp [B] at bad; omega
  have hfl : 81 * K * B ≤ W B := w_caller_floor B (Or.inl (by dsimp [B]; omega)) hnc
  have hBn : 2^j * n ≤ 8 * B := by rw [← heq]; dsimp [B]; omega
  have hm : (2^j * n) % 9 = 2 := by rw [← heq]; omega
  have hlo : P (244 + 288 * k) ↔ P (1 + 2^(j - 2) * n) := by
    have e1 : 244 + 288 * k = 20 + 2^(6 + (j - 4)) * 3^0 * n := by
      have hp1 : 2^(6 + (j - 4)) * 3^0 * n = 4 * (2^j * n) := by
        rw [show 6 + (j - 4) = 2 + j by omega, pow_add]; ring
      rw [hp1, ← heq]; ring
    rw [e1, centre_one hp run20.1 run20.2, show j - 4 + 2 * (0 + 1) = j - 2 by omega]
  have hup : P (9 * (244 + 288 * k) - 1) ↔ P (44 + 2^(j - 8) * 3^7 * n) := by
    have e1 : 9 * (244 + 288 * k) - 1 = 179 + 2^10 * (2^(j - 8) * 3^2 * n) := by
      have hp1 : 2^10 * 2^(j - 8) = 4 * 2^j := by
        rw [← pow_add, show 10 + (j - 8) = 2 + j by omega, pow_add]; ring
      have hmul : 2^10 * (2^(j - 8) * 3^2 * n) = 36 * (2^j * n) := by
        calc 2^10 * (2^(j - 8) * 3^2 * n)
            = (2^10 * 2^(j - 8)) * (3^2 * n) := by ring
          _ = (4 * 2^j) * (9 * n) := by rw [hp1]; ring
          _ = 36 * (2^j * n) := by ring
      rw [hmul, ← heq]; omega
    have e2 : 44 + 3^5 * (2^(j - 8) * 3^2 * n) = 44 + 2^(j - 8) * 3^7 * n := by ring
    rw [e1, affine_run hp 10, run179_t.1, run179_t.2, e2]
  have hchain : P (1 + 2^(j - 2) * n) ↔ P (44 + 2^(j - 8) * 3^7 * n) := by
    have h0 : P (1 + 2^(j - 2) * n) ↔ P (1 + 2^(j - 6) * 3^2 * n) := by
      have t := grade_transport hp 2 (j - 6) n
      rw [show j - 6 + 2 * 2 = j - 2 by omega] at t; exact t.symm
    have h1 : P (1 + 2^(j - 6) * 3^2 * n) ↔ P (1538 + 2^(j - 8) * 3^10 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 852 7 0 7 13 2 1 15 8 1538 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 7) - 13 = j - 6 by omega, show (j + 7) - 15 = j - 8 by omega] at t
      exact t
    have h2 : P (1538 + 2^(j - 8) * 3^10 * n) ↔ P (13850 + 2^(j - 8) * 3^12 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 81931 12 1 6 10 20 11 13850 20 7 1538 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 12) - 20 = j - 8 by omega] at t
      exact t.symm
    have h3 : P (13850 + 2^(j - 8) * 3^12 * n) ↔ P (373922 + 2^(j - 8) * 3^15 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 138331 8 4 5 10 16 11 373922 16 6 13850 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 8) - 16 = j - 8 by omega] at t
      exact t.symm
    have h4 : P (373922 + 2^(j - 8) * 3^15 * n) ↔ P (373916 + 2^(j - 8) * 3^15 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 874386 17 0 6 6 6 25 15 373922 25 13 373916 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 17) - 25 = j - 8 by omega] at t
      exact t
    have h5 : P (373916 + 2^(j - 8) * 3^15 * n) ↔ P (514 + 2^(j - 8) * 3^9 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 327892 14 1 7 22 8 514 22 12 373916 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 14) - 22 = j - 8 by omega] at t
      exact t.symm
    have h6 : P (514 + 2^(j - 8) * 3^9 * n) ↔ P (124780 + 2^(j - 8) * 3^14 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 10258 9 1 6 6 6 17 8 514 17 11 124780 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 9) - 17 = j - 8 by omega] at t
      exact t
    have h7 : P (124780 + 2^(j - 8) * 3^14 * n) ↔ P (1541 + 2^(j - 8) * 3^10 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 207730 7 5 9 7 7 15 5 1541 15 7 124780 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 7) - 15 = j - 8 by omega] at t
      exact t.symm
    have h8 : P (1541 + 2^(j - 8) * 3^10 * n) ↔ P (374311 + 2^(j - 8) * 3^15 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 553906 10 4 7 9 10 18 6 1541 18 9 374311 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 10) - 18 = j - 8 by omega] at t
      exact t
    have h9 : P (374311 + 2^(j - 8) * 3^15 * n) ↔ P (41590 + 2^(j - 8) * 3^13 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 138475 8 4 7 10 16 11 374311 16 7 41590 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 8) - 16 = j - 8 by omega] at t
      exact t
    have h10 : P (41590 + 2^(j - 8) * 3^13 * n) ↔ P (172 + 2^(j - 8) * 3^8 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 30772 9 2 6 17 6 172 17 9 41590 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 9) - 17 = j - 8 by omega] at t
      exact t.symm
    have h11 : P (172 + 2^(j - 8) * 3^8 * n) ↔ P (41735 + 2^(j - 8) * 3^13 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 658708 15 1 9 23 7 172 23 10 41735 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 15) - 23 = j - 8 by omega] at t
      exact t
    have h12 : P (41735 + 2^(j - 8) * 3^13 * n) ↔ P (20 + 2^(j - 8) * 3^6 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 439124 16 0 7 24 6 20 24 11 41735 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 24 = j - 8 by omega] at t
      exact t.symm
    have h13 : P (20 + 2^(j - 8) * 3^6 * n) ↔ P (13121 + 2^(j - 8) * 3^12 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 404 6 0 8 14 6 20 14 10 13121 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 6) - 14 = j - 8 by omega] at t
      exact t
    have h14 : P (13121 + 2^(j - 8) * 3^12 * n) ↔ P (485 + 2^(j - 8) * 3^9 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 10900 6 3 8 14 9 13121 14 4 485 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 6) - 14 = j - 8 by omega] at t
      exact t
    have h15 : P (485 + 2^(j - 8) * 3^9 * n) ↔ P (1451 + 2^(j - 8) * 3^10 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 48916 5 5 9 13 4 485 13 3 1451 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 5) - 13 = j - 8 by omega] at t
      exact t
    have h16 : P (1451 + 2^(j - 8) * 3^10 * n) ↔ P (1450 + 2^(j - 8) * 3^10 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 102971 14 0 5 10 22 10 1451 22 8 1450 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 14) - 22 = j - 8 by omega] at t
      exact t
    have h17 : P (1450 + 2^(j - 8) * 3^10 * n) ↔ P (1457 + 2^(j - 8) * 3^10 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 25739 12 0 6 10 20 10 1450 20 8 1457 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 12) - 20 = j - 8 by omega] at t
      exact t
    have h18 : P (1457 + 2^(j - 8) * 3^10 * n) ↔ P (117973 + 2^(j - 8) * 3^14 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 1241419 16 1 6 10 24 9 1457 24 11 117973 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 24 = j - 8 by omega] at t
      exact t
    have h19 : P (117973 + 2^(j - 8) * 3^14 * n) ↔ P (2 + 2^(j - 8) * 3^4 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 1241428 16 1 7 24 3 2 24 11 117973 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 24 = j - 8 by omega] at t
      exact t.symm
    have h20 : P (2 + 2^(j - 8) * 3^4 * n) ↔ P (433 + 2^(j - 8) * 3^9 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 180 5 0 6 13 4 2 13 7 433 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 5) - 13 = j - 8 by omega] at t
      exact t
    have h21 : P (433 + 2^(j - 8) * 3^9 * n) ↔ P (3895 + 2^(j - 8) * 3^11 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 553291 15 1 6 10 23 10 3895 23 6 433 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 15) - 23 = j - 8 by omega] at t
      exact t.symm
    have h22 : P (3895 + 2^(j - 8) * 3^11 * n) ↔ P (35054 + 2^(j - 8) * 3^13 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 737739 17 0 6 10 25 13 35054 25 9 3895 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 17) - 25 = j - 8 by omega] at t
      exact t.symm
    have h23 : P (35054 + 2^(j - 8) * 3^13 * n) ↔ P (17 + 2^(j - 8) * 3^6 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 553300 15 1 7 23 5 17 23 10 35054 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 15) - 23 = j - 8 by omega] at t
      exact t.symm
    have h24 : P (17 + 2^(j - 8) * 3^6 * n) ↔ P (47 + 2^(j - 8) * 3^7 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 22292 12 0 9 20 6 17 20 5 47 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 12) - 20 = j - 8 by omega] at t
      exact t
    have h25 : P (47 + 2^(j - 8) * 3^7 * n) ↔ P (33446 + 2^(j - 8) * 3^13 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 49492 10 2 7 18 5 47 18 9 33446 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 10) - 18 = j - 8 by omega] at t
      exact t
    have h26 : P (33446 + 2^(j - 8) * 3^13 * n) ↔ P (3716 + 2^(j - 8) * 3^11 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 21995 12 0 7 10 20 13 33446 20 9 3716 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 12) - 20 = j - 8 by omega] at t
      exact t
    have h27 : P (3716 + 2^(j - 8) * 3^11 * n) ↔ P (100306 + 2^(j - 8) * 3^14 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 166987 7 5 6 10 15 6 3716 15 7 100306 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 7) - 15 = j - 8 by omega] at t
      exact t
    have h28 : P (100306 + 2^(j - 8) * 3^14 * n) ↔ P (1241 + 2^(j - 8) * 3^10 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 37108 8 3 6 16 7 1241 16 9 100306 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 8) - 16 = j - 8 by omega] at t
      exact t.symm
    have h29 : P (1241 + 2^(j - 8) * 3^10 * n) ↔ P (33473 + 2^(j - 8) * 3^13 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 792523 14 2 6 10 22 8 1241 22 9 33473 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 14) - 22 = j - 8 by omega] at t
      exact t
    have h30 : P (33473 + 2^(j - 8) * 3^13 * n) ↔ P (46 + 2^(j - 8) * 3^7 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 1056532 16 1 9 24 6 46 24 10 33473 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 24 = j - 8 by omega] at t
      exact t.symm
    have h31 : P (46 + 2^(j - 8) * 3^7 * n) ↔ P (100054 + 2^(j - 8) * 3^14 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 263218 14 1 7 8 8 22 6 46 22 11 100054 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 14) - 22 = j - 8 by omega] at t
      exact t
    have h32 : P (100054 + 2^(j - 8) * 3^14 * n) ↔ P (11117 + 2^(j - 8) * 3^12 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 444178 10 4 6 6 6 18 10 100054 18 6 11117 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 10) - 18 = j - 8 by omega] at t
      exact t
    have h33 : P (11117 + 2^(j - 8) * 3^12 * n) ↔ P (100010 + 2^(j - 8) * 3^14 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 49330 10 2 7 10 9 18 10 11117 18 10 100010 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 10) - 18 = j - 8 by omega] at t
      exact t
    have h34 : P (100010 + 2^(j - 8) * 3^14 * n) ↔ P (1235 + 2^(j - 8) * 3^10 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 701586 17 0 6 6 6 25 10 1235 25 12 100010 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 17) - 25 = j - 8 by omega] at t
      exact t.symm
    have h35 : P (1235 + 2^(j - 8) * 3^10 * n) ↔ P (137 + 2^(j - 8) * 3^8 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 87572 14 0 10 22 10 1235 22 6 137 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 14) - 22 = j - 8 by omega] at t
      exact t
    have h36 : P (137 + 2^(j - 8) * 3^8 * n) ↔ P (10910 + 2^(j - 8) * 3^12 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 1377620 18 0 7 26 8 137 26 10 10910 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 18) - 26 = j - 8 by omega] at t
      exact t
    have h37 : P (10910 + 2^(j - 8) * 3^12 * n) ↔ P (98182 + 2^(j - 8) * 3^14 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 96859 11 2 5 10 19 10 10910 19 10 98182 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 11) - 19 = j - 8 by omega] at t
      exact t
    have h38 : P (98182 + 2^(j - 8) * 3^14 * n) ↔ P (3644 + 2^(j - 8) * 3^11 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 1162324 13 3 7 21 8 3644 21 9 98182 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 13) - 21 = j - 8 by omega] at t
      exact t.symm
    have h39 : P (3644 + 2^(j - 8) * 3^11 * n) ↔ P (32555 + 2^(j - 8) * 3^13 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 2676 9 0 6 17 11 3644 17 11 32555 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 9) - 17 = j - 8 by omega] at t
      exact t
    have h40 : P (32555 + 2^(j - 8) * 3^13 * n) ↔ P (32557 + 2^(j - 8) * 3^13 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 1027732 16 1 8 24 12 32557 24 10 32555 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 24 = j - 8 by omega] at t
      exact t.symm
    have h41 : P (32557 + 2^(j - 8) * 3^13 * n) ↔ P (134 + 2^(j - 8) * 3^8 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 144532 10 3 8 18 5 134 18 8 32557 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 10) - 18 = j - 8 by omega] at t
      exact t.symm
    have h42 : P (134 + 2^(j - 8) * 3^8 * n) ↔ P (44 + 2^(j - 8) * 3^7 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 10548 11 0 6 19 8 134 19 5 44 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 11) - 19 = j - 8 by omega] at t
      exact t
    exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24.trans (h25.trans (h26.trans (h27.trans (h28.trans (h29.trans (h30.trans (h31.trans (h32.trans (h33.trans (h34.trans (h35.trans (h36.trans (h37.trans (h38.trans (h39.trans (h40.trans (h41.trans (h42))))))))))))))))))))))))))))))))))))))))))
  exact (hlo.trans hchain).trans hup.symm

set_option maxHeartbeats 4000000 in
theorem companion_from8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (h j n : ℕ) (hj : 8 ≤ j) (heq : 56 + 216 * h = 2^j * n)
    (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  let B := 82 + 288 * h
  have hB : 0 < B := by dsimp [B]; omega
  have h8 : 2^8 ∣ 56 + 216 * h :=
    (Nat.pow_dvd_pow 2 hj).trans (heq ▸ dvd_mul_right _ _)
  have hnc : ¬ Cheap B := by
    rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, _, lo, _⟩)
    · dsimp [B] at bad; omega
    · dsimp [B] at bad; omega
    · apply lo; simpa only [show B / 288 = h by dsimp [B]; omega] using h8
  have hfl : 81 * K * B ≤ W B := w_caller_floor B (Or.inr (Or.inr (by dsimp [B]; omega))) hnc
  have hBn : 2^j * n ≤ 8 * B := by rw [← heq]; dsimp [B]; omega
  have hm : (2^j * n) % 9 = 2 := by rw [← heq]; omega
  have hlo : P (82 + 288 * h) ↔ P (1 + 2^(j - 2) * n) :=
    ThreeAlignedDefect.lo314 hp h j n (by omega) heq
  have hup : P (9 * (82 + 288 * h) - 1) ↔ P (17 + 2^(j - 8) * 3^6 * n) := by
    have e1 : 9 * (82 + 288 * h) - 1 = 65 + 2^10 * (2^(j - 8) * 3 * n) := by
      have hp1 : 2^10 * 2^(j - 8) = 4 * 2^j := by
        rw [← pow_add, show 10 + (j - 8) = 2 + j by omega, pow_add]; ring
      have hmul : 2^10 * (2^(j - 8) * 3 * n) = 12 * (2^j * n) := by
        calc 2^10 * (2^(j - 8) * 3 * n)
            = (2^10 * 2^(j - 8)) * (3 * n) := by ring
          _ = (4 * 2^j) * (3 * n) := by rw [hp1]
          _ = 12 * (2^j * n) := by ring
      rw [hmul, ← heq]; omega
    have e2 : 17 + 3^5 * (2^(j - 8) * 3 * n) = 17 + 2^(j - 8) * 3^6 * n := by ring
    rw [e1, affine_run hp 10, run65_t.1, run65_t.2, e2]
  have hchain : P (1 + 2^(j - 2) * n) ↔ P (17 + 2^(j - 8) * 3^6 * n) := by
    have h0 : P (1 + 2^(j - 2) * n) ↔ P (1 + 2^(j - 6) * 3^2 * n) := by
      have t := grade_transport hp 2 (j - 6) n
      rw [show j - 6 + 2 * 2 = j - 2 by omega] at t; exact t.symm
    have h1 : P (1 + 2^(j - 6) * 3^2 * n) ↔ P (1538 + 2^(j - 8) * 3^10 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 852 7 0 7 13 2 1 15 8 1538 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 7) - 13 = j - 6 by omega, show (j + 7) - 15 = j - 8 by omega] at t
      exact t
    have h2 : P (1538 + 2^(j - 8) * 3^10 * n) ↔ P (13850 + 2^(j - 8) * 3^12 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 81931 12 1 6 10 20 11 13850 20 7 1538 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 12) - 20 = j - 8 by omega] at t
      exact t.symm
    have h3 : P (13850 + 2^(j - 8) * 3^12 * n) ↔ P (373922 + 2^(j - 8) * 3^15 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 138331 8 4 5 10 16 11 373922 16 6 13850 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 8) - 16 = j - 8 by omega] at t
      exact t.symm
    have h4 : P (373922 + 2^(j - 8) * 3^15 * n) ↔ P (373916 + 2^(j - 8) * 3^15 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 874386 17 0 6 6 6 25 15 373922 25 13 373916 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 17) - 25 = j - 8 by omega] at t
      exact t
    have h5 : P (373916 + 2^(j - 8) * 3^15 * n) ↔ P (514 + 2^(j - 8) * 3^9 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 327892 14 1 7 22 8 514 22 12 373916 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 14) - 22 = j - 8 by omega] at t
      exact t.symm
    have h6 : P (514 + 2^(j - 8) * 3^9 * n) ↔ P (124780 + 2^(j - 8) * 3^14 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 10258 9 1 6 6 6 17 8 514 17 11 124780 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 9) - 17 = j - 8 by omega] at t
      exact t
    have h7 : P (124780 + 2^(j - 8) * 3^14 * n) ↔ P (1541 + 2^(j - 8) * 3^10 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 207730 7 5 9 7 7 15 5 1541 15 7 124780 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 7) - 15 = j - 8 by omega] at t
      exact t.symm
    have h8 : P (1541 + 2^(j - 8) * 3^10 * n) ↔ P (374311 + 2^(j - 8) * 3^15 * n) := by
      have t := g314_pos hp hB hBn hm hfl below 553906 10 4 7 9 10 18 6 1541 18 9 374311 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 10) - 18 = j - 8 by omega] at t
      exact t
    have h9 : P (374311 + 2^(j - 8) * 3^15 * n) ↔ P (41590 + 2^(j - 8) * 3^13 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 138475 8 4 7 10 16 11 374311 16 7 41590 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 8) - 16 = j - 8 by omega] at t
      exact t
    have h10 : P (41590 + 2^(j - 8) * 3^13 * n) ↔ P (172 + 2^(j - 8) * 3^8 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 30772 9 2 6 17 6 172 17 9 41590 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 9) - 17 = j - 8 by omega] at t
      exact t.symm
    have h11 : P (172 + 2^(j - 8) * 3^8 * n) ↔ P (41735 + 2^(j - 8) * 3^13 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 658708 15 1 9 23 7 172 23 10 41735 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 15) - 23 = j - 8 by omega] at t
      exact t
    have h12 : P (41735 + 2^(j - 8) * 3^13 * n) ↔ P (20 + 2^(j - 8) * 3^6 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 439124 16 0 7 24 6 20 24 11 41735 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 24 = j - 8 by omega] at t
      exact t.symm
    have h13 : P (20 + 2^(j - 8) * 3^6 * n) ↔ P (13121 + 2^(j - 8) * 3^12 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 404 6 0 8 14 6 20 14 10 13121 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 6) - 14 = j - 8 by omega] at t
      exact t
    have h14 : P (13121 + 2^(j - 8) * 3^12 * n) ↔ P (485 + 2^(j - 8) * 3^9 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 10900 6 3 8 14 9 13121 14 4 485 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 6) - 14 = j - 8 by omega] at t
      exact t
    have h15 : P (485 + 2^(j - 8) * 3^9 * n) ↔ P (1451 + 2^(j - 8) * 3^10 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 48916 5 5 9 13 4 485 13 3 1451 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 5) - 13 = j - 8 by omega] at t
      exact t
    have h16 : P (1451 + 2^(j - 8) * 3^10 * n) ↔ P (1450 + 2^(j - 8) * 3^10 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 102971 14 0 5 10 22 10 1451 22 8 1450 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 14) - 22 = j - 8 by omega] at t
      exact t
    have h17 : P (1450 + 2^(j - 8) * 3^10 * n) ↔ P (1457 + 2^(j - 8) * 3^10 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 25739 12 0 6 10 20 10 1450 20 8 1457 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 12) - 20 = j - 8 by omega] at t
      exact t
    have h18 : P (1457 + 2^(j - 8) * 3^10 * n) ↔ P (117973 + 2^(j - 8) * 3^14 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 1241419 16 1 6 10 24 9 1457 24 11 117973 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 24 = j - 8 by omega] at t
      exact t
    have h19 : P (117973 + 2^(j - 8) * 3^14 * n) ↔ P (2 + 2^(j - 8) * 3^4 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 1241428 16 1 7 24 3 2 24 11 117973 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 16) - 24 = j - 8 by omega] at t
      exact t.symm
    have h20 : P (2 + 2^(j - 8) * 3^4 * n) ↔ P (433 + 2^(j - 8) * 3^9 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 180 5 0 6 13 4 2 13 7 433 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 5) - 13 = j - 8 by omega] at t
      exact t
    have h21 : P (433 + 2^(j - 8) * 3^9 * n) ↔ P (3895 + 2^(j - 8) * 3^11 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 553291 15 1 6 10 23 10 3895 23 6 433 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 15) - 23 = j - 8 by omega] at t
      exact t.symm
    have h22 : P (3895 + 2^(j - 8) * 3^11 * n) ↔ P (35054 + 2^(j - 8) * 3^13 * n) := by
      have t := g303_pos hp hB hBn hm hfl below 737739 17 0 6 10 25 13 35054 25 9 3895 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 17) - 25 = j - 8 by omega] at t
      exact t.symm
    have h23 : P (35054 + 2^(j - 8) * 3^13 * n) ↔ P (17 + 2^(j - 8) * 3^6 * n) := by
      have t := g224_pos hp hB hBn hm hfl below 553300 15 1 7 23 5 17 23 10 35054 (by decide +kernel) (by decide) (by omega)
      rw [show (j + 15) - 23 = j - 8 by omega] at t
      exact t.symm
    exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23)))))))))))))))))))))))
  exact (hlo.trans hchain).trans hup.symm

open private full_mark full_nine full314_of_ns nine_full_mark nine_full314 nine_prior_below
  from Collatz.Community.Ledger.ThreeAllRowsDropRank

private theorem all_prior_below {P : ℕ → Prop} {b : ℕ}
    (eqn : ThreeAllRowsDropRank.W b = 16777216 * ThreeHeightFourNineRank.W b)
    (below : TriplingAgreementBelowWith ThreeAllRowsDropRank.W P b) :
    TriplingAgreementBelowWith ThreeHeightFourNineRank.W P b := by
  intro c pc ac lt
  apply below c pc ac
  have hb : ThreeAllRowsDropRank.W c ≤ 16777216 * ThreeHeightFourNineRank.W c := by
    unfold ThreeAllRowsDropRank.W; split <;> omega
  calc ThreeAllRowsDropRank.W c ≤ 16777216 * ThreeHeightFourNineRank.W c := hb
       _ < 16777216 * ThreeHeightFourNineRank.W b := Nat.mul_lt_mul_of_pos_left lt (by decide)
       _ = ThreeAllRowsDropRank.W b := eqn.symm
open private nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank

private theorem nc_mark (i : ℕ) (mark : i % 576 = 76) : ¬ Cheap (91 + 144 * i) := by
  rintro (⟨bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨bad, _, _, _⟩)
  · omega
  · apply bad; omega
  · omega

private theorem nc_nine (i : ℕ) (hn : Nine (91 + 144 * i)) : ¬ Cheap (91 + 144 * i) := by
  rintro (⟨bad, _⟩ | ⟨_, _, _, bad⟩ | ⟨bad, _, _, _⟩)
  · omega
  · exact bad hn
  · omega

private theorem nc_seed (h g w : ℕ) (eqn : 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w) :
    ¬ Cheap (82 + 288 * h) := by
  rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, _, _, bad⟩)
  · omega
  · omega
  · apply bad
    have h4 : 2^22 ∣ 4^(g + 11) := by
      have d : 4^11 ∣ 4^(g + 11) := Nat.pow_dvd_pow 4 (by omega)
      have e : (2 : ℕ)^22 = 4^11 := by decide
      rw [e]; exact d
    have hsub : 3 * (82 + 288 * h) - 278 = 4^(g + 11) * w := by omega
    rw [hsub]
    exact dvd_mul_of_dvd_left h4 w

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2^8 ∣ 56 + 72 * k →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2^7 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ Nine (91 + 144 * i) →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2^6 ∣ 46 + 162 * h) ∨ (2^8 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224, row303, row314⟩ n positive unit
    apply agreement_of_rank_change hp (W := W) (M := 682439420541841132237701410527872058330219765347385344) (by decide)
      (fun c _ _ => w_cap' c) (fun b _ _ off => w_fixed' b off) ?_ positive unit
    intro b _ _ _ bottom below
    rcases bottom with row | row | row
    · obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
      by_cases hi8 : 2^8 ∣ 56 + 72 * k
      · obtain ⟨m, eqn⟩ := hi8
        exact q224_from8 hp k 8 m le_rfl eqn below
      · exact row224 k hi8 below
    · obtain ⟨i, rfl⟩ : ∃ i, b = 91 + 144 * i := ⟨b / 144, by omega⟩
      by_cases hi7 : 2^7 ∣ 272 + 432 * i
      · obtain ⟨m, eqn⟩ := hi7
        exact q303_from7 hp i 7 m le_rfl eqn below
      · by_cases mark : i % 576 = 76
        · have ba := prior_below (full _ (nc_mark i mark)) below
          have b9 := all_prior_below (full_mark i mark) ba
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u, hu⟩ : ∃ u, i = 76 + 576 * u := ⟨i / 576, by omega⟩
          have hb : 91 + 144 * i = 11035 + 82944 * u := by omega
          rw [hb] at bt ⊢
          exact selected_paid hp u bt
        · by_cases hn : Nine (91 + 144 * i)
          · have ba := prior_below (full _ (nc_nine i hn)) below
            have b9 := all_prior_below (full_nine i hn) ba
            exact nine_paid hp _ hn b9
          · exact row303 i hi7 mark hn below
    · obtain ⟨h, rfl⟩ : ∃ h, b = 82 + 288 * h := ⟨b / 288, by omega⟩
      by_cases h6 : 2^6 ∣ 46 + 162 * h
      · obtain ⟨m, eqn⟩ := h6
        exact q314_from6 hp h 6 m le_rfl eqn below
      · by_cases h8 : 2^8 ∣ 56 + 216 * h
        · obtain ⟨m, eqn⟩ := h8
          exact companion_from8 hp h 8 m le_rfl eqn below
        · by_cases hseed : ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19
          · rcases hseed with ⟨g, w, eqn, phase⟩
            have hns : (82 + 288 * h) % 9437184 ≠ 6010930 := by
              have dv : 256 ∣ 4^(g + 11) := by
                have d := Nat.pow_dvd_pow (4 : ℕ) (by omega : 4 ≤ g + 11)
                norm_num at d
                exact d
              obtain ⟨z, hz⟩ := dv
              rw [hz, Nat.mul_assoc] at eqn
              omega
            have ba := prior_below (full _ (nc_seed h g w eqn)) below
            have b9 := all_prior_below (full314_of_ns h hns) ba
            have bt := nine_prior_below (nine_full314 h hns) b9
            have bse := original_below (scale314 h) bt
            exact seed_paid hp h g w eqn phase bse
          · exact row314 h (fun bad => bad.elim h6 (fun bad2 => bad2.elim h8 hseed)) below

#print axioms q224_from8
#print axioms companion_from8
#print axioms residue_agreement_iff_remaining

end CollatzConjecture.ThreeDeepDropRank

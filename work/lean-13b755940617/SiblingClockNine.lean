import Mathlib
import Collatz.Community.Ledger.SiblingSharpClockFive
import Collatz.Community.Ledger.SiblingClockSix
import Collatz.Community.Ledger.SiblingClockSeven
import Collatz.Community.Ledger.SiblingClockEight

/-!
# Sibling e=0 abstract clock at `P = 9`: exact range `-40 ≤ w ≤ 111`, modulo named exotic gaps

Part lean-13b755940617 (Pandoro240; asked for by @bradley), extending
`SiblingClockEight.sibling_clock_P8` (Pandoro238) and `SiblingClockSeven.sibling_clock_P7`
(Pandoro235).  Same abstract hypotheses: naturals `h m d p q`, `d ≤ p`, `a = h + 2 + d`,
integers `B w` with `-(2^d) ≤ B`, `B + 2^p ≤ 3^d (2^(p-d) - 1)`,
`(3^a w + B) 2^q = (2^m w - 1) 2^p`, `3^a 2^q ≠ 2^(p+m)`, here with `max p q = 9`.  No
actual-intercept hypothesis, no Step / S-membership claim.  With `t = p + m - q`, the two exotic
configurations
* `w > 0`, `q ≤ p + m`, `2^t - 3^a ∈ {5, 7, 13, 23, 29, 31, 37, 47, 53, 55}`, `a ≥ 8`, and
* `w < 0`, `q ≤ p + m`, `3^a - 2^t ∈ {11, 17, 19, 25, 35, 59, 65, 67, 73, 83, 89, 91, 97, 107, 113, 115, 121, 131, 137, 139, 145, 155}`, `a ≥ 8`
are excluded by hypothesis (no Pillai-type exclusion is proved here).  Conclusion:
`-40 ≤ w ≤ 111`.  Both ends are attained: `(p,q,d,h,m,B,w) = (9,1,3,0,0,1187,111)` and
`(9,3,2,0,0,616,-40)` (brute force over `h < 120`, `m < 260`: exactly `[-40, 111]`).

Proof.  `w (3^a 2^q - 2^(p+m)) = 2^p (2^q - 1) - 2^q (B + 2^p)`.
* `a = 2`: `SiblingClockEight.case_two8` gives `-7 ≤ w ≤ 73`.
* `a ≥ 3`, `q > p + m`: `(C - 1) |w| < K` (`SiblingClockEight.far8`): `|w| ≤ 29` (`d ≤ 1`),
  `|w| ≤ 14` (`d = 2`, `a ≥ 4`), `|w| ≤ 27` (`d ≥ 3`, `a ≥ 5`).
* `a ≥ 3`, `q ≤ p + m`: parity forces `q ≤ p = 9` and `w D + B = -u`, `D = 3^a - 2^t`,
  `u = 2^(9-q) ∈ [1, min 512 2^t]` (`near9`).  New public gap facts (mod 32 and 3):
  `13 ≤ 2^t - 3^a ≤ 59` forces `13, 23, 29, 31, 37, 47, 53, 55` (`gap_neg_13_59`);
  `13 ≤ 3^a - 2^t ≤ 160` forces the negative list above (without 11) plus `41, 43, 49`
  (`gap_pos_13_160`); `41, 43, 49` are impossible by the `SiblingClockSeven` gap lemmas.
  Positive bottleneck: `D = -13`, `a = 5`, `d ≤ 3`, `13 w ≤ 1445`.  Negative bottleneck:
  `D = 17`, `a = 4`, `d ≤ 2`, `17 |w| ≤ 695`.  For `a ≤ 7` the remaining cases die by
  `u ≤ 2^t = 3^a - D` or by `SiblingClockEight.two_pow_gap8`.
-/

namespace SiblingClockNine

open SiblingSharpClockFive SiblingClockSix SiblingClockSeven SiblingClockEight

/-- Mod-32 / mod-3: for `a ≥ 1`, `t ≥ 5`, `13 ≤ 2^t - 3^a ≤ 59` forces
`2^t - 3^a ∈ {13, 23, 29, 31, 37, 47, 53, 55}`. -/
theorem gap_neg_13_59 (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) (hl : 13 ≤ (2:ℤ)^t - 3^a)
    (hu : (2:ℤ)^t - 3^a ≤ 59) :
    (2:ℤ)^t - 3^a = 13 ∨ (2:ℤ)^t - 3^a = 23 ∨ (2:ℤ)^t - 3^a = 29 ∨ (2:ℤ)^t - 3^a = 31 ∨
      (2:ℤ)^t - 3^a = 37 ∨ (2:ℤ)^t - 3^a = 47 ∨ (2:ℤ)^t - 3^a = 53 ∨ (2:ℤ)^t - 3^a = 55 := by
  obtain ⟨k, hk⟩ := three_pow_res32 a
  obtain ⟨j, hj⟩ := two_pow_res3 t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 5 := ⟨t - 5, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+5) = 2^t' * 32 := by rw [pow_add]; norm_num
  rw [e1] at hk hl hu ⊢
  rw [e2] at hj hl hu ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  obtain ⟨D, hD⟩ : ∃ D, D = Y * 32 - X * 3 := ⟨_, rfl⟩
  rw [← hD] at hl hu ⊢
  have r32 : D % 32 = 31 ∨ D % 32 = 29 ∨ D % 32 = 23 ∨ D % 32 = 5 ∨ D % 32 = 15 ∨
      D % 32 = 13 ∨ D % 32 = 7 ∨ D % 32 = 21 := by omega
  have r3 : D % 3 = 1 ∨ D % 3 = 2 := by omega
  clear hk hj hD
  interval_cases D <;> omega

/-- Mod-32 / mod-3: for `a ≥ 1`, `t ≥ 5`, `13 ≤ 3^a - 2^t ≤ 160` forces
`3^a - 2^t ∈ {17, 19, 25, 35, 41, 43, 49, 59, 65, 67, 73, 83, 89, 91, 97, 107, 113, 115, 121,
131, 137, 139, 145, 155}`. -/
theorem gap_pos_13_160 (a t : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ t) (hl : 13 ≤ (3:ℤ)^a - 2^t)
    (hu : (3:ℤ)^a - 2^t ≤ 160) :
    (3:ℤ)^a - 2^t = 17 ∨ (3:ℤ)^a - 2^t = 19 ∨ (3:ℤ)^a - 2^t = 25 ∨ (3:ℤ)^a - 2^t = 35 ∨
      (3:ℤ)^a - 2^t = 41 ∨ (3:ℤ)^a - 2^t = 43 ∨ (3:ℤ)^a - 2^t = 49 ∨ (3:ℤ)^a - 2^t = 59 ∨
      (3:ℤ)^a - 2^t = 65 ∨ (3:ℤ)^a - 2^t = 67 ∨ (3:ℤ)^a - 2^t = 73 ∨ (3:ℤ)^a - 2^t = 83 ∨
      (3:ℤ)^a - 2^t = 89 ∨ (3:ℤ)^a - 2^t = 91 ∨ (3:ℤ)^a - 2^t = 97 ∨ (3:ℤ)^a - 2^t = 107 ∨
      (3:ℤ)^a - 2^t = 113 ∨ (3:ℤ)^a - 2^t = 115 ∨ (3:ℤ)^a - 2^t = 121 ∨ (3:ℤ)^a - 2^t = 131 ∨
      (3:ℤ)^a - 2^t = 137 ∨ (3:ℤ)^a - 2^t = 139 ∨ (3:ℤ)^a - 2^t = 145 ∨ (3:ℤ)^a - 2^t = 155 := by
  obtain ⟨k, hk⟩ := three_pow_res32 a
  obtain ⟨j, hj⟩ := two_pow_res3 t
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 5 := ⟨t - 5, by omega⟩
  have e1 : (3:ℤ)^(a'+1) = 3^a' * 3 := pow_succ _ _
  have e2 : (2:ℤ)^(t'+5) = 2^t' * 32 := by rw [pow_add]; norm_num
  rw [e1] at hk hl hu ⊢
  rw [e2] at hj hl hu ⊢
  generalize (3:ℤ)^a' = X at *
  generalize (2:ℤ)^t' = Y at *
  obtain ⟨D, hD⟩ : ∃ D, D = X * 3 - Y * 32 := ⟨_, rfl⟩
  rw [← hD] at hl hu ⊢
  have r32 : D % 32 = 1 ∨ D % 32 = 3 ∨ D % 32 = 9 ∨ D % 32 = 27 ∨ D % 32 = 17 ∨
      D % 32 = 19 ∨ D % 32 = 25 ∨ D % 32 = 11 := by omega
  have r3 : D % 3 = 1 ∨ D % 3 = 2 := by omega
  clear hk hj hD
  interval_cases D <;> omega

/-- `N = 3^d (2^(9-d) - 1)` for `d ≤ 9`. -/
private lemma N_facts9 (d : ℕ) (hd : d ≤ 9) :
    (3:ℤ)^d * (2^(9-d) - 1) ≤ 6561 ∧ (d ≤ 1 → (3:ℤ)^d * (2^(9-d) - 1) ≤ 765) ∧
    (d ≤ 2 → (3:ℤ)^d * (2^(9-d) - 1) ≤ 1143) ∧ (d ≤ 3 → (3:ℤ)^d * (2^(9-d) - 1) ≤ 1701) ∧
    (d ≤ 4 → (3:ℤ)^d * (2^(9-d) - 1) ≤ 2511) ∧ (d ≤ 5 → (3:ℤ)^d * (2^(9-d) - 1) ≤ 3645) ∧
    (2:ℤ)^d ≤ 512 ∧ (d ≤ 1 → (2:ℤ)^d ≤ 2) := by
  interval_cases d <;> norm_num

/-- `N` is monotone in `p`. -/
private lemma N_mono9 (d p : ℕ) (hdp : d ≤ p) (hp : p ≤ 9) :
    (3:ℤ)^d * (2^(p-d) - 1) ≤ 3^d * (2^(9-d) - 1) := by
  have h1 : (2:ℤ)^(p-d) ≤ 2^(9-d) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0:ℤ) ≤ 3^d := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h3

/-- The near case `q ≤ p = 9`, `t = 9 + m - q`: `w D + B = -2^(9-q)`, `D = 3^a - 2^t`. -/
private lemma near9 (a t d q : ℕ) (w B : ℤ) (ha : 3 ≤ a) (hda : d + 2 ≤ a) (hd9 : d ≤ 9)
    (hq9 : q ≤ 9) (hqt : 9 ≤ q + t)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 512 ≤ 3^d * (2^(9-d) - 1))
    (heq : w * ((3:ℤ)^a - 2^t) + B = -2^(9-q)) (hc : (3:ℤ)^a - 2^t ≠ 0)
    (hex1 : 0 < w → ¬ (((2:ℤ)^t - 3^a = 5 ∨ (2:ℤ)^t - 3^a = 7 ∨ (2:ℤ)^t - 3^a = 13 ∨ (2:ℤ)^t - 3^a = 23 ∨
      (2:ℤ)^t - 3^a = 29 ∨ (2:ℤ)^t - 3^a = 31 ∨ (2:ℤ)^t - 3^a = 37 ∨ (2:ℤ)^t - 3^a = 47 ∨
      (2:ℤ)^t - 3^a = 53 ∨ (2:ℤ)^t - 3^a = 55) ∧ 8 ≤ a))
    (hex2 : w < 0 → ¬ (((3:ℤ)^a - 2^t = 11 ∨ (3:ℤ)^a - 2^t = 17 ∨ (3:ℤ)^a - 2^t = 19 ∨ (3:ℤ)^a - 2^t = 25 ∨
      (3:ℤ)^a - 2^t = 35 ∨ (3:ℤ)^a - 2^t = 59 ∨ (3:ℤ)^a - 2^t = 65 ∨ (3:ℤ)^a - 2^t = 67 ∨
      (3:ℤ)^a - 2^t = 73 ∨ (3:ℤ)^a - 2^t = 83 ∨ (3:ℤ)^a - 2^t = 89 ∨ (3:ℤ)^a - 2^t = 91 ∨
      (3:ℤ)^a - 2^t = 97 ∨ (3:ℤ)^a - 2^t = 107 ∨ (3:ℤ)^a - 2^t = 113 ∨ (3:ℤ)^a - 2^t = 115 ∨
      (3:ℤ)^a - 2^t = 121 ∨ (3:ℤ)^a - 2^t = 131 ∨ (3:ℤ)^a - 2^t = 137 ∨ (3:ℤ)^a - 2^t = 139 ∨
      (3:ℤ)^a - 2^t = 145 ∨ (3:ℤ)^a - 2^t = 155) ∧ 8 ≤ a)) :
    -40 ≤ w ∧ w ≤ 111 := by
  have hu1 : (1:ℤ) ≤ 2^(9-q) := one_le_pow₀ (by norm_num)
  have hu512 : (2:ℤ)^(9-q) ≤ 512 := by
    calc (2:ℤ)^(9-q) ≤ 2^9 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 512 := by norm_num
  have hut : (2:ℤ)^(9-q) ≤ 2^t := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨n1, n2, n3, n4, n5, n6, e1, e2⟩ := N_facts9 d hd9
  have h27 : (27:ℤ) ≤ 3^a := by
    calc (27:ℤ) = 3^3 := by norm_num
      _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha
  have hE1 : (1:ℤ) ≤ 2^d := one_le_pow₀ (by norm_num)
  generalize hU : (2:ℤ)^(9-q) = u at hu1 hu512 hut heq
  generalize hN : (3:ℤ)^d * (2^(9-d) - 1) = N at n1 n2 n3 n4 n5 n6 hB2
  generalize hE : (2:ℤ)^d = E at e1 e2 hB1 hE1
  obtain ⟨D, hD⟩ : ∃ D, D = (3:ℤ)^a - 2^t := ⟨_, rfl⟩
  rw [← hD] at heq hc
  -- `t ≥ 3` whenever `D < 23`
  have ht3 : D < 23 → 3 ≤ t := by
    intro hD23
    by_contra hlt
    have : (2:ℤ)^t ≤ 4 := by
      calc (2:ℤ)^t ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    linarith
  -- `t ≥ 6` whenever `2^t > 32`
  have ht6 : 32 < (2:ℤ)^t → 6 ≤ t := by
    intro h32
    by_contra hlt
    have : (2:ℤ)^t ≤ 32 := by
      calc (2:ℤ)^t ≤ 2^5 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 32 := by norm_num
    linarith
  have p4 : (2:ℤ)^4 = 16 := by norm_num
  have p5 : (2:ℤ)^(4+1) = 32 := by norm_num
  have p6 : (2:ℤ)^6 = 64 := by norm_num
  have p7 : (2:ℤ)^(6+1) = 128 := by norm_num
  have p7' : (2:ℤ)^7 = 128 := by norm_num
  have p8 : (2:ℤ)^(7+1) = 256 := by norm_num
  have p9 : (2:ℤ)^9 = 512 := by norm_num
  have p10 : (2:ℤ)^(9+1) = 1024 := by norm_num
  have p11 : (2:ℤ)^11 = 2048 := by norm_num
  have p12 : (2:ℤ)^(11+1) = 4096 := by norm_num
  refine ⟨?_, ?_⟩
  · -- `w ≤ -41` is impossible
    by_contra hcon
    have hw : w ≤ -41 := by linarith
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · have k1 : 41 * (-D) ≤ (-w) * (-D) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [neg_mul_neg] at k1
      have hD12 : -D ≤ 12 := by linarith
      rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
          (by rw [← hD]; exact hc) with g | g | g | g
      · linarith
      · have ha3 : a = 3 := by
          by_contra hne3
          exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
        have := e2 (by omega)
        linarith
      · exact two_pow_ne_three_pow_add_seven a t ha (by linarith)
      · linarith
    · have k1 : 41 * D ≤ (-w) * D := mul_le_mul_of_nonneg_right (by linarith) hDp.le
      simp only [neg_mul] at k1
      have hD160 : D ≤ 160 := by linarith
      have hlin : -(w * D) ≤ 3^a - D + N - 512 := by linarith
      rcases le_or_gt 8 a with ha8 | ha8
      · have h6561 : (6561:ℤ) ≤ 3^a := by
          calc (6561:ℤ) = 3^8 := by norm_num
            _ ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha8
        have ht6' : 6 ≤ t := ht6 (by linarith)
        have hwn : w < 0 := by omega
        rcases le_or_gt 13 D with h13 | h13
        · rcases gap_pos_13_160 a t (by omega) (by omega) (by linarith) (by linarith)
            with g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact three_pow_ne_two_pow_add_41 a t ha (by omega) (by linarith)
          · exact three_pow_ne_two_pow_add_43 a t ha (by omega) (by linarith)
          · exact three_pow_ne_two_pow_add_49 a t ha ht6' (by linarith)
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
        · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
            (by rw [← hD]; exact hc) with g | g | g | g
          · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
          · linarith
          · linarith
          · exact hex2 hwn ⟨by rw [g]; norm_num, ha8⟩
      · -- `a ≤ 7`: `42 D ≤ 3^a + N - 512`
        have k2 : 42 * D ≤ 3^a + N - 512 := by linarith
        interval_cases a
        · have := n2 (by omega)
          have c3 : (3:ℤ)^3 = 27 := by norm_num
          exact two_pow_gap8 t 4 (by linarith) (by linarith)
        · have := n3 (by omega)
          have c3 : (3:ℤ)^4 = 81 := by norm_num
          exact two_pow_gap8 t 6 (by linarith) (by linarith)
        · have := n4 (by omega)
          have c3 : (3:ℤ)^5 = 243 := by norm_num
          exact two_pow_gap8 t 7 (by linarith) (by linarith)
        · have := n5 (by omega)
          have c3 : (3:ℤ)^6 = 729 := by norm_num
          exact two_pow_gap8 t 9 (by linarith) (by linarith)
        · have := n6 (by omega)
          have c3 : (3:ℤ)^7 = 2187 := by norm_num
          exact two_pow_gap8 t 11 (by linarith) (by linarith)
  · -- `w ≥ 112` is impossible
    by_contra hcon
    have hw : 112 ≤ w := by linarith
    rcases lt_or_gt_of_ne hc with hDn | hDp
    · have k1 : 112 * (-D) ≤ w * (-D) := mul_le_mul_of_nonneg_right hw (by linarith)
      simp only [mul_neg] at k1
      have hD58 : -D ≤ 58 := by linarith
      have hlin : -(w * D) ≤ 3^a - D + N - 512 := by linarith
      rcases le_or_gt 13 (-D) with h13 | h13
      · have ht6' : 6 ≤ t := ht6 (by linarith)
        rcases le_or_gt 8 a with ha8 | ha8
        · rcases gap_neg_13_59 a t (by omega) (by omega) (by linarith) (by linarith)
            with g|g|g|g|g|g|g|g <;>
            exact hex1 (by omega) ⟨by rw [g]; norm_num, ha8⟩
        · have k2 := mul_le_mul_of_nonneg_right (show (111:ℤ) ≤ w - 1 by linarith)
            (show (0:ℤ) ≤ -D by linarith)
          have k3 : 111 * (-D) ≤ -(w * D) + D := by
            have : (w - 1) * (-D) = -(w * D) + D := by ring
            linarith
          interval_cases a
          · have := n2 (by omega)
            have c3 : (3:ℤ)^3 = 27 := by norm_num
            linarith
          · have := n3 (by omega)
            have c3 : (3:ℤ)^4 = 81 := by norm_num
            linarith
          · have := n4 (by omega)
            have c3 : (3:ℤ)^5 = 243 := by norm_num
            linarith
          · have c3 : (3:ℤ)^6 = 729 := by norm_num
            exact two_pow_gap8 t 9 (by linarith) (by linarith)
          · have c3 : (3:ℤ)^7 = 2187 := by norm_num
            exact two_pow_gap8 t 11 (by linarith) (by linarith)
      · rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
          (by rw [← hD]; exact hc) with g | g | g | g
        · linarith
        · have ha3 : a = 3 := by
            by_contra hne3
            exact two_pow_ne_three_pow_add_five a t (by omega) (by linarith)
          subst ha3
          have := n2 (by omega)
          have c3 : (3:ℤ)^3 = 27 := by norm_num
          have hD5 : D = -5 := by linarith
          have hwD : w * D = -5 * w := by rw [hD5]; ring
          linarith
        · exact two_pow_ne_three_pow_add_seven a t ha (by linarith)
        · linarith
    · have k1 : 112 * D ≤ w * D := mul_le_mul_of_nonneg_right hw hDp.le
      rcases gap_classify13 a t (by omega) (ht3 (by linarith)) (by linarith) (by linarith)
          (by rw [← hD]; exact hc) with g | g | g | g
      · exact three_pow_ne_two_pow_add_one a t ha (by linarith)
      · linarith
      · linarith
      · linarith

/-- **Sibling clock at `P = 9`, exact range modulo the named exotic gaps:** with
`t = p + m - q`, unless (`w > 0`, `q ≤ p + m`, `2^t - 3^a ∈ {5, 7, 13, 23, 29, 31, 37, 47, 53, 55}`, `a ≥ 8`) or
(`w < 0`, `q ≤ p + m`, `3^a - 2^t ∈ {11, 17, 19, 25, 35, 59, 65, 67, 73, 83, 89, 91, 97, 107, 113, 115, 121, 131, 137, 139, 145, 155}`, `a ≥ 8`), `-40 ≤ w ≤ 111`. -/
theorem sibling_clock_P9 (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p) (hP : max p q = 9)
    (hB1 : -(2:ℤ)^d ≤ B) (hB2 : B + 2^p ≤ 3^d * (2^(p-d) - 1))
    (heq : (3^(h+2+d) * w + B) * 2^q = (2^m * w - 1) * 2^p)
    (hne : (3:ℤ)^(h+2+d) * 2^q ≠ 2^(p+m))
    (hex1 : ¬ (0 < w ∧ q ≤ p + m ∧
      ((2:ℤ)^(p+m-q) - 3^(h+2+d) = 5 ∨ (2:ℤ)^(p+m-q) - 3^(h+2+d) = 7 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 13 ∨ (2:ℤ)^(p+m-q) - 3^(h+2+d) = 23 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 29 ∨ (2:ℤ)^(p+m-q) - 3^(h+2+d) = 31 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 37 ∨ (2:ℤ)^(p+m-q) - 3^(h+2+d) = 47 ∨
        (2:ℤ)^(p+m-q) - 3^(h+2+d) = 53 ∨ (2:ℤ)^(p+m-q) - 3^(h+2+d) = 55) ∧ 8 ≤ h+2+d))
    (hex2 : ¬ (w < 0 ∧ q ≤ p + m ∧
      ((3:ℤ)^(h+2+d) - 2^(p+m-q) = 11 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 17 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 19 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 25 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 35 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 59 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 65 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 67 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 73 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 83 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 89 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 91 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 97 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 107 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 113 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 115 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 121 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 131 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 137 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 139 ∨
        (3:ℤ)^(h+2+d) - 2^(p+m-q) = 145 ∨ (3:ℤ)^(h+2+d) - 2^(p+m-q) = 155) ∧ 8 ≤ h+2+d)) :
    -40 ≤ w ∧ w ≤ 111 := by
  have hp9 : p ≤ 9 := hP ▸ le_max_left p q
  have h2p : (0:ℤ) < 2^p := by positivity
  have h2q : (0:ℤ) < 2^q := by positivity
  have h1q : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hp512 : (2:ℤ)^p ≤ 512 := by
    calc (2:ℤ)^p ≤ 2^9 := pow_le_pow_right₀ (by norm_num) hp9
      _ = 512 := by norm_num
  have hX0 : 0 ≤ B + 2^p := by
    have : (2:ℤ)^d ≤ 2^p := pow_le_pow_right₀ (by norm_num) hdp
    linarith
  have hid : w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) = 2^p * (2^q - 1) - 2^q * (B + 2^p) := by
    rw [pow_add (2:ℤ) p m]; linear_combination heq
  rcases (show (h = 0 ∧ d = 0) ∨ 3 ≤ h + 2 + d by omega) with ⟨rfl, rfl⟩ | ha3
  · have h9 : (3:ℤ)^(0+2+0) = 9 := by norm_num
    have hB : B = -1 := by
      have e1 : -(2:ℤ)^0 = -1 := by norm_num
      have e2 : (3:ℤ)^0 * (2^(p-0) - 1) = 2^p - 1 := by simp
      rw [e1] at hB1
      rw [e2] at hB2
      linarith
    rw [h9, hB] at hid
    rw [h9] at hne
    obtain ⟨r1, r2⟩ := case_two8 m p q w (by linear_combination hid) hne
    clear hex1 hex2
    generalize (2:ℤ)^p = T at r2 hp512 h2p
    constructor <;> rcases r2 with r2 | r2 <;> omega
  · have hd9 : d ≤ 9 := le_trans hdp hp9
    obtain ⟨n1, n2, n3, n4, n5, n6, e1, e2⟩ := N_facts9 d hd9
    have hNm := N_mono9 d p hdp hp9
    rcases le_or_gt q (p+m) with hle | hlt
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have htq : p + m - q = t := by omega
      rw [htq] at hex1 hex2
      have e : (2:ℤ)^(p+m) = 2^q * 2^t := by rw [ht]; ring
      have hk : (2:ℤ)^q * (w * ((3:ℤ)^(h+2+d) - 2^t) + B) = -2^p := by
        rw [e] at hid; linear_combination hid
      have hqp : q ≤ p := by
        by_contra hqp
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (not_le.mp hqp)
        have e2' : (2:ℤ)^q = 2^p * (2 * 2^j) := by rw [hj]; ring
        rw [e2'] at hk
        have hk2 : 2 * (2^j * (w * ((3:ℤ)^(h+2+d) - 2^t) + B)) = -1 := by
          have : 2^p * (2 * (2^j * (w * ((3:ℤ)^(h+2+d) - 2^t) + B))) = 2^p * (-1) := by
            linear_combination hk
          exact mul_left_cancel₀ h2p.ne' this
        omega
      have hp9' : p = 9 := by
        have := hP
        rw [max_eq_left hqp] at this
        exact this
      subst hp9'
      have e9 : (2:ℤ)^9 = 2^q * 2^(9-q) := by rw [← pow_add]; congr 1; omega
      have hk' : w * ((3:ℤ)^(h+2+d) - 2^t) + B = -2^(9-q) := by
        rw [e9] at hk
        have : 2^q * (w * ((3:ℤ)^(h+2+d) - 2^t) + B) = 2^q * (-2^(9-q)) := by
          linear_combination hk
        exact mul_left_cancel₀ h2q.ne' this
      have hc : (3:ℤ)^(h+2+d) - 2^t ≠ 0 := by
        intro hc
        apply hne
        have h7 : (3:ℤ)^(h+2+d) = 2^t := by linarith
        rw [e, h7]; ring
      have hB2' : B + 512 ≤ 3^d * (2^(9-d) - 1) := by
        have : (2:ℤ)^9 = 512 := by norm_num
        rw [this] at hB2; exact hB2
      exact near9 (h+2+d) t d q w B ha3 (by omega) hd9 hqp (by omega) hB1 hB2' hk' hc
        (fun hw g => hex1 ⟨hw, hle, g.1, g.2⟩) (fun hw g => hex2 ⟨hw, hle, g.1, g.2⟩)
    · have hlo : -(2^q * ((3:ℤ)^d * (2^(9-d) - 1))) ≤ w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) := by
        have := mul_le_mul_of_nonneg_left hNm h2q.le
        have := mul_le_mul_of_nonneg_left hB2 h2q.le
        have := mul_nonneg h2p.le (show (0:ℤ) ≤ 2^q - 1 by linarith)
        rw [hid]; linarith
      have hhi : w * ((3:ℤ)^(h+2+d) * 2^q - 2^(p+m)) < 2^q * 2^p := by
        have := mul_nonneg h2q.le hX0
        rw [hid]; nlinarith
      have hw1 := le_abs_self w
      have hw2 := neg_abs_le w
      rcases le_or_gt d 1 with hd1 | hd1
      · have hN := n2 hd1
        have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 766 := by
          have k1 := mul_le_mul_of_nonneg_left hN h2q.le
          have k2 := mul_le_mul_of_nonneg_left hp512 h2q.le
          rw [← abs_mul, abs_lt]
          constructor <;> linarith
        have h27 : (27:ℤ) ≤ 3^(h+2+d) := by
          calc (27:ℤ) = 3^3 := by norm_num
            _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) ha3
        have := far8 (h+2+d) p m q w 766 27 hlt (by norm_num) h27 hb
        constructor <;> linarith
      · rcases le_or_gt d 2 with hd2 | hd2
        · have hN := n3 hd2
          have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 1144 := by
            have k1 := mul_le_mul_of_nonneg_left hN h2q.le
            have k2 := mul_le_mul_of_nonneg_left hp512 h2q.le
            rw [← abs_mul, abs_lt]
            constructor <;> linarith
          have h81 : (81:ℤ) ≤ 3^(h+2+d) := by
            calc (81:ℤ) = 3^4 := by norm_num
              _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
          have := far8 (h+2+d) p m q w 1144 81 hlt (by norm_num) h81 hb
          constructor <;> linarith
        · have hb : |w| * |(3:ℤ)^(h+2+d) * 2^q - 2^(p+m)| < 2^q * 6562 := by
            have k1 := mul_le_mul_of_nonneg_left n1 h2q.le
            have k2 := mul_le_mul_of_nonneg_left hp512 h2q.le
            rw [← abs_mul, abs_lt]
            constructor <;> linarith
          have h243 : (243:ℤ) ≤ 3^(h+2+d) := by
            calc (243:ℤ) = 3^5 := by norm_num
              _ ≤ 3^(h+2+d) := pow_le_pow_right₀ (by norm_num) (by omega)
          have := far8 (h+2+d) p m q w 6562 243 hlt (by norm_num) h243 hb
          constructor <;> linarith

end SiblingClockNine

import Collatz.Community.Ledger.SparseShareDyadic
import Collatz.Community.Ledger.SymmetricShare
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Ledger.MixedResiduesMore

/-! # A share of the sparse set from a union of dyadic classes with both forward tests

Row 248 of the paper request table, `⟨273951, 165888, 15584842, 9437184⟩`, has 1087 classes
`t ≡ tau [MOD 2 ^ 20]` on which the source prefix of length 31 never contracts and both forward
tests of `TriplingExactWordDecision.improved` hold for every member; 256 of them are listed in
`rows` here.  On such a class the parent is `B = 15584842 + 9437184 * tau + 9 * 2 ^ 40 * s` and both
`B` and `9 * B - 1` reach a value below `B / 196609` at a clock `jL`, `jU ≤ 40` recorded in the
table (`low_check`, `up_check`), hence `test4 (B / 144) = true` (`accepted`).  Distinct classes have
distinct source residues modulo `2 ^ 31 * 81`, so `FullHorizonShare.class_window_lower` applies to
each and the counts add:

`union_share_mul : 2 ^ 59 ≤ X → 256 * #{c ≤ X | S c} ≤ 18822 * 24 * 2 ^ 64 * #{c ≤ X | S c ∧ test4 (c / 144) = true}`
`union_share     : 2 ^ 59 ≤ X → #{c ≤ X | S c} ≤ 18822 * 24 * 2 ^ 56 * #{c ≤ X | S c ∧ test4 (c / 144) = true}`

The constant `18822 * 24 * 2 ^ 56 = 2 ^ 74.79` improves on `18822 * 24 * 2 ^ 58 = 2 ^ 76.79` from the
single class of `SparseShareDyadic.dyadic_share` (check b8d9e97e1e6b4e07830d6fd79b8d9cd2), whose
`ray248_mem` is reused here; the full 1087-row table of the same shape gives
`2 ^ 72.70`.  Request 0 is not used; every class is dyadic in the parent.  These are bounded-clock
certificates on congruence classes and a lower bound only.  Findings n-d20b10b908 (the 365,159
certified cylinders of row 248 and the three measured losses; the 25.3 bits of
`SymmetricShare.sparse_le_tot` cap any constant of this shape at `2 ^ -25.3`).
Counting lemmas: `FullHorizonClassShare`, `SymmetricShare`; pattern of `MixedWordSourceShare`. -/

namespace CollatzConjecture.SparseShareDyadicUnion

open Finset Function FullHorizonOccupancy FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## The per-class certificate -/

/-- One pass over the first `k` parity steps of `n`, checking `a * 2 ^ i ≤ b * slope i` at each
step `i ≤ k` with the running scalars carried instead of recomputed. -/
def preChk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, b => decide (a ≤ b)
  | k + 1, n, a, b =>
      decide (a ≤ b) && preChk k (shortcutStep n) (2 * a) (b * (if Even n then 1 else 3))

theorem slope_zero (n : ℕ) : shortcutSlope 0 n = 1 := rfl

theorem slope_succ (k n : ℕ) :
    shortcutSlope (k + 1) n = (if Even n then 1 else 3) * shortcutSlope k (shortcutStep n) := rfl

theorem preChk_sound : ∀ (k n a b : ℕ), preChk k n a b = true →
    ∀ i, i ≤ k → a * 2 ^ i ≤ b * shortcutSlope i n := by
  intro k
  induction k with
  | zero =>
    intro n a b h i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [preChk, decide_eq_true_eq] at h
    rw [slope_zero, pow_zero, Nat.mul_one, Nat.mul_one]
    exact h
  | succ k ih =>
    intro n a b h i hi
    rw [preChk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_zero_or_pos i with hi0 | hpos
    · subst hi0
      rw [slope_zero, pow_zero, Nat.mul_one, Nat.mul_one]
      exact h.1
    · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      subst hj
      have key := ih (shortcutStep n) (2 * a) (b * (if Even n then 1 else 3)) h.2 j (by omega)
      calc a * 2 ^ (j + 1) = 2 * a * 2 ^ j := by ring
        _ ≤ b * (if Even n then 1 else 3) * shortcutSlope j (shortcutStep n) := key
        _ = b * shortcutSlope (j + 1) n := by rw [slope_succ]; ring

/-- The literal check on one dyadic class `t ≡ tau [MOD 2 ^ 20]` of row 248: the source prefix of
length 31 never contracts, and both forward tests of the parent are discharged at the clocks
`jL`, `jU` for every member of the class. -/
def rowChk (tau jL jU : ℕ) : Bool :=
  decide (273951 + 165888 * tau < 173946175488) &&
  preChk 31 (273951 + 165888 * tau) 1 1 &&
  decide (jL ≤ 40) &&
  decide (jU ≤ 40) &&
  decide (0 < shortcutStep^[jL] (15584842 + 9437184 * tau)) &&
  decide (196609 * shortcutStep^[jL] (15584842 + 9437184 * tau) ≤ 15584842 + 9437184 * tau) &&
  decide (196609 * shortcutSlope jL (15584842 + 9437184 * tau) * (9895604649984 / 2 ^ jL) ≤
    9895604649984) &&
  decide (0 < shortcutStep^[jU] (9 * (15584842 + 9437184 * tau) - 1)) &&
  decide (196609 * shortcutStep^[jU] (9 * (15584842 + 9437184 * tau) - 1) ≤
    15584842 + 9437184 * tau) &&
  decide (196609 * shortcutSlope jU (9 * (15584842 + 9437184 * tau) - 1) *
    (89060441849856 / 2 ^ jU) ≤ 9895604649984)

/-- The same data as a proposition. -/
structure Cert (tau jL jU : ℕ) : Prop where
  nlt : 273951 + 165888 * tau < 173946175488
  pre : ∀ i, i ≤ 31 → 2 ^ i ≤ shortcutSlope i (273951 + 165888 * tau)
  jLle : jL ≤ 40
  jUle : jU ≤ 40
  lpos : 0 < shortcutStep^[jL] (15584842 + 9437184 * tau)
  lres : 196609 * shortcutStep^[jL] (15584842 + 9437184 * tau) ≤ 15584842 + 9437184 * tau
  lslope : 196609 * shortcutSlope jL (15584842 + 9437184 * tau) * (9895604649984 / 2 ^ jL) ≤
    9895604649984
  upos : 0 < shortcutStep^[jU] (9 * (15584842 + 9437184 * tau) - 1)
  ures : 196609 * shortcutStep^[jU] (9 * (15584842 + 9437184 * tau) - 1) ≤
    15584842 + 9437184 * tau
  uslope : 196609 * shortcutSlope jU (9 * (15584842 + 9437184 * tau) - 1) *
    (89060441849856 / 2 ^ jU) ≤ 9895604649984

theorem cert_of_chk {tau jL jU : ℕ} (h : rowChk tau jL jU = true) : Cert tau jL jU := by
  rw [rowChk] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨h1, fun i hi => ?_, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have := preChk_sound 31 (273951 + 165888 * tau) 1 1 h2 i hi
  omega

/-! ## Both forward tests on the whole class -/

/-- The orbit of the parent on the class, as an affine function of the class parameter. -/
theorem low_orbit {tau jL jU : ℕ} (c : Cert tau jL jU) (s : ℕ) :
    shortcutStep^[jL] (15584842 + 9437184 * tau + 9895604649984 * s)
      = shortcutStep^[jL] (15584842 + 9437184 * tau)
        + shortcutSlope jL (15584842 + 9437184 * tau) * ((9895604649984 / 2 ^ jL) * s) := by
  have hpow : (9895604649984 : ℕ) = 2 ^ 40 * 9 := by norm_num
  have hdvd : (2 : ℕ) ^ jL ∣ 9895604649984 := by
    rw [hpow]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 c.jLle) 9
  have hq : 2 ^ jL * (9895604649984 / 2 ^ jL) = 9895604649984 := Nat.mul_div_cancel' hdvd
  have e : 15584842 + 9437184 * tau + 9895604649984 * s
      = (15584842 + 9437184 * tau) + 2 ^ jL * ((9895604649984 / 2 ^ jL) * s) := by
    rw [← Nat.mul_assoc, hq]
  rw [e, shortcutIterate_add_pow]

theorem up_orbit {tau jL jU : ℕ} (c : Cert tau jL jU) (s : ℕ) :
    shortcutStep^[jU] (9 * (15584842 + 9437184 * tau + 9895604649984 * s) - 1)
      = shortcutStep^[jU] (9 * (15584842 + 9437184 * tau) - 1)
        + shortcutSlope jU (9 * (15584842 + 9437184 * tau) - 1) *
            ((89060441849856 / 2 ^ jU) * s) := by
  have hpow : (89060441849856 : ℕ) = 2 ^ 40 * 81 := by norm_num
  have hdvd : (2 : ℕ) ^ jU ∣ 89060441849856 := by
    rw [hpow]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 c.jUle) 81
  have hq : 2 ^ jU * (89060441849856 / 2 ^ jU) = 89060441849856 := Nat.mul_div_cancel' hdvd
  have e : 9 * (15584842 + 9437184 * tau + 9895604649984 * s) - 1
      = (9 * (15584842 + 9437184 * tau) - 1) + 2 ^ jU * ((89060441849856 / 2 ^ jU) * s) := by
    rw [← Nat.mul_assoc, hq]
    omega
  rw [e, shortcutIterate_add_pow]

theorem clock {tau jL jU : ℕ} (c : Cert tau jL jU) {s : ℕ} (hs : 1 ≤ s) :
    jL ≤ (15584842 + 9437184 * tau + 9895604649984 * s).log2 + 1 ∧
    jU ≤ (15584842 + 9437184 * tau + 9895604649984 * s).log2 + 1 := by
  have h40 : (2 : ℕ) ^ 40 ≤ 15584842 + 9437184 * tau + 9895604649984 * s := by
    have e : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
    have : 9895604649984 * 1 ≤ 9895604649984 * s := Nat.mul_le_mul_left _ hs
    omega
  have nz : 15584842 + 9437184 * tau + 9895604649984 * s ≠ 0 := by omega
  have hlog := (Nat.le_log2 nz).2 h40
  have hjL := c.jLle
  have hjU := c.jUle
  exact ⟨by omega, by omega⟩

theorem low_check {tau jL jU : ℕ} (c : Cert tau jL jU) {s : ℕ} (hs : 1 ≤ s) :
    ResistantTwoBlockNative.forwardCheck (15584842 + 9437184 * tau + 9895604649984 * s)
      (15584842 + 9437184 * tau + 9895604649984 * s) = true := by
  apply (ResistantTwoBlockNative.forwardCheck_true _ _).mpr
  refine ⟨jL, (clock c hs).1, ?_, ?_⟩
  · rw [low_orbit c s]
    have := c.lpos
    omega
  · rw [low_orbit c s]
    have key : 196609 * (shortcutSlope jL (15584842 + 9437184 * tau) *
        ((9895604649984 / 2 ^ jL) * s)) ≤ 9895604649984 * s := by
      calc 196609 * (shortcutSlope jL (15584842 + 9437184 * tau) *
            ((9895604649984 / 2 ^ jL) * s))
          = (196609 * shortcutSlope jL (15584842 + 9437184 * tau) *
              (9895604649984 / 2 ^ jL)) * s := by ring
        _ ≤ 9895604649984 * s := Nat.mul_le_mul_right s c.lslope
    have hres := c.lres
    omega

theorem up_check {tau jL jU : ℕ} (c : Cert tau jL jU) {s : ℕ} (hs : 1 ≤ s) :
    ResistantTwoBlockNative.forwardCheck (15584842 + 9437184 * tau + 9895604649984 * s)
      (9 * (15584842 + 9437184 * tau + 9895604649984 * s) - 1) = true := by
  apply (ResistantTwoBlockNative.forwardCheck_true _ _).mpr
  refine ⟨jU, (clock c hs).2, ?_, ?_⟩
  · rw [up_orbit c s]
    have := c.upos
    omega
  · rw [up_orbit c s]
    have key : 196609 * (shortcutSlope jU (9 * (15584842 + 9437184 * tau) - 1) *
        ((89060441849856 / 2 ^ jU) * s)) ≤ 9895604649984 * s := by
      calc 196609 * (shortcutSlope jU (9 * (15584842 + 9437184 * tau) - 1) *
            ((89060441849856 / 2 ^ jU) * s))
          = (196609 * shortcutSlope jU (9 * (15584842 + 9437184 * tau) - 1) *
              (89060441849856 / 2 ^ jU)) * s := by ring
        _ ≤ 9895604649984 * s := Nat.mul_le_mul_right s c.uslope
    have hres := c.ures
    omega

/-- Every parent of the class is accepted by `test4`. -/
theorem accepted {tau jL jU : ℕ} (c : Cert tau jL jU) {s : ℕ} (hs : 1 ≤ s) :
    TriplingFullHorizonResidual.test4
      ((15584842 + 9437184 * tau + 9895604649984 * s) / 144) = true := by
  have hk : (15584842 + 9437184 * tau + 9895604649984 * s) / 144
      = 108228 + 65536 * tau + 68719476736 * s := by omega
  have hB : 10 + 144 * (108228 + 65536 * tau + 68719476736 * s)
      = 15584842 + 9437184 * tau + 9895604649984 * s := by ring
  have fl := low_check c hs
  have fu := up_check c hs
  rw [hk]
  unfold TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
  simp only [hB, fl, fu, Bool.true_or, Bool.and_self]

/-- A live source of the class puts its parent in the sparse set. -/
theorem sparse_mem {tau : ℕ} {s : ℕ}
    (live : Live (273951 + 165888 * tau + 173946175488 * s)) :
    sparse Nat.size paperRequests (15584842 + 9437184 * tau + 9895604649984 * s) = true := by
  have par : parent SparseShareDyadic.ray248 (tau + 1048576 * s)
      = 15584842 + 9437184 * tau + 9895604649984 * s := by
    change 15584842 + 9437184 * (tau + 1048576 * s) = _
    ring
  have src : source SparseShareDyadic.ray248 (tau + 1048576 * s)
      = 273951 + 165888 * tau + 173946175488 * s := by
    change 273951 + 165888 * (tau + 1048576 * s) = _
    ring
  rw [← par]
  apply sparse_of_request SparseShareDyadic.ray248_mem
    (by decide : 0 < SparseShareDyadic.ray248.parentStride)
  · rw [par]; omega
  · rw [src]; exact SymmetricShare.live_no_drops live

def rows : List (ℕ × ℕ × ℕ) := [
  (22,40,40), (118,40,40), (1430,39,39), (1558,40,40), (2486,39,39), (3366,40,40), (5558,40,40), (6166,40,40),
  (6678,40,40), (7406,40,40), (7833,36,36), (9718,39,39), (10774,36,36), (11421,40,40), (11542,40,40), (11801,40,40),
  (12470,37,37), (14873,39,39), (15222,40,40), (16406,40,40), (17686,34,34), (17942,40,40), (18652,39,39), (19222,39,39),
  (20022,40,40), (21430,40,40), (21942,39,39), (22038,40,40), (22966,40,40), (23065,40,40), (25110,39,39), (26006,39,39),
  (27062,37,37), (27926,40,40), (28185,40,40), (31158,37,37), (31382,40,40), (31510,40,40), (32790,39,39), (32921,40,40),
  (33206,40,40), (33302,40,40), (33418,40,40), (34070,34,34), (35126,40,40), (36118,37,37), (38326,40,40), (38422,40,40),
  (38934,37,37), (39446,39,39), (41238,39,39), (41334,40,40), (42326,37,37), (45494,37,37), (46510,37,37), (48406,40,40),
  (50454,34,34), (54806,39,39), (55318,40,40), (55734,39,39), (55830,40,40), (55833,40,40), (58646,37,37), (59162,40,40),
  (60950,40,40), (61238,40,40), (63350,40,40), (63926,36,36), (64025,39,39), (66070,40,40), (66838,34,34), (67094,37,37),
  (68902,37,37), (71094,39,39), (71542,39,39), (71702,39,39), (72217,40,40), (72982,37,37), (73369,36,36), (74262,39,39),
  (77078,37,37), (78262,40,40), (79158,40,40), (80310,39,39), (82077,37,37), (82454,40,40), (83222,34,34), (83254,40,40),
  (83830,37,37), (86582,40,40), (88086,40,40), (88502,40,40), (88601,39,39), (89629,40,40), (89753,40,40), (91094,40,40),
  (91446,39,39), (95385,39,39), (98457,40,40), (98742,40,40), (98838,39,39), (99862,40,40), (100889,40,40), (103558,40,40),
  (103702,39,39), (103734,37,37), (104982,37,37), (105113,40,40), (106137,39,39), (106926,40,40), (107798,39,39), (109014,40,40),
  (109209,40,40), (109846,36,36), (111030,40,40), (111126,40,40), (111894,37,37), (113177,37,37), (115990,34,34), (117401,39,39),
  (118681,40,40), (118838,40,40), (119062,39,39), (120246,37,37), (121270,37,37), (121366,40,40), (123062,40,40), (123414,37,37),
  (124698,39,39), (125462,37,37), (126230,40,40), (126486,40,40), (127414,40,40), (129462,36,36), (130713,37,37), (131254,39,39),
  (131510,40,40), (132374,34,34), (132630,39,39), (133590,37,37), (134438,39,39), (137654,40,40), (137750,39,39), (138518,39,39),
  (138742,40,40), (138761,40,40), (138905,36,36), (141846,36,36), (142614,39,39), (143385,40,40), (143542,37,37), (146294,40,40),
  (147609,40,40), (147894,40,40), (148758,34,34), (149014,40,40), (152118,40,40), (152918,40,40), (152966,39,39), (154038,39,39),
  (158134,37,37), (158998,40,40), (159254,40,40), (161110,39,39), (162230,37,37), (162582,40,40), (164278,39,39), (165142,34,34),
  (165398,40,40), (166198,40,40), (167190,37,37), (169238,37,37), (170006,37,37), (173334,37,37), (173398,37,37), (175382,36,36),
  (175638,40,40), (176566,37,37), (177430,39,39), (177582,37,37), (178845,39,39), (179478,40,40), (181526,34,34), (181654,37,37),
  (181974,40,40), (184886,40,40), (185134,40,40), (188950,40,40), (189718,37,37), (190614,40,40), (190998,39,39), (192022,39,39),
  (192669,40,40), (194998,36,36), (195225,39,39), (198166,37,37), (198454,40,40), (198806,39,39), (199126,39,39), (200566,40,40),
  (201270,40,40), (203190,39,39), (204054,37,37), (204441,36,36), (208150,37,37), (208758,39,39), (209334,40,40), (210230,40,40),
  (210870,39,39), (211478,39,39), (211830,40,40), (213149,37,37), (214186,40,40), (214294,34,34), (214550,40,40), (214902,37,37),
  (216322,40,40), (217654,39,39), (220470,40,40), (220822,39,39), (220825,40,40), (223001,40,40), (224257,40,40), (226274,40,40),
  (227766,40,40), (228900,40,40), (230678,34,34), (230934,39,39), (231126,40,40), (231961,40,40), (234806,37,37), (236054,37,37),
  (236185,40,40), (236822,39,39), (238890,40,40), (238934,39,39), (240086,40,40), (240918,36,36), (241078,40,40), (242102,39,39),
  (242198,40,40), (242966,37,37), (244249,37,37), (244598,40,40), (245014,40,40), (246425,40,40), (247062,34,34), (247318,40,40),
  (247510,39,39), (249753,40,40), (250038,40,40), (251318,37,37), (252342,37,37), (252838,40,40), (254486,37,37), (254617,39,39)]

/-! ## The union over the certified classes -/

/-- The row check as a predicate on packed rows. -/
def chk (R : ℕ × ℕ × ℕ) : Bool := rowChk R.1 R.2.1 R.2.2

theorem rows_ok : rows.all chk = true := by decide +kernel

theorem rows_nodup : (rows.map Prod.fst).Nodup := by decide +kernel

theorem rows_len : (rows.map Prod.fst).length = 256 := by decide +kernel

/-- The certified classes, indexed by the residue of `t` modulo `2 ^ 20`. -/
def taus : Finset ℕ := (rows.map Prod.fst).toFinset

theorem taus_card : taus.card = 256 := by
  rw [taus, List.toFinset_card_of_nodup rows_nodup, rows_len]

theorem cert_of_mem {tau : ℕ} (h : tau ∈ taus) : ∃ jL jU, Cert tau jL jU := by
  rw [taus, List.mem_toFinset, List.mem_map] at h
  obtain ⟨R, hR, hfst⟩ := h
  subst hfst
  exact ⟨R.2.1, R.2.2, cert_of_chk (List.all_eq_true.mp rows_ok R hR)⟩

/-- Live sources of one class in the window `r + 1 = 14` levels above the shell `m`. -/
private noncomputable def window (tau m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (273951 + 165888 * tau + 2 ^ 31 * (81 * 2 ^ (m + 13 + 1)))
             (273951 + 165888 * tau + 2 ^ 31 * (81 * (2 * 2 ^ (m + 13 + 1))))).filter
    (fun n => Nat.ModEq (2 ^ 31 * 81) n (273951 + 165888 * tau) ∧ Live n)

private theorem window_lower {tau : ℕ} (h : tau ∈ taus) (m : ℕ) :
    tot dyadicBarrier m ≤ 4 * (window tau m).card := by
  classical
  obtain ⟨jL, jU, c⟩ := cert_of_mem h
  have hC : 273951 + 165888 * tau + 2 * (2 ^ 31 * 81) ≤ 2 ^ (31 + 8) := by
    have e1 : (2 : ℕ) ^ 31 * 81 = 173946175488 := by norm_num
    have e2 : (2 : ℕ) ^ (31 + 8) = 549755813888 := by norm_num
    have hn := c.nlt
    rw [e1, e2]
    omega
  exact class_window_lower (273951 + 165888 * tau) 31 81 8 13 m ⟨40, by decide⟩ c.pre hC
    (by norm_num)

private theorem mem_fact {tau m n : ℕ} (htau : tau ∈ taus) (hn : n ∈ window tau m) :
    ∃ s, 1 ≤ s ∧ s < 2 * 2 ^ (m + 13 + 1) ∧ n = 273951 + 165888 * tau + 173946175488 * s := by
  classical
  obtain ⟨jL, jU, c⟩ := cert_of_mem htau
  obtain ⟨hIco, hmod, -⟩ := mem_filter.mp hn
  have hb := mem_Ico.mp hIco
  have e1 : (2 : ℕ) ^ 31 * 81 = 173946175488 := by norm_num
  have e2 : (2 : ℕ) ^ 31 * (81 * 2 ^ (m + 13 + 1)) = 173946175488 * 2 ^ (m + 13 + 1) := by
    rw [← Nat.mul_assoc]; norm_num
  have e3 : (2 : ℕ) ^ 31 * (81 * (2 * 2 ^ (m + 13 + 1)))
      = 173946175488 * (2 * 2 ^ (m + 13 + 1)) := by
    rw [← Nat.mul_assoc]; norm_num
  have hA : 1 ≤ (2 : ℕ) ^ (m + 13 + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hres : n % 173946175488 = 273951 + 165888 * tau := by
    have h : n % (2 ^ 31 * 81) = (273951 + 165888 * tau) % (2 ^ 31 * 81) := hmod
    rw [e1] at h
    rw [h, Nat.mod_eq_of_lt c.nlt]
  rw [e2] at hb
  rw [e3] at hb
  refine ⟨(n - (273951 + 165888 * tau)) / 173946175488, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- The parent of a source of row 248. -/
def parMap (n : ℕ) : ℕ := 15584842 + 9437184 * ((n - 273951) / 165888)

private theorem parMap_val (tau s : ℕ) :
    parMap (273951 + 165888 * tau + 173946175488 * s)
      = 15584842 + 9437184 * tau + 9895604649984 * s := by
  have e : 273951 + 165888 * tau + 173946175488 * s - 273951 = 165888 * (tau + 1048576 * s) := by
    omega
  rw [parMap, e, Nat.mul_div_cancel_left _ (by norm_num : 0 < 165888)]
  ring

private noncomputable def srcBig (m : ℕ) : Finset ℕ := by
  classical
  exact taus.biUnion (fun tau => window tau m)

private theorem disj (m : ℕ) :
    ∀ x ∈ taus, ∀ y ∈ taus, x ≠ y → Disjoint (window x m) (window y m) := by
  classical
  intro x hx y hy hne
  rw [Finset.disjoint_left]
  intro n h1 h2
  obtain ⟨jL, jU, cx⟩ := cert_of_mem hx
  obtain ⟨jL', jU', cy⟩ := cert_of_mem hy
  have e1 : (2 : ℕ) ^ 31 * 81 = 173946175488 := by norm_num
  have q1 : n % 173946175488 = 273951 + 165888 * x := by
    have h : n % (2 ^ 31 * 81) = (273951 + 165888 * x) % (2 ^ 31 * 81) := (mem_filter.mp h1).2.1
    rw [e1] at h
    rw [h, Nat.mod_eq_of_lt cx.nlt]
  have q2 : n % 173946175488 = 273951 + 165888 * y := by
    have h : n % (2 ^ 31 * 81) = (273951 + 165888 * y) % (2 ^ 31 * 81) := (mem_filter.mp h2).2.1
    rw [e1] at h
    rw [h, Nat.mod_eq_of_lt cy.nlt]
  exact hne (by omega)

private theorem count {m X : ℕ} (bound : 2 ^ (m + 59) ≤ X) :
    256 * tot dyadicBarrier m ≤ 4 * (SparseShareDyadic.acceptedUpTo X).card := by
  classical
  have hA : (2 : ℕ) ^ (m + 59) = 2 ^ (m + 13 + 1) * 35184372088832 := by
    rw [show m + 59 = m + 13 + 1 + 45 by omega, pow_add]
    norm_num
  have step1 : 256 * tot dyadicBarrier m ≤ ∑ tau ∈ taus, 4 * (window tau m).card := by
    have h := Finset.sum_le_sum (fun tau (ht : tau ∈ taus) => window_lower ht m)
    rw [Finset.sum_const, taus_card, smul_eq_mul] at h
    exact h
  have step2 : ∑ tau ∈ taus, 4 * (window tau m).card = 4 * (srcBig m).card := by
    rw [← Finset.mul_sum, srcBig, Finset.card_biUnion (disj m)]
  have step3 : (srcBig m).image parMap ⊆ SparseShareDyadic.acceptedUpTo X := by
    intro B hB
    obtain ⟨n, hn, hBn⟩ := Finset.mem_image.mp hB
    obtain ⟨tau, htau, hnw⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨jL, jU, c⟩ := cert_of_mem htau
    obtain ⟨s, hs1, hs2, hns⟩ := mem_fact htau hnw
    have hlive : Live n := (mem_filter.mp hnw).2.2
    have hA1 : 1 ≤ (2 : ℕ) ^ (m + 13 + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hnlt := c.nlt
    rw [hns] at hlive
    rw [← hBn, hns, parMap_val]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, sparse_mem hlive, accepted c hs1⟩
    omega
  have step4 : ((srcBig m).image parMap).card = (srcBig m).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    obtain ⟨tx, htx, hax⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨ty, hty, hby⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨sa, -, -, hsa⟩ := mem_fact htx hax
    obtain ⟨sb, -, -, hsb⟩ := mem_fact hty hby
    rw [hsa, parMap_val] at hab
    rw [hsb, parMap_val] at hab
    rw [hsa, hsb]
    omega
  calc 256 * tot dyadicBarrier m ≤ ∑ tau ∈ taus, 4 * (window tau m).card := step1
    _ = 4 * (srcBig m).card := step2
    _ = 4 * ((srcBig m).image parMap).card := by rw [step4]
    _ ≤ 4 * (SparseShareDyadic.acceptedUpTo X).card :=
        Nat.mul_le_mul_left 4 (Finset.card_le_card step3)

/-- **The union bound.**  256 disjoint dyadic classes of row 248, each carrying both forward
tests, together price the share of the sparse set accepted by `test4`. -/
theorem union_share_mul (X : ℕ) (large : 2 ^ 59 ≤ X) :
    256 * (SymmetricShare.sparseUpTo X).card ≤
      451728 * 2 ^ 64 * (SparseShareDyadic.acceptedUpTo X).card := by
  classical
  have e59 : (2 : ℕ) ^ 59 = 576460752303423488 := by norm_num
  have nx : X ≠ 0 := by rw [e59] at large; omega
  have lx : 59 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  let m := X.log2 - 59
  have em : m + 59 = X.log2 := by dsimp only [m]; omega
  have bound : 2 ^ (m + 59) ≤ X := em ▸ Nat.log2_self_le nx
  have w := count bound
  have allS := SymmetricShare.sparse_le_tot X
    ((by norm_num : (51208120046 : ℕ) ≤ 2 ^ 59).trans large)
  have growth := tot_add_le dyadicBarrier m 64
  rw [show m + 64 = X.log2 + 5 by omega] at growth
  calc 256 * (SymmetricShare.sparseUpTo X).card
      ≤ 256 * (18822 * (6 * tot dyadicBarrier (X.log2 + 5))) := Nat.mul_le_mul_left _ allS
    _ ≤ 256 * (18822 * (6 * (2 ^ 64 * tot dyadicBarrier m))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ growth))
    _ = 18822 * 6 * 2 ^ 64 * (256 * tot dyadicBarrier m) := by ring
    _ ≤ 18822 * 6 * 2 ^ 64 * (4 * (SparseShareDyadic.acceptedUpTo X).card) :=
        Nat.mul_le_mul_left _ w
    _ = 451728 * 2 ^ 64 * (SparseShareDyadic.acceptedUpTo X).card := by ring

/-- The same bound with the constant divided out: the share of the sparse set that `test4`
accepts is at least `1 / (32550432839565110673408) > 2 ^ (-72.7)`. -/
theorem union_share (X : ℕ) (large : 2 ^ 59 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      32550432839565110673408 * (SparseShareDyadic.acceptedUpTo X).card := by
  have h := union_share_mul X large
  have hc : 451728 * 2 ^ 64 * (SparseShareDyadic.acceptedUpTo X).card ≤
      256 * (32550432839565110673408 * (SparseShareDyadic.acceptedUpTo X).card) := by
    have hk : 451728 * 2 ^ 64 ≤ 256 * 32550432839565110673408 := by norm_num
    calc 451728 * 2 ^ 64 * (SparseShareDyadic.acceptedUpTo X).card
        ≤ (256 * 32550432839565110673408) * (SparseShareDyadic.acceptedUpTo X).card :=
          Nat.mul_le_mul_right _ hk
      _ = 256 * (32550432839565110673408 * (SparseShareDyadic.acceptedUpTo X).card) := by ring
  exact Nat.le_of_mul_le_mul_left (h.trans hc) (by norm_num)

#print axioms rows_ok
#print axioms taus_card
#print axioms accepted
#print axioms union_share_mul
#print axioms union_share

end CollatzConjecture.SparseShareDyadicUnion

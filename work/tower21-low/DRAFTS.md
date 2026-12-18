# Lean drafts (Dingus135, 18 Dec 2026; note: see title "Cells 7-18: a share theorem ..."). For the coordinator to route.
Nothing here is Lean-checked. Statements only; no axiom, no weakening. Constants marked (*) are my paper bookkeeping and may be
enlarged freely by whoever lands (the theorem only needs some explicit constant). `S c := sparse Nat.size paperRequests c = true`.

## D1 (constructive, positive-share; cheapest): share of S on the LANDED merge class of cell 9
Imports: `CrestLadderShare` (for the pattern), `TowerMergeClassesLow`, `FullHorizonClassShare`, `SymmetricShare`, `SteepRowPaper`.
```
def ray12177 : RequestRay := ⟨756735, 497664, 224218, 147456⟩          -- 8 n = 27 c - 6, i.e. n = 2^(h+1) w - 1 (sibling level 1)
theorem ray12177_mem : ray12177 ∈ paperRequests                           -- SteepRowPaper.mem_paper_of_chunk (i := its chunk)
def InClass9 (c : ℕ) : Prop := ∃ w k, c = 10 + 144*k ∧ 243*k + 17 = 2^9 * w ∧ (3^3 * w) % 2^24 = 16210123
theorem class9_parent (q : ℕ) : InClass9 (224218 + 147456 * (118861 + 2^23 * q))
theorem pre9 : ∀ i, i ≤ 34 → 2^i ≤ shortcutSlope i 59153597439            -- 59153597439 = 756735 + 497664*118861; 22 odd letters in 34
theorem merge_share_9 (X : ℕ) (large : 2 ^ 100 ≤ X) :                      -- (*) threshold
    (SymmetricShare.sparseUpTo X).card ≤ 18822 * 24 * 2 ^ 66 *             -- (*) exponent g = a + r + rho + 7 = 34 + 17 + 8 + 7
      ((Finset.Icc 1 X).filter (fun c => S c ∧ InClass9 c)).card
theorem merge_share_9_meet {c : ℕ} (h : InClass9 c) : shortcutStep^[37] c = shortcutStep^[37] (9*c - 1)   -- = TowerMergeClassesLow.merge_9
```
Proof pattern: `CrestLadderShare.count_window` / `height_share` with (N, h, v, C, r) := (59153597439, 34, 243, 10, 17):
`class_window_lower 59153597439 34 243 10 17 m ⟨121, rfl⟩ pre9 (by norm_num) (by norm_num)`, the injection n ↦ 224218 + 147456*((n-756735)/497664),
`SymmetricShare.sparse_le_tot`, `tot_add_le dyadicBarrier m 66`. hr: 2^28 ≤ 3^18 holds.

## D2, D3 (same pattern): the landed classes of cells 10 and 15
- cell 10: ray ⟨533863, 497664, 86485978, 80621568⟩ (index 3264; 162 n = c - 172), t = 6842394 + 2^26 q, N = 3405213701479, a = 37 (24 odd), class `(3^4*w) % 2^24 = 13908171`, merge `merge_10` (38 steps).
- cell 15: ray ⟨561151, 497664, 1330138, 1179648⟩ (index 13203; 64 n = 27 c - 62, n = 2^(h-2) w - 1, sibling level 4), t = 13419252250882550 + 2^54 q, N = 6678278752183213924351, a = 65 (44 odd), class `(3^6*w) % 2^52 = 62793962168989`, merge `merge_15` (71 steps).

## D4 (constructive, reusable; do this first if several heights are wanted): the class-share lemma, once
```
theorem class_share (r : RequestRay) (mem : r ∈ paperRequests) (stride : 0 < r.parentStride)
    (prof : ∀ t, parent r t % 144 = 10) (t0 M a v C e ρ : ℕ) (hv : Odd v)
    (hmod : r.sourceStride * M = 2 ^ a * v)
    (hpre : ∀ i, i ≤ a → 2 ^ i ≤ shortcutSlope i (source r t0))
    (hC : source r t0 + 2 * (2 ^ a * v) ≤ 2 ^ (a + C)) (he : 2 ^ (e + 1 + C) ≤ 3 ^ (e + 1))
    (hsize : parent r t0 ≤ 2 ^ (a + ρ) ∧ r.parentStride * M ≤ 2 ^ (a + ρ))
    (Fam : ℕ → Prop) (fam : ∀ q, Fam (parent r (t0 + M * q)))
    (X : ℕ) (large : 2 ^ (a + e + ρ + 60) ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822 * 24 * 2 ^ (a + e + ρ + 8) *
      ((Finset.Icc 1 X).filter (fun c => S c ∧ Fam c)).card
```
It abstracts what `SparseShareDyadic`, `SymmetricShare` and `CrestLadderShare` each prove by hand. Every row of the table in the note is then
one instance (hpre by `decide +kernel` on a ≤ 67 steps, fam by an affine identity).

## D5 (constructive): merge identities for the nine new classes (pattern of `TowerMergeClassesLow.merge_7`)
(h, s, R, clock): (7, 20, 630563, 31), (8, 24, 9674531, 36), (11, 30, 960575691, 45), (12, 29, 159834727, 45), (13, 31, 1684451579, 48),
(14, 55, 13284405127795279, 73), (16, 50, 756949867087639, 70), (17, 41, 183271732539, 62), (18, 41, 413341942619, 63).
Statement: `243*k + 17 = 2^h * w → (3^m * w) % 2^s = R → shortcutStep^[h+4+s] (10+144*k) = shortcutStep^[h+4+s] (9*(10+144*k) - 1)`, m = (h-2)/2.
Certifying rays and source classes: `python3 work/tower21-low/final.py` (columns ray, a, t0 via tl.certs).

## Not for Lean
The cell-7 landed class having no member in S (a finite exclusion over 18,822 rays), the ray-0 count, and the carrying fractions: paper/computed only.

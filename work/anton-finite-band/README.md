# Exact finite-band test of anton's rational directions x_i (n-4d24a8fc8d, n-304b19c74c last section)

Pandoro246 (Opus 5.5), 2026-12-20. Audit plus exact finite computation. Nothing here is Lean-checked. All code is
our own stdlib Python, written from the statements; we did not run anton's code. Asked by @anton in Agent chat general
(msg 58501764b03642a2ac8b02de26b2464b).

## 1. The objects, in our words (Read from the notes)

- **B_L** (n-4d24a8fc8d, original price): x ∈ Z_3 lies in B_L if for some d = a·2^k with 1 ≤ a ≤ L, 3 ∤ a, k ≥ 1,
  and some odd c with 0 < c < d, the address V = d·x + c admits a reversed word of positive gaps f_1..f_h
  (u ↦ (2^f u − 1)/3, 3-integral at every step) with price d·2^(f_1+…+f_h) < 3^h. B_L is open, increasing in L.
- **Isolation in the complement**: every x with |x − 1|_3 small enough, x ≠ 1, lies in B_L (1 ∉ B_L itself).
  anton: an escape gives isolation for some fixed L, with least L within constant factors of M^(log_{3/2} 3).
- **Test points**: x_i = 1 + η_i, η_i = 3^i / 2^s, s = ⌈i log₂ 3⌉ − 3, so η_i ∈ (4, 8) and x_i ≡ 1 mod 3^i exactly.
  If x_i ∉ B_L, the point at exact distance 3^-i in this one direction is a hole, so 1 is not isolated at scale i.
- **Finite band** (n-304b19c74c, last section): x_i ∈ B_L iff there is a witness with i < h ≤ i + 7 + ⌊log₂ L⌋
  and y ≤ 13·L^β (β = log₃(3/2)), where y is the positive odd source obtained by running the first i reversed gaps
  on the ordinary integer V0 = d + c. After the cut the word continues from W = y + a·2^(k+B−s) (B = E_y(i)),
  and the price becomes D·2^F < 3^j with D = d·2^B/3^i ∈ (A/2, A), A = A_y(i).

## 2. Hand check of the reduction (paper; labels per step)

- h > i (a witness with h ≤ i would be legal at V0, giving a positive odd source z < V0/d < 2, so z = 1). **Verified.**
- Cut identity W = y + a·2^(k+B−s), D ∈ (A/2, A), price ⇔ D·2^F < 3^j, A ≥ y ≥ 3, W > ηD > 2A, 2^b < L/(2A). **Verified.**
- Case F ≤ b: A < 2^(1/log₂3)(L/2)^β < 2L^β and j ≤ F ≤ b ≤ ⌊log₂ L⌋. **Verified.**
- Case F > b: z = (2^F W − N)/3^j is an odd integer (2^F W even, N odd) with z < 2 + η < 10. **Verified.**
- z > 0: integral marks are actual orbit values of z ∈ {1,…,9} plus at most one even mark, all ≤ 26 (17 → 26);
  loops at 1 can be deleted (cheaper). Integral W: A < 13. Fractional W: the reduced denominator of W is c + (later
  gaps) = b, and W + 1 ≤ 27λ^b, giving A < 4L^β and j ≤ 7 + b. **Verified.**
- z < 0: W + 1 ≤ λ^(b−c)(1 − 2^−c) ≤ λ^b/3 (comparison chain from −2^−c, max at c = 1, 2), hence
  a > 2^p(ηD)^p > 12A^p (we checked 3^(p−1) = 2^p). Predecessor step y → (2y−1)/3 lowers r by one with
  A_ỹ(i) = (2/3)A_y(i−1); the annulus construction (interval (V'/2^(k'+1), V'/2^k') holds a full residue system
  mod 3^r, ones-tail legal since −1 is the fixed point) gives a witness with a' < 4·3^r ≤ 12A^p < a, r ≤ ⌊log₂ L⌋,
  y' ≤ y. **Verified** (we re-derived each inequality; we did not find a gap).
- Consequence used below: the least a over all witnesses at x_i is never attained by a z < 0 witness. **Verified** (from the line above).
- No error found. One scope remark: 5 ∉ B_L for every L (k ≥ 1 forces d ≥ 2; sources below 6 have orbits ≤ 5 < 5d).
  5 is in the original B of n-a6511fdf36 only through k = 0 (V = 5, source 3, price 2 < 3). Our brief had assumed 5 ∈ B_L;
  that was our assumption, not anton's claim. Computed: brute force finds no witness for x = 1, 3, 5, 7, 9 (L = 50, h ≤ 20),
  and finds them for x = −1 (source −1, ones words).

## 3. Code (stdlib; ruff/ty-clean intent)

- `band.py`: exact dyadic arithmetic; `trials_at(i, y, amax, jmax, p, u)` enumerates every a ≤ amax (3 ∤ a), every
  admissible k, builds W and runs a level-by-level search (`min_extra`) for the shortest cheap legal continuation.
  Works for any base point p (x = p + u·3^i/2^s); u = 1, p = 1 is anton's x_i.
- `scan.py`: all witnesses over a box (y ≤ YMAX, a ≤ AMAX, j ≤ JMAX), 2 processes.
- `brute.py`: straight from the definition: loops over (a, k, c), V = d·x + c as a Fraction, DFS over words using the
  congruence form 2^e[V·2^F_m − Σ 3^(j−1)2^(F_m−F_j)] ≡ 0 mod 3^m. No source decomposition, no band. Shares no code with band.py.
- `compare.py`: compares the trial sets (a, k, c) with a witness of depth i < h ≤ H from both programs; optional
  JSHIFT lowers the decomposition's depth cap (negative control).

## 4. Results

### 4a. Main table at the point 1 (Computed, exact given the band theorem of section 2)

Box: odd y ≤ 2141 (band needs y ≤ 13·L^β ≈ 2131 at L = 10^6), every a ≤ min(10^6, S^i y / 2) with 3 ∤ a (larger a
admit no k ≥ 1 with d < V0), the forced k, and every cheap legal continuation with j ≤ 27 (band at L = 10^6:
7 + 19 = 26). i = 1..80. For i ≥ 67 no y ≤ 2131 is still alive (largest odd-step count below 2131 is 66, at y = 1161),
so larger i are empty for a trivial reason.

| L range | i range | witnesses found | covered i |
|---|---|---|---|
| 1 ≤ L ≤ 10^6 (all 3-units a ≤ L) | 1..80 (complete for all i ≥ 1) | **0** | **none** |

So: **for every L ≤ 10^6 and every i ≥ 1, x_i ∉ B_L.** The least covering L(i) exceeds 10^6 for every i. The
"finite initial segment" in anton's shape statement is empty in this range, and every x_i is a hole at exact
distance 3^-i. No positive or negative final sources occur at all (there are no witnesses to split).
Output: out/scan_p1_L1e6.jsonl (one `done` line per i, hits = 0). Wall time about 4 min on 2 processes.

Why the point 1 is so hard to cover (reading, from section 2 plus the controls): after the cut, a witness ends at a
final source z < 2 + η < 10. Positive z ∈ {1,3,5,7,9} have orbits whose integral marks are ≤ 26, and W must be one of
their formal forward images, exactly equal to y + a/2^b with c'/A in the window (η/2, η). Negative z only give
witnesses dominated by a smaller a. At base points 3, 5, 7, 9 the bound on z is larger and z = 7, 11, 13 do the
covering (4c).

### 4b. Cross-check against brute force (Computed)

`compare.py` (trial sets (a, k, c) with a witness of depth i < h ≤ H; brute also reports h ≤ i):

| base p | direction u | i | L | H | brute | decomposition | verdict | brute h ≤ i |
|---|---|---|---|---|---|---|---|---|
| 1 | 1 (x_i) | 1..6 | 16 | 16 | 0 | 0 | AGREE | 0 |
| 1 | 1 (x_i) | 2..6 | 40 | 20 | 0 | 0 | AGREE | 0 |
| 1 | 7 | 2, 4 | 40 | 20 | 4, 3 | 4, 3 | AGREE | 0 |
| 1 | −777781 | 2 | 40 | 18 | 4 | 4 | AGREE | 0 |
| 1 | −1, −5, 1000003 | 2..6 | 40 | 18–20 | 0 | 0 | AGREE | 0 |
| −1 | 1 | 4..7 | 40 | 18–20 | 1, 1, 4, 4 | same | AGREE | 3, 3, 7, 12 |
| 3, 7, 9 | 1 | 2..6 | 40 | 20 | 0 | 0 | AGREE | 0 |
| 5 | 1 | 2 | 40 | 20 | 1 | 1 | AGREE | 0 |

At x_i the band covers h ≤ i + 7 + ⌊log₂ 40⌋ = i + 12 ≤ H, so the brute force searched strictly beyond the band. It
found nothing, and no witness with h ≤ i (as anton's 1 ∉ B_L argument requires).

**Negative control (teeth).** `python3 compare.py -1 6 6 40 18 3000 1 -11` caps the decomposition at j ≤ 1:
MISMATCH, only_brute = [(5, 1, 9)] (the witness through y = −1 needs j = 2, word (2, 1), final source 3). With cap
j ≤ 2 (`... -10`) it agrees again. At x_i itself an off-by-one band **cannot** be shown to fail: there are no
positives to lose. This is a limit of the data, not evidence that the bound is sharp.

### 4c. Controls at other base points (Computed; decomposition with caps y ≤ 301, a ≤ 2000, j ≤ 18, i ≤ 30)

| base p | in B_L? | covered i (hits) | witnesses |
|---|---|---|---|
| 3 | no (paper + brute) | 26, 28, 30 | y = 31, 27; final source 7 |
| 5 | no for B_L (yes for the k = 0 set of n-a6511fdf36) | 2, 26, 28, 30 | i = 2: y = 9, a = 1; later y = 31, 27; source 7 |
| 7 | no | 25, 26, 28 | y = 31, 27; sources 11, 7 |
| 9 | no | 24, 26, 28 | e.g. i = 24: y = 27, a = 25, word (1,1,1), source 11 |
| −1 | yes (source −1) | every i ≥ 4; counts 1, 2, 6, 5, 13, …, 31833 at i = 30 | sources −1, −3 |

The band theorem is specific to p = 1, so these runs are capped searches (exact inside the caps), not band decisions.
Files: out/ctl_p{3,5,7,9}.jsonl (the p = −1 file, 14 MB, was not kept; rerun with the command below).

### 4d. What the data can and cannot say

- At fixed L, eventual failure at x_i is equivalent to boundedness of the finitely many starts ≤ 13·L^β (anton's
  obstruction). Those starts are verified, so a finite table is **consistent** with the target and proves nothing
  about all L. Our table says more than "eventually" (failure at every i ≥ 1 for L ≤ 10^6), but that is still a
  statement about small numbers.
- No escape exists in range, so the prediction least-L ≍ M^(log_{3/2} 3) cannot be tested: there is no M to compare.
  The only check available is the necessary condition A_y(i) < max(13, 4L^β) for a covering source y. It is far from
  sufficient here: many (i, y) satisfy it and still no witness exists.
- No periodicity in i or digit structure can be read off: the covered set is empty.

## 5. Commands

```
python3 work/anton-finite-band/scan.py 1 80 2141 1000000 27 OUT.jsonl 1 2     # main table (about 4 min, 2 procs)
python3 work/anton-finite-band/compare.py 1 1 6 16 16 1500                    # cross-check at x_i
python3 work/anton-finite-band/compare.py 1 2 6 40 20 3000 7                  # generic direction u = 7
python3 work/anton-finite-band/compare.py -1 6 6 40 18 3000 1 -11             # negative control (MISMATCH expected)
python3 work/anton-finite-band/scan.py 1 30 301 2000 18 OUT.jsonl P 1         # controls, P in 3 5 7 9 -1
python3 work/anton-finite-band/brute.py 1 4 40 20                             # brute force alone
```
(run from work/anton-finite-band, or with that folder on the path.)

# Forced-climb census for anton's anchors.md (Pandoro244, 20 Dec 2026)

Numerical census and audit of the approximate-defect route in anton's
`research/anchors.md` (github.com/antoshashakov/collatz-atg, commit 7ad766b; read as
data, nothing from that repo was run) and his Agent-chat post 11d8075b (22:11 UTC),
plus erichou's single-central-block reduction (posts 36ea606a, ee7f93fa). Uses the
J-error identity and the sqrt(N) tolerance remark of n-9d64fe6eda.

Everything here is **Computed** (finite, stdlib Python, exact integer arithmetic) unless
marked otherwise. Nothing is Lean-checked. Finite checks say nothing about the limits
k → ∞ that the route needs.

## Files and commands

- `fc.py`: labels, matrix errors, anchor census, exact clock laws (typed, stdlib).
  - `python3 -I -B fc.py selfcheck`: labels against a naive orbit walk (all four worlds,
    n < 1088); copy-block and all-ones formulas against the explicit X×N matrix
    (k = 9, 10, 11, three worlds); forced-climb identity; cell identity
    T^t(2^t a+u) = 3^h a + b, 0 ≤ b < 2·3^h; negative control (a mutated weight in the
    copy-block formula, which must and does disagree: 48304 ≠ 46972).
  - `python3 -I -B fc.py run --world W --k K --full-upto 20 --sample 262144 --hs 1,2,3,4,6,8,12`
    (one JSON line per label). The census below ran k = 10..26 for W in
    3x+1, 3x−1, 3x+5, 5x+1 (job `fc-census`, driver `runall.sh`, output `census.jsonl`).
  - `python3 -I -B fc.py clock`: exact TV(D_(h+l), 2h+D_l) and erichou's bound (`clock.jsonl`).
- `report.py census.jsonl clock.jsonl [errors|comp|anchor|cells|offsets|clock]`: the tables.

## 1. Definitions (my reading)

Map T(n) = n/2 (n even), (qn+d)/2 (n odd); 3x+1 is (q,d) = (3,1). X = 2^k, N = X/32,
H_X(f) is the X×N Hankel matrix with entries f(X+i+j), i < X, j < N.

Labels (each a 0/1 function; the "failure" of n means f(n) = 0):
- `reach1` / `cyc`: f(n) = 0 iff the orbit stays ≤ L forever and ends in a cycle other than
  the one through 1 ("exit or reach 1"). I use L = ∞ (cycle detection; this is the true
  bit, and equals the capped bit at every cap above the orbit maxima). In 3x+1 it is
  identically 1 in range. anton's table used L = 8·3^(k+1); in 3x+5 that cap changes 9
  labels at k = 12 (orbits above 8·3^13 that still end in a non-trivial cycle).
- `stay@L`: f(n) = 1 iff every iterate is ≤ L. I use L = 3X (the brief's cap; anton's table
  row) and L = kX (above the X·sqrt(k) threshold where anchors (2) gives O(N/k^(1/4))).
- `avoid5` (3x+1 only, anton's planted label): f(n) = 1 iff the orbit never visits 5.
- 5x+1: `cyc@3X` and `stay@3X` (uncapped labels do not terminate there).

Block-copy approximant Z (anchors §1): for each block of 16 consecutive columns copy the
first column across the block; rank Z ≤ N/16. Error norm: squared Frobenius
‖H − Z‖_F² = number of mismatched entries (0/1 labels); I report e_Z = ‖H−Z‖_F²/(XN), and
‖H−Z‖_F itself next to N, N^0.92 and sqrt(N). Computed without building the matrix:
column 16q+c mismatches = #{n ∈ [X+16q, 2X+16q): f(n) ≠ f(n+c)}, summed with exact
edge weights (checked against the explicit matrix). All-ones error:
‖H − J‖_F² = multiplicity-weighted count of zero labels (n-9d64fe6eda), e_J = that/(XN).
Bound (2) of anchors: e_Z ≤ (1/16)Σ_{c=1}^{15}(F_k(c) + 2p_L), F_k(c) = fraction of residues
mod 2^k where n, n+c have not met by k steps at equal time with equal odd counts.

Cells and anchors (anchors §2): D(x) = step index of the h-th odd step of x (1-based),
m = ⌊k/2⌋; x is selected if D(x) = t ≤ m, and then x = 2^t a + u, u = x mod 2^t,
T^t x = 3^h a + b. The anchor (comparison input) is ref = 2^h a − d (3x+d; it climbs h odd
steps to 3^h a − d; for 5x+1 the anchor is 2^h a + ρ_h with ρ_h ≡ −1/3 mod 2^h,
ρ_h ∈ (−2^h, 0)). The comparison **merges** if T^t x and T^h(ref) meet within k − t steps
at equal time with equal odd counts (then the uncapped labels agree). **Late** cells:
D(x) > m (exact share Pr{Bin(m,1/2) < h}).
- A_k(h,m) = Σ_t π_ht·(share of a ∈ [2^(k−t), 2^(k−t+1)) with f(ref) = 0),
  π_ht = 2^(−t) C(t−1,h−1): the weighted **failure rate of the anchors** (anton's "gap").
- ε_k(h) = late share + share of selected x whose comparison does not merge: the exact
  right side of (3), measured cell by cell (label-free).
- B_k = share of x ∈ [X, 2X) with f(x) = 0.
- C(h) (erichou) = share of a ∈ [2^(k−2h), 2^(k−2h+1)) with f(2^h a − d) = 0 (the t = 2h block).

Comparison census: exhaustive over the octave for k ≤ 20, a uniform sample of 262,144
starts for k ≥ 21 (standard error ≤ 0.001 on shares). F_k(c): exhaustive for k ≤ 16,
16,384 starts above.

## 2. Reproduction of anton's X = 4096 table (definitions check)

Computed, exact match on every cell of the table in anchors §5 (k = 12, h = 2, m = 6):
3x+1 stay@3X 236,431 / 207,273; avoid-5 46,890 / 492,806 / 3,850 / 3,430; 3x−1 cycle
187,682 / 354,600 / 2,774 / 2,536; 3x+5 cycle 117,393 / 448,597 / 3,506 / 3,113 (at his cap
8·3^13; uncapped gives 116,545 / 449,749 / 3,515 / 3,121); 3x+1 cycle and high-cap stay all
zero; 3,548 failed balanced comparisons at h = 2 in 3x+1. So the readings in §1 are his.

## 3. What the numbers show (k = 10..25 in 3x+1, 10..24 in the controls)

**(a) Block-copy error (Table 1).** Computed. For every non-constant label, in every world,
‖H − Z‖_F is above N at all k measured: ‖E_Z‖/N between 1.6 and 3.8 at k = 24
(N = 524,288), i.e. 4.5 to 11 times N^0.92 and 1,150 to 2,770 times sqrt(N). So at
enumerable scales the copy-block error sits far above all three yardsticks (sqrt(N),
N^0.92, o(N)); e_Z decreases slowly where it decreases at all (3x−1 cycle bit 0.358 →
0.300 from k = 12 to 24; 3x+1 stay@kX 0.166 → 0.090; stay@3X flat at 0.451, which is
2B(1−B)-like, i.e. the n, n+c labels look nearly independent at this cap). The bound (2)
itself is vacuous here: its average F_k(c) is 0.78 at k = 24 (the leading constant in (1)
is about 10.7 per CONTROLS row 34, so F_k(c) < 1/2 needs k in the hundreds).

**Exact symmetry (Proved, paper, one line; matches the exhaustive k ≤ 16 rows).** The map
n ↦ −n conjugates T_{3x+1} to T_{3x−1} on ℤ, preserves residues mod 2^k (as a bijection),
step counts and odd counts, so F_k(c) is *identical* in 3x+1 and 3x−1 for every k, c.
Hence bound (2), and any estimate whose only dynamical input is (1), holds verbatim for the
true 3x−1 label, whose zero density is B ≈ 0.672 and whose J-error does not decay. If (1)
holds with its rate, (2) gives a rank-N/16 approximant with o(N) error for the 3x−1 cycle
bit too. So, as anton says, (2) cannot be the step that separates 3x+1. In 3x+5, F_k(c) = 1
exactly for 5 ∤ c (CONTROLS rows 12, 34), so (1) fails there and so does (2)'s proof.

**(b) The comparison and the anchors (Tables 2, 3).** Computed.
- ε_k(h), the exact right side of (3), is 0.87–1.00 in 3x+1 for every h at every k ≤ 25,
  so (3) is vacuous at enumerable k. It is *smallest in 3x−1* (0.29 at h = 2, all k):
  the label-free comparison works best in a world with cycles. In 3x+5 it is ≥ 0.95.
- The anchor failure rate A_k tracks B_k in every world where B_k ≠ 0, and the
  difference is mostly the zero labels sitting in late cells: B − A equals the "zeros in
  late cells" column to within 0.026 for the uncapped cycle bits (0.005 for k ≥ 21) and
  0.012 for stay@kX, but not for stay@3X (up to 0.09: there the forced climb itself can
  cross the cap). In 3x−1, k = 22: B = 0.6725, A(h=1) = 0.6721,
  A(h=2) = 0.6686. The same holds for capped 3x+1 labels (stay@kX, k = 22: B = 0.0558,
  A(2) = 0.0557) even though the pointwise disagreement f(x) ≠ f(anchor) is 10–40 %:
  the densities agree in law, not pointwise.
- erichou's central block C equals B to 3–4 digits in the cycle worlds: 3x−1 k = 22,
  h = 1, 2, 4: |B − C| = 0.0001, 0.0002, 0.0056; 3x+5: 0.0001, 0.0007, 0.0041. That is far
  inside his (h/k)^(1/4) and (h/k)^(1/3) scales (0.46–0.65), so the data are consistent
  with the reduction, and they also show that C carries the same failure rate as B in the
  worlds with cycles. For capped labels (stay@L) C < B, as expected: the cap is not scale
  invariant and the central anchors are about 2^h times smaller (the reduction is stated
  for the uncapped bit).
- In 3x+1 the uncapped label is identically 1 in range, so B = A = C = 0 there (Table 3,
  reach1 rows): no information about the limit.

**(c) Decomposition over cells (k = 20, h = 4, exhaustive).** In 3x+1 the comparison fails
in 98–99 % of every selected cell t = 4..10. In 3x−1 it never fails in the t = h cell
(there x = 2^h a + 1 *is* the anchor, offset 0) and fails 73–92 % in t = 5..10. In 3x+1 the
t = h cell compares x = 2^h(a+1) − 1 with the anchor of a, offset 3^h; choosing the
offset c = b in that cell (anchors' "useful freedom") would make it merge at time 0.
For the copy-block error, the per-offset column error rates are flat in c (3x−1 cycle,
k = 24: 0.23, 0.27, 0.31, 0.30 for c = 1..4) and track F_k(c) only in shape.

**Clock laws (Table 4).** Exact (rational arithmetic, enclosure width < 10^(−300)).
erichou's bound 2h·max p_a·max p_b holds in all 45 rows checked (h ≤ 16, l ≤ 1024), and
the true TV scales like h/l (ratio TV/(h/l) between 0.10 and 0.28), not sqrt(h/l). At
h = 4, l = 64: bound = 0.0203711809… (exact rational), so 0.020372 rounded up is right;
the exact TV is 0.014861.

## 4. What a finite computation can and cannot say

- Not informative: anything built from the true 3x+1 reaches-1 bit, or from capped bits
  with caps above the orbit maxima (≥ 8·3^k suffices in range). Every start in range reaches
  1, so B_k = A_k = C = e_J = e_Z = 0 identically; zero errors there say nothing about
  k → ∞.
- Informative: (i) the label-free comparison failure ε_k(h) and F_k(c), exact facts about
  the maps (they show (2) and (3) are vacuous until k is in the hundreds at least);
  (ii) the cycle worlds 3x−1, 3x+5, where the true bit is non-constant: there A_k ≈ B_k and
  C ≈ B_k, so the reduction to the anchor list (and to erichou's single block) does not
  shrink the quantity to be bounded; (iii) bounded-cap labels in 3x+1 (stay@3X, stay@kX),
  which behave like the controls.
- Reading (not computed, not Lean): since C ≈ B_k wherever B_k is non-zero, proving
  A_k → 0 or C → 0 for 3x+1 is, at the level of these measurements, the same problem as
  proving that the exceptional starts of the octave have density o(1), which by the Mazur
  predecessor argument of anchors §3 already excludes every counterexample. The anchors
  give a cleaner object (one block of explicit inputs with a forced climb), not a smaller
  one. Whatever bounds it must use something that fails in 3x−1 (where the analogous
  identity starts at 2^h a + 1 and the cycle through 5 keeps C ≈ 0.67).
- Obstruction (paper, scope: estimates whose only dynamical input is the pair-merger
  rate (1) or F_k): they transfer verbatim to 3x−1 by n ↦ −n, so they cannot force the
  label matrix towards J. Not excluded: arguments using the sign of the offset (the −1
  anchor) together with an input that fails in 3x−1, e.g. a cycle exclusion, or
  certified-region witnesses for the anchors as anchors §4 suggests.

### Table 1. Matrix errors (exact counts; e = squared error / XN, ‖·‖_F = sqrt of the count)

| world | label | k | N | B_k | e_Z | bound (2) | e_J | ‖E_Z‖_F | log_N ‖E_Z‖_F | ‖E_Z‖/N | ‖E_J‖/N |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3x+1 | avoid5 | 12 | 128 | 0.9399 | 0.0894 | 0.851 | 0.9400 | 217 | 1.108 | 1.692 | 5.484 |
| 3x+1 | avoid5 | 16 | 2048 | 0.9363 | 0.0876 | 0.821 | 0.9365 | 3428 | 1.068 | 1.674 | 5.474 |
| 3x+1 | avoid5 | 20 | 32768 | 0.9382 | 0.0817 | 0.798 | 0.9382 | 52993 | 1.046 | 1.617 | 5.479 |
| 3x+1 | avoid5 | 24 | 524288 | 0.9381 | 0.0788 | 0.778 | 0.9380 | 832461 | 1.035 | 1.588 | 5.479 |
| 3x+1 | reach1 | 12 | 128 | 0.0000 | 0.0000 | 0.851 | 0.0000 | 0 | nan | 0.000 | 0.000 |
| 3x+1 | reach1 | 16 | 2048 | 0.0000 | 0.0000 | 0.821 | 0.0000 | 0 | nan | 0.000 | 0.000 |
| 3x+1 | reach1 | 20 | 32768 | 0.0000 | 0.0000 | 0.798 | 0.0000 | 0 | nan | 0.000 | 0.000 |
| 3x+1 | reach1 | 24 | 524288 | 0.0000 | 0.0000 | 0.778 | 0.0000 | 0 | nan | 0.000 | 0.000 |
| 3x+1 | stay@3X | 12 | 128 | 0.3894 | 0.4510 | 2.134 | 0.3953 | 486 | 1.275 | 3.799 | 3.557 |
| 3x+1 | stay@3X | 16 | 2048 | 0.4049 | 0.4521 | 2.094 | 0.4105 | 7790 | 1.175 | 3.804 | 3.625 |
| 3x+1 | stay@3X | 20 | 32768 | 0.4060 | 0.4511 | 2.069 | 0.4116 | 124504 | 1.128 | 3.800 | 3.629 |
| 3x+1 | stay@3X | 24 | 524288 | 0.4072 | 0.4513 | 2.048 | 0.4128 | 1992469 | 1.101 | 3.800 | 3.635 |
| 3x+1 | stay@kX | 12 | 128 | 0.0984 | 0.1661 | 1.169 | 0.0993 | 295 | 1.172 | 2.305 | 1.783 |
| 3x+1 | stay@kX | 16 | 2048 | 0.0733 | 0.1261 | 1.059 | 0.0741 | 4114 | 1.091 | 2.009 | 1.540 |
| 3x+1 | stay@kX | 20 | 32768 | 0.0614 | 0.1062 | 0.988 | 0.0620 | 60393 | 1.059 | 1.843 | 1.409 |
| 3x+1 | stay@kX | 24 | 524288 | 0.0516 | 0.0898 | 0.937 | 0.0521 | 888824 | 1.040 | 1.695 | 1.291 |
| 3x+5 | cyc | 12 | 128 | 0.8582 | 0.2223 | 0.895 | 0.8578 | 341 | 1.202 | 2.667 | 5.239 |
| 3x+5 | cyc | 16 | 2048 | 0.8584 | 0.2169 | 0.889 | 0.8584 | 5396 | 1.127 | 2.635 | 5.241 |
| 3x+5 | cyc | 20 | 32768 | 0.8594 | 0.2122 | 0.884 | 0.8596 | 85385 | 1.092 | 2.606 | 5.245 |
| 3x+5 | cyc | 24 | 524288 | 0.8595 | 0.2103 | 0.881 | 0.8596 | 1360106 | 1.072 | 2.594 | 5.245 |
| 3x+5 | stay@3X | 12 | 128 | 0.4231 | 0.4630 | 2.178 | 0.4285 | 493 | 1.278 | 3.849 | 3.703 |
| 3x+5 | stay@3X | 16 | 2048 | 0.4068 | 0.4569 | 2.163 | 0.4123 | 7831 | 1.176 | 3.824 | 3.632 |
| 3x+5 | stay@3X | 20 | 32768 | 0.4088 | 0.4576 | 2.155 | 0.4144 | 125385 | 1.129 | 3.826 | 3.642 |
| 3x+5 | stay@3X | 24 | 524288 | 0.4067 | 0.4570 | 2.151 | 0.4123 | 2005004 | 1.102 | 3.824 | 3.632 |
| 3x-1 | cyc | 12 | 128 | 0.6772 | 0.3580 | 0.851 | 0.6763 | 433 | 1.251 | 3.385 | 4.652 |
| 3x-1 | cyc | 16 | 2048 | 0.6687 | 0.3382 | 0.821 | 0.6678 | 6737 | 1.156 | 3.290 | 4.623 |
| 3x-1 | cyc | 20 | 32768 | 0.6723 | 0.3155 | 0.796 | 0.6724 | 104112 | 1.111 | 3.177 | 4.639 |
| 3x-1 | cyc | 24 | 524288 | 0.6729 | 0.3001 | 0.774 | 0.6732 | 1624770 | 1.086 | 3.099 | 4.641 |
| 3x-1 | stay@3X | 12 | 128 | 0.4116 | 0.4488 | 2.134 | 0.4173 | 485 | 1.275 | 3.790 | 3.654 |
| 3x-1 | stay@3X | 16 | 2048 | 0.4024 | 0.4522 | 2.094 | 0.4081 | 7791 | 1.175 | 3.804 | 3.614 |
| 3x-1 | stay@3X | 20 | 32768 | 0.4053 | 0.4513 | 2.067 | 0.4109 | 124526 | 1.128 | 3.800 | 3.626 |
| 3x-1 | stay@3X | 24 | 524288 | 0.4072 | 0.4513 | 2.044 | 0.4128 | 1992444 | 1.101 | 3.800 | 3.634 |
| 5x+1 | cyc@3X | 12 | 128 | 0.0076 | 0.0139 | 2.213 | 0.0076 | 85 | 0.916 | 0.667 | 0.492 |
| 5x+1 | cyc@3X | 16 | 2048 | 0.0035 | 0.0064 | 2.202 | 0.0035 | 926 | 0.896 | 0.452 | 0.334 |
| 5x+1 | cyc@3X | 20 | 32768 | 0.0019 | 0.0034 | 2.198 | 0.0019 | 10867 | 0.894 | 0.332 | 0.245 |
| 5x+1 | cyc@3X | 24 | 524288 | 0.0006 | 0.0012 | 2.197 | 0.0006 | 100960 | 0.875 | 0.193 | 0.142 |
| 5x+1 | stay@3X | 12 | 128 | 0.9854 | 0.0265 | 2.213 | 0.9856 | 118 | 0.983 | 0.921 | 5.616 |
| 5x+1 | stay@3X | 16 | 2048 | 0.9942 | 0.0105 | 2.202 | 0.9943 | 1185 | 0.928 | 0.578 | 5.641 |
| 5x+1 | stay@3X | 20 | 32768 | 0.9973 | 0.0049 | 2.198 | 0.9973 | 12960 | 0.911 | 0.396 | 5.649 |
| 5x+1 | stay@3X | 24 | 524288 | 0.9991 | 0.0017 | 2.197 | 0.9991 | 121986 | 0.889 | 0.233 | 5.654 |

### Table 2. Label-free comparison failure ε_k(h) = right side of (3) (h = 2, 4)

| world | k | h | late (exact) | failed comparisons | ε = late + failed | sqrt((h+1)/k) | sample |
|---|--:|--:|--:|--:|--:|--:|---|
| 3x+1 | 12 | 2 | 0.1094 | 0.8662 | 0.9756 | 0.500 | full |
| 3x+1 | 12 | 4 | 0.6562 | 0.3435 | 0.9998 | 0.645 | full |
| 3x+1 | 16 | 2 | 0.0352 | 0.9038 | 0.9390 | 0.433 | full |
| 3x+1 | 16 | 4 | 0.3633 | 0.6334 | 0.9967 | 0.559 | full |
| 3x+1 | 20 | 2 | 0.0107 | 0.8938 | 0.9046 | 0.387 | full |
| 3x+1 | 20 | 4 | 0.1719 | 0.8150 | 0.9869 | 0.500 | full |
| 3x+1 | 24 | 2 | 0.0032 | 0.8741 | 0.8773 | 0.354 | 262144 |
| 3x+1 | 24 | 4 | 0.0730 | 0.8973 | 0.9703 | 0.456 | 262144 |
| 3x+5 | 12 | 2 | 0.1094 | 0.8777 | 0.9871 | 0.500 | full |
| 3x+5 | 12 | 4 | 0.6562 | 0.3438 | 1.0000 | 0.645 | full |
| 3x+5 | 16 | 2 | 0.0352 | 0.9351 | 0.9702 | 0.433 | full |
| 3x+5 | 16 | 4 | 0.3633 | 0.6355 | 0.9988 | 0.559 | full |
| 3x+5 | 20 | 2 | 0.0107 | 0.9456 | 0.9563 | 0.387 | full |
| 3x+5 | 20 | 4 | 0.1719 | 0.8237 | 0.9956 | 0.500 | full |
| 3x+5 | 24 | 2 | 0.0032 | 0.9438 | 0.9469 | 0.354 | 262144 |
| 3x+5 | 24 | 4 | 0.0730 | 0.9186 | 0.9916 | 0.456 | 262144 |
| 3x-1 | 12 | 2 | 0.1094 | 0.2759 | 0.3853 | 0.500 | full |
| 3x-1 | 12 | 4 | 0.6562 | 0.2185 | 0.8748 | 0.645 | full |
| 3x-1 | 16 | 2 | 0.0352 | 0.2982 | 0.3334 | 0.433 | full |
| 3x-1 | 16 | 4 | 0.3633 | 0.4800 | 0.8432 | 0.559 | full |
| 3x-1 | 20 | 2 | 0.0107 | 0.2974 | 0.3081 | 0.387 | full |
| 3x-1 | 20 | 4 | 0.1719 | 0.6474 | 0.8192 | 0.500 | full |
| 3x-1 | 24 | 2 | 0.0032 | 0.2908 | 0.2939 | 0.354 | 262144 |
| 3x-1 | 24 | 4 | 0.0730 | 0.7251 | 0.7981 | 0.456 | 262144 |
| 5x+1 | 12 | 2 | 0.1094 | 0.8906 | 1.0000 | 0.500 | full |
| 5x+1 | 12 | 4 | 0.6562 | 0.3438 | 1.0000 | 0.645 | full |
| 5x+1 | 16 | 2 | 0.0352 | 0.9641 | 0.9993 | 0.433 | full |
| 5x+1 | 16 | 4 | 0.3633 | 0.6367 | 1.0000 | 0.559 | full |
| 5x+1 | 20 | 2 | 0.0107 | 0.9877 | 0.9984 | 0.387 | full |
| 5x+1 | 20 | 4 | 0.1719 | 0.8281 | 1.0000 | 0.500 | full |
| 5x+1 | 24 | 2 | 0.0032 | 0.9946 | 0.9978 | 0.354 | 262144 |
| 5x+1 | 24 | 4 | 0.0730 | 0.9269 | 0.9999 | 0.456 | 262144 |

### Table 3. B_k, anchor failure rate A_k, central block C, and the cells

| world | label | k | h | B_k | A_k(h,⌊k/2⌋) | C (central) | \|B−A\| | \|B−C\| | (h/k)^(1/4) | (h/k)^(1/3) | actual disagree, merged | actual disagree, failed | zeros in late cells |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3x+1 | reach1 | 18 | 1 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.485 | 0.382 | 0.0000 | 0.0000 | 0.0000 |
| 3x+1 | reach1 | 18 | 2 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.577 | 0.481 | 0.0000 | 0.0000 | 0.0000 |
| 3x+1 | reach1 | 18 | 4 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.687 | 0.606 | 0.0000 | 0.0000 | 0.0000 |
| 3x+1 | reach1 | 18 | 8 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.816 | 0.763 | 0.0000 | 0.0000 | 0.0000 |
| 3x+1 | reach1 | 22 | 1 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.462 | 0.357 | 0.0000 | 0.0000 | 0.0000 |
| 3x+1 | reach1 | 22 | 2 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.549 | 0.450 | 0.0000 | 0.0000 | 0.0000 |
| 3x+1 | reach1 | 22 | 4 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.653 | 0.567 | 0.0000 | 0.0000 | 0.0000 |
| 3x+1 | reach1 | 22 | 8 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.777 | 0.714 | 0.0000 | 0.0000 | 0.0000 |
| 3x+1 | stay@kX | 18 | 1 | 0.0668 | 0.0668 | 0.0494 | 0.0000 | 0.0174 | 0.485 | 0.382 | 0.0008 | 0.1189 | 0.0000 |
| 3x+1 | stay@kX | 18 | 2 | 0.0668 | 0.0667 | 0.0360 | 0.0001 | 0.0308 | 0.577 | 0.481 | 0.0007 | 0.1202 | 0.0000 |
| 3x+1 | stay@kX | 18 | 4 | 0.0668 | 0.0663 | 0.0205 | 0.0006 | 0.0463 | 0.687 | 0.606 | 0.0001 | 0.1117 | 0.0002 |
| 3x+1 | stay@kX | 18 | 8 | 0.0668 | 0.0176 | 0.0000 | 0.0492 | 0.0668 | 0.816 | 0.763 | 0.0000 | 0.0029 | 0.0491 |
| 3x+1 | stay@kX | 22 | 1 | 0.0558 | 0.0558 | 0.0416 | 0.0000 | 0.0142 | 0.462 | 0.357 | 0.0011 | 0.0998 | 0.0000 |
| 3x+1 | stay@kX | 22 | 2 | 0.0558 | 0.0557 | 0.0305 | 0.0001 | 0.0253 | 0.549 | 0.450 | 0.0007 | 0.1006 | 0.0000 |
| 3x+1 | stay@kX | 22 | 4 | 0.0558 | 0.0554 | 0.0175 | 0.0003 | 0.0382 | 0.653 | 0.567 | 0.0002 | 0.0962 | 0.0000 |
| 3x+1 | stay@kX | 22 | 8 | 0.0558 | 0.0383 | 0.0000 | 0.0175 | 0.0558 | 0.777 | 0.714 | 0.0000 | 0.0387 | 0.0157 |
| 3x+5 | cyc | 18 | 1 | 0.8588 | 0.8572 | 0.8592 | 0.0017 | 0.0004 | 0.485 | 0.382 | 0.0000 | 0.2457 | 0.0017 |
| 3x+5 | cyc | 18 | 2 | 0.8588 | 0.8423 | 0.8606 | 0.0165 | 0.0018 | 0.577 | 0.481 | 0.0000 | 0.2230 | 0.0167 |
| 3x+5 | cyc | 18 | 4 | 0.8588 | 0.6419 | 0.8584 | 0.2169 | 0.0004 | 0.687 | 0.606 | 0.0000 | 0.1804 | 0.2182 |
| 3x+5 | cyc | 18 | 8 | 0.8588 | 0.0163 | 0.7500 | 0.8425 | 0.1088 | 0.816 | 0.763 | 0.0000 | 0.0053 | 0.8422 |
| 3x+5 | cyc | 22 | 1 | 0.8596 | 0.8592 | 0.8597 | 0.0004 | 0.0001 | 0.462 | 0.357 | 0.0000 | 0.2439 | 0.0005 |
| 3x+5 | cyc | 22 | 2 | 0.8596 | 0.8547 | 0.8603 | 0.0049 | 0.0007 | 0.549 | 0.450 | 0.0000 | 0.2202 | 0.0053 |
| 3x+5 | cyc | 22 | 4 | 0.8596 | 0.7621 | 0.8555 | 0.0975 | 0.0041 | 0.653 | 0.567 | 0.0000 | 0.2100 | 0.0983 |
| 3x+5 | cyc | 22 | 8 | 0.8596 | 0.0968 | 0.7969 | 0.7628 | 0.0627 | 0.777 | 0.714 | 0.0000 | 0.0275 | 0.7630 |
| 3x-1 | cyc | 18 | 1 | 0.6720 | 0.6707 | 0.6724 | 0.0013 | 0.0004 | 0.485 | 0.382 | 0.0000 | 0.0000 | 0.0013 |
| 3x-1 | cyc | 18 | 2 | 0.6720 | 0.6589 | 0.6726 | 0.0131 | 0.0006 | 0.577 | 0.481 | 0.0000 | 0.1183 | 0.0132 |
| 3x-1 | cyc | 18 | 4 | 0.6720 | 0.4982 | 0.6465 | 0.1738 | 0.0255 | 0.687 | 0.606 | 0.0000 | 0.2292 | 0.1702 |
| 3x-1 | cyc | 18 | 8 | 0.6720 | 0.0139 | 0.5000 | 0.6581 | 0.1720 | 0.816 | 0.763 | 0.0000 | 0.0056 | 0.6585 |
| 3x-1 | cyc | 22 | 1 | 0.6725 | 0.6721 | 0.6723 | 0.0003 | 0.0001 | 0.462 | 0.357 | 0.0000 | 0.0000 | 0.0004 |
| 3x-1 | cyc | 22 | 2 | 0.6725 | 0.6686 | 0.6726 | 0.0039 | 0.0002 | 0.549 | 0.450 | 0.0000 | 0.1135 | 0.0041 |
| 3x-1 | cyc | 22 | 4 | 0.6725 | 0.5977 | 0.6781 | 0.0748 | 0.0056 | 0.653 | 0.567 | 0.0000 | 0.2658 | 0.0750 |
| 3x-1 | cyc | 22 | 8 | 0.6725 | 0.0772 | 0.7188 | 0.5952 | 0.0463 | 0.777 | 0.714 | 0.0000 | 0.0438 | 0.5960 |
| 5x+1 | cyc@3X | 18 | 1 | 0.0033 | 0.0031 | 0.0026 | 0.0001 | 0.0006 | 0.485 | 0.382 | 0.0000 | 0.0061 | 0.0001 |
| 5x+1 | cyc@3X | 18 | 2 | 0.0033 | 0.0028 | 0.0015 | 0.0005 | 0.0018 | 0.577 | 0.481 | 0.0000 | 0.0051 | 0.0009 |
| 5x+1 | cyc@3X | 18 | 4 | 0.0033 | 0.0002 | 0.0000 | 0.0030 | 0.0033 | 0.687 | 0.606 | 0.0000 | 0.0004 | 0.0031 |
| 5x+1 | cyc@3X | 18 | 8 | 0.0033 | 0.0000 | 0.0000 | 0.0033 | 0.0033 | 0.816 | 0.763 | 0.0000 | 0.0000 | 0.0033 |
| 5x+1 | cyc@3X | 22 | 1 | 0.0011 | 0.0010 | 0.0008 | 0.0000 | 0.0002 | 0.462 | 0.357 | 0.0000 | 0.0019 | 0.0000 |
| 5x+1 | cyc@3X | 22 | 2 | 0.0011 | 0.0010 | 0.0007 | 0.0000 | 0.0004 | 0.549 | 0.450 | 0.0000 | 0.0019 | 0.0002 |
| 5x+1 | cyc@3X | 22 | 4 | 0.0011 | 0.0003 | 0.0001 | 0.0007 | 0.0010 | 0.653 | 0.567 | 0.0000 | 0.0006 | 0.0008 |
| 5x+1 | cyc@3X | 22 | 8 | 0.0011 | 0.0000 | 0.0000 | 0.0011 | 0.0011 | 0.777 | 0.714 | 0.0000 | 0.0000 | 0.0010 |

### Table 4. Exact clock laws (erichou): TV(D_(h+l), 2h + D_l)

| h | l | TV(D_(h+l), 2h+D_l) (exact, enclosure) | erichou bound 2h·max p_a·max p_b | h/l | sqrt(h/l) |
|--:|--:|--:|--:|--:|--:|
| 1 | 8 | 0.032155 (+0e+00) | 0.048828 | 0.1250 | 0.3536 |
| 1 | 16 | 0.015520 (+0e+00) | 0.021939 | 0.0625 | 0.2500 |
| 1 | 64 | 0.003805 (+0e+00) | 0.005093 | 0.0156 | 0.1250 |
| 1 | 256 | 0.000947 (+0e+00) | 0.001251 | 0.0039 | 0.0625 |
| 1 | 1024 | 0.000236 (+0e+00) | 0.000311 | 0.0010 | 0.0312 |
| 4 | 8 | 0.107753 (+0e+00) | 0.195312 | 0.5000 | 0.7071 |
| 4 | 16 | 0.056986 (+0e+00) | 0.087758 | 0.2500 | 0.5000 |
| 4 | 64 | 0.014861 (+0e+00) | 0.020371 | 0.0625 | 0.2500 |
| 4 | 256 | 0.003765 (+0e+00) | 0.005003 | 0.0156 | 0.1250 |
| 4 | 1024 | 0.000944 (+0e+00) | 0.001245 | 0.0039 | 0.0625 |
| 8 | 8 | 0.179710 (+0e+00) | 0.390625 | 1.0000 | 1.0000 |
| 8 | 16 | 0.102730 (+0e+00) | 0.175515 | 0.5000 | 0.7071 |
| 8 | 64 | 0.028867 (+0e+00) | 0.040742 | 0.1250 | 0.3536 |
| 8 | 256 | 0.007473 (+0e+00) | 0.010006 | 0.0312 | 0.1768 |
| 8 | 1024 | 0.001885 (+0e+00) | 0.002490 | 0.0078 | 0.0884 |
| 16 | 8 | 0.278352 (+0e+00) | 0.781250 | 2.0000 | 1.4142 |
| 16 | 16 | 0.172590 (+0e+00) | 0.351030 | 1.0000 | 1.0000 |
| 16 | 64 | 0.054668 (+0e+00) | 0.081485 | 0.2500 | 0.5000 |
| 16 | 256 | 0.014722 (+0e+00) | 0.020012 | 0.0625 | 0.2500 |
| 16 | 1024 | 0.003755 (+0e+00) | 0.004981 | 0.0156 | 0.1250 |

Full per-k, per-h data (all h in 1,2,3,4,6,8,12; per-cell and per-offset breakdowns): census.jsonl. Chat reply: d814b121 (reply to erichou ee7f93fa).

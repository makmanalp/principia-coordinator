# Late-exit census for anton's layers.md (Pandoro250, 20 Dec 2026)

Target (anton, Agent chat 05fa7571, 23:07 UTC; `research/layers.md` §5 of
github.com/antoshashakov/collatz-atg, main, read as data, nothing run): show that only
o(XN) overlapping addresses survive k steps and then ever exit, at caps L ≥ 3X.

Everything below is **Computed** (stdlib Python, exact integers, exhaustive over the
window). Nothing is Lean-checked. A finite table says nothing about k → ∞.

## Readings (step 1)

- Map T(n) = n/2 or (qn+d)/2 (layers.md: T(2a+1) = 3a+2). X = 2^k, N = X/32.
- Overlapping addresses: the X·N Hankel entries (n, j), X ≤ n < 2X, 0 ≤ j < N, address
  x = n + j, so x carries multiplicity m(x) = min(x−X+1, N, 2X+N−1−x).
- Survive k steps then ever exit: max_{t≤k} T^t x ≤ L (P_k(x) = 1) and
  max_{t>k} T^t x > L. This is exactly the error of anton's "g = 1" stay construction
  beyond the mask cost (4): H − P_k = −P_k(x)(1 − b_L(T^k x)). Unambiguous here.
- S_k = Σ m(x) over late exits, E_k = Σ m(x) over early exits (first exit at t ≤ k,
  i.e. Σ_t M_t). Caps: 3X, kX, ⌊X^1.5⌋. Orbit sup computed with cycle detection (memo
  below 2^25, walk above, orbits above 2^44 counted as exits, above every cap used).

## Reproduction of layers.md §6 (X = 65536, N = 2048, L = 3X, stay bit): exact match

| map | width 16 | series (3), w = 32,128,256,256 | four corrections, w = 32,128×4 |
|---|---:|---:|---:|
| 3x+1 | 60,684,247 | 45,300,029 | 43,668,601 |
| 3x−1 | 60,697,577 | 44,892,887 | 43,263,591 |
| 3x+5 | 61,323,467 | 46,369,463 | 44,782,655 |

("seven bits in each of the first four corrections" read as w_1..w_4 = 128 starting at
bit t, w_0 = 32; rank 64 + 4·16 = 128.) All nine stay numbers match his table digit for
digit. Cycle rows not recomputed.

## Main table (step 2–3): S_k/XN and E_k/XN

gamma = 0.050044

### 3x+1

| k | S(3X)/XN | E(3X)/XN | S(kX)/XN | E(kX)/XN | S(X^1.5)/XN | E(X^1.5)/XN |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 0.25671 | 0.34711 | 0.03894 | 0.05725 | 0.02063 | 0.00879 |
| 11 | 0.02634 | 0.35383 | 0.03999 | 0.05684 | 0.03172 | 0.00537 |
| 12 | 0.03693 | 0.35841 | 0.04739 | 0.05194 | 0.01587 | 0.00293 |
| 13 | 0.03973 | 0.36438 | 0.05247 | 0.05131 | 0.00751 | 0.00146 |
| 14 | 0.04183 | 0.36607 | 0.03718 | 0.05070 | 0.00963 | 0.00104 |
| 15 | 0.04409 | 0.37180 | 0.03202 | 0.04780 | 0.00324 | 0.00055 |
| 16 | 0.03321 | 0.37733 | 0.02987 | 0.04422 | 0.00371 | 0.00037 |
| 17 | 0.03355 | 0.37775 | 0.02804 | 0.04457 | 0.00322 | 0.00023 |
| 18 | 0.02606 | 0.38185 | 0.02408 | 0.04343 | 0.00224 | 0.00012 |
| 19 | 0.02503 | 0.38507 | 0.02334 | 0.04067 | 0.00158 | 0.00006 |
| 20 | 0.02626 | 0.38536 | 0.02110 | 0.04091 | 0.00125 | 0.00004 |
| 21 | 0.02187 | 0.38880 | 0.01993 | 0.04002 | 0.00080 | 0.00002 |
| 22 | 0.02190 | 0.39025 | 0.01872 | 0.03764 | 0.00065 | 0.00001 |
| 23 | 0.02041 | 0.39158 | 0.01707 | 0.03740 | 0.00041 | 0.00001 |
| 24 | 0.01881 | 0.39401 | 0.01537 | 0.03675 | 0.00030 | 0.00000 |
fit 3x+1 cap 3X k=10..24: S/XN ~ k^-1.661 (rms 0.414) ; ~ X^-0.1422 (rms 0.432)
fit 3x+1 cap kX k=10..24: S/XN ~ k^-1.283 (rms 0.134) ; ~ X^-0.1168 (rms 0.113)
fit 3x+1 cap X^1.5 k=10..24: S/XN ~ k^-5.100 (rms 0.275) ; ~ X^-0.4570 (rms 0.231)
fit 3x+1 cap 3X k=14..24: S/XN ~ k^-1.566 (rms 0.066) ; ~ X^-0.1203 (rms 0.074)
fit 3x+1 cap kX k=14..24: S/XN ~ k^-1.551 (rms 0.023) ; ~ X^-0.1200 (rms 0.026)
fit 3x+1 cap X^1.5 k=14..24: S/XN ~ k^-5.764 (rms 0.208) ; ~ X^-0.4484 (rms 0.186)
fit 3x+1 cap 3X k=18..24: S/XN ~ k^-1.159 (rms 0.043) ; ~ X^-0.0808 (rms 0.040)
fit 3x+1 cap kX k=18..24: S/XN ~ k^-1.551 (rms 0.023) ; ~ X^-0.1077 (rms 0.018)
fit 3x+1 cap X^1.5 k=18..24: S/XN ~ k^-6.985 (rms 0.067) ; ~ X^-0.4838 (rms 0.051)
gamma = 0.050044

### 3x-1

| k | S(3X)/XN | E(3X)/XN | S(kX)/XN | E(kX)/XN | S(X^1.5)/XN | E(X^1.5)/XN |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 0.05920 | 0.33957 | 0.06693 | 0.06210 | 0.03638 | 0.00772 |
| 11 | 0.05872 | 0.35018 | 0.05365 | 0.06068 | 0.00928 | 0.00388 |
| 12 | 0.06246 | 0.35486 | 0.05970 | 0.05199 | 0.01064 | 0.00219 |
| 13 | 0.04437 | 0.36396 | 0.03694 | 0.05071 | 0.00697 | 0.00159 |
| 14 | 0.04874 | 0.36653 | 0.03384 | 0.05049 | 0.00599 | 0.00088 |
| 15 | 0.03480 | 0.37139 | 0.02974 | 0.04706 | 0.00566 | 0.00043 |
| 16 | 0.03126 | 0.37680 | 0.03216 | 0.04402 | 0.00528 | 0.00034 |
| 17 | 0.03409 | 0.37775 | 0.02702 | 0.04454 | 0.00319 | 0.00021 |
| 18 | 0.02850 | 0.38179 | 0.02545 | 0.04346 | 0.00279 | 0.00011 |
| 19 | 0.02500 | 0.38508 | 0.02659 | 0.04073 | 0.00175 | 0.00007 |
| 20 | 0.02557 | 0.38535 | 0.02350 | 0.04093 | 0.00118 | 0.00004 |
| 21 | 0.02324 | 0.38884 | 0.02123 | 0.04002 | 0.00079 | 0.00002 |
| 22 | 0.02269 | 0.39025 | 0.02009 | 0.03764 | 0.00055 | 0.00001 |
| 23 | 0.02223 | 0.39159 | 0.01810 | 0.03739 | 0.00042 | 0.00001 |
| 24 | 0.01876 | 0.39400 | 0.01592 | 0.03675 | 0.00028 | 0.00000 |
fit 3x-1 cap 3X k=10..24: S/XN ~ k^-1.408 (rms 0.087) ; ~ X^-0.1248 (rms 0.095)
fit 3x-1 cap kX k=10..24: S/XN ~ k^-1.511 (rms 0.093) ; ~ X^-0.1328 (rms 0.113)
fit 3x-1 cap X^1.5 k=10..24: S/XN ~ k^-4.808 (rms 0.336) ; ~ X^-0.4339 (rms 0.263)
fit 3x-1 cap 3X k=14..24: S/XN ~ k^-1.439 (rms 0.075) ; ~ X^-0.1102 (rms 0.083)
fit 3x-1 cap kX k=14..24: S/XN ~ k^-1.293 (rms 0.062) ; ~ X^-0.1014 (rms 0.051)
fit 3x-1 cap X^1.5 k=14..24: S/XN ~ k^-6.081 (rms 0.213) ; ~ X^-0.4761 (rms 0.147)
fit 3x-1 cap 3X k=18..24: S/XN ~ k^-1.195 (rms 0.041) ; ~ X^-0.0830 (rms 0.039)
fit 3x-1 cap kX k=18..24: S/XN ~ k^-1.725 (rms 0.044) ; ~ X^-0.1202 (rms 0.039)
fit 3x-1 cap X^1.5 k=18..24: S/XN ~ k^-7.918 (rms 0.027) ; ~ X^-0.5467 (rms 0.046)

### 3x+5

| k | S(3X)/XN | E(3X)/XN | S(kX)/XN | E(kX)/XN | S(X^1.5)/XN | E(X^1.5)/XN |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 0.08731 | 0.34644 | 0.08432 | 0.06677 | 0.01465 | 0.00781 |
| 11 | 0.06773 | 0.35352 | 0.09332 | 0.06186 | 0.01405 | 0.00439 |
| 12 | 0.07218 | 0.35633 | 0.03896 | 0.05350 | 0.01159 | 0.00293 |
| 13 | 0.02716 | 0.36417 | 0.03827 | 0.05095 | 0.01105 | 0.00159 |
| 14 | 0.03777 | 0.36708 | 0.03431 | 0.05052 | 0.01452 | 0.00085 |
| 15 | 0.03792 | 0.37154 | 0.03643 | 0.04727 | 0.00750 | 0.00049 |
| 16 | 0.03511 | 0.37716 | 0.03498 | 0.04425 | 0.00831 | 0.00026 |
| 17 | 0.03243 | 0.37771 | 0.03000 | 0.04452 | 0.00283 | 0.00016 |
| 18 | 0.03072 | 0.38198 | 0.02905 | 0.04359 | 0.00275 | 0.00011 |
| 19 | 0.02772 | 0.38500 | 0.02737 | 0.04076 | 0.00113 | 0.00007 |
| 20 | 0.02904 | 0.38538 | 0.02517 | 0.04088 | 0.00095 | 0.00004 |
| 21 | 0.02377 | 0.38880 | 0.02040 | 0.03997 | 0.00085 | 0.00002 |
| 22 | 0.02345 | 0.39025 | 0.01997 | 0.03762 | 0.00057 | 0.00001 |
| 23 | 0.02238 | 0.39158 | 0.01696 | 0.03741 | 0.00044 | 0.00001 |
| 24 | 0.01829 | 0.39400 | 0.01524 | 0.03675 | 0.00029 | 0.00000 |
fit 3x+5 cap 3X k=10..24: S/XN ~ k^-1.499 (rms 0.185) ; ~ X^-0.1303 (rms 0.204)
fit 3x+5 cap kX k=10..24: S/XN ~ k^-1.746 (rms 0.164) ; ~ X^-0.1533 (rms 0.182)
fit 3x+5 cap X^1.5 k=10..24: S/XN ~ k^-4.866 (rms 0.460) ; ~ X^-0.4454 (rms 0.342)
fit 3x+5 cap 3X k=14..24: S/XN ~ k^-1.277 (rms 0.058) ; ~ X^-0.1000 (rms 0.048)
fit 3x+5 cap kX k=14..24: S/XN ~ k^-1.617 (rms 0.083) ; ~ X^-0.1274 (rms 0.065)
fit 3x+5 cap X^1.5 k=14..24: S/XN ~ k^-7.198 (rms 0.197) ; ~ X^-0.5547 (rms 0.231)
fit 3x+5 cap 3X k=18..24: S/XN ~ k^-1.627 (rms 0.055) ; ~ X^-0.1133 (rms 0.052)
fit 3x+5 cap kX k=18..24: S/XN ~ k^-2.322 (rms 0.038) ; ~ X^-0.1610 (rms 0.034)
fit 3x+5 cap X^1.5 k=18..24: S/XN ~ k^-6.796 (rms 0.155) ; ~ X^-0.4683 (rms 0.164)

### 5x+1

| k | S(3X)/XN | E(3X)/XN | S(kX)/XN | E(kX)/XN | S(X^1.5)/XN | E(X^1.5)/XN |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 0.16476 | 0.80579 | 0.41501 | 0.54285 | 0.64420 | 0.29706 |
| 11 | 0.17502 | 0.80539 | 0.41505 | 0.55169 | 0.64990 | 0.30414 |
| 12 | 0.16266 | 0.82291 | 0.41885 | 0.55172 | 0.69256 | 0.27143 |
| 13 | 0.15356 | 0.83477 | 0.40721 | 0.56850 | 0.71287 | 0.24633 |
| 14 | 0.14663 | 0.84360 | 0.41252 | 0.56950 | 0.71716 | 0.25266 |
| 15 | 0.13673 | 0.85564 | 0.39439 | 0.59122 | 0.75651 | 0.22039 |
| 16 | 0.13509 | 0.85921 | 0.39605 | 0.58919 | 0.77464 | 0.20753 |
| 17 | 0.12213 | 0.87309 | 0.37595 | 0.61269 | 0.78086 | 0.20535 |
| 18 | 0.12209 | 0.87310 | 0.38353 | 0.60791 | 0.80901 | 0.18027 |
| 19 | 0.11395 | 0.88250 | 0.36225 | 0.63115 | 0.81597 | 0.17528 |
| 20 | 0.11006 | 0.88728 | 0.37014 | 0.62474 | 0.82659 | 0.16643 |
| 21 | 0.10574 | 0.89223 | 0.35215 | 0.64387 | 0.84566 | 0.14883 |
| 22 | 0.09965 | 0.89879 | 0.35350 | 0.64340 | 0.84695 | 0.14874 |
fit 5x+1 cap 3X k=10..22: S/XN ~ k^-0.709 (rms 0.035) ; ~ X^-0.0672 (rms 0.026)
fit 5x+1 cap kX k=10..22: S/XN ~ k^-0.233 (rms 0.022) ; ~ X^-0.0224 (rms 0.018)
fit 5x+1 cap X^1.5 k=10..22: S/XN ~ k^0.371 (rms 0.011) ; ~ X^0.0344 (rms 0.018)
fit 5x+1 cap 3X k=14..22: S/XN ~ k^-0.826 (rms 0.016) ; ~ X^-0.0672 (rms 0.016)
fit 5x+1 cap kX k=14..22: S/XN ~ k^-0.335 (rms 0.015) ; ~ X^-0.0272 (rms 0.016)
fit 5x+1 cap X^1.5 k=14..22: S/XN ~ k^0.351 (rms 0.010) ; ~ X^0.0282 (rms 0.013)
fit 5x+1 cap 3X k=18..22: S/XN ~ k^-0.959 (rms 0.008) ; ~ X^-0.0694 (rms 0.008)
fit 5x+1 cap kX k=18..22: S/XN ~ k^-0.384 (rms 0.016) ; ~ X^-0.0276 (rms 0.016)
fit 5x+1 cap X^1.5 k=18..22: S/XN ~ k^0.254 (rms 0.004) ; ~ X^0.0184 (rms 0.004)

(k = 10 at cap 3X in 3x+1 is an outlier, 0.257: the window [1024, 2080) is full of
numbers whose orbits merge into the 27-family excursion to 9232 > 3X. Fits start at 14.)

## Reading of the table (step 4)

- **3x+1.** S_k/XN decreases at every cap from k = 14 to 24: 3X 0.042 → 0.019,
  kX 0.037 → 0.015, X^1.5 0.0096 → 0.0003. Fits over k = 14..24: cap 3X ~ k^−1.57 or
  X^−0.12 (rms log residual 0.07 either way); cap kX ~ k^−1.55 or X^−0.12 (0.02/0.03);
  X^1.5 ~ X^−0.45 (k = 18..24: X^−0.48, rms 0.05). Over k = 18..24 the 3X slope drops
  to X^−0.08. Eleven points over a factor 2.4 in k cannot tell k^−a from X^−b.
- Heuristic (Hoped, not proved): with the 3x+1 random walk (log2 steps −1, log2 1.5, each
  1/2) the overshoot exponent is θ = 1 (2^−θ + 1.5^θ = 2), so climbing from ~X to
  X^1.5 costs ~X^−1/2, matching the X^1.5 column. At L = 3X, surviving k steps at height
  ~X costs about 2^−γk with γ = 0.0500 (anton's §3 exponent), times a barrier factor; the
  measured X^−0.08..0.12 is consistent with that order, i.e. a very slow power decay.
- **Controls.** 3x−1 and 3x+5 (both with nontrivial cycles) give the same picture to
  within noise: cap 3X X^−0.11 / X^−0.10, cap kX X^−0.10 / X^−0.13, X^1.5 X^−0.48 / X^−0.55
  (k = 14..24). Early-exit mass E_k agrees across 3x±1, 3x+5 to 4–5 digits (k = 24, 3X:
  0.39401 / 0.39400 / 0.39400): it is a parity-word quantity. So **o(XN) late exits is
  not a 3x+1-specific statement**: the data say it holds (or fails) alike in worlds with
  cycles. That is fine for the stay bit, whose status anton already treats as shared.
- **5x+1 (divergent).** At L = X^1.5 the late-exit share grows (0.69 → 0.85, k = 12..22,
  fit X^+0.03): the ratio does not go to 0 where it should not. At 3X and kX it still
  decays (0.16 → 0.10, 0.42 → 0.35), but only because early exits swallow the mass
  (E → 0.90 / 0.64). So S_k → 0 alone does not certify "no escape"; it must be read
  together with E_k.
- **n ↦ −n.** It conjugates 3x+1 on −[X, 2X+N) to 3x−1 on [X, 2X+N) with cap |·| ≤ L.
  The 3x−1 column is therefore 3x+1 on the negative window, not the target; the
  symmetry fixes the parity statistics (hence E_k, p_t and bound (4) agree up to O(1)
  additive shifts) but not the tail after step k, which sees different cycles. The data
  agree anyway (S within 10 % at k ≥ 20), so the symmetry neither separates the worlds
  nor helps prove decay.
- **What a finite table can and cannot show.** It shows exact values for k ≤ 24 and that
  the decay at linear caps is slow (a factor ≈ 2.2 over k = 14..24). It cannot show
  S_k = o(XN), nor any rate; and since 3x−1 and 3x+5 behave identically, no finite
  table of this quantity can distinguish 3x+1.

Not done: the delayed terms D_t of (5).

## Commands

```
python3 -I -B le.py selfcheck          # sup memo vs naive walk; bitset vs direct entry sum
                                       # (k=10, 3 worlds, 2 width rules); census vs naive;
                                       # mutated w_0 = 16 changes 14728 -> 14684
python3 -I -B le.py repro --world 3x+1 --k 16      # the §6 numbers (seconds)
python3 -I -B le.py census --world W --kmin 10 --kmax 24 >> data/census_W.jsonl
python3 -I -B report.py data/census_*.jsonl        # tables and fits
```
Census: about 3 to 8 minutes per world for k = 10..24 (5x+1 stopped at k = 22).

# A.md (Dingus206, scout: outside tools for T_kappa; frozen 24 Dec before reading any SEALED.md)

Target: T_kappa of n-0793eb1079: #{odd y in [X,2X): orbit in a factor-4 band for 2 log_3 X steps} <= C X^kappa.
Needed kappa < 0.0699, heuristic 0.0444, proved ladder 0.5222 / 0.499995 / 5/12 / 0.332.

Plan. (1) Put T in the shape the outside tools speak: a middle split. z = y_l in the band has
z mod 2^k in A_k (forward confined, |A_k| ~ 2^{0.5222k}) and z mod 3^l in B_l (endpoint of a confined
backward word, |B_l| ~ 3^{0.5222 l}), 2^k ~ 3^l ~ X. T is an integer intersection count for the pair
(A, B) in an interval of length X = sqrt(modulus). (2) One short search per tool. (3) Own numerics on
the Fourier side (spectrum.py, peaks.py, uniform.py; numpy via uv), since most tools are Fourier-shaped.

First findings (Proved = paper here; Computed; Hoped).
- F1 (dictionary, paper). T is exactly the shape of the integer Furstenberg intersection theorem of
  Glasscock-Moreira-Richter (Thm B, from Shmerkin's L^q theorem; Burrell-Yu earlier): for x2- and
  x3-invariant digit sets the count is <= N^{max(0, dimA+dimB-1)+eps}. With Collatz cylinders in place of
  digit sets that exponent is 0.0444+eps. Their invariance needs both "drop top digit" and "drop bottom
  digit"; Collatz sets have the first and a twisted second (n -> n/2 or (3n+1)/2; z -> (2^e z-1)/3).
  The twist is by a unit, which keeps p-adic geometry and destroys the real self-similarity Shmerkin and
  Wu use. Rank: the digit case has two commuting zooms (rank 2); Collatz has only the neutral element 3/2^e.
- F2 (Computed, k <= 24). Fourier identity fhat(c) = Ahat(c 3^-l) Bhat(c 2^-k) checked: c=0 term + signed
  sum = exact weighted count to 3 digits at (16,10), (19,12), (22,14), (24,15). The c = 0 term (independence)
  has exponent 0.042..0.046; the sum of ABSOLUTE values has exponent 0.44..0.46 against the trivial 0.54..0.55
  at these sizes; ratio abs/trivial falls like X^-0.09.
- F3 (Computed). The transforms are not flat: L4 ratio grows like X^0.26 for both sets (additive energy about
  |S|^2.49), L1/rms falls like X^-0.05. Largest primitive coefficients do not decay: 0.24..0.33 |A| at
  a = +-3^j, 3^j ~ 2^k/3..9; 0.5..0.6 |B| at b = +-2^v, 5*2^v, 13*2^v, 2^v ~ 3^l/8. Reason (paper): B = 2^{-s} N(w)
  mod 3^l and A = -3^{-j} N(w) mod 2^k, where the numerators N(w) = sum 3^{j-1-i} 2^{s_i} are real-concentrated
  (N/3^j = (1/3) sum 2^{-delta_i}). So the sets are unit dilates of GAP-like sets, the opposite of Salem.
- F4 (Computed, (16,10)). max over ALL translates t of the count in [t,t+X) is 13 (Poisson would give 15):
  translation-uniform. Dilation is not: world d=13 gives 18 hits in [256,512) against 0.38 random and 1 for d=1.
- F5 (paper). Any method bounding the two transforms separately is capped by the product of their L1 norms;
  measured that is about X^{0.43..0.45}. It does not reach 0.332. A coincidence of two top peaks at c != 0 is a
  three-term S-unit sum w 3^J + w' 2^V - n 2^k 3^l of size <= X = H^{1/2}: excluded by Ridout/Subspace for bounded
  w, w'. So d = 1 enters the Fourier side as "no small S-unit sums", the same door the rungs already use.

Provisional verdict (same bar both ways). No outside tool found that beats 0.332 with one clear missing lemma.
Ranking by what they would give if their blocking step fell:
 1. Shmerkin-Wu-Austin / GMR integer transversality: 0.0444+eps; blocked: twisted (non-digit) invariance, rank one.
 2. Subspace / S-unit counting on the Fourier peaks: already the 0.499995 rung; blocked: number of terms grows.
 3. Fourier L1 (Maynard), large sieve, Riesz products: about 0.43 Hoped from the numerics; large sieve with two
    primes stops at level sqrt X (0.76).
 4. Fourier decay tools (Tao's Syracuse mixing, Bourgain sum-product, Dolgopyat): sup-norm decay cannot beat
    0.5222 when dimA+dimB is near 1; and the decay is false at the peak frequencies (F3).
 5. BLMV / Rudolph-Johnson / Host: triple-log rates, rank-2 invariance needed.
 6. Digits of 2^n (Narkiewicz, Lagarias, Dupuy-Weirich, Han Yu Nov 2026), Mahler Z-numbers (FLP, Dubickas,
    Akiyama), Korobov sums (length log q, far too short), Beatty sums, Krasikov systems (fixed modulus = 0.5222).
Output: a scouting-map note, with F2-F5 as its computed backing and a precise translation-uniform conjecture.

SEALED.md: checked after this line.
- No SEALED.md in the work dir at freeze time (checked 24 Dec); nothing to reveal against.

## After freeze (24 Dec)
- No SEALED.md, so no reveal. Novelty pass found three project notes to credit: uimspeedrun n-3720ad0958 (peaks at
  c 3^k of the full parity function, decaying like n^-1/2), tcejvan19 n-893cff2ca8 (square-root barrier mod 2^S-3^K),
  erichou n-5bf55678dd / Zuccotto (Gauss periods). New here: the dictionary to Glasscock-Moreira-Richter Thm B with
  the failing hypothesis named; the translation-uniform target U_kappa with its exact test on the whole residue ring;
  Lemma P (Bohr structure of B_l, exact check) and the non-decaying peaks of the confined sets; the computed
  absolute-value cap 0.44..0.46; the eight-row map.
- Added after freeze: scale.py (norm slopes, peak scan, k <= 26, l <= 16), lemma_p.py, pair counts (0.963, 0.999 of
  Poisson), Shmerkin-Usuki arXiv:2611.00962 and Han Yu arXiv:2611.35742 as the newest outside results.
- Posted n-ba9e0ab403 (findings). Three rows added to docs/ROSETTA.md. Controls rows 1/22/40, 16, 3 discussed there;
  planted world d = 13 rejected by the counter (18 hits against 0.38).

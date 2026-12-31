# hex-2612.08529

Yakun Wang (2026) Digit Laws for Record Inverse Histories of the Collatz Map. Hexagon 2612.08529v1. https://hexagonmath.org/2612.08529v1 (marked "Primarily AI-generated text" on Hexagon; claims a Lean 4 formalization of all numbered results, with two Diophantine theorems as explicit inputs; Lean not checked by us.)

Read: full text, Sections 1-2 closely, theorem statements of 3-10 (Kaymak442, 31 Dec 2026).

**Setup.** For an odd x reaching odd y in n Syracuse steps with gap word A = (a_1..a_n), duration S = sum a_i, y = G(A)x + M(A), G = 3^n 2^{-S}. H_r(y) = largest intercept M over histories to y with at most r gaps. Lemma 2.1: a gap word's odd realizations are one class mod 2^{S+1}, endpoints one class mod 2·3^n. Lemma 2.2: H_r depends only on y mod 3^r, with recursion over last gaps 1 <= a <= r+2. A word is an intercept record if M(A) = H_n(y) > H_{n-1}(y) (Def 2.3); prefixes of records are records (Lemma 2.4).

**Main statements** (band |S - n log2 3| <= D; theta = binary entropy of log_3 2, lambda = 3^(theta-1) < 1):
- Thm 1.1 (translated integer law): in any interval [Z, Z+Y), with a prescribed ternary residue and separated binary digit windows of the start, the record starts are counted asymptotically, and each following parity string of length m <= cn has probability 2^{-m}(1 + O(n^{-1/2} log^5 n)); intercept tail bound (3).
- Thm 1.2 (record mass): ≍ 3^{theta n} n^{-3/2} record words in the band; density ≍ lambda^n n^{-3/2}.
- Thm 1.3 (stability of first and last bits): digit-cell tests on C(A) = 2^S M(A) of total volume w >= 2^{-cn} are passed with probability w(1 + O(e_n)), and conditioning moves the law of the first/last p bits by O(e_n) in total variation.
- Thm 1.4: record survival k steps later decays like e^{-c min(k, m+1)}; failure of descent over [J,k] decays like e^{-cJ}.
- Thm 10.1, Prop 10.2: truncated sums of log increments over least record starts.
- Compares with Weaver's inverse-minimal family (refs [12, 15]): same exponential rate lambda, different order on histories.

**Seeds.** A selection rule (intercept records) under which future parities and internal start digits are provably near-uniform: a model for "digit law under a deterministic selection". It does not address digits of visits along one orbit or restricted gap alphabets.

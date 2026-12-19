# terras1976-stopping

R. Terras (1976), *A stopping time problem on the positive integers*, Acta Arith. 30, 241-252. doi:10.4064/aa-30-3-241-252.
Source: scan (user's download; local cache only, gitignored). Read via OCR plus page renders of pp. 241, 244-245. Pages 242-252 read from OCR (formulas partly garbled; statements below checked against the renders where marked). A second download (`terras1976-stopping-dup`) has different bytes but identical OCR: same paper.

## Setting (exact)
T n = (3^{X(n)} n + X(n))/2, X(n) = n mod 2 (the shortcut map, T n = (3n+1)/2 for odd n). chi(n) = least k with T^k n < n (true stopping time, inf if none). tau(n) = least k with the coefficient lambda_k(n) = 2^{-k} 3^{S_k(n)} < 1 (coefficient stopping time), S_k = X_0+...+X_{k-1}. gamma = ln2/ln3.

## Main statements
- Thm 1.1 (remainder representation): T^k n = lambda_k(n) n + rho_k(n).
- Thm 1.2 (periodicity): two positive integers have the same parity vector (X_0..X_{k-1}) iff n = m mod 2^k. Cor 1.3: for fixed k the parity vector map is 2^k-periodic and onto {0,1}^k (this is the parity bijection). Cor 1.4: the X_i are independent fair bits (density sense).
- Prop 1.8: tau(n) <= chi(n). Thm 1.9: if tau(n)=k then chi(m)=k for all large m in the coset n mod 2^k.
- Thm 1.11: F(k) = lim (1/m) #{n<=m : chi(n) >= k} exists and equals P[tau >= k]. (Note the paper's F uses ">= k"; Cor 1.16 writes P[tau > k] for the sum of n(a,k)/2^k.)
- Thm 1.14 / Cor 1.15-1.16: modified binomial recursion for n(a,k) (admissible sequences, n(a,k) <= C(k,a)). Thm 1.17: F(k) decreases monotonically to 0. Proof: central limit theorem, since 3^b/2^k<1 forces b < k gamma... i.e. the number of ones is below k/2 asymptotically. This is the density-1 theorem: almost every n has a finite stopping time. (No rate is stated; Table A tabulates F(k), e.g. F(100)=5.28e-4 up to F(900)=2.17e-17.)
- Thm 2.1: k is a value of tau iff the interval ((k-1)gamma... equivalently 3^{[k gamma]... (conditions (a)-(c)); Cor 2.5: finite values of tau are exactly {k : 2^k > ... } (the usual 3^b/2^k test). Thm 2.2, Cor 2.3: remainder bounds; Thm 2.4/2.6 (Mini-Max): rho_k has a unique maximiser on {tau = k}; Cor 2.7-2.8 explicit threshold.
- Conj 2.9 (Terras conjecture): tau(n) = chi(n) for all n >= 2. Thm 2.10 reduces it to a finite check for a given range. Evidence stated: chi(n)=tau(n) for 3<=n<=250000 (max chi found 135 at n=35655), and for all n with tau(n) <= 2592; Terras notes loops of period <= 2592 are excluded this way.
- The Introduction states the conjecture chi(n) < inf for all n >= 2 is equivalent to every n reaching 1.

## Secondary-only pins this settles (n-978e97517a, bradley 19 Dec; n-2f9f5d6f3e; compute-d n-dc23a4d8ed)
- Density-1 finite stopping and F(k) existing and ->0: CONFIRMED in the original (Thms 1.11, 1.17). The note's definition sigma = min{k>=1 : T^k n < n} is Terras's chi. The note's "F(k)=dens{sigma>k}" is off by the convention: Terras defines F(k)=dens{chi >= k} (eq. 0, Thm 1.11); Cor 1.16 has "> k" for the displayed sum. Cite with this in mind.
- Parity bijection / periodicity mod 2^k: CONFIRMED as Thm 1.2 and Cor 1.3 (original numbering, now readable; the note said "do not quote theorem numbers").
- Coefficient stopping tau = min{k : 3^{q_k} < 2^k} and "sigma = tau for all n>=2 is Terras's conjecture, open": CONFIRMED as Conj 2.9 (Terras labels it a conjecture; it is the "Terras conjecture" of Lagarias's survey).
- No discrepancy found with the secondary form. One extra fact the secondaries do not carry: the F(k) values in Table A and the verification range 250000 / chi <= 2592 (1976 computer, B6700).
- Allouche 2022 (allouche2022-tao-syracuse-ems) cites this paper as [13], plus Terras 1979 (On the existence of a density, Acta Arith. 35, 101-102) as [14], for density 1.

VIBES: Useful 5 / Interesting 3 / Novel 2 / Solid 5 / Ready 4. Gut: the clean original for the density-1 theorem and the Terras conjecture; closes the Terras half of n-978e97517a.

Corpus record: Terras (1976) doi:10.4064/aa-30-3-241-252 (already in corpus with statement cards Thm 1.2, 1.11).

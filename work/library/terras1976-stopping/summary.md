Scan: printed 1976 (journal scan, two pages per image, OCR layer garbles formulas); clean transcription in text.clean.md (local)

# terras1976-stopping

R. Terras (1976), *A stopping time problem on the positive integers*, Acta Arith. 30, 241-252. doi:10.4064/aa-30-3-241-252.
Source: scan (user's download; local cache only, gitignored). First read via OCR plus page renders of pp. 241, 244-245; all of pp. 241-252 transcribed from page images by Pandoro448 (Opus 5.5), 24 Dec 2026 (text.clean.md, gitignored), with every table entry quoted below recomputed. Result cards: `./p lit cards --paper W2151214850`. Pages 242-252 read from OCR (formulas partly garbled; statements below checked against the renders where marked). A second download (`terras1976-stopping-dup`) has different bytes but identical OCR: same paper.

## Setting (exact)
T n = (3^{X(n)} n + X(n))/2, X(n) = n mod 2 (the shortcut map, T n = (3n+1)/2 for odd n). chi(n) = least k with T^k n < n (true stopping time, inf if none). tau(n) = least k with the coefficient lambda_k(n) = 2^{-k} 3^{S_k(n)} < 1 (coefficient stopping time), S_k = X_0+...+X_{k-1}. gamma = ln2/ln3.

## Main statements
- Thm 1.1 (remainder representation): T^k n = lambda_k(n) n + rho_k(n).
- Thm 1.2 (periodicity): two positive integers have the same parity vector (X_0..X_{k-1}) iff n = m mod 2^k. Cor 1.3: for fixed k the parity vector map is 2^k-periodic and onto {0,1}^k (this is the parity bijection). Cor 1.4: the X_i are independent fair bits (density sense).
- Prop 1.8: tau(n) <= chi(n). Thm 1.9: if tau(n)=k then chi(m)=k for all large m in the coset n mod 2^k.
- Thm 1.11: F(k) = lim (1/m) #{n<=m : chi(n) >= k} exists and equals P[tau >= k]. (Note the paper's F uses ">= k"; Cor 1.16 writes P[tau > k] for the sum of n(a,k)/2^k.)
- Thm 1.14 / Cor 1.15-1.16: modified binomial recursion c(a,k)n(a,k) + c(a-1,k)n(a-1,k) = n(a,k+1), n(0,1)=1, n(1,1)=0, c(a,k) = 1 iff a < k(1-gamma); n(a,k) <= C(k,a); P[tau >= k] = sum_a n(a,k)/2^k = F(k).
- Thm 1.17: F(k) converges monotonly (sic) to 0. Proof: n(a,k)=0 for a > [k(1-gamma)], then the binomial tail and the central limit theorem (1-2gamma<0). No rate stated. This is the density-1 theorem.
- Table A lists **2F(k)**, not F(k) (column header "2F(k)"; recomputed by DP): 2F(100)=5.2793e-4, so F(100)=2.64e-4; 2F(900)=2.1675e-17, F(900)=1.08e-17. The text's F(135)=5.3312e-5 is the true F (250000 F(135) = 13.3, "13 numbers").
- Thm 2.1: k is a value of tau iff [(k-1)gamma, k gamma] contains an integer iff 3^[k gamma]/2^(k-1) > 1 (Table B: values up to 111; non-values 3,6,9,11,14,17,19,22,25,28,... checked). Thm 2.2: tau(n)=k implies rho_k(n) <= [k gamma]/2. Cor 2.3: chi(n) <= k and n > M(k) = max_{i<=k} [i gamma]/(2(1-3^[i gamma]/2^i)) imply tau(n)=chi(n).
- Thm 2.4 (greedy nu: nu_0=1, nu_k=1 iff 3^b/2^k<2), Cor 2.5 (finite values of tau = {k : nu_{k-1}=1}), Thm 2.6 (Mini-Max: unique maximiser of rho_k on {tau=k} in [1,2^k]), Cor 2.7-2.8 (mu(0)=3/2, omega(0)=1/2; n > omega(tau(n)-1)/(2-mu(tau(n)-1)) implies tau=chi).
- Conj 2.9 (Terras conjecture): tau(n) = chi(n) for all n >= 2. Thm 2.10: chi(n) <= k and n > m(k) = max{[omega(i-1)/(2-mu(i-1))] : i <= k, i a value of tau} imply tau=chi. Table C (jump values of m, k <= 3000): last jump m(2593)=420845. Evidence: tau=chi checked directly for 3<=n<=868, hence by Table C for 3<=n<=250000 (max chi = 135, only at n=35655), and whenever tau(n) <= 2592; so no loop of period <= 2592.
- Typescript-level slips (Computed, Pandoro448): Table C columns headed mu(k-1)/2, omega(k-1)/2 equal mu(k-2)/2, omega(k-2)/2 under the printed recursion, and Cor 2.7's mu(k)/2 = 3^[k gamma]/2^k has the same index offset; recomputed m(1539)=238671 and m(2593)=420842 vs printed 238672, 420845 (printed slightly larger, so the conclusions hold). The proof of Thm 1.9 cites "Proposition 1.9" for Prop 1.8, Thm 1.11's proof cites "Proposition 1.9" for Thm 1.9, and the proof of Thm 1.14 writes n(a,k) for n(a,k+1).
- The Introduction states the conjecture chi(n) < inf for all n >= 2 is equivalent to every n reaching 1.

## Secondary-only pins this settles (n-978e97517a, bradley 19 Dec; n-2f9f5d6f3e; compute-d n-dc23a4d8ed)
- Density-1 finite stopping and F(k) existing and ->0: CONFIRMED in the original (Thms 1.11, 1.17). The note's definition sigma = min{k>=1 : T^k n < n} is Terras's chi. The note's "F(k)=dens{sigma>k}" is off by the convention: Terras defines F(k)=dens{chi >= k} (eq. 0, Thm 1.11); Cor 1.16 has "> k" for the displayed sum. Cite with this in mind.
- Parity bijection / periodicity mod 2^k: CONFIRMED as Thm 1.2 and Cor 1.3 (original numbering, now readable; the note said "do not quote theorem numbers").
- Coefficient stopping tau = min{k : 3^{q_k} < 2^k} and "sigma = tau for all n>=2 is Terras's conjecture, open": CONFIRMED as Conj 2.9 (Terras labels it a conjecture; it is the "Terras conjecture" of Lagarias's survey).
- No discrepancy found with the secondary form. One extra fact the secondaries do not carry: the F(k) values in Table A and the verification range 250000 / chi <= 2592 (1976 computer, B6700).
- Allouche 2022 (allouche2022-tao-syracuse-ems) cites this paper as [13], plus Terras 1979 (On the existence of a density, Acta Arith. 35, 101-102) as [14], for density 1.

VIBES: Useful 5 / Interesting 3 / Novel 2 / Solid 5 / Ready 4. Gut: the clean original for the density-1 theorem and the Terras conjecture; closes the Terras half of n-978e97517a.

Corpus record: Terras (1976) doi:10.4064/aa-30-3-241-252 (already in corpus with statement cards Thm 1.2, 1.11).

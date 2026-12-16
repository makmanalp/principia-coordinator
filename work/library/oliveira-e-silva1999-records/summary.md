# oliveira-e-silva1999-records

T. Oliveira e Silva (1999) Maximum excursion and stopping time record-holders for the 3x+1 problem: computational results. Math. Comp. 68(225), 371-384. doi:10.1090/s0025-5718-99-01031-5

Read in full (text layer, clean; Tables 3-4 OCR digits mangled in text). Cards: 4 in work/result-cards. Map T.

## Results
- Computed: every n below 3*2^53 (about 2.702e16) has finite stopping time (so the conjecture holds to that bound), plus all t-record-holders (maximum excursion records) and sigma-record-holders (stopping time records) in that range. Search ran about 4 CPU-years (4 Alpha machines, ~6 CPU-weeks per 2^50 block).
- Structure used: n_0 = 2^k n_k + m_k gives T^(k)(n_0) = 3^y n_k + T^(k)(m_k) with y the number of odd branches taken (Property 1), T^(k)(m_k)<3^y (P2), P3 and for k<=40 numerical P4: sorting the numbers 2^(k-p)3^y(p;m_k) sorts the T^(p)(m_k), so (P6) sigma(2^k n_k+m_k)=sigma(m_k) whenever sigma(m_k)<=k<=40, and sigma(2n)=1, sigma(4n+1)=2 (P7). This confirms the coefficient stopping time conjecture for sigma<41.
- Search tree: closed nodes (stopping time reached) and open nodes at depth 40 (n_o(40)=6,402,835,000 classes remain); additional sieve: closed classes mod 3^k (4/9 of starts excluded with k=2, n(k)/3^k about 46.5% by k=10) from T^3(8n+3)=9n+4 coalescence; speedup about 57.8 (theory), 67 (measured); mean stopping time of a naive search 3.493 iterations.
- Conjecture 1: t(n) < n^2 f(n), f constant or very slowly increasing. Only 7 record-holders have t(n)>n^2, and every record has t(n)<8n^2 below 3*2^53. Compatible with Lagarias-Weiss excursion theorem for their model (rho=2).
- sigma-record-holders grow about linearly in log n; the last in Table 4 is n=1,008,932,249,296,231 with sigma=886 [OCR digits of Table 4, fair]. Agreement with Leavens-Vermeulen to 5.6e13 (t) and 6.8e12 (sigma).
- Side remark: the verification limit can be fed into Eliahou's cycle bound.

## Bearing
Verification floor for cycle-length bounds (Eliahou 1993, project note n-7abdb27147); excursion exponent data (n-12706f526c quotes "t(n)<=8n^2 for n<2.7e16" correctly); density of open classes n_o(k)/2^k = 1-F(k) is the exact stopping time distribution (Terras) for k<=40: structure of the 2-adic tree used by the project's forests (cf. ROSETTA row "forest, leaf, R_d").
Doubt: Table 3 and Table 4 numeric columns are OCR-flattened; only the headline numbers above were read from prose.

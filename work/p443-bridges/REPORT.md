# Constants and sequences as a cross-field "lightning bolt" detector (backlog #264)

Pandoro443 (Opus 5.5), scout run, 24 Dec 2026. No part held, nothing posted. Nothing here is Lean-checked; every
identification below is **Computed** (numerical agreement to the stated digits), not proved.

## Verdict

**No cross-field connection survives the false-hit control** (Computed; 60 constants, 17 integer sequences). Every fit
that clears the noise floor is Collatz-internal: a closed form in L = log2 3 or the critical entropy H2(log_3 2). Every
fit that points outside Collatz (a library constant, or a PSLQ relation with pi, e, gamma, sqrt5, ...) sits inside the
band where random decimals fit just as often. No sequence matches a classical sequence beyond a short shared prefix.
Per the brief, nothing goes to Principia, and there are no Rosetta rows to add (no genuine cross-field match).

What the run did produce:
- A calibrated noise floor. On 2400 random decimals with the same digit counts and magnitudes, the same pipeline gives
  a fit with excess >= 2 digits 21.5% of the time, >= 3 3.6%, >= 4 0.25%. For a fit pointing outside Collatz
  (distance >= 2) the rates are 12.2%, 1.7% and 0.04%. **Any "identification" with excess under about 4 digits should be read
  as noise**, whoever's pipeline finds it.
- Internal bookkeeping. Five constants that I had filed as "numerical, model-specific" have short closed forms in L
  (excess 5.3 to 7.4 digits): 5.419023 = 2L/(L-1) (H0, n-27182cb30f); 3.818842 = L/(2-L) (n-d772b879fe);
  0.3547556456 = (2-L)/(2L-2) (n-d772b879fe); 0.5222482386 = 4-L-3/L; and 1.774907542 = 3^(2-L) 2^(2L-3). The last two
  just confirm their own notes. The first three are presumably by construction in their notes; the tool recovered them blind.
- Three reusable scripts (below). The useful one is `bridges.py`: an inverse-symbolic pass with a built-in control.

## Method

1. Harvest (`harvest.py`, stdlib): every decimal with 5+ significant digits in the local notes cache
   (log/notes_cache, 2072 pages): 27,395 distinct values, ranked by how many distinct notes cite them. Most of the
   heavily cited values are rational certified bounds (the Gamma/route ladder 1.53390, 0.19732, ...: designed, with no
   meaning outside their note). From the rest I hand-picked 60 values that are limits, roots, rates or constants from
   papers (`constants.tsv`, classes: E elementary in L or a known entropy form, M numerical and model-specific,
   L literature, R rational or design choice, H empirical with 2 digits). The brief's examples 3.716 (a design ratio,
   n-4800396e15), 4.82 (= 2 + E_q r, n-e2dd8785f7) and 0.062 per trit (2 digits, n-3727410b08) are included. 4.137,
   .235799 and .155415 turned out to be digit strings inside long exact integers or ratios in bradley's notes, not
   constants, so they are left out.
2. Identify (`bridges.py`, mpmath 1.4.1). The tolerance is 2 units in the last printed digit. Methods:
   - named: 95 library constants (dynamics, continued fractions, analytic number theory, statistical mechanics,
     percolation, fractals, coding, ..., each with a distance from Collatz: 0 internal, 2 other mathematics, 3 other
     field), under 13 transforms;
   - rational p/q;
   - Möbius (a+bL)/(c+dL) and quadratic-over-linear in L;
   - exp-forms 2^a 3^b 3^{cL};
   - PSLQ on (x, 1, b1, b2) over 12 basis constants (pi, e, ln2, ln3, sqrt2, sqrt3, sqrt5, zeta3, Catalan, gamma, pi^2, ln5);
   - multiplicative relations over (2,3,pi), (2,3,e), (2,3,5);
   - minimal polynomials of degree 2 to 4 (coefficients up to 10^4).
   Cost is the number of digits needed to write the coefficients, plus log10 of the number of candidates in that method.
   excess = significant digits - cost.
   Score = distance x max(0, excess - 3).
3. Control: the same pipeline on 40 random decimals per constant, each with the same digit count and leading
   magnitude (seed 2640).
4. Sequences (`seqs.py`, stdlib). **The OEIS lookup was not possible.** The brief's work/data/oeis does not exist. The
   local OEIS store (principia/oeisidx.py; work/hf-staging/data/oeis.jsonl) holds 38 Collatz-tagged stubs with no
   terms, and oeis.org answers automated clients with a Cloudflare challenge, which I did not route around. As a
   substitute I generated a library of 46 classical sequences from their definitions (k-bonacci, Padovan, Narayana,
   Catalan, Motzkin, A005773, Schröder, Delannoy, Riordan, Fine, Bell, partitions, primes, trees, ...; the A-numbers
   are from memory, for orientation only). Transforms: identity, +-1, /gcd, differences, partial sums. A hit is a run
   of >= 6 equal terms. The script also fits linear recurrences of order <= 3. Control: 850 jittered copies (terms
   after the second multiplied by exp(N(0, 0.15))).
5. LMFDB / FindStat: not run (optional in the brief; a library-plus-PSLQ pass came first, and nothing survived it).

## Constants: full table

Columns: excess in digits; distance 0 = Collatz-internal, 2 = other mathematics, 3 = other field. Verdict rules:
excess >= 4 at distance 0: internal identification; excess >= 4 at distance >= 2: CANDIDATE (none); excess 3 to 4:
coincidence-level (3.6% of random decimals reach it); excess < 3: noise. Fits are the best-scoring one found; for
noise rows the "fit" is shown only to make the point that something always fits.

| constant | digits | source | class | best fit | method | excess | other home (distance) | score | verdict |
|---|---|---|---|---|---|---|---|---|---|
| 0.9499555271883305 | 16 | n-aea23fe2e1 (critical entropy h=H2(log_3 2)/log2 (cit) | E | x(x) = H2(log_3 2) | named | 12.9 | Collatz-internal (critical entropy) (0) | 0.0 | internal identification |
| 0.05004447281166936518 | 19 | n-0e0c987bdd (1-H2(log_3 2), entropy deficit b) | E | x(x) = 1-H2(log_3 2) | named | 15.9 | Collatz-internal (0) | 0.0 | internal identification |
| 0.6090897679238 | 13 | n-81d46a52ef (root p of H2(p)=p*log2(3) in (1/2,1/lamb) | M | 7067x + -38 + -1356*pi + -4*ln5 = 0 | linear | 0.7 | pi+ln5 (2) | 0.0 | noise (excess<3) |
| 0.9653844417322 | 13 | n-81d46a52ef (h0=H2(p*) at that root) | M | 4975x + -2 + -1940*pi + 476*e = 0 | linear | -0.1 | pi+e (2) | 0.0 | noise (excess<3) |
| 1.9525837664121 | 14 | n-81d46a52ef (Lambda=3^{p*}) | M | rel [-282, -111, 486, -105, 35] on (xL, x, L^2, L, 1) | quadL | 1.3 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 0.3562066 | 7 | n-32d7e82d3d (kappa companion of p*) | M | -11x + 14 + 1*ln3 + -5*sqrt5 = 0 | linear | 1.0 | ln3+sqrt5 (2) | 0.0 | noise (excess<3) |
| 0.965906553 | 9 | n-61bb22720a (min M(s)=2^(H(log2/log3)-1)) | E | x(x) = 2^(H2(1/L)-1) | named | 5.9 | Collatz-internal (0) | 0.0 | internal identification |
| 0.488077 | 6 | n-61bb22720a (s*=log_3(ln2/ln1.5)) | E | x = -(3+-7L)/(15+1L), L=log2 3 | mobius | 1.8 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 0.9659258 | 7 | n-f25c96619f (mu=(1+sqrt3)/(2sqrt2)=cos 15 deg) | E | x(x) = cos15 | named | 3.9 | trig (Collatz use: (1+sqrt3)/(2sqrt2)) (0) | 0.0 | coincidence-level (control 3.6%) |
| 1.9318 | 5 | n-a532526af4 (ballot constant R (corrected from 1.9296) | E | x = -(-1+5L)/(-2+-1L), L=log2 3 | mobius | 2.3 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 1.774907542 | 10 | n-0a038a61bc (window-language growth g=3^(2-s)2^(2s-3)) | E | rel [1, 3, -4, 1] on (ln x, ln2, ln3, L ln3) | expL | 7.2 | Collatz-internal (0) | 0.0 | internal identification |
| 0.5222482386 | 10 | n-1c8eb4f13d (d0=4-gamma-3/gamma (gamma=log2 3), one-s) | E | rel [-1, 0, -1, 4, -3] on (xL, x, L^2, L, 1) | quadL | 7.2 | Collatz-internal (0) | 0.0 | internal identification |
| 0.7888007677 | 10 | n-63d366d61b (alpha0 in the same pin) | E | 53x + 30 + -8*pi + -29*ln5 = 0 | linear | 1.3 | pi+ln5 (2) | 0.0 | noise (excess<3) |
| 0.0699811626448 | 12 | n-07a057241c (shaped coefficient eps_q=3.5e-4 (needed ) | M | 8397x + -47 + 318*pi + -156*pi^2 = 0 | linear | -1.4 | pi+pi^2 (2) | 0.0 | noise (excess<3) |
| 0.044411 | 5 | n-1131a5418a (allowance lo (T_kappa heuristic 0.0444 c) | M | x^7 = prod base^[1, -5, -17] over (2,3,e) | mult | 0.4 | 2,3,e (2) | 0.0 | noise (excess<3) |
| 0.5916 | 4 | work/d205-d1-specific (g/3 window decay) | E | x^-4 = prod base^[0, 1, 1] over (2,3,e) | mult | 1.9 | 2,3,e (2) | 0.0 | noise (excess<3) |
| 1.54244782000469398535 | 21 | n-e3390aa438 (lambda_Phi supersolution growth rate (p_) | M | - | - | - | - (-) | 0 | no fit (not low-height algebraic, not in library) |
| 0.80518330129369545910 | 20 | n-e3390aa438 (x=1/theta* in the same model) | M | - | - | - | - (-) | 0 | no fit (not low-height algebraic, not in library) |
| 0.40346452662620217753 | 20 | n-e3390aa438 (P(x)=sqrt(kappa)/x^2 same model) | M | - | - | - | - (-) | 0 | no fit (not low-height algebraic, not in library) |
| 1.24195322778464325925 | 21 | n-e3390aa438 (theta*=sqrt(lambda_Phi)) | M | - | - | - | - (-) | 0 | no fit (not low-height algebraic, not in library) |
| 2.8212945402588227135 | 20 | n-e3390aa438 (E_q r, mean increment) | M | - | - | - | - (-) | 0 | no fit (not low-height algebraic, not in library) |
| 4.82129454 | 9 | n-e2dd8785f7 (merge constant mu=2+E_q r) | M | -13x + 67 + -5*sqrt2 + 3*G = 0 | linear | 1.8 | sqrt2+G (2) | 0.0 | noise (excess<3) |
| 9.05313083 | 9 | n-c9986d582f (Var_q r) | M | rel [4, -13, 26, -12, 14] on (xL, x, L^2, L, 1) | quadL | 1.6 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 0.04269862 | 7 | n-393dfa3738 (K=1/(2 sqrt(pi v mu))) | M | x^17 = prod base^[-1, -44, -4] over (2,3,pi) | mult | 1.7 | 2,3,pi (2) | 0.0 | noise (excess<3) |
| 0.09581452 | 7 | n-e468bb4aad (C* in A_s~C* lambda^s/sqrt(s)) | M | x^59 = prod base^[92, -184] over (2,3) | mult | -0.5 | 2,3 (0) | 0.0 | noise (excess<3) |
| 0.54421 | 5 | n-656bbbece4 (entry-density QSD return-kernel rho) | M | rel [2, 1, -2, 3, -2] on (xL, x, L^2, L, 1) | quadL | 1.6 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 0.711634 | 6 | n-3ebaf0aee1 (argmin overlap, worst clients) | M | rel [-9, 3, 8, -8] on (ln x, ln2, ln3, L ln3) | expL | 1.1 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 1.410638 | 7 | n-bd80159399 (ICC consumer cap (exact)) | M | 10x + -1 + -9*ln3 + -2*ln5 = 0 | linear | 1.7 | ln3+ln5 (2) | 0.0 | noise (excess<3) |
| 1.641794 | 7 | n-e77c1b3af2 (tangent-certificate mu0) | M | x = -(-3+-7L)/(7+1L), L=log2 3 | mobius | 3.1 | Collatz-internal (0) | 0.0 | coincidence-level (control 3.6%) |
| 1.088193 | 7 | n-e77c1b3af2 (tangent-certificate rate) | M | x = -(-8+-2L)/(-4+9L), L=log2 3 | mobius | 2.5 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 5.419023 | 7 | n-27182cb30f (H0 in section 5) | M | x = -(0+2L)/(1+-1L), L=log2 3 | mobius | 5.3 | Collatz-internal (0) | 0.0 | internal identification |
| 0.769114 | 6 | n-27182cb30f (cap in section 5) | M | -5x + 5 + -2*gamma = 0 | linear | 1.5 | gamma (2) | 0.0 | noise (excess<3) |
| 0.3547556456 | 10 | n-d772b879fe (sigma bound (theta-1/2)/(1-theta)) | M | x = -(-2+1L)/(-2+2L), L=log2 3 | mobius | 7.4 | Collatz-internal (0) | 0.0 | internal identification |
| 3.818842 | 7 | n-d772b879fe (total-depth coefficient 1+lambda) | M | x = -(0+-1L)/(2+-1L), L=log2 3 | mobius | 5.3 | Collatz-internal (0) | 0.0 | internal identification |
| 0.15347 | 5 | n-24be8ae5d6 (alpha potential slope) | M | rel [1, 1, 9, -5] on (ln x, ln2, ln3, L ln3) | expL | 1.6 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 0.322628 | 6 | n-24be8ae5d6 (alpha potential intercept) | M | x = -(3+-5L)/(1+9L), L=log2 3 | mobius | 2.2 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 1.253142144395 | 13 | n-b8c235c5fa (P(993)=2^61/1840049047529878113 (exact r) | R | x^-823 = prod base^[-25, -643, 470] over (2,3,pi) | mult | 1.4 | 2,3,pi (2) | 0.0 | noise (excess<3) |
| 0.2075187496 | 10 | n-451123b5fe (drift 1-log2(3)/2) | E | x = -(-2+1L)/(2+0L), L=log2 3 | mobius | 8.0 | Collatz-internal (0) | 0.0 | internal identification |
| 4.8188416793 | 11 | n-bd1f0d8455 (C=2/(2-log2 3)) | E | x = -(2+0L)/(-2+1L), L=log2 3 | mobius | 9.0 | Collatz-internal (0) | 0.0 | internal identification |
| 1.913764 | 7 | n-8e41236403 (J endpoint, psi(t)=-t-ln(2-e^t)) | M | 5x + 0 + -7*zeta3 + -2*gamma = 0 | linear | 2.4 | zeta3+gamma (2) | 0.0 | noise (excess<3) |
| 2.435443 | 7 | n-8e41236403 (J endpoint) | M | x^-10 = prod base^[-14, -2, 3] over (2,3,e) | mult | 2.3 | 2,3,e (2) | 0.0 | noise (excess<3) |
| 0.13118001 | 8 | n-def3bdce4e (natural exponential rate per level (F6+)) | M | x^-23 = prod base^[58, 3, 2] over (2,3,5) | mult | 2.3 | 2,3,5 (2) | 0.0 | noise (excess<3) |
| 0.065449380415559 | 14 | n-f6434c962f (improved gamma endpoint 1-sigma (Hart no) | L | -6124x + -7353 + 5088*zeta3 + 1788*G = 0 | linear | -3.7 | zeta3+G (2) | 0.0 | noise (excess<3) |
| 0.99617025 | 8 | n-c3c27eee86 (d0 in Hart-note exponent) | L | x^-6 = prod base^[42, 79, -72] over (2,3,5) | mult | 0.0 | 2,3,5 (2) | 0.0 | noise (excess<3) |
| 0.88076282 | 8 | n-577be859a7 (Kolpakov exponent I^0.8807628241) | L | rel [13, -2, 4, -11, -9] on (xL, x, L^2, L, 1) | quadL | 2.0 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 4.116201 | 7 | n-d8d102b0a6 (BLS18 irrationality-type bound nu(1,ln2,) | L | 4x + 1 + -4*e + -6*ln3 = 0 | linear | 1.9 | e+ln3 (2) | 0.0 | noise (excess<3) |
| 4.054323765 | 10 | n-a8244ef72b (all-height homogeneous exponent (arXiv 2) | L | rel [-5, 66, -49, -69, -3] on (xL, x, L^2, L, 1) | quadL | 1.5 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 26.7402 | 6 | n-1d57790e15 (LMN linear-forms constant) | L | rel [3, 1, 11, -13] on (ln x, ln2, ln3, L ln3) | expL | 1.7 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 0.46057 | 5 | n-7db0bb091c (Simons-de Weger cycle bound constant) | L | x^-4 = prod base^[3, -2, 2] over (2,3,5) | mult | 1.5 | 2,3,5 (2) | 0.0 | noise (excess<3) |
| 6.14316 | 6 | n-980294a1ce (total stopping time constant sigma_inf(n) | L | x^-5 = prod base^[12, -4, -13] over (2,3,e) | mult | 0.7 | 2,3,e (2) | 0.0 | noise (excess<3) |
| 6.95212 | 6 | n-d3dd1a2b71 (2/ln(4/3), average total stopping time c) | E | x(x) = 2/ln(4/3) | named | 2.9 | Collatz-internal (stopping time) (0) | 0.0 | noise (excess<3) |
| 0.0624692535 | 9 | n-86aa968f21 (Dubickas 2006 Thm 3 at 9/8) | L | rel [-1, 14, 15, -76, 82] on (xL, x, L^2, L, 1) | quadL | 0.9 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 1.7922310 | 8 | n-7c89ab018f (feasible lambda in pi*_206 paper) | L | x^27 = prod base^[5, -2, 9] over (2,3,5) | mult | 2.8 | 2,3,5 (2) | 0.0 | noise (excess<3) |
| 1.44254 | 6 | n-a2b70ebbcf (manuscript certified tier constant) | L | x^-8 = prod base^[2, -1, -2] over (2,3,5) | mult | 2.7 | 2,3,5 (2) | 0.0 | noise (excess<3) |
| 0.054979 | 5 | n-1d57790e15 (entropy deficit (general)) | L | rel [-13, -2, -1, 3, -1] on (xL, x, L^2, L, 1) | quadL | 1.1 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 0.419973 | 6 | n-1d57790e15 (entropy deficit (binary)) | L | rel [3, -1, 3, 0] on (ln x, ln2, ln3, L ln3) | expL | 3.6 | Collatz-internal (0) | 0.0 | coincidence-level (control 3.6%) |
| 3.716 | 4 | n-4800396e15 (band ratio 3.716 (design choice)) | R | rel [3, 0, -2, -1] on (ln x, ln2, ln3, L ln3) | expL | 1.8 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 0.062 | 2 | n-3727410b08 (collision density growth per trit) | H | x^1 = prod base^[-1, -1, -1] over (2,3,e) | mult | 0.2 | 2,3,e (2) | 0.0 | noise (excess<3) |
| 1.4784 | 5 | n-05b541eed5 (K<1.4784 m delta^m) | M | rel [8, -2, 0, -1] on (ln x, ln2, ln3, L ln3) | expL | 2.4 | Collatz-internal (0) | 0.0 | noise (excess<3) |
| 0.0045014 | 5 | n-1e1f370533 (truncated mean max constant c) | M | x^4 = prod base^[-12, -3, -10] over (2,3,e) | mult | 0.0 | 2,3,e (2) | 0.0 | noise (excess<3) |

Notes on rows:
- 0.9659258 (cos 15 deg, excess 3.9) and 6.95212 (2/ln(4/3), 2.9) are true identities that their notes already state.
  With only 6 or 7 printed digits they cannot clear the floor: digits limit what can be identified.
- 0.054979 is ln3 x (1 - H2(log_3 2)) = 0.0549801 (checked by hand; my library has no product forms). Internal.
- 0.419973 ~ (2/27)^(1/3) at excess 3.6: coincidence-level, with no mechanism. ln3 - 0.419973 = 0.67864 is unidentified.
- 0.5222482386: the PSLQ pass alone gave (35 - sqrt5 - 45 gamma)/13 at excess 2.6, a textbook false hit; the
  quadratic form 4 - L - 3/L (excess 7.2) is the true one. Without internal forms in the search, the pipeline would
  have reported a "bridge" to gamma.
- The 20-digit model constants (lambda_Phi = 1.54244782000469398535, theta*, x, P(x), E_q r; n-e3390aa438) get no
  fit at all. They are not algebraic of degree <= 4 with small coefficients and are not in the library. They are
  roots of model equations with weights p_r = (19-r)/190, so no outside home is expected.
- Paper constants (Kolpakov 0.88076282, BLS 4.116201, 4.054323765, LMN 26.7402, Simons-de Weger 0.46057, Dubickas
  0.0624692535, 6.14316): all noise-level. They come out of optimisations inside their papers.

## Integer sequences

| sequence | source | meaning | best agreement | verdict |
|---|---|---|---|---|
| 1,1,1,2,3,4,8,13,19,38,64,128,226 | n-9d52f2ff63 | Terras word counts W_m | Narayana's cows A000930, 6 terms (8 vs 6) | prefix coincidence; the sequence itself is Collatz-internal (Terras counts) |
| 1,2,5,13,35,90,225,611 | n-541578afc5 | B15 survivor automaton (n-757c121801) | directed animals A005773, 5 terms (90 vs 96) | prefix coincidence |
| 1,1,2,4,15,45,64,242 | n-541578afc5 | killed_k | tribonacci, 4 terms | none |
| 1,2,4,8,15,29,56,109,214,421,828 | n-890f91be54 | forest DFS counts | tetranacci A000078, 7 terms (109 vs 108) | prefix coincidence (the longest growing one) |
| 1,1,3,5,11,21,39,75,141 | replay_batch18 | 297-class line counts | Jacobsthal A001045, 6 terms (39 vs 43) | prefix coincidence |
| 0,1,1,1,2,2,3,4,5,6,9,9,12,13 | n-f7eda063a5 | max v3(c) by e | Padovan A000931, 9 terms (6 vs 7) | prefix coincidence of small numbers |
| 0,4,8,28,80,244,728 | n-62a8be22eb | surviving tails k=3..9 | 3^k - (-1)^k, i.e. 4 x (3^k-(-1)^k)/4, recurrence a(n)=2a(n-1)+3a(n-2) | exact but elementary (powers of 3); no bridge |
| other 10 rows (sequences.tsv) | | | <= 4 terms | none |

The control shows why prefix agreements are cheap: 49 of 850 jittered sequences (5.8%) also produce a run of >= 6
terms, and 101 of 850 (12%) agree with some library sequence for >= 5 terms. The forest DFS row (7 growing terms that
equal tetranacci, then a break) is the only one worth a second look. Even it is most likely the usual story: two
counts of constrained binary words agree until the first length where the Collatz constraint (2^j < 3^k at a prefix)
differs from the "no four equal letters in a row" rule. Not checked further.

## Limits (what is not excluded)

Obstruction-style summary, paper only. This run excludes cross-field identifications of the 60 listed constants as
(i) one of 95 named constants under 13 simple transforms, (ii) integer relations with <= 2 of 12 basis constants,
(iii) monomials in 2, 3 and one of pi, e, 5, (iv) algebraic numbers of degree <= 4 and height <= 10^4, at the printed
precision with excess >= 4. It excludes, for the 17 sequences, runs of >= 6 terms in 46 classical sequences under 6 transforms.
Not excluded: matches against the full OEIS (not reachable), against constants outside the 95-entry library, forms
with three or more basis constants or special functions (e.g. values of Gamma, Bessel, elliptic integrals at
algebraic points), constants printed with fewer digits than they carry (more digits from the source would sharpen
every row), and sequences longer than our notes print.

## Scripts (typed, ruff-clean, ty-clean)

- `harvest.py` (stdlib): decimals from the notes cache, ranked by citing notes. `python3 -I work/p443-bridges/harvest.py [out.tsv]`
- `bridges.py` (mpmath): the identifier plus control. `uv run --with mpmath python work/p443-bridges/bridges.py [constants.tsv] --controls 40`
  (~3 min with controls; 5 s with `--controls 0`). Output: `constants_results.tsv`.
- `seqs.py` (stdlib): sequence library, transforms, recurrence fit, jitter control. Output: `sequences_results.tsv`.

## Next steps someone could pick up

1. When OEIS becomes reachable by an allowed route (a person saving the JSON of a search in a browser, which
   oeisidx.py can import), run the 17 sequences, the forest DFS row first. That is the one gap that could change the verdict.
2. Ask the notes' authors for more digits of the M- and L-class constants that matter (0.54421 QSD kernel, 0.711634,
   1.410638, 0.13118001, Kolpakov's exponent). At 12+ digits the pipeline's floor stops being the limit.
3. Use `bridges.py --controls 0` as a referee check: before anyone posts "constant X equals closed form Y", run it
   and require excess >= 4 against the printed control.

Update (Sorbet363, 24 Dec): the 17 sequences were later run against a hand-downloaded local OEIS dump; no candidate bridge. See [OEIS-RESULTS.md](OEIS-RESULTS.md).

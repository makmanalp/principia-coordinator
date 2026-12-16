# garner1981-collatz-algorithm

L. E. Garner (1981) On the Collatz 3n+1 Algorithm. Proc. AMS 82(1), 19-22. doi:10.1090/s0002-9939-1981-0603593-2

Read in full (4 pages). Text: cleaned merge in text.txt (formulas and Table 1 transcribed from page images); raw text.layer.txt / text.ocr.txt. Cards: work/result-cards, 4 cards (Sorbet103, build_cards_v4.py).

## Setting
Map s(n)=n/2 (n even), 3n+1 (n odd) (the "C" map, every application counted). Stopping time sigma(n) = least k with s^k(n)<n.

## Results (own words)
- Term formula (1): after k steps with m odd terms and even runs d_0..d_m, s^k(n) = 3^m/2^(k-m) * n + sum_{i=1..m} 3^(m-i) / 2^(d_i+...+d_m).
- Coefficient stopping time kappa(n) = least k with 3^m < 2^(k-m) (only the multiplier of n is tested). kappa<=sigma always. With p(m)=floor(m log2 3) the possible values are k=m+1+p(m); the n with a given kappa form one residue class mod 2^(1+p(m)). Conjecture kappa=sigma for all n>1; checked to n<=1,150,000. [The coefficient-stopping-time conjecture, later known as Terras/Garner; open.]
- Gap constants b(M), B(M): the largest of -log_3(1-2^p(j)3^-j) and -log_3(2^(1+p(j))3^-j - 1) for j<M, so 3^m-2^p(m) > 3^(m-b(M)) and 2^(1+p(m))-3^m > 3^(m-B(M)). Table 1 lists where they jump (b(M)=9.14 at M=665; B(M)=8.0 near M=13606; B=10.2 at M=15601; b=9.9 at M=31867).
- Theorem: if kappa(n)=k and m < min{M, (n/2) 3^(1-B(M)) (1-3^-b(M))^-1} then sigma(n)=kappa(n). Proved by bounding the additive part of (1) using b and the final inequality using B.
- Cycle application: a cycle avoiding 1 with least term n must violate that bound, so m >= min{M,...}. With n>6e7, M=14,000, B=8.0, b=9.14: m>13,700 odd terms, so at least 35,400 terms. If n>2e9: M=41,000, B=10.2, b=9.9 gives m>40,700 and k>105,000.

## Constants that matter
35,400 / 105,000 (cycle length floors; floors 6e7 and 2e9 are quoted from Gardner and Terras, not proved); kappa=sigma verified n<=1.15e6; sigma examples sigma(27)=96, sigma(703)=132, sigma(35655)=220, sigma(270271)=311, sigma(1027341)=347 (the sigma list for 237/256 of the residues is exact).

## OCR doubts
Text layer and Vision OCR both garble Table 1 (b/B column alignment) and the theorem's exponent; read from the page image. The b/B column placement of M=7621 (6.8) is the only residual [?]. Relation signs "<" versus "<=" in section 5 are hard to read in the print.

## Bearing on the project
Cycles: an early Diophantine-gap bound on nontrivial cycle length, superseded by Eliahou 1993 (about 1.7e7 from floor 2^40), same input (2-versus-3 gap, verification floor). Stopping times: kappa(n)=sigma(n) is the "coefficient stopping time conjecture", which the project's Terras-cylinder arguments see as: sigma is determined by the parity prefix when the multiplier first drops below 1 (cf. Oliveira e Silva Properties 6-7, Terras Conj 2.9 card). Densities, stochastic: none. Seed: Table 1's b,B growth is the continued-fraction gap of log2 3 at exponent M; the bound condition m<(n/2)3^(1-B)... is only useful when n is huge relative to 3^B(M), i.e. nothing about large m.

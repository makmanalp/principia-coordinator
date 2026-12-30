# krasikov-lagarias-2003-difference-inequalities

Ilia Krasikov, Jeffrey C. Lagarias (2003). Bounds for the 3x+1 problem using difference inequalities. Acta Arithmetica 109(3), 237-258.
DOI 10.4064/aa109-3-4; OpenAlex W2093458350. PDF from IMPAN (CC BY), fetched 30 Dec 2026. Article page: https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/109/3/81918/bounds-for-the-3x-1-problem-using-difference-inequalities; free download https://www.impan.pl/shop/en/publication/transaction/download/product/81918. Full text extracted into text.txt.

## Main results (paraphrased; see the PDF for exact statements)
- **Setting** (pp. 237-238): the counting function pi_1(x) of integers below x reaching 1. Krasikov (1989) used systems I_k of difference inequalities (mod 3^k); Krasikov got x^0.43 (k=2), Wirsching x^0.48 (k=3), Applegate-Lagarias (1995) x^0.81 (k=9) via nonlinear programming after a truncation step.
- **Main theorem / method** (p. 238 on): the nonlinear-programming lower-bound method is extended directly to the original systems I_k, which contain "advanced" variables (no truncation needed), giving linear-program families L_k(lambda) with growth constant lambda and gamma = log2(lambda).
- **Numerical result** (Section 6): computations by Applegate for 2 <= k <= 11 give pi_1(x) > x^0.84 for all sufficiently large x, the best published explicit exponent at the time. The authors hope for x^(1-eps) from larger k.
- Experiments suggest a second family (L^EL) gives no better bounds for 2 <= k <= 5 (k=5 the computability limit).

## Relevance to the project
Density lower bound for integers reaching 1 (x^0.84); the benchmark exponent for density-of-convergers arguments. Project notes: n-8e74a57977 and n-c2d58a7162 (literature-b pins on Krasikov-Lagarias and Applegate-Lagarias).

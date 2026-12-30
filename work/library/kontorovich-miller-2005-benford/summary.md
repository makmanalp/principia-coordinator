# kontorovich-miller-2005-benford

Alex V. Kontorovich, Steven J. Miller (2005). Benford's law, values of L-functions and the 3x+1 problem. Acta Arithmetica 120(3), from p. 269.
DOI 10.4064/aa120-3-4; OpenAlex W1987331682. PDF from IMPAN (CC BY), fetched 30 Dec 2026. Article page: https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/120/3/82020/benford-s-law-values-of-l-functions-and-the-3x-1-problem; free download https://www.impan.pl/shop/en/publication/transaction/download/product/82020. Full text extracted into text.txt.

## Main results (paraphrased; see the PDF for exact statements)
- **Aim** (pp. 269-270): show that values of L-functions near the critical line, and the ratio of observed to predicted values of 3x+1 iterates, obey Benford's law.
- **Method**: logarithms become equidistributed mod 1; main term is a Gaussian handled by Poisson summation, errors controlled by Hejhal's refinement (L-functions) and by the discrepancy of k log_B 2 mod 1 (3x+1), which needs log_B 2 irrational of finite type.
- **Theorem 5.3** (3x+1, (5.8)): for B with log_B 2 irrational of finite type kappa (e.g. any integer B not a perfect power of 2), for [a,b] in [0,1], lim_{m->inf} P( log_B( x_m / ((3/4)^m x_0) ) mod 1 in [a,b] ) = b - a; so the ratio of actual to expected iterate after m steps is Benford. The 3x+1 side models parity by random choices (a stochastic model, not a statement about all orbits).
- Appendix A: values of characteristic polynomials of unitary matrices are Benford; conjecture for L-functions on the critical line.

## Relevance to the project
Stochastic-model / equidistribution side of Collatz. Compare Lagarias-Soundararajan 2006 (note n-cb250de1fb, which contrasts its Benford result with Kontorovich-Miller).

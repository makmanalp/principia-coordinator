# bell-lagarias-2015-natural-boundaries

Jason P. Bell, Jeffrey C. Lagarias (2015). 3x+1 inverse orbit generating functions almost always have natural boundaries. Acta Arithmetica 170(2), from p. 101.
DOI 10.4064/aa170-2-1; OpenAlex W1771617140. PDF from IMPAN (CC BY), fetched 30 Dec 2026. Article page: https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/170/2/82190/3x-1-inverse-orbit-generating-functions-almost-always-have-natural-boundaries; free download https://www.impan.pl/shop/en/publication/transaction/download/product/82190. Full text extracted into text.txt.

## Main results (paraphrased; see the PDF for exact statements)
- **Objects** (p. 102): backward-orbit generating functions f_{k,m}(z) = sum of z^n over n in O^-_k(m) cap N+, for the 3x+k map T_k (k = +-1 mod 6), analytic in the unit disk.
- **Theorem 1.1** (p. 104): for a finite union S of backward orbits of T_k, the generating function g(z) of S cap N+ is rational if and only if, beyond some point, S coincides with a union of residue classes mod |k| (g minus a rational function of the shape sum z^a/(1 - z^|k|) is a polynomial). Combined with the Polya-Carlson dichotomy (rational or the unit circle is a natural boundary), for each k coprime to 6 and almost all m >= 1 the function f_{k,m} has the unit circle as natural boundary.
- Also treats the 3x-1 problem (three known cycles {1}, {5,7,10}, {17,...,34}), the involution J(x) = -x conjugating T_k and T_{-k} (negative orbits), and uses the Skolem-Mahler-Lech theorem.
- Consequence for the conjecture: the 3x+1 conjecture says f_{1,1}(z) = z/(1-z), which is rational; the exceptional m (possibly 1, 2, 4, 8) are exactly the ones where rationality is not excluded.

## Relevance to the project
Analytic obstruction: a natural boundary shows backward orbits are not 'eventually periodic sets' for almost all m. Project notes: n-9cba01622e (arXiv pin), n-433b909196 (theorem map).

# simons-deweger-2005-m-cycles

John Simons, Benne de Weger (2005). Theoretical and computational bounds for m-cycles of the 3n+1 problem. Acta Arithmetica 117(1), 51-70.
DOI 10.4064/aa117-1-3; OpenAlex W2117023484. PDF from IMPAN (CC BY), fetched 30 Dec 2026. Article page: https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/117/1/82263/theoretical-and-computational-bounds-for-m-cycles-of-the-3n-1-problem; free download https://www.impan.pl/shop/en/publication/transaction/download/product/82263. Full text extracted into text.txt.

## Main results (paraphrased; see the PDF for exact statements)
- **m-cycles** (pp. 51-53): a cycle with m local minima, K odd and L even steps; Lambda = (K+L) log 2 - K log 3. Steiner (1977) excluded nontrivial 1-cycles, Simons (2004) 2-cycles.
- **Results** (p. 51-52): (1) an upper bound for Lambda exponential in K from the cycle structure; (2) a lower bound for Lambda subexponential in K from transcendence theory (linear forms in logarithms); (3) hence upper bounds for K, L and the minimal element x_min, apparently exponential in m; (4) for small m (up to 68) brute force plus diophantine approximation of log 3/log 2 (continued fractions, lattice reduction) gives lower bounds on K, L that exceed the upper bounds, so no nontrivial m-cycles for m <= 68; for medium m (up to 515620) the upper bounds improve but stay exponential in m. (Simons 2008, Acta Arith 131, quotes m <= 75 as the later figure.)
- Uses Crandall's lemma with a verified lower bound X0 for x_min.

## Relevance to the project
Cycle-exclusion for small m: the main published route to 'no nontrivial m-cycle for m <= 68'. Project notes: n-f37969be24 (literature-b primary read, Thm 3), n-d264cc6bd2 (audit of it).

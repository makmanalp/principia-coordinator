# simons-2008-exotic-collatz-cycles

John L. Simons (2008). Exotic Collatz cycles. Acta Arithmetica 134(3), from p. 201.
DOI 10.4064/aa134-3-1; OpenAlex W2169284412. PDF from IMPAN (CC BY), fetched 30 Dec 2026. Article page: https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/134/3/82029/exotic-collatz-cycles; free download https://www.impan.pl/shop/en/publication/transaction/download/product/82029. Full text extracted into text.txt.

## Main results (paraphrased; see the PDF for exact statements)
- **Setting** (p. 201): the px+q problem (p >= 5 prime, q odd, gcd(p,q)=1): x -> x/2 or (px+q)/2. Cycles with gcd(x_i,q)=1 are primitive; an m-cycle is trivial if it is a multiple of an m*-cycle with m* < m.
- **Cycle equations** (p. 201): in an m-cycle (p-2) x_i = a_i 2^{k_i} - q, giving a diophantine system for (a_i, k_i, l_i). Lemma 1 / Corollary 2: a 1-cycle exists iff there are k, l and odd r with 2^{k+l} - p^k = q r and x_0 = (p^k - 2^k) / ((p-2) r) odd; this gives a primitive 1-cycle exactly when x_0 = (p^k - 2^k) q / ((p-2)(2^{k+l} - p^k)) is an integer coprime to q.
- **Results** (p. 202): for every p there are infinitely many q with a primitive 1-cycle (Lemma 3 with q = v/gcd(u,v)); for every p and d > 0 infinitely many px+q problems have more than d primitive cycles; conditionally on infinitude of S(p) (primes q with 2^{k+l} - p^k = q, k >= 2; conjectured), also with q prime.
- Fits Matthews' conjectures (almost all trajectories divergent for p >= 5; finite number of cycles); cites Lagarias, Brox, Simons-de Weger and Belaga-Mignotte.

## Relevance to the project
Counting cycles of px+q maps; side material for 'how many cycles can a generalized map have'. No project notes found citing it.

# thomas-2017-nonuniform-orbits

Alain Thomas (2017). A non-uniform distribution property of most orbits, in case the 3x+1 conjecture is true. Acta Arithmetica 178(2), from p. 125.
DOI 10.4064/aa8385-9-2016; OpenAlex W2308211480. PDF from IMPAN (CC BY), fetched 30 Dec 2026. Article page: https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/178/2/92112/a-non-uniform-distribution-property-of-most-orbits-in-case-the-3x-1-conjecture-is-true; free download https://www.impan.pl/shop/en/publication/transaction/download/product/92112. Full text extracted into text.txt.

## Main results (paraphrased; see the PDF for exact statements)
- **Theorem 1** (p. 125): let O_n be the orbit of n under T (3n+1 for odd n, n/2 for even n), c_i(n) the number of orbit elements = i mod 18, I = {1,5,7,11,13,17}. Let W be the set of n whose orbit reaches 1 and whose odd-residue proportions c_i / sum_{j in I} c_j stay below 1/6 + 0.0215 for all i in I. Then #(W cap [1,N]) <= N^0.9999 for large N. So (if the conjecture holds) most orbits are non-uniform in the residue classes mod 18.
- **Remark 2** (p. 126): the statement stays true when "reaches 1" is replaced by "reaches a fixed n_0".
- **Method** (pp. 126-127): same as Krasikov-Lagarias: describe the antecedents of 1 under Sinai's map S(n) = (3n+1)/2^k on Pi = {1,5,7,11,13,17} + 18Z by n_alpha = (2^{eps_1+...+eps_alpha} - ...)/3^alpha, with the choices of eps governed by the residue of n_j mod 18; Lemma 3 gives two-sided size estimates for n_alpha. Residue 7 mod 18 forces large steps, which is why c_7 is small in the example.
- Numerical example for n <= 26 (Remark 2) illustrates the c_i counts.

## Relevance to the project
Conditional/density statement about residue distribution mod 18 of orbits; uses the Krasikov-Lagarias antecedent technique. Appears in project note n-6afe26e238 (arXiv:1512.05852 version).

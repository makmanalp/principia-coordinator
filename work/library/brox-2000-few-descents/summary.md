# brox-2000-few-descents

T. Brox (2000). Collatz cycles with few descents. Acta Arithmetica 92(2), 181-188.
DOI 10.4064/aa-92-2-181-188; OpenAlex W898122667. PDF via IMPAN -> matwbn.icm.edu.pl (DML-PL), fetched 30 Dec 2026 (IMPAN download link https://www.impan.pl/shop/en/publication/transaction/download/product/111840 answers 302 to https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9229.pdf). Article page: https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/92/2/111840/collatz-cycles-with-few-descents (CC BY stated for the article). Full text extracted into text.txt.

## Main results (paraphrased; see the PDF for exact statements)
- **Setting** (p. 181): T1 on odd integers, 2^{k(x)} T1(x) = 3x+1; an odd x is descending if k(x) >= 2; delta(Gamma) is the number of descending elements of a cycle Gamma (period |Gamma|).
- **Theorem 1.1**: the number of Collatz cycles with delta(Gamma) < 2 log |Gamma| is finite. Generalizes Steiner's theorem that the only positive cycle with delta = 1 is the fixed point 1 (p. 181-182).
- **Corollary 1.2**: for each fixed nu >= 1, only finitely many Collatz cycles have delta <= nu.
- **Method** (Section 2): cycle existence as a divisibility problem M x_i = phi_{n-1}(k_{i+1},...,k_{i+n-1}) with M = 2^k - 3^n; Section 4 sketches the extension to 3x+d maps.

## Relevance to the project
Finiteness of cycles with few descents; companion cycle-exclusion result to Simons-de Weger 2005.

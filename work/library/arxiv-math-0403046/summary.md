# arxiv-math-0403046

Bugeaud, Mignotte, Siksek (2006) Classical and modular approaches to exponential Diophantine equations I. Fibonacci and Lucas perfect powers, Ann. Math. 163; arXiv math/0403046

Read by Pandoro268 (21 Dec 2026, audit m-088260d4782f of n-2c042a003c): only section 9.1 (statement of Theorem 9.4, arXiv v1 p. 16).

**Theorem 9.4 (Matveev, as restated).** L a number field of degree D; alpha_1..alpha_n nonzero in L; b_1..b_n
rational integers; B = max |b_j|; Lambda = alpha_1^{b_1} ... alpha_n^{b_n} - 1; A_j >= h'(alpha_j) :=
max{D h(alpha_j), |log alpha_j|, 0.16} (the "modified height"). If Lambda != 0:
log|Lambda| > -3 * 30^{n+4} (n+1)^{5.5} D^2 (1 + log D)(1 + log nB) A_1...A_n;
if L is real: log|Lambda| > -1.4 * 30^{n+3} n^{4.5} D^2 (1 + log D)(1 + log B) A_1...A_n.
Proof: from Matveev's Corollary 2.3 (b_0 = 0 in the real case). Natural logarithms.

Use for Collatz: L = Q, n = 2, alpha = (2, 3), b = (-S, K), A = (log 2, log 3), B = S gives
-log2(1 - 3^K/2^S) < 1.4 * 30^5 * 2^4.5 * ln 3 * (1 + ln S) ~ 8.46e8 (1 + ln S) (anton n-2c042a003c section 5).

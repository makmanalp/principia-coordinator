# lokam2009-rigidity-monograph

Lokam. Complexity lower bounds using linear algebra. Foundations and Trends in TCS 4(1-2) (2009) 1-155, doi:10.1561/0400000011. Full text (fetched by the user 20 Dec 2026). Read: contents, Section 2.2 theorem statements, Section 3.2 through Lemma 3.7. Not read: Sections 4-7. No mention of Hankel or Toeplitz matrices anywhere in the text.

- Thm 2.1 (Valiant): a linear circuit of size s, depth d gives R_A(s log t / log d) <= 2^{O(d/t)} n; so R_A(eps n) >= n^{1+delta} forces size Omega(n log log n) at log depth.
- Thms 2.5, 2.7, 2.8, 2.9: explicit bounds R_A(r) >= (n^2 / 4(r+1)) log(n/r) (Cauchy, code generator, prime-order Fourier, Vandermonde on distinct positive reals), all by "every submatrix is nonsingular" plus an untouched-submatrix count.
- Def 3.2: l2-rigidity l2-Rig^2_A(r) = min over rank(B) <= r of the squared Frobenius distance; bounded-change rigidity R_A(r, theta).
- Lemma 3.5: l2-Rig^2_A(r) = sum_{i>r} sigma_i(A)^2 (Eckart-Young via Hoffman-Wielandt).
- Lemma 3.6, 3.7: rank(B) >= ||B||_F^2 / ||A||^2 for a submatrix B of A; rank(B) >= Re<A,B> / (||A|| ||B||).
- Why it matters here: anton's approximate Hankel target is a Frobenius error at rank <= N/16. Over the reals the least possible such error is exactly the singular-value tail of the window (Lemma 3.5), so it can be COMPUTED, with no construction: a floor for every real low-rank approximant, in 3x+1 and in the controls. Caveat: anton's criterion needs structured approximants (integral, parity conditions), so the tail is a lower bound on his error, not a proof of his target.
- The explicit-bound technique (all minors nonzero) is the same shape as anton's exact Hankel rigidity theorem.

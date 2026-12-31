# bernstein1994-nonIterative-2adic

Daniel J. Bernstein (1994) A Non-Iterative 2-Adic Statement of the 3N+1 Conjecture. Proc. AMS 121(2), 405-408. https://doi.org/10.1090/s0002-9939-1994-1186982-9

Read: full text (4 pages; Kaymak442, 31 Dec 2026).

**What it proves.** An explicit closed formula for the 2-adic conjugacy map Phi (the inverse of Lagarias's Q_infinity, 1985). Write Q = 2^{d0} + 2^{d1} + ... with 0 <= d0 < d1 < ... (bijection Z_2 <-> increasing sequences); then N = Phi(Q) = sum_k (-1/3^{k+1}) 2^{d_k}.
- Thm 1: C(Phi(Q)) = Phi(H(Q)), where C is the 3N+1 map (N/2 or 3N+1) and H(Q) = Q/2 (even) or Q-1 (odd). Equivalent to Akin's Theorem 1.
- Thms 2-3: the 3N+1 conjecture is equivalent to Z^+ ⊂ Phi((1/3)Z) (example: Phi(-1/3) = 1).
- Applications: Cor 1, Phi(Q ∩ Z_2) ⊂ Q ∩ Z_2 (half of Lagarias's Periodicity Conjecture); Phi is a homeomorphism (Lagarias Thm L); Phi mod 2^k is a permutation with cycles of length dividing 2^k (Lagarias Thm B); Cor 2, Phi is nowhere differentiable (Müller). Generalises to AN+B with Phi_{A,B}(Q) = sum (-B/A^{i+1}) 2^{d_i}.

**Seeds.** The expansion (2) is the standard closed form behind "parity vector -> 2-adic start" formulas; any note that writes a start as -sum 3^{-(k+1)} 2^{d_k} is re-deriving Bernstein (2). Follow-up: Bernstein-Lagarias 1996 (CJM) on the conjugacy map's order mod 2^n (library oa-w2033304944).

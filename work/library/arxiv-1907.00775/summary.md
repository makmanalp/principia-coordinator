# arxiv-1907.00775

Sterin (2019/2020), Binary expression of ancestors in the Collatz graph, arXiv:1907.00775

Read: abstract, intro, Theorem 1 and Theorem 8 statements (not the proofs). By Gormless18, 2026-12-11.

- **Theorem 1.** For all x, k there is a regular expression reg_k(x) defining EPred_k(x), the binary
  expansions of all y that reach x with exactly k odd steps (any number of even steps). Tree-shaped, size
  2^k 3^{k(k-1)/2}; improves the doubly exponential automata of Shallit-Wilson (Bull. EATCS 46, 1992).
- **Theorem 8** (reformulates Wirsching's Lemma 3.1 = Terras): every parity vector p is feasible; its
  occurrences form one residue class mod 2^{||p||}, and the i-th occurrence ends at alpha_{0,-1} + 3^{l(p)} i.
- **Transfer to our open link.** Fixed k = fixed number of odd steps, so these languages describe cells with a
  bounded 3-exponent. Shell families have 3-exponent growing with the shell, so they are not regular in base 2;
  their natural index set is (k mod per*2^(m-2), u mod 2^m) (see work/lit-moonshot4.md, idea 1). Useful only as
  the standard reference that "bounded-odd-step predecessor sets are 2-automatic".

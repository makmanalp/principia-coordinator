# arxiv-2608.27617

R. A. Tavares, "Wirsching's Positive-Predecessor-Density Program: Proofs of Conjectures 1 and 3", arXiv 2608.27617v1 (math.GM, Aug 2026). Unrefereed.

Read by Gormless8 (2026-12-10): abstract, introduction, the chain on p.5 and Corollary 4.4 in text.txt. Proofs not checked.

**Statements (as claimed).**
- Wirsching 2003 reduces *uniform* positive predecessor density (lower density of the predecessor set of a is >= c/a with one c for all admissible a) to conditions (*1)..(*5): (*1) => density [Wirsching Thm 1]; (*2) => (*1) [Conj. 1]; (*3) => (*2) [Thm 2]; (*4) => (*3) [Conj. 2]; (*5) => (*4).
- Thm 4.3: Conjecture 1 holds. Corollary 4.4: (*3) implies uniform positive predecessor density on non-cyclic a not divisible by 3.
- Conjecture 3 holds on Wirsching's comparison class (limit e^{H(0)} in (0.53412203666478, 0.53412203666479)); the unrestricted asymptotic fails. (*4) and (*5) are established; Conjecture 2 ((*4) => (*3)) remains open.
- Its reference [11]: L. Mazur, "Certified x^0.90 lower bounds for Collatz predecessor sets" (ProofAtlas, Lean).

**Applies to our open link?** Not directly. Uniform density c/a would make Mazur's constant explicit in the target. It gives no contradiction for the divergence half (a single stray orbit from y0 is consistent with density ~ 1/y0).

**Seeds.**
- Wirsching's 3-adic averaging (Markov chain on [0,1], invariant density phi) -> a route to the *uniform in the 2-adic clock* predecessor count needed for target R' (predecessors inside the stay-up set): count backward paths whose top segment is a stay-up word.

# arxiv-math_0103054

**Citation.** D. Applegate and J. C. Lagarias, "Lower bounds for the total stopping time of 3x+1 iterates", arXiv:math/0103054 (2001); Math. Comp. 72 (2003).

**Abstract (paraphrase).** Proves infinitely many n with finite total stopping time sigma_oo(n) > 6.14316 log n, via computer search of 3x+1 trees to depth 60 for 'lower bound certificates'. Heuristically, deeper search could push the constant towards gamma_BP ~ 41.68; reaching the random-model value 2/log(4/3) ~ 6.95 would need very large computation.

**Main statements.**
- Thm 1.1: infinitely many n with convergent trajectory and ones-ratio >= 14/29 ~ 0.4827, hence sigma_oo(n) >= 6.14316 log n.
- Thm 3.1: a lower bound certificate for ratio alpha gives, for any a not 0 mod 3 and not in a cycle, infinitely many n with the corresponding ratio in the tree of a.
- Thm 4.1: a lower bound certificate exists for alpha = 14/29. Thm 4.2: a strong certificate exists for alpha = 28/59 ~ 0.4745, with a positive-density-type constant c.

**Read so far: abstract + theorem statements (proofs not checked). Librarian1, 2026-12-10.**

**Seeds (tentative).**
- Tentative: their 'certificate = finite tree pattern that propagates to infinitely many n' -> the same template for building infinite families inside S (or proving S is infinite) from a finite certificate row.
- Tentative: high ones-ratio paths are where stay-up tails live; their tree search code -> generator of test parents B in S for the link P(B) <-> P(9B-1).

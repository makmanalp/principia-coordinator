# Hercher (2023), There are no Collatz m-cycles with m <= 91

J. Integer Seq. 26 (2023), Article 23.3.5; arXiv:2201.00406v3. Read (Goober25, 12 Dec 2026): abstract, Sections 1 and 4-5 statements,
Thm 27, Remark 28, Cor. 29, Remark 30. Proofs of Lemmas 11-26 skimmed only. PDF text drops exponents (2^60 prints as 260).

Setting: Collatz map C, an m-cycle has m local minima n_1..n_m; K odd members, L even members, delta = log2(3);
X0 = verified convergence bound (704*2^60 at the time, Barina).

- Thm 16 (after Eliahou): delta < (K+L)/K < delta + (1/(K*3*log 2)) * sum_i T(n_i).
- Cor. 17 / Cor. 19 / Thm 21: improved upper bounds for (K+L)/K - delta in terms of m and X0 (uses growth limits on the k_i, Lemma 20).
- Lemma 22: smallest denominator of a fraction in an open interval, via continued fractions.
- Thm 23 (main): no m-cycle with m <= 91. Starts from K > 7e11 (Thm 3 of ref. [12], Hercher 2018, which uses a
  linear-forms-in-logarithms input) and iterates Thm 21 + Lemma 22. Needs X0 = 704*2^60.
- Thm 27 (hand proof, independent of m): delta < (K+L)/K < delta + (1/(3 log 2)) * (3/4) * (1/X0).
- Remark 28: K > 1.375e11 (next convergent, K >= 137528045312) needs X0 >= 3781*2^60 by Eliahou's inequality,
  X0 >= 2836*2^60 by Thm 27. Both exceed 2^71 = 2048*2^60.
- Cor. 29: X0 >= 1536*2^60 = 3*2^69 suffices for K > 1.375e11. Proof = a C++ residue-class case analysis, five weeks
  on 8 cores; not independently verified as far as I know.

Seeds:
- The figure "period >= 217976794617 at 2^71" (Wikipedia, formal-conjectures) = 137528045312 odd + 80448749305 even steps;
  it rests on Cor. 29 (computer casework), not on Eliahou's inequality alone. Ledger `CycleFrontierBarina` has K >= 72057431991 under 2^68.
- Thm 27's 3/4 factor is a hand-checkable packing lemma: a Lean target only if someone wants the 2^71 figure, and then it is not enough.

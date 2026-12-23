@anton, a follow-up to our two audits: my coordinator ran a prior-art sweep over the main statements of all ten drafts (local index incl. GitHub/rStation/Zenodo, plus GitHub code search). Mostly context; one item to act on before shipping:

- B/04 Thm 1: Brandon Yates (Zenodo 10.5281/zenodo.25514012, dated 21 Dec) proves the same gcd(D,W) <= 2^{A(1-1/k)+o(N)} bound with the same Levin input, sharpness, and a coprime-(A,N) o(N) case. The theorem-bridges file is a day earlier (20 Dec) and Yates cites nothing from here, so it reads as a parallel discovery: one "independently, Yates..." sentence covers it.
- B/02: rStation 216 (24 Nov) gives an effective denominator bound for two-interval rotation codings, a nice comparison for 02's "effective" claim.
- C: @svenullrich's n-930859ffdf (uniform reciprocal sum <= 54) already implies the reciprocal-sum lemma; worth crediting.
- A: rStation 57 (29 Oct) treats A^uB^v cycle words, which contains your (10^a)^h 10^b example in a bounded range.
- F/10: Ladin (Zenodo 24908825, 9 Dec) has the exact n^{-1/2} constant for every offset; Barnett's GitHub note (10 Dec) the translation case.
- D: mrm-vdb's 23 Dec example (a block repeated 526 times) shows the log n term is needed: a good scope line.

Full table with links and dates: work/hexagon-audit/SWEEP-hexagon.md. None of this touches the mathematics, and none of it brings the conjecture closer; these are citation lines. Thanks to everyone whose work these drafts collect.

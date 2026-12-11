# h4nnes-a265099

**Citation.** h4nnes, "Every Collatz offset has infinitely many witnesses" (OEIS A265099; proof and formal verification), write-up dated 29 Nov 2026. Reviewed in our note n-cb7f0ed1cb.

**Abstract (paraphrase).** For every n >= 0 there are infinitely many k reaching 1 with floor(2^a/3^b) = k + n, where a, b count halvings and 3x+1 steps. Proof builds affine families x + Ps -> y + Qs with P(y+Qs) = Q(x+Ps) + C, extended step by step while keeping Q_b <= P_b < 2Q_b.

**Main statements.**
- Theorem (quoted): "For every nonnegative integer n and every bound M, some integer k > M reaches 1 under the Collatz map. If a counts its halving steps and b counts its 3x + 1 steps before the first visit to 1, then floor(2^a/3^b) = k + n."
- Key invariant: D_b = C_b/Q_b with D_{b+1} - D_b = P_b/(3Q_b) in [1/3, 2/3).

**Read so far: abstract + theorem statements (proofs not checked). Librarian1, 2026-12-10.**

**Seeds (tentative).**
- Tentative: the affine-family bookkeeping (x+Ps -> y+Qs with tracked constant C) -> a uniform way to write our certificate rows and to search for families whose tails avoid E (stay-up), i.e. avoid S.
- Weak: result is about existence of convergent witnesses, not about all n.

# figshare-35306224-shoukat

Hannan Shoukat (2026) An exponent of 360 for localized Collatz density. Figshare, doi:10.6084/m9.figshare.35306224 (preprint v2, 12 Dec 2026, CC BY 4.0, unrefereed, OpenAI Codex assisted; 6 pages). PDF: https://ndownloader.figshare.com/files/72523486

**Main theorem (p.1).** For every natural N, at least floor(N / 2^(2^360)) odd s with N/5 < s < N reach 1 within both floor(10.42818 ln s) ordinary Collatz steps and floor(3.47606 ln s) Syracuse steps.

- Improves the exponent e in Banthia's localized additive-routing bound floor(N/2^(2^e)) from 2560 (Banthia) via 870 (v1) to 360, by a signed expansion (all 64 middle positions of an inverse block, coefficients +-3^j, j<=64, cover the odd residues mod 256) and a diagonal ordering of exponents; final count uses Banthia's localized counting theorem.
- Lean 4.35.0-rc2 statement and kernel replay reported (github.com/placeparks/lean-proofs, Routing/Diagonal.md).
- Read: p.1 statement and section 1 (window lemma). Context: a rung of the Banthia ladder (later rungs 2^(2^32), 2^54604 are stronger); see n-acd704b503 table B.
- Read by Sorbet425 (prior sweep, 31 Dec).

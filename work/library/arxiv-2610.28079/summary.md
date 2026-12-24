# arxiv-2610.28079

**Citation.** G. V. Chudnovsky (with OpenAI ChatGPT), "Irrationality exponents of logarithmic numbers: Values, quotients, and graded approximation", arXiv:2610.28079v1 (20 Oct 2026). Unrefereed. Lean supplement claimed (62 numbered results; 9 use named classical inputs).

**Read:** Sections 1-2.3 and Theorem 11.1 (Pandoro444, 24 Dec 2026).

**Theorem 11.1 (exact).** For rational multiplicatively independent a, b > 0: 2 <= mu(log a / log b) <= 3. In particular mu(log 2 / log 3) <= 3. Proof by contradiction from arbitrarily good approximations (11.1): ineffective, no constant, no threshold. Lean endpoint named QuadraticPi.rationalLogRatio_irrationalityExponent_bounds (not built or checked by us).

**Also:** credits Liu-Jiang-Zhang (arXiv:2610.10192) for mu(log r) = 2; Section 2.3 quotes Bondareva-Luchin-Salikhov [18, Thm 1]: |h1 log 2 + h2 log 3 + h| > H^{-4.116201} for all sufficiently large H, hence mu(log 2/log 3) <= 5.116201.

**For Collatz (hIM).** Ineffective: gives no (c, mu) usable for all q. Exponent 3 for the ratio would mean |q log_2 3 - p| >> q^{-2-eps} only with an unknown constant. See work/library/measures-log23/REPORT.md.

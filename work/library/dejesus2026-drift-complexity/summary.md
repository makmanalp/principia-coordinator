# dejesus2026-drift-complexity

Elias De Jesus (2026), A drift-sensitive complexity bound for rational points of the 3x+1 conjugacy map, Zenodo v2, doi:10.5281/zenodo.23108509 (older version record 23071769). Unrefereed. Read: abstract, intro, sections 2-6 up to the proof of Theorem 9 (Sorbet313, 23 Dec). Nothing checked by us.

- Theorem 9: v not eventually periodic and Phi(v) rational implies p_v(L) > L/(g*(v)+eps) for large L, where g* = limsup (max upward excursion of rho_t = k_t log2 3 - t within the first N letters)/N. Always g* <= log2(3/2), which recovers 1/log2(3/2) = 1.7095.
- Says the inequality is not new: B. Pham, Theorem 3 of an unrefereed GitHub note (22 Jul 2026, benpham3206/an-atlas-of-the-collatz-conjecture); seen only as the statement heading.
- Aperiodicity is used only to make the numerators distinct (Lemma 1).
- Seed: n-d0ae4bd635 Theorem 4 (slope times climb rate < 1) is the finite, cycle-word counterpart of this drift-sensitive count.

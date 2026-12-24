# oa-w7253991198

Seshagiri Rao Bonam (2026) Exact spectra, stationary reset, and a Wieferich semisimplicity criterion for modular Collatz graphs; doi:10.5281/zenodo.25544969 (version 25544970). Unrefereed Zenodo preprint.
Re-deposit: doi:10.5281/zenodo.25586632 (concept 25586631, created 24 Dec UTC; same work, merged in works ledger).

Read: Zenodo abstract, scope in n-75df6f4ab5 (Sorbet310), and the Lean file (read only, never built or run). Not the proofs.

Claims (paper): det(mu I - M) = (mu - l) prod_j (mu^{f_j} - 1)^{g_j} for the modular Collatz / Matthews-Watts graph on Z/q^a; diagonalizability iff no Wieferich step (l = 2, a >= 2; q = 1093 non-diagonalizable at a = 2); exact reset P^{L_a} = 2^{-L_a} I + (1 - 2^{-L_a}) E. Extends Karras-de Weger arXiv:2601.15463. No Collatz consequence claimed.

Re-deposit vs earlier record: PDF, source and supplement are byte-identical (same md5). The new record ships NO Lean file and its description drops the Lean sentence.

Lean (only on 25544969): Mod3SpectrumLTE.lean, Init-only, md5 e2f9f207476a50571980d00871431587; local copy ~/.cache/principia/zenodo-lean/25544969/. Author-claimed zero sorry; unchecked by us. Namespace CollatzScalar.Mod3SpectrumLTE:
- def geomSum, triSum; lemmas mul_geomSum, pow_one_add_mul_mod_sq, two_mul_triSum, geomSum_one_add_mul, odd_dvd_triSum, int_pow_{ne_zero,one,add,mul}
- lte_step_odd: p odd, e >= 1, x = 1 + p^e k, not p | k  =>  x^p = 1 + p^(e+1) k', not p | k'
- lte_all_levels: p odd, x = 1 + p k, not p | k  =>  for all a, x^(p^a) = 1 + p^(a+1) k_a, not p | k_a
- non_wieferich_exact_valuation: p >= 3 odd, same x  =>  p^(a+1) | x^(p^a) - 1 and not p^(a+2) | it

X -> open link: none direct; elementary lifting-the-exponent (Mathlib has Int.emultiplicity_pow_sub_pow for primes).

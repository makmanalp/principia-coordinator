# CHANGES-6 (#214: `./p affine pairs`, pair-law caller census)

- principia/affine/pairs.c: C core, adapted from work/row30-donor/pairdfs.c (Dingus106) and work/b17-rec95-donor/pair95.c
  (Pandoro107). Whole line only (no trit fixing, so no u128 mulmod issue in need()); source given by X0 mod 2^64, X0 mod 3^80,
  J0, G, TB, log2(X1/S1); real price bound F; node budget; residue filter D = r mod 2^a 3^b at leaves; kids are listed
  before descent so a budget cut counts the pending subtrees (frontier) exactly and records per-top-branch status.
- principia/affine/pairs.py: Source (derives heads/TB/G/J0 from S0, S1, K, sub-line), `census` (both orientations, C or the
  pure-Python twin, identical output), TSV writer/reader (source + summary in the header), `replay` (exact identities,
  random big w, perturbations +2^20, +2^K, slope x3 must break every contact).
- cli: `./p affine pairs ...` (exit 3 on partial coverage), `--replay F.tsv [--perturb]`.
- tests/test_affine_pairs.py (10 tests, ~20 s): brute force to clock 18 (C and Python), C == Python incl. budget cuts,
  partial reporting, price/residue filters, Pandoro's D<S line result (S itself, straight, to clock 31), his crossed clock-48
  caller replayed + perturbed, TSV round trip with tampering, CLI, sub-line.
- Not reproduced by search: Pandoro's crossed clock-48 caller (6e9 nodes, about an hour); replayed from his D instead.
  Straight clock 34 with residue 82/288 takes ~60 s per orientation here.
- Dropped vs pair95.c: trit fixing (E>0), SPLIT, EST estimator, NOPRUNE, FAM labels. Row-30 Carry-price trit-class job (E>0)
  is not covered.
- Docs: affine/README.md section, SKILL.md one-liner.

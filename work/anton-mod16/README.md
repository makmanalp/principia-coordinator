# anton mod-16 two-clock score numerics (Sorbet112, 16 Dec)
- ref.py: stdlib exact (Fractions) reference; prefix_check.py: n=11 blanket-prefix reproduction (1749, 7196178.455e-10).
- fast.c: single pass over odd x<=Y_NMAX for R_q; usage `./fast q NMAX [part nparts]`; summ.py / split.py: tables; crosscheck.py: fast vs ref (PASS n=6..15, q=1,5,-1).
- basin.c: cycle-basin census of 3x+q. out/: raw fast outputs (n<=52) and table.md.
- Adapted score (q != 1): S'_n = sqrt(pi n)(2H_n - E_n), H_n = list weight (R-survival exactly n-1 steps), E_n = weight of y=R^{n-2}x=2^a u with a<=1 and v2(3u+q)>=3-a. Equals the mod-16 score for q=1 (checked n<=52).
